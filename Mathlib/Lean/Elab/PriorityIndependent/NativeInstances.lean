/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Mathlib.Lean.Elab.PriorityIndependent
public meta import Lean.Elab.Command
meta import Lean.Util.PPExt
meta import Lean.Util.Sorry

/-!
# Checking a native instance application in a definition

This reader follows the pinned Lean elaborator's cache lookup trace, emitted before the lookup
or the search can supply a dictionary. It supports a definition whose body is a single identifier
and whose elaborated value applies that constant to one instance argument. Its declaration fixes
the class and has a result type independent of the dictionary. Each checked occurrence needs one
query at the identifier's exact source range. Other routes in the command are outside this check.

`#check_instance_definition name : TypeName := callee` records the declaration and the checked
identifier's byte range in the current environment. Importing a compiled module does not replay
these records.
-/

public meta section

namespace Mathlib.Elab.PriorityIndependent.NativeInstances

open Lean Elab Command Meta

/-- A checked declaration and the half-open byte range of its native instance application. -/
structure CheckedDefinition where
  /-- Kernel name of the definition produced by the checked source command. -/
  declaration : Name
  /-- First UTF-8 byte of the checked right-hand-side occurrence in the frontend input. -/
  startByte : Nat
  /-- Byte immediately after the checked occurrence. -/
  endByte : Nat
  /-- Type of the resulting kernel definition, retained for comparison with the producer. -/
  type : Expr
  /-- Body of the resulting kernel definition, including the native dictionary. -/
  value : Expr
  deriving Inhabited

private initialize checkedDefinitionExt : EnvExtension (Array CheckedDefinition) ←
  registerEnvExtension (pure #[])

/-- Successful checks performed in this environment, without evidence from imported modules. -/
def checkedDefinitions (env : Environment) : Array CheckedDefinition :=
  checkedDefinitionExt.getState env

private def traceChildren? : MessageData → Option (Array MessageData)
  | .withNamingContext _ m | .withContext _ m => traceChildren? m
  | .tagged `trace (.trace data _ children) => if data.cls.isAnonymous then some children else none
  | _ => none

private def queryPayload? (message : MessageData) :
    Option (MessageDataContext × (Option PPContext → BaseIO Dynamic)) := do
  let .trace data (.withContext ctx (.compose (.ofFormatWithInfos marker) (.ofLazy thunk _))) #[] :=
    message | none
  guard <| data.cls == `Meta.synthInstance.cache &&
    (marker.fmt matches .text "new: " | .text "cached: ")
  return (ctx, thunk)

/-- Count observed pre-search events at the positions reported by the native command.
Both fresh and cached lookups count. Nested traces have no independent source reference and
are excluded. Counts measure attempts, without establishing choice coverage or coherence. -/
def queryCountsAt (messages : MessageLog) (fileName : String) :
    Array (Position × Option Position × Nat) := Id.run do
  let mut counts : Array (Position × Option Position × Nat) := #[]
  let mut indices : Std.HashMap ((Nat × Nat) × Option (Nat × Nat)) Nat := {}
  for batch in #[messages.reported, messages.unreported] do
    for msg in batch do
      unless msg.fileName == fileName do continue
      let some children := traceChildren? msg.data | continue
      let n := children.countP fun child => (queryPayload? child).isSome
      if n == 0 then continue
      let key := ((msg.pos.line, msg.pos.column), msg.endPos.map fun p => (p.line, p.column))
      if let some i := indices[key]? then
        counts := counts.modify i fun (start, stop, previous) => (start, stop, previous + n)
      else
        indices := indices.insert key counts.size
        counts := counts.push (msg.pos, msg.endPos, n)
  return counts

private structure NativeQuery where
  context : MessageDataContext
  goal : Expr

-- In Lean 4.34 MessageData.ofExpr holds a lazy call to ppExprWithInfos. Read its argument
-- using a printer private to this one thunk evaluation. No text is parsed or re-elaborated.
private def readQuery (message : MessageData) : CommandElabM NativeQuery := do
  let some (ctx, thunk) := queryPayload? message |
    throwError "priority-independent native instance: unsupported query event"
  let raw ← IO.mkRef (#[] : Array Expr)
  let env := ppExt.modifyState ctx.env fun fns => { fns with
    ppExprWithInfos := fun _ e => do
      raw.modify (·.push e)
      return (Format.nil : Format) }
  let ppContext : PPContext := {
    env, mctx := ctx.mctx, lctx := ctx.lctx, opts := pp.raw.set ctx.opts false }
  let _ ← thunk (some ppContext)
  let #[goal] ← raw.get | throwError "priority-independent native instance: missing typed query"
  return ⟨ctx, goal⟩

private def eventsAt (messages : MessageLog) (fileName : String) (fileMap : FileMap)
    (range : Syntax.Range) : Array MessageData := Id.run do
  let mut events := #[]
  for batch in #[messages.reported, messages.unreported] do
    for msg in batch do
      if msg.fileName == fileName && msg.pos == fileMap.toPosition range.start &&
          msg.endPos == some (fileMap.toPosition range.stop) then
        if let some children := traceChildren? msg.data then events := events ++ children
  return events

private def auditQuery (rhs : Syntax) (callee : Name) (definitionBody : Expr)
    (query : NativeQuery) (resultType? : Option Name) : MetaM Unit := do
  let ctx := query.context
  let opts := ctx.opts.setBool `trace.Meta.synthInstance.cache false
  withEnv ctx.env <| withOptions (fun _ => opts) <|
      withMCtx ctx.mctx <| withLCtx ctx.lctx #[] do
    -- Lean's message context does not carry LocalInstances. With no class-valued local
    -- declarations, the missing array is known to be empty, including for recursive premises.
    for decl in ctx.lctx do
      if (← isClass? decl.type).isSome then
        throwError "priority-independent native instance: local instance context is unavailable"
    let .app fn native := definitionBody.consumeMData |
      throwError "priority-independent native instance: missing instance application"
    unless fn.isConstOf callee do
      throwError "priority-independent native instance: definition does not use the source constant"
    let info ← getConstInfo callee
    let .forallE _ domain body .instImplicit := info.type |
      throwError "priority-independent native instance: expected one instance parameter"
    if let some resultType := resultType? then
      unless body == mkConst resultType do
        throwError "priority-independent native instance: callee has a different result type"
    unless info.levelParams.isEmpty && !body.hasLooseBVars && !body.isForall &&
        query.goal == domain && !query.goal.hasMVar && !query.goal.hasFVar &&
        !query.goal.hasSorry && (← isClass? domain).isSome do
      throwError "priority-independent native instance: the declaration does not fix this query"
    let capture ← captureRigidInstance ⟨← mkFreshId, rhs⟩ query.goal
    let verdict ← decide capture
    match verdict.decision with
    | .noInterpretation => throwError "priority-independent native instance: no admissible instance"
    | .unknown reason =>
      throwError "priority-independent native instance: incomplete evidence: {reason}"
    | .ambiguous _ _ =>
      if let some conflict := verdict.prerequisiteConflict then
        throwError "priority-independent native instance: distinct prerequisite dictionaries\
          {describePrerequisites conflict}"
      throwError "priority-independent native instance: distinct dictionaries"
    | .coherent witness =>
      unless !native.hasMVar && !native.hasFVar && !native.hasSorry &&
          (← withoutModifyingState <| withNewMCtxDepth <| withTransparency .all <|
            isDefEq witness native) do
        throwError "priority-independent native instance: native dictionary differs from verdict"

private def checkDefinition (cmd : Syntax) (resultType? : Option Name) :
    CommandElabM (Option CheckedDefinition) := do
  unless cmd.isOfKind ``Parser.Command.declaration && cmd[1].isOfKind ``Parser.Command.definition do
    throwError "priority-independent native instance: expected a definition"
  let some val := cmd[1].getArgs.find? (·.isOfKind ``Parser.Command.declValSimple) |
    throwError "priority-independent native instance: expected a simple definition body"
  let rhs := val[1]
  let some range := rhs.getRange? |
    throwError "priority-independent native instance: missing source position"
  unless rhs.isIdent && rhs.getHeadInfo matches .original .. do
    throwError "priority-independent native instance: expected a source identifier"
  let callee ← resolveGlobalConstNoOverload rhs
  let saved ← get
  try
    modify fun s => { s with messages := {} }
    withScope (fun scope => { scope with opts :=
      (scope.opts.setBool `trace.Meta.synthInstance.cache true).setBool `Elab.async false }) <|
      withoutCommandIncrementality true <| elabCommand cmd
    let messages := (← get).messages
    if messages.hasErrors then
      set { saved with messages := saved.messages ++ messages }
      return none
    let fileMap ← getFileMap
    let fileName ← getFileName
    let events := eventsAt messages fileName fileMap range
    let #[event] := events |
      throwErrorAt rhs "priority-independent native instance: expected one query at the identifier, \
        found {events.size}"
    let query ← readQuery event
    let declName ← resolveGlobalConstNoOverload cmd[1][1][0]
    let .defnInfo info ← getConstInfo declName |
      throwError "priority-independent native instance: missing definition"
    unless !saved.env.contains declName && !info.value.hasSorry && !info.type.hasSorry &&
        !info.value.hasMVar && !info.type.hasMVar do
      throwError "priority-independent native instance: expected a new, complete declaration"
    if let some resultType := resultType? then
      unless info.levelParams.isEmpty && info.type == mkConst resultType do
        throwError "priority-independent native instance: declaration has a different result type"
    liftCoreM <| MetaM.run' <| auditQuery rhs callee info.value query resultType?
    -- Restore the user's ordinary diagnostics after consuming the private capture messages.
    let requested ← isTracingEnabledFor `Meta.synthInstance.cache
    let keep := fun (m : Message) => requested || !(traceChildren? m.data).any fun children =>
      !children.isEmpty && children.all fun child => match child with
        | .trace d .. => d.cls == `Meta.synthInstance.cache
        | _ => false
    modify fun s => { s with messages := saved.messages ++
      { messages with unreported := messages.unreported.filter keep } }
    return some ⟨declName, range.start.byteIdx, range.stop.byteIdx, info.type, info.value⟩
  catch ex =>
    set saved
    throw ex

/-- Elaborate an ordinary definition and audit its single bare-identifier body occurrence. -/
def elabCheckedDefinition (cmd : Syntax) : CommandElabM Unit :=
  discard <| checkDefinition cmd none

/-- Define a constant by one audited instance application at its original source location. -/
syntax (name := checkedInstanceDefinition)
  "#check_instance_definition " ident " : " ident " := " ident : command

/-- Expected instance site in the parsed command. Synthetic or recovered syntax has no receipt. -/
def checkedDefinitionSite? (stx : Syntax) : Option Syntax := do
  guard <| stx.isOfKind ``checkedInstanceDefinition && stx.getNumArgs == 6
  guard <| stx.getArgs.all fun arg => arg.getHeadInfo matches .original ..
  guard <| stx[0].isToken "#check_instance_definition" && stx[2].isToken ":" && stx[4].isToken ":="
  guard <| stx[1].isIdent && stx[3].isIdent && stx[5].isIdent
  return stx[5]

/-- Check the active handlers and command parser for this bounded syntax on pinned Lean. -/
def hasTrustedDefinitionDispatch (env : Environment) (stx : Syntax) : Bool := Id.run do
  unless (checkedDefinitionSite? stx).isSome do return false
  let some cat := Parser.getParserCategory? env `command | return false
  let keyword := Name.mkSimple "#check_instance_definition"
  let parsers := cat.tables.leadingTable.getD keyword []
  unless cat.tables.leadingParsers.isEmpty && parsers.length == 1 do return false
  let macros := fun kind => (macroAttribute.getEntries env kind).map (·.declName)
  let commands := fun kind => (commandElabAttribute.getEntries env kind).map (·.declName)
  let declarations := commands ``Parser.Command.declaration
  let native := [`Lean.Elab.Command.elabDeclaration]
  return commands ``checkedInstanceDefinition ==
      [`Mathlib.Elab.PriorityIndependent.NativeInstances.elabInstanceDefinition] &&
    (macros ``checkedInstanceDefinition).isEmpty &&
    (Term.termElabAttribute.getEntries env identKind).map (·.declName) ==
      [`Lean.Elab.Term.elabIdent] && (macros identKind).isEmpty &&
    (declarations == native || declarations == `Mathlib.OperatorPolicy.elabDeclaration :: native) &&
    macros ``Parser.Command.declaration ==
      [`Lean.Elab.Tactic.Do.expandDefContract, `Lean.Elab.Command.expandNamespacedDeclaration]

/-- Record the checked definition and the source identifier that triggers instance synthesis. -/
@[command_elab checkedInstanceDefinition] def elabInstanceDefinition : CommandElab := fun stx => do
  let some rhs := checkedDefinitionSite? stx |
    throwError "priority-independent native instance: expected a source definition"
  unless hasTrustedDefinitionDispatch (← getEnv) stx do
    throwError "priority-independent native instance: unsupported command dispatch"
  let decl : Ident := ⟨stx[1]⟩
  let typeId : Ident := ⟨stx[3]⟩
  let fn : Ident := ⟨rhs⟩
  let typeName ← resolveGlobalConstNoOverload typeId
  let typeInfo ← getConstInfo typeName
  unless typeInfo.levelParams.isEmpty && typeInfo.type.isSort do
    throwErrorAt typeId "priority-independent native instance: expected a closed type constant"
  let cmd ← `(command| def $decl : $typeId := $fn)
  if let some entry ← checkDefinition cmd (some typeName) then
    modifyEnv fun env => checkedDefinitionExt.modifyState env (·.push entry)

/-- Literal occurrence in an ordinary, binder-free definition with a written carrier name. -/
def numeralDefinitionSite? (cmd : Syntax) : Option Syntax := do
  let `(command| def $decl:ident : $ty:ident := $rhs:term) := cmd | none
  guard <| decl.getId.isAtomic && ty.getId.isAtomic && rhs.raw.isNatLit?.isSome
  guard <| #[decl.raw, ty.raw, rhs.raw].all fun s => s.getHeadInfo matches .original ..
  return rhs.raw

-- The other official parser indexed at a numeral is BitVec's `num noWs "#" noWs term:max`.
-- Check the two actual registrations and exclude that parser on this source character.
private def trustedNumeralDispatch (env : Environment) (typeId : Name) : Bool := Id.run do
  let some commands := Parser.getParserCategory? env `command | return false
  let some terms := Parser.getParserCategory? env `term | return false
  let parsers := terms.tables.leadingTable
  unless commands.tables.leadingParsers.isEmpty && terms.tables.leadingParsers.isEmpty &&
      (commands.tables.leadingTable.getD `def []).length == 1 &&
      (parsers.getD identKind []).length == 1 && (parsers.getD typeId []).isEmpty &&
      terms.kinds.contains ``Parser.Term.num && terms.kinds.contains ``BitVec.«term__#__» &&
      (parsers.getD numLitKind []).length == 2 do return false
  let nativeOnly := fun kind handler =>
    (macroAttribute.getEntries env kind).isEmpty &&
    (Term.termElabAttribute.getEntries env kind).map (·.declName) == [handler]
  let decls := (commandElabAttribute.getEntries env ``Parser.Command.declaration).map (·.declName)
  let native := [`Lean.Elab.Command.elabDeclaration]
  return nativeOnly identKind `Lean.Elab.Term.elabIdent &&
    nativeOnly numLitKind `Lean.Elab.Term.elabNumLit &&
    (decls == native || decls == `Mathlib.OperatorPolicy.elabDeclaration :: native) &&
    (macroAttribute.getEntries env ``Parser.Command.declaration).map (·.declName) ==
      [`Lean.Elab.Tactic.Do.expandDefContract, `Lean.Elab.Command.expandNamespacedDeclaration]

/-- Verify an original numeral definition after native elaboration with the cache query trace
enabled. Missing context, additional defaults, or a missing query cannot issue a receipt. -/
def verifyNumeralDefinition (input : Parser.InputContext) (pmctx : Parser.ParserModuleContext)
    (initial : Parser.ModuleParserState) (cmd : Syntax) (after : Command.State) :
    CommandElabM CheckedDefinition := do
  let some rhs := numeralDefinitionSite? cmd |
    throwError "priority-independent numeral: explicit closed carrier required"
  let `(command| def $decl:ident : $ty:ident := $_) := cmd | throwUnsupportedSyntax
  let some range := rhs.getRange? (canonicalOnly := true) |
    throwError "missing numeral source range"
  let some start := cmd.getPos? (canonicalOnly := true) | throwError "missing declaration position"
  unless !initial.recovering && initial.pos ≤ start && !Elab.async.get pmctx.options &&
      String.Pos.Raw.extract input.inputString range.start range.stop == rhs[0].getAtomVal &&
      (input.atEnd range.stop || input.get range.stop != '#') &&
      trustedNumeralDispatch pmctx.env ty.getId do
    throwError "priority-independent numeral: unsupported source dispatch"
  let carrierName ← withEnv pmctx.env <| resolveGlobalConstNoOverload ty
  let some (.inductInfo carrier) := pmctx.env.find? carrierName |
    throwError "priority-independent numeral: expected a closed inductive carrier"
  unless carrierName != ``Nat && carrier.levelParams.isEmpty && carrier.type.isSort do
    throwError "priority-independent numeral: expected a closed nondefault carrier"
  let declName ← resolveGlobalConstNoOverload decl
  let some (.defnInfo info) := after.env.find? declName | throwError "missing numeral definition"
  let carrier := mkConst carrierName
  let value := info.value.consumeMData
  let number := mkRawNatLit rhs.isNatLit?.get!
  unless !pmctx.env.contains declName && info.type == carrier && info.levelParams.isEmpty &&
      !value.hasMVar && !value.hasFVar && !value.hasSorry && value.isAppOfArity ``OfNat.ofNat 3 do
    throwError "priority-independent numeral: expected the native literal application"
  let #[actualCarrier, actualNumber, dictionary] := value.getAppArgs | unreachable!
  unless actualCarrier == carrier && actualNumber == number && !after.messages.hasErrors do
    throwError "priority-independent numeral: failed or mismatched native literal"
  let #[event] := eventsAt after.messages input.fileName input.fileMap range |
    throwError "priority-independent numeral: missing unique literal query"
  let query ← readQuery event
  let ctx := query.context
  liftCoreM <| MetaM.run' <| withEnv ctx.env <| withMCtx ctx.mctx <| withLCtx ctx.lctx #[] <|
    withOptions (fun _ => ctx.opts.setBool `trace.Meta.synthInstance.cache false) do
      let goal := mkApp2 (mkConst ``OfNat value.getAppFn.constLevels!) carrier number
      -- Lean introduces a local recursive reference even for this binder-free definition.
      -- A local of this fixed, non-class inductive type cannot supply an instance.
      if Lean.isClass ctx.env carrierName then throwError "unsupported class-valued numeral carrier"
      for localDecl in ctx.lctx do
        unless localDecl.type == carrier do throwError "unsupported local context at numeral"
      unless query.goal == goal do
        throwError "priority-independent numeral: original query does not match the written carrier"
      unless (← getDefaultInstances ``OfNat).all (fun entry => entry.1 == ``instOfNatNat) do
        throwError "priority-independent numeral: unsupported additional default instance"
      let capture ← captureRigidInstance ⟨← mkFreshId, rhs⟩ goal
      let verdict ← decide capture
      match verdict.decision with
      | .ambiguous .. =>
        if let some conflict := verdict.prerequisiteConflict then
          throwError "priority-independent numeral: distinct prerequisite dictionaries\
            {describePrerequisites conflict}"
        throwError "priority-independent numeral: distinct dictionaries"
      | .noInterpretation => throwError "priority-independent numeral: no admissible dictionary"
      | .unknown reason => throwError "priority-independent numeral: incomplete evidence: {reason}"
      | .coherent witness =>
        unless ← withoutModifyingState <| withNewMCtxDepth <| withTransparency .all <|
            isDefEq witness dictionary do
          throwError "priority-independent numeral: native dictionary differs from verdict"
  return ⟨declName, range.start.byteIdx, range.stop.byteIdx, info.type, info.value⟩

end Mathlib.Elab.PriorityIndependent.NativeInstances
