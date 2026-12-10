/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Mathlib.Lean.Elab.PriorityIndependent.NativeInstances
public meta import Lean.Elab.App
meta import Lean.Util.Sorry

/-!
# Replay of a postponed instance at a selected application

The supported source term is a constant applied to written value identifiers, with a known
result type independent of all of its arguments. Each leading implicit type parameter is the
domain of exactly one later explicit argument. One instance binder precedes those arguments.
The observer allocates that instance metavariable itself, attempts synthesis before reading
the explicit arguments, and checks that Lean reports it as stuck. It then fixes its type holes
from those identifiers, searches the original local context, and compares the dictionary with
the one chosen by a separate elaboration of the ordinary application.

`#check_postponed_definition` selects this route for a binder-free source definition, checks
the definition's own native elaboration, and records its byte range. No receipt joins native
trace events to metavariables by type or claims coverage of arbitrary applications.
-/

public meta section

namespace Mathlib.Elab.PriorityIndependent.Postponed

open Lean Elab Command Meta Term

/-- A later source identifier and the leading implicit parameter its type independently fixes. -/
structure LaterArgument where
  /-- Metavariable for the implicit type parameter fixed by this argument. -/
  hole : MVarId
  /-- Zero-based index of that parameter among the leading implicit arguments. -/
  parameterIndex : Nat
  /-- Inclusive UTF-8 byte offset of the written argument in the frontend input. -/
  startByte : Nat
  /-- Exclusive UTF-8 byte offset of the written argument in the frontend input. -/
  endByte : Nat
  /-- Value resolved from the written identifier without an expected type. -/
  value : Expr
  /-- Independently inferred type of the value, used to assign `hole`. -/
  type : Expr
  deriving Inhabited

/-- The creation snapshot, independently resolved inputs, and completed native application. -/
structure CheckedApplication where
  /-- Source occurrence of the checked application. -/
  site : ChoiceSite
  /-- Exact synthetic instance metavariable that was postponed. -/
  mvarId : MVarId
  /-- Metavariable context captured after allocation and before the first synthesis attempt. -/
  originalMCtx : MetavarContext
  /-- Original declaration of `mvarId`, including its type, local context, and local instances. -/
  original : MetavarDecl
  /-- Whether the environment was exporting when the instance metavariable was created. -/
  isExporting : Bool
  /-- Written arguments and their independently resolved types in source order. -/
  laterArguments : Array LaterArgument
  /-- Zero-based position of the instance argument in the completed application. -/
  dictionaryIndex : Nat
  /-- Instance goal after applying the independently established type constraints. -/
  goal : Expr
  /-- Dictionary from the coherent replay. -/
  dictionary : Expr
  /-- Dictionary inserted by native elaboration of the application. -/
  nativeDictionary : Expr
  /-- Completed application returned by native elaboration. -/
  value : Expr

private def rigid (e : Expr) : Bool :=
  !e.hasMVar && !e.hasSorry && !e.hasLooseBVars

private def same (a b : Expr) : MetaM Bool :=
  if rigid a && rigid b then
    withoutModifyingState <| withNewMCtxDepth <| withTransparency .all <| isDefEq a b
  else pure false

private def isSourceIdent (stx : Syntax) : Bool :=
  stx.isIdent && (stx.getHeadInfo matches .original ..) &&
    (stx.getRange? (canonicalOnly := true)).isSome

private def isWrittenIdent (file : FileMap) (stx : Syntax) : Bool := Id.run do
  let .ident _ spelling _ _ := stx | return false
  let some range := stx.getRange? (canonicalOnly := true) | return false
  return range.start < range.stop && range.stop.byteIdx ≤ file.source.utf8ByteSize &&
    String.Pos.Raw.extract file.source range.start range.stop == spelling.toString

private def applicationParts? (stx : Syntax) : Option (Syntax × Array Syntax) := do
  let `($fn:term $args:term*) := stx | none
  guard <| stx.isOfKind ``Parser.Term.app && isSourceIdent fn.raw &&
    (stx.getRange? (canonicalOnly := true)).isSome && args.size ≥ 1 && args.size ≤ 4 &&
    args.all (isSourceIdent ·.raw)
  return (fn.raw, args.map (·.raw))

private def trustedTerms (env : Environment) : Bool :=
  let only := fun kind handler =>
    (macroAttribute.getEntries env kind).isEmpty &&
      (termElabAttribute.getEntries env kind).map (·.declName) == [handler]
  only identKind `Lean.Elab.Term.elabIdent && only ``Parser.Term.app `Lean.Elab.Term.elabApp

private def resolveWrittenValue (stx : Syntax) : TermElabM (Expr × Expr) :=
    withRef stx <| withoutModifyingState do
  let some e ← resolveId? stx |
    throwError "priority-independent postponement: expected an independently resolved identifier"
  let e ← instantiateMVars e
  let ty ← instantiateMVars (← inferType e)
  unless rigid e && rigid ty && !ty.isForall && (e.isFVar || e.isConst) do
    throwError "priority-independent postponement: the later argument is not independently rigid"
  return (e, ty)

private def sourceCallee (stx : Syntax) : TermElabM (Expr × Expr) := withRef stx do
  let some fn ← resolveId? stx |
    throwError "priority-independent postponement: expected a source constant"
  let .const name [] := fn |
    throwError "priority-independent postponement: expected a monomorphic source constant"
  let env ← getEnv
  let info ← getConstInfo name
  -- An unexposed public definition can be represented by an axiom while exporting. Its type is
  -- sufficient here because application elaboration never needs to unfold the callee's body.
  unless (info matches .defnInfo _ | .opaqueInfo _ | .axiomInfo _) do
    throwError "priority-independent postponement: expected a term constant as callee"
  unless rigid info.type && !hasElabWithoutExpectedType env name &&
      !elabAsElim.hasTag env name && (env.getProjectionFnInfo? name).isNone &&
      !(← isRec name) && !isCasesOnRecursor env name && !isBRecOnRecursor env name &&
      !isRecOnRecursor env name do
    throwError "priority-independent postponement: unsupported callee dispatch"
  return (fn, info.type)

private def describe (outcome : ChoiceOutcome) : MessageData :=
  m!"{outcome.route}: {outcome.value}"

private def checkApplicationCore (site : ChoiceSite) (expectedType? : Option Expr) :
    TermElabM CheckedApplication := do
  let stx := site.ref
  let some (head, arguments) := applicationParts? stx |
    throwError "priority-independent postponement: expected an application to written identifiers"
  unless (arguments.push head).all (isWrittenIdent (← getFileMap)) do
    throwError "priority-independent postponement: missing original identifier positions"
  let context ← readThe Term.Context
  unless trustedTerms (← getEnv) && !context.ignoreTCFailures && !context.inPattern do
    throwError "priority-independent postponement: unsupported term dispatch"
  let some resultType := expectedType? |
    throwError "priority-independent postponement: expected a fixed result type"
  let resultType ← instantiateMVars resultType
  unless rigid resultType && !resultType.isForall && !(← isProp resultType) do
    throwError "priority-independent postponement: expected a fixed non-propositional result type"
  let outer ← saveState
  let (fn, fnType) ← sourceCallee head
  let mut type := fnType
  let mut holes := #[]
  for _ in arguments do
    let .forallE _ domain tail .implicit := type |
      throwError "priority-independent postponement: no independent later constraint \
        for each type hole"
    unless domain.isSort do
      throwError "priority-independent postponement: expected leading implicit type parameters"
    let hole ← mkFreshExprMVar domain
    holes := holes.push hole.mvarId!
    type := tail.instantiate1 hole
  let .forallE _ goal body .instImplicit := type |
    throwError "priority-independent postponement: expected one instance implicit \
      before the arguments"
  unless goal.getAppFn.isConst && (← isClass? goal).isSome && goal.hasMVar &&
      !goal.hasLevelMVar && !goal.hasSorry do
    throwError "priority-independent postponement: expected a dependent class query"
  unless (← getDefaultInstances goal.getAppFn.constName!).isEmpty do
    throwError "priority-independent postponement: unsupported default instance route"
  -- These are the allocation and attempt made by `Term.mkInstMVar` on 4.34. Keep the exact
  -- identity and pre-search declaration before attempting synthesis.
  let dictionary ← mkFreshExprMVar goal .synthetic
  let id := dictionary.mvarId!
  let original := ← id.getDecl
  let originalMCtx ← getMCtx
  let env ← getEnv
  let options ← getOptions
  type := body.instantiate1 dictionary
  let mut explicitHoles := #[]
  for _ in arguments do
    let .forallE _ argType rest .default := type |
      throwError "priority-independent postponement: expected a later explicit argument"
    let .mvar hole := argType |
      throwError "priority-independent postponement: later argument does not fix a type hole"
    unless holes.contains hole && !explicitHoles.contains hole && !rest.hasLooseBVar 0 do
      throwError "priority-independent postponement: later arguments do not independently \
        fix the inputs"
    explicitHoles := explicitHoles.push hole
    type := rest
  unless rigid type && !(← whnf type).isForall && (← same type resultType) do
    throwError "priority-independent postponement: result type constrains the instance inputs"
  let stuck ← withoutModifyingState do
    -- The `.undef` arm is the only unassigned case where `synthesizeInstMVarCore` postpones.
    let .undef ← id.withContext <| trySynthInstance original.type | return false
    return !(← id.isAssignedOrDelayedAssigned) && !(← holes.anyM MVarId.isAssignedOrDelayedAssigned)
  unless stuck do
    throwError "priority-independent postponement: the instance did not genuinely postpone"
  registerSyntheticMVarWithCurrRef id (.typeClass none)
  let some pending ← getSyntheticMVarDecl? id |
    throwError "priority-independent postponement: missing pending instance"
  unless (pending.kind matches .typeClass none) && pending.stx == stx &&
      (← getThe Term.State).pendingMVars.contains id do
    throwError "priority-independent postponement: mismatched pending instance"
  let mut written : Array LaterArgument := #[]
  for argument in arguments, hole in explicitHoles do
    let (value, carrier) ← resolveWrittenValue argument
    let some range := argument.getRange? (canonicalOnly := true) |
      throwErrorAt argument "priority-independent postponement: missing later argument position"
    let some parameterIndex := holes.findIdx? (· == hole) |
      throwErrorAt argument "priority-independent postponement: unknown input hole"
    written := written.push {
      hole, parameterIndex, startByte := range.start.byteIdx, endByte := range.stop.byteIdx
      value, type := carrier }
  let dictionaryIndex := holes.size
  -- Replay in the pre-search state. Neither the initial search nor native defaults can have
  -- assigned one of these holes. Only the independently resolved later identifiers supply types.
  let (fixedGoal, witness, application) ← withEnv env <| withOptions (fun _ => options) <|
    withMCtx originalMCtx <| withLCtx original.lctx original.localInstances do
      for arg in written do
        unless ← same (← inferType arg.type) (← arg.hole.getType) do
          throwError "priority-independent postponement: later carrier has a different universe"
        arg.hole.assign arg.type
      let fixedGoal ← instantiateMVars original.type
      unless rigid fixedGoal do
        throwError "priority-independent postponement: unresolved original instance constraint"
      let capture ← captureRigidInstance site fixedGoal
      let verdict ← decide capture
      unless verdict.key == site.key && capture.site.key == site.key do
        throwError "priority-independent postponement: mismatched replay occurrence"
      let witness ← match verdict.decision with
        | .noInterpretation =>
          throwError "priority-independent postponement: no admissible instance"
        | .unknown reason =>
          throwError "priority-independent postponement: incomplete evidence: {reason}"
        | .ambiguous first second =>
          if let some conflict := verdict.prerequisiteConflict then
            throwError "priority-independent postponement: distinct prerequisite dictionaries\
              {describePrerequisites conflict}"
          throwError "priority-independent postponement: distinct dictionaries\
            \n  {describe first}\n  {describe second}"
        | .coherent witness => pure witness
      let carriers ← holes.mapM fun hole => instantiateMVars (mkMVar hole)
      let result := mkAppN fn ((carriers.push witness) ++ written.map (·.value))
      return (fixedGoal, witness, result)
  -- Re-elaborate the exact ordinary application from the state before the observer's search.
  outer.restore
  let native ← withSynthesize (postpone := .no) <| elabTermEnsuringType stx resultType
  let native := (← instantiateMVars native).consumeMData
  unless rigid native && native.getAppFn == fn &&
      native.getAppNumArgs == dictionaryIndex + 1 + written.size do
    throwError "priority-independent postponement: native application used an unsupported route"
  let nativeDictionary := native.getArg! dictionaryIndex
  let nativeArgs := native.getAppArgs.extract (dictionaryIndex + 1) native.getAppNumArgs
  unless nativeArgs.map Expr.consumeMData == written.map (·.value) do
    throwError "priority-independent postponement: native arguments differ from the source values"
  unless (← same (← inferType nativeDictionary) fixedGoal) &&
      (← same witness nativeDictionary) && (← same application native) do
    throwError "priority-independent postponement: native completion differs from replay"
  return {
    site, mvarId := id, originalMCtx, original, isExporting := env.isExporting
    laterArguments := written, dictionaryIndex, goal := fixedGoal, dictionary := witness
    nativeDictionary, value := native }

/--
Observe one explicitly selected application. All assigned metavariables belong to the observer's
branch. `expectedType?` must be independently fixed by the caller and agrees with the complete
callee result before the later arguments are read.
-/
def checkApplication (stx : Syntax) (expectedType? : Option Expr) :
    TermElabM CheckedApplication := withRef stx <| withoutErrToSorry do
  let site : ChoiceSite := ⟨← mkFreshId, stx⟩
  withoutModifyingState <| checkApplicationCore site expectedType?

private initialize checkedDefinitionExt : EnvExtension (Array NativeInstances.CheckedDefinition) ←
  registerEnvExtension (pure #[])

/-- Checked selected definitions from this elaboration environment. -/
def checkedDefinitions (env : Environment) : Array NativeInstances.CheckedDefinition :=
  checkedDefinitionExt.getState env

/-- A successful postponement joined to the actual declaration and its inserted dictionary. -/
structure CheckedPostponement where
  /-- Receipt for the native declaration containing the checked application. -/
  definition : NativeInstances.CheckedDefinition
  /-- Postponement and replay evidence for the declaration's application. -/
  application : CheckedApplication
  /-- Dictionary found in the value of the actual native declaration. -/
  definitionDictionary : Expr

private initialize postponedExt : EnvExtension (Array CheckedPostponement) ←
  registerEnvExtension (pure #[])

/-- Complete postponement handoffs from successful commands in this environment. -/
def checkedPostponements (env : Environment) : Array CheckedPostponement :=
  postponedExt.getState env

/-- Define a constant by a checked postponed instance application. -/
syntax (name := checkedPostponedDefinition)
  "#check_postponed_definition " ident " : " ident " := " term : command

/-- Source application expected in a selected declaration. -/
def checkedDefinitionSite? (stx : Syntax) : Option Syntax := do
  guard <| stx.isOfKind ``checkedPostponedDefinition && stx.getNumArgs == 6
  guard <| stx[0].isToken "#check_postponed_definition" && stx[2].isToken ":" &&
    stx[4].isToken ":=" && isSourceIdent stx[1] && isSourceIdent stx[3] &&
    (applicationParts? stx[5]).isSome
  guard <| #[stx[0], stx[2], stx[4]].all fun t => t.getHeadInfo matches .original ..
  return stx[5]

/-- Supported command and term dispatch on pinned Lean. -/
def hasTrustedDefinitionDispatch (env : Environment) (stx : Syntax) : Bool := Id.run do
  unless (checkedDefinitionSite? stx).isSome && trustedTerms env do return false
  let some cat := Parser.getParserCategory? env `command | return false
  let parsers := cat.tables.leadingTable.getD (Name.mkSimple "#check_postponed_definition") []
  unless cat.tables.leadingParsers.isEmpty && parsers.length == 1 do return false
  let macros := fun kind => (macroAttribute.getEntries env kind).map (·.declName)
  let commands := fun kind => (commandElabAttribute.getEntries env kind).map (·.declName)
  let declarations := commands ``Parser.Command.declaration
  let native := [`Lean.Elab.Command.elabDeclaration]
  return commands ``checkedPostponedDefinition ==
      [`Mathlib.Elab.PriorityIndependent.Postponed.elabCheckedPostponedDefinition] &&
    (macros ``checkedPostponedDefinition).isEmpty &&
    (declarations == native || declarations == `Mathlib.OperatorPolicy.elabDeclaration :: native) &&
    macros ``Parser.Command.declaration ==
      [`Lean.Elab.Tactic.Do.expandDefContract, `Lean.Elab.Command.expandNamespacedDeclaration]

/-- Elaborate a selected definition and record its independently checked postponement. -/
@[command_elab checkedPostponedDefinition]
def elabCheckedPostponedDefinition : CommandElab := fun stx => do
  let some rhs := checkedDefinitionSite? stx |
    throwError "priority-independent postponement: expected a selected source definition"
  unless hasTrustedDefinitionDispatch (← getEnv) stx do
    throwError "priority-independent postponement: unsupported command dispatch"
  let some range := rhs.getRange? (canonicalOnly := true) |
    throwError "priority-independent postponement: missing source range"
  let decl : Ident := ⟨stx[1]⟩
  let ty : Ident := ⟨stx[3]⟩
  let fn : Term := ⟨rhs⟩
  let exporting := (← getScope).isPublic || !(← getEnv).header.isModule
  let (result, checked) ← withExporting (isExporting := exporting) do
    let name ← resolveGlobalConstNoOverload ty
    let typeInfo ← getConstInfo name
    unless typeInfo.levelParams.isEmpty && typeInfo.type.isSort do
      throwErrorAt ty "priority-independent postponement: expected a closed result type constant"
    let result := Lean.mkConst name
    return (result, ← liftTermElabM <| checkApplication rhs result)
  unless !checked.value.hasFVar do
    throwErrorAt rhs "priority-independent postponement: expected a binder-free definition"
  let cmd ← `(command| def $decl : $ty := $fn)
  let before ← get
  try
    modify fun s => { s with messages := {} }
    withScope (fun scope => { scope with opts := Elab.async.set scope.opts false }) <|
      withoutCommandIncrementality true <| elabCommand cmd
    let messages := (← get).messages
    if messages.hasErrors then
      set { before with messages := before.messages ++ messages }
      return
    let declName ← resolveGlobalConstNoOverload decl
    let some (.defnInfo info) := (← getEnv).checked.get.find? declName |
      throwErrorAt rhs "priority-independent postponement: missing native definition"
    let value := info.value.consumeMData
    let expected := checked.value
    let slot := checked.dictionaryIndex
    unless !before.env.contains declName && info.levelParams.isEmpty && info.type == result &&
        rigid value && !value.hasFVar && value.getAppFn == expected.getAppFn &&
        value.getAppNumArgs == slot + 1 + checked.laterArguments.size do
      throwErrorAt rhs "priority-independent postponement: native definition differs from replay"
    let definitionDictionary := value.getArg! slot
    withExporting (isExporting := exporting) <| liftTermElabM do
      for arg in checked.laterArguments, i in *...checked.laterArguments.size do
        unless (value.getArg! (slot + 1 + i)).consumeMData.equal arg.value &&
            (← same (value.getArg! arg.parameterIndex) arg.type) do
          throwErrorAt rhs "priority-independent postponement: native argument differs from source"
      unless (← same (← inferType definitionDictionary) checked.goal) &&
          (← same definitionDictionary checked.dictionary) &&
          (← same definitionDictionary checked.nativeDictionary) && (← same info.value expected) do
        throwErrorAt rhs "priority-independent postponement: native definition differs from replay"
    modify fun s => { s with messages := before.messages ++ messages }
    let entry : NativeInstances.CheckedDefinition :=
      ⟨declName, range.start.byteIdx, range.stop.byteIdx, info.type, info.value⟩
    modifyEnv fun env =>
      let env := checkedDefinitionExt.modifyState env (·.push entry)
      postponedExt.modifyState env (·.push ⟨entry, checked, definitionDictionary⟩)
  catch ex =>
    set before
    throw ex

end Mathlib.Elab.PriorityIndependent.Postponed
