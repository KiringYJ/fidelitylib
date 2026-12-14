/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Mathlib.Lean.Elab.PriorityIndependent
public meta import Lean.Elab.Command
public meta import Lean.Elab.App
public meta import Lean.Server.InfoUtils
public meta import Lean.Data.Json.FromToJson.Basic
meta import Lean.Util.PPExt
meta import Lean.Util.Sorry

/-!
# Observing native instance arguments

On Lean 4.34 the ordinary application elaborator reports each newly inserted argument through
`trace.Elab.app.args`. Its structured payload contains the actual expression and metavariable
context before the elaborator advances to the next argument. A retained term info can still have
that very metavariable in its application spine. This observer joins those objects by identity
and binder index. It does not match search queries by type.

Certification is narrower than observation. An application must match the committed declaration
body (including a direct `by exact`), result type, or corresponding operand of an equality in its
result type. Bare identifiers can introduce instance arguments in each position. A callee's
signature and independently resolved written identifiers must determine its instance inputs.
An explicit application can supply its own arguments when the written identifiers match the
committed arguments. For a polymorphic proof projection, exact matches against written
local proof types can also determine preceding arguments and universe parameters. The target
dictionary must be absent from the remaining signature. The result concerns individual slots.
-/

public meta section

namespace Mathlib.Elab.PriorityIndependent.NativeApplications

open Lean Elab Command Meta

/-- A written argument whose independently resolved carrier determines an implicit input. -/
structure WrittenConstraint where
  /-- Source identifier whose type supplies the constraint. -/
  ref : Syntax
  /-- Implicit type metavariable constrained by the identifier. -/
  hole : MVarId
  /-- Local variable or global constant obtained by independently resolving the identifier. -/
  value : Expr
  /-- Type of `value` from which the input for `hole` was recovered. -/
  type : Expr

/-- Native creation and completion of the same metavariable at a zero-based application slot. -/
structure Observation where
  /-- Source application and occurrence key derived from the allocated metavariable's name. -/
  site : ChoiceSite
  /-- Zero-based argument position in the elaborated application, including implicit binders. -/
  slot : Nat
  /-- Enclosing declaration recorded in the application's term information, when available. -/
  parentDecl? : Option Name
  /-- Environment, options and contexts saved when Lean traced the new argument. -/
  origin : MessageDataContext
  /-- Dictionary metavariable shared by the creation trace and retained application slot. -/
  mvarId : MVarId
  /-- Declaration of `mvarId` at creation, including its open goal and local instances. -/
  original : MetavarDecl
  /-- Native application instantiated in the retained term information's final context. -/
  application : Expr
  /-- Type of the dictionary slot after applying the native elaborator's assignments. -/
  goal : Expr
  /-- Value of the native slot obtained from its final metavariable assignment. -/
  dictionary : Expr
  /-- Later written arguments verified as independent inputs to the replayed instance goal. -/
  constraints : Array WrittenConstraint
  /-- Checker's verdict for this individual slot, including any reason it remains unresolved. -/
  decision : ChoiceDecision
  /-- Pair of completed recursive dictionaries witnessing ambiguity at a shared prerequisite. -/
  prerequisiteConflict : Option (PrerequisiteOutcome × PrerequisiteOutcome)

/-- Independent slot inventory from the native application and its telescope, without traces. -/
structure NativeSlot where
  /-- Source syntax of the application containing the instance binder. -/
  ref : Syntax
  /-- First UTF-8 byte of the application in the frontend input. -/
  startByte : Nat
  /-- Byte immediately after the application in the frontend input. -/
  endByte : Nat
  /-- Zero-based position of the instance binder in the full application spine. -/
  slot : Nat
  /-- Enclosing declaration named by the retained term information, when available. -/
  parentDecl? : Option Name
  /-- Metavariable identifier when the retained argument still has the form `?m`. -/
  mvarId? : Option MVarId
  /-- Argument expression after instantiating assignments from the retained native context. -/
  dictionary : Expr

/-- Source applications with unavailable or non-unique evidence cannot certify a slot. -/
structure Report where
  /-- Instance slots found by inspecting the retained native applications and their telescopes. -/
  slots : Array NativeSlot := #[]
  /-- Slots joined to a unique native allocation, together with their individual verdicts. -/
  observations : Array Observation := #[]
  /-- Source locations and reasons for missing, conflicting or unsupported evidence. -/
  unresolved : Array (Syntax × String) := #[]

private structure Creation where
  slot : Nat
  id : MVarId
  ctx : MessageDataContext
  decl : MetavarDecl
  successful : Bool

private def creation? (message : MessageData) (successful : Bool) : BaseIO (Option Creation) := do
  let .trace td (.withContext ctx (.compose (.compose (.compose (.compose (.ofFormatWithInfos tag)
      (.ofFormatWithInfos number)) _) (.ofFormatWithInfos colon)) (.ofLazy thunk _))) #[] := message
    | return none
  unless td.cls == `Elab.app.args && (tag.fmt matches .text "arg ") &&
      (colon.fmt matches .text ": ") do return none
  let some (.succ slot) := number.fmt.pretty.toNat? | return none
  -- Only the argument-number marker is textual. Intercept its Expr thunk with a private printer
  -- so the original MVarId survives delaboration and printing.
  let raw ← IO.mkRef (#[] : Array Expr)
  let env := ppExt.modifyState ctx.env fun fns => { fns with
    ppExprWithInfos := fun _ e => do
      raw.modify (·.push e)
      return (Format.nil : Format) }
  let ppCtx : PPContext := {
    env, mctx := ctx.mctx, lctx := ctx.lctx, opts := pp.raw.set ctx.opts false }
  let _ ← thunk (some ppCtx)
  let #[.mvar id] ← raw.get | return none
  let some decl := ctx.mctx.findDecl? id | return none
  unless decl.kind matches .synthetic do return none
  return some ⟨slot, id, ctx, decl, successful⟩

private partial def creations (msg : MessageData) (successful := true) :
    BaseIO (Array Creation) := do
  if let some e ← creation? msg successful then return #[e]
  match msg with
  | .withContext _ m | .withNamingContext _ m | .tagged _ m => creations m successful
  | .trace data _ children =>
    let ok := successful && (data.result? matches none | some .success)
    return (← children.mapM (creations · ok)).flatten
  | _ => return #[]

private def originalIdent (file : FileMap) (stx : Syntax) : Bool := Id.run do
  let .ident (.original ..) raw .. := stx | return false
  let some span := stx.getRange? (canonicalOnly := true) | return false
  return span.start < span.stop && span.stop.byteIdx ≤ file.source.utf8ByteSize &&
    String.Pos.Raw.extract file.source span.start span.stop == raw.toString

private def sourceParts? (stx : Syntax) : Option (Syntax × Array Syntax) := do
  if stx.isIdent then return (stx, #[])
  let `($f:term $xs:term*) := stx | none
  guard <| stx.isOfKind ``Parser.Term.app && f.raw.isIdent && !xs.isEmpty
  return (f.raw, xs.map (·.raw))

private def isExplicitApp (stx : Syntax) : Bool :=
  stx.isOfKind ``Parser.Term.app && stx[0].isOfKind ``Parser.Term.explicit

private inductive Location where
  | body
  | result
  | lhs
  | rhs
  deriving BEq

-- Each source range selects a specific subexpression of the kernel declaration. In particular
-- equal operands of a reflexive statement are distinct sites, even if their values coincide.
private def locations (cmd : Syntax) : Array (Syntax × Location) := Id.run do
  unless cmd.isOfKind `lemma || (cmd.isOfKind ``Parser.Command.declaration &&
      (cmd[1].isOfKind ``Parser.Command.definition || cmd[1].isOfKind ``Parser.Command.«theorem» ||
        cmd[1].isOfKind ``Parser.Command.abbrev || cmd[1].isOfKind ``Parser.Command.instance)) do
    return #[]
  let some body := cmd[1].getArgs.find? (·.isOfKind ``Parser.Command.declValSimple) | return #[]
  if body[2].getRange?.isSome || body[3].getRange?.isSome then return #[]
  let value := match body[1] with
    | `(by exact $e) => e.raw
    | stx => stx
  let sites : Array (Syntax × Location) := #[(value, .body)]
  let signature := if cmd[1].isOfKind ``Parser.Command.instance then cmd[1][4] else cmd[1][2]
  let spec := if signature.isOfKind ``Parser.Command.declSig then signature[1]
    else signature[1][0]
  unless spec.isOfKind ``Parser.Term.typeSpec do return sites
  match spec[1] with
  | `($lhs = $rhs) => return sites ++ #[(lhs.raw, .lhs), (rhs.raw, .rhs)]
  | stx => return sites.push (stx, .result)

/-- Select small ordinary declarations containing a direct application or bare identifier.
This is a trace-volume filter, not a command-coverage judgment. -/
def needsTrace (cmd : Syntax) : Bool := Id.run do
  let some span := cmd.getRange? (canonicalOnly := true) | return false
  unless span.stop.byteIdx ≤ span.start.byteIdx + 4096 do return false
  return (locations cmd).any fun (src, _) =>
    (sourceParts? src).isSome || src.isOfKind ``Parser.Term.app

private def rigid (e : Expr) : Bool := !e.hasMVar && !e.hasSorry && !e.hasLooseBVars

private def sameLocals (a b : LocalContext) : Bool :=
  let ids := a.getFVarIds
  ids == b.getFVarIds && ids.all fun id => Id.run do
    let some x := a.find? id | return false
    let some y := b.find? id | return false
    return x.userName == y.userName && x.binderInfo == y.binderInfo &&
      x.type.equal y.type && x.value? == y.value? &&
      x.isImplementationDetail == y.isImplementationDetail

private def sameCreation (a b : MetavarDecl) : Bool :=
  (a.kind matches .synthetic) && (b.kind matches .synthetic) && a.type.equal b.type &&
    sameLocals a.lctx b.lctx && a.localInstances.size == b.localInstances.size &&
    (a.localInstances.zip b.localInstances).all fun (x, y) =>
      x.className == y.className && x.fvar.equal y.fvar

private structure NativeArgument where
  binder : BinderInfo
  value : Expr

private def binderArguments (rawApp : Expr) : MetaM (Array NativeArgument) := do
  let finalCtx ← getMCtx
  let mut ty ← inferType rawApp.getAppFn
  let mut args := #[]
  for arg in rawApp.getAppArgs do
    let .forallE _ _ body bi ← whnf ty | throwError "unsupported native application telescope"
    -- Retain the argument in the original context. The telescope walk can update its own state.
    let value ← withMCtx finalCtx (instantiateMVars arg)
    args := args.push ⟨bi, value⟩
    ty := body.instantiate1 (← instantiateMVars arg)
  return args

private def independentIdentifier (stx : Syntax) : MetaM (Expr × Expr) := do
  let locals := (← getLCtx).decls.toArray.filterMap id |>.filter fun d =>
    !d.isImplementationDetail && d.userName == stx.getId
  let e ← match locals with
    | #[d] => pure d.toExpr
    | #[] => do
      let n ← resolveGlobalConstNoOverload stx
      unless (← getConstInfo n).levelParams.isEmpty do throwError "polymorphic written identifier"
      pure (mkConst n)
    | _ => throwError "shadowed written identifier"
  let ty ← inferType e
  unless rigid ty && !ty.isForall do throwError "unsettled written identifier"
  return (e, ty)

private structure ProofInputs where
  terms : Array (FVarId × Expr × Nat) := #[]
  levels : Array (Name × Level) := #[]

private structure ReconstructedInputs where
  goal : Expr
  constraints : Array WrittenConstraint
  unresolvedPredecessor : Option MessageData := none

private partial def matchInputLevel (params : List Name) (pattern actual : Level) :
    StateT ProofInputs Option Unit := do
  match pattern, actual with
  | .param name, value =>
    if params.contains name then
      if let some (_, prior) := (← get).levels.find? (·.1 == name) then
        guard (prior == value)
      else
        modify fun s => { s with levels := s.levels.push (name, value) }
    else
      guard (pattern == actual)
  | .succ l, .succ r => matchInputLevel params l r
  | _, _ => guard (pattern == actual)

private def matchInputTerm (id : FVarId) (value : Expr) (written : Nat) :
    StateT ProofInputs Option Unit := do
  if let some (_, prior, _) := (← get).terms.find? (·.1 == id) then
    guard (prior.equal value)
  else
    modify fun s => { s with terms := s.terms.push (id, value, written) }

-- Match expressions as written in the kernel types, modulo annotations and head beta reduction.
-- Only a bare telescope variable or level parameter can acquire a value. In particular, a
-- universe expression under max does not determine its constituent parameters.
private partial def matchProofType (params : Array Expr) (levels : List Name) (written : Nat)
    (pattern actual : Expr) : StateT ProofInputs Option Unit := do
  let pattern := pattern.consumeMData.headBeta
  let actual := actual.consumeMData.headBeta
  match pattern, actual with
  | .fvar id, _ =>
    if params.contains pattern then matchInputTerm id actual written
    else guard (pattern.equal actual)
  | .const f us, .const g vs =>
    guard (f == g && us.length == vs.length)
    for (u, v) in us.zip vs do matchInputLevel levels u v
  | .sort u, .sort v => matchInputLevel levels u v
  | .app f x, .app g y =>
    matchProofType params levels written f g
    matchProofType params levels written x y
  | .proj f i x, .proj g j y =>
    guard (f == g && i == j)
    matchProofType params levels written x y
  | _, _ => guard (pattern.equal actual)

private def proofProjectionInputs (xs : Array Syntax) (rawApp : Expr) (target : Creation)
    (finalCtx : MetavarContext) (info : ConstantInfo) (projection : ProjectionFunctionInfo) :
    MetaM ReconstructedInputs := do
  let arguments := rawApp.getAppArgs
  let ids := arguments.filterMap fun a => if a.isMVar then some a.mvarId! else none
  unless projection.fromClass && projection.numParams == target.slot &&
      arguments[target.slot]? == some (mkMVar target.id) &&
      ids.toList.eraseDups.length == ids.size do
    throwError "unsupported or reused projection argument"
  let written ← xs.mapM fun ref => do
    let (value, type) ← independentIdentifier ref
    unless value.isFVar && (← isProp type) do throwError "expected a written local proof"
    return (value, type)
  let context ← getLCtx
  let rigidLocal := fun e : Expr => e.fvarId?.any fun id =>
    (context.find? id).any fun decl => !decl.isLet
  let native ← withMCtx finalCtx (instantiateMVars rawApp)
  let (goal, evidence, predecessors) ←
    forallBoundedTelescope info.type (some target.slot) fun parameters suffix => do
    let .forallE _ _ body .instImplicit := suffix | throwError "different projection binder"
    unless !body.hasLooseBVar 0 do throwError "the result or another binder uses the dictionary"
    let count := (arguments.toList.drop target.slot).length
    forallBoundedTelescope suffix (some count) (whnfType := true) fun rest result => do
      let params := parameters ++ rest
      unless params.size == arguments.size && !result.isForall do
        throwError "unsettled proof projection telescope"
      let signature ← params.mapM (fun x => x.fvarId!.getDecl)
      let matchWritten : StateT ProofInputs Option (Array FVarId × Array Name) := do
        let mut index := 0
        let mut carriers := #[]
        let mut universes := #[]
        for decl in signature do
          if decl.binderInfo == .default then
            let some (value, type) := written[index]? | failure
            matchProofType params info.levelParams index decl.type type
            matchInputTerm decl.fvarId value index
            let expected := decl.type.consumeMData.headBeta
            let actual := type.consumeMData.headBeta
            -- Only the rigid equality head anchors the carrier and its universe. A match
            -- inside an application of a multiplication or numeral projection cannot do this.
            if expected.isAppOfArity ``Eq 3 && actual.isAppOfArity ``Eq 3 then
              if let .fvar carrier := (expected.getArg! 0).consumeMData then
                carriers := carriers.push carrier
              if let [Level.succ (Level.param levelName)] := expected.getAppFn.constLevels! then
                universes := universes.push levelName
            index := index + 1
        guard (index == written.size)
        return (carriers, universes)
      let some ((carriers, universes), solution) := matchWritten.run {} |
        throwError "written proof types do not match the projection signature"
      let levels ← info.levelParams.mapM fun name => do
        unless universes.contains name do throwError "universe has no written equality anchor"
        let some (_, level) := solution.levels.find? (·.1 == name) |
          throwError "universe is not fixed by an independent written type"
        return level
      unless native.getAppFn.constLevels! == levels do throwError "different native universes"
      let mut replacements := #[]
      let mut evidence := #[]
      for decl in signature, i in *...signature.size do
        if i == target.slot then
          replacements := replacements.push decl.toExpr
        else
          let hidden := decl.binderInfo == .implicit ||
            (decl.binderInfo == .strictImplicit && target.slot < i)
          unless hidden || decl.binderInfo == .default do
            throwError "unsupported projection binder"
          let some (_, value, index) := solution.terms.find? (·.1 == decl.fvarId) |
            throwError "projection input is not fixed by a written proof"
          unless (native.getArg! i).consumeMData.equal value do
            throwError "native projection input differs from the written evidence"
          if hidden && arguments[i]!.isMVar then
            let (proof, type) := written[index]!
            evidence := evidence.push ⟨xs[index]!, arguments[i]!.mvarId!, proof, type⟩
          replacements := replacements.push value
      let fix := fun e : Expr =>
        (e.instantiateLevelParams info.levelParams levels).replaceFVars params replacements
      let targetType := signature[target.slot]!.type
      let goal := fix targetType
      unless rigid goal && goal.getAppArgs.all rigidLocal &&
          (← isProp goal) do throwError "unsettled projection class goal"
      let mut predecessors := #[]
      for decl in signature, i in *...signature.size do
        unless i == target.slot do
          let type ← inferType replacements[i]!
          let expected := fix decl.type
          unless ← withNewMCtxDepth <| withTransparency .all <| isDefEq expected type do
            throwError "written projection inputs have different types"
          if decl.binderInfo.isImplicit && i < target.slot then
            if decl.type.isSort then
              unless carriers.contains decl.fvarId do
                throwError "projection carrier has no written equality anchor"
            else
              unless rigid expected && expected.getAppArgs.all rigidLocal &&
                  (← isClass? expected).isSome do
                throwError "dependent projection input is not independently fixed"
              predecessors := predecessors.push (expected, replacements[i]!)
      let env ← getEnv
      unless goal.getAppFn.constName? == env.getProjectionStructureName? info.name do
        throwError "projection class differs from the observed slot"
      return (goal, evidence, predecessors)
  -- The symbolic telescope is gone. None of its placeholders can supply an instance.
  for (goal', value) in predecessors do
    let site : ChoiceSite := ⟨← mkFreshId, xs[0]!⟩
    let verdict ← decide (← captureRigidInstance site goal')
    let display ← ppExpr goal'
    let .coherent witness := verdict.decision | return {
      goal
      constraints := evidence
      unresolvedPredecessor := some m!"no coherent proof of predecessor {display}" }
    unless ← withNewMCtxDepth <| withTransparency .all <| isDefEq witness value do
      return {
        goal
        constraints := evidence
        unresolvedPredecessor := some m!"written dictionary differs for predecessor {display}" }
  return ⟨goal, evidence, none⟩

private def checkCallee (file : FileMap) (f : Syntax) (xs : Array Syntax) (rawApp : Expr) :
    MetaM ConstantInfo := do
  unless (xs.push f).all (originalIdent file) do throwError "unsupported written argument"
  let env ← getEnv
  let nativeDecls := [`Lean.Elab.Command.elabDeclaration]
  let handlers :=
    (commandElabAttribute.getEntries env ``Parser.Command.declaration).map (·.declName)
  let guardedDecls := `Mathlib.OperatorPolicy.elabDeclaration :: nativeDecls
  unless (handlers == nativeDecls || handlers == guardedDecls) &&
      (macroAttribute.getEntries env ``Parser.Command.declaration).map (·.declName) ==
        [`Lean.Elab.Tactic.Do.expandDefContract, `Lean.Elab.Command.expandNamespacedDeclaration] do
    throwError "unsupported declaration dispatch"
  for (kind, builtin) in [(identKind, `Lean.Elab.Term.elabIdent),
      (``Parser.Term.app, `Lean.Elab.Term.elabApp)] do
    unless (macroAttribute.getEntries env kind).isEmpty &&
        (Term.termElabAttribute.getEntries env kind).map (·.declName) == [builtin] do
      throwError "unsupported application dispatch"
  let .const name _ := rawApp.getAppFn | throwError "unsupported callee"
  unless !(← getLCtx).decls.toArray.any (fun d => d.any (·.userName == f.getId)) &&
      (← resolveGlobalConstNoOverload f) == name do throwError "callee differs from source"
  let info ← getConstInfo name
  unless !Lean.Elab.Term.elabAsElim.hasTag env name &&
      !Lean.Elab.Term.hasElabWithoutExpectedType env name &&
      !(← isRec name) && !isCasesOnRecursor env name && !isBRecOnRecursor env name &&
      !isRecOnRecursor env name do throwError "unsupported callee"
  return info

-- Only natural type holes may vary. Previous instance arguments must not fix an input, and
-- neither the result type nor another premise may impose a condition on the dictionary.
private def inputs (file : FileMap) (f : Syntax) (xs : Array Syntax) (rawApp : Expr)
    (target : Creation) (finalCtx : MetavarContext) : MetaM ReconstructedInputs := do
  let info ← checkCallee file f xs rawApp
  let levels := rawApp.getAppFn.constLevels!
  if let some projection := (← getEnv).getProjectionFnInfo? info.name then
    if !levels.isEmpty && !info.levelParams.isEmpty then
      return ← proofProjectionInputs xs rawApp target finalCtx info projection
  unless levels.isEmpty && info.levelParams.isEmpty do throwError "unsupported polymorphic callee"
  let mut ty := info.type
  let mut holes : Array MVarId := #[]
  let mut evidence := #[]
  let mut written := 0
  let mut template? := none
  for arg in rawApp.getAppArgs, i in *...rawApp.getAppNumArgs do
    let .forallE _ domain body bi := ty | throwError "unsupported application telescope"
    match bi with
    | .implicit =>
      unless domain.isSort && arg.isMVar && !holes.contains arg.mvarId! do
        throwError "unsupported implicit input"
      let id := arg.mvarId!
      unless (← getMCtx).findDecl? id |>.isSome do throwError "input absent at creation"
      if ← id.isAssignedOrDelayedAssigned then throwError "input already assigned at creation"
      holes := holes.push id
    | .instImplicit =>
      if domain.hasLevelMVar ||
          (domain.find? fun e => e.isMVar && !holes.contains e.mvarId!).isSome then
        throwError "coupled instance inputs"
      if i == target.slot then
        unless arg == mkMVar target.id && domain.equal target.decl.type do
          throwError "different original instance binder"
        template? := some domain
    | .default =>
      let some ref := xs[written]? | throwError "missing written argument"
      let (value, carrier) ← independentIdentifier ref
      let nativeArg ← withMCtx finalCtx (instantiateMVars arg)
      unless nativeArg.consumeMData.equal value do
        throwError "native argument differs from written identifier"
      if let .mvar h := domain then
        unless holes.contains h do throwError "argument depends on an instance choice"
        if let some other := evidence.find? (fun (a : WrittenConstraint) => a.hole == h) then
          unless other.type.equal carrier do throwError "conflicting later carriers"
        evidence := evidence.push ⟨ref, h, value, carrier⟩
      else
        unless rigid domain && (← isDefEq domain carrier) do throwError "dependent written input"
      written := written + 1
    | _ => throwError "unsupported strict implicit input"
    ty := body.instantiate1 arg
  unless written == xs.size && rigid ty && !ty.isForall &&
      holes.all (fun h => evidence.any (·.hole == h)) do
    throwError "unsettled application constraints"
  let some template := template? | throwError "not an instance binder"
  for item in evidence do
    unless (← isDefEq (← item.hole.getType) (← inferType item.type)) do
      throwError "different input universe"
    item.hole.assign item.type
  let goal ← instantiateMVars template
  unless rigid goal do throwError "incomplete original goal"
  return ⟨goal, evidence, none⟩

private def checkCommitted (decl : ConstantInfo) (loc : Location) (app : Expr)
    (lctx : LocalContext) : MetaM Unit := do
  let xs := lctx.decls.toArray.filterMap id |>.filterMap fun d =>
    if d.isImplementationDetail then none else some d.toExpr
  if loc == .body then
    let some value := decl.value? (allowOpaque := true) | throwError "missing declaration value"
    unless (← mkLambdaFVars xs app).consumeMData == value.consumeMData do
      throwError "different committed application"
    return
  let mut ty := decl.type
  for x in xs do
    let .forallE _ domain body bi := ty.consumeMData | throwError "different declaration telescope"
    let d ← x.fvarId!.getDecl
    unless !d.isLet && bi == d.binderInfo && domain.consumeMData == d.type.consumeMData do
      throwError "different signature binder"
    ty := body.instantiate1 x
  ty := ty.consumeMData
  if loc == .lhs || loc == .rhs then
    unless ty.isAppOfArity ``Eq 3 do throwError "the committed result is not an equality"
    ty := ty.getArg! (if loc == .lhs then 1 else 2)
  unless ty.consumeMData == app.consumeMData do throwError "different committed signature"

-- An explicit application has no inferred slots here only if every argument is itself
-- independently determined. In particular `@f _` does not select a dictionary.
private def checkExplicit (file : FileMap) (term : TermInfo)
    (committed? : Option (ConstantInfo × Location)) : MetaM Unit := do
  let some (decl, loc) := committed? | throwError "unsupported explicit application position"
  let app ← instantiateMVars term.expr
  let args := term.stx[1].getArgs
  let info ← checkCallee file term.stx[0][1] args app
  unless rigid app && info.levelParams.isEmpty && args.size == app.getAppNumArgs do
    throwError "unsettled explicit application"
  checkCommitted decl loc app term.lctx
  for arg in args, value in app.getAppArgs do
    let (written, _) ← independentIdentifier arg
    unless written == value.consumeMData do throwError "explicit argument differs from source"

private def check (file : FileMap) (src : Syntax) (ci : ContextInfo) (term : TermInfo)
    (c : Creation) (committed? : Option (ConstantInfo × Location)) : MetaM Observation := do
  let ctx := c.ctx
  let site : ChoiceSite := ⟨c.id.name, src⟩
  let completeApp ← withMCtx ci.mctx (instantiateMVars term.expr)
  let goal ← withMCtx ci.mctx (instantiateMVars c.decl.type)
  let dictionary ← withMCtx ci.mctx (instantiateMVars (mkMVar c.id))
  let base : Observation := ⟨site, c.slot, ci.parentDecl?, ctx, c.id, c.decl, completeApp, goal,
    dictionary, #[], .unknown "native creation observed without complete coverage", none⟩
  try
    let some (decl, loc) := committed? | throwError "unsupported declaration position"
    unless rigid completeApp && rigid goal && rigid dictionary do
      throwError "unresolved native result"
    checkCommitted decl loc completeApp term.lctx
    let some (f, args) := sourceParts? src | throwError "unsupported source application"
    withEnv ctx.env <| withOptions (fun _ => ctx.opts.setBool `trace.Elab.app.args false) <|
        withMCtx ctx.mctx <| withLCtx c.decl.lctx c.decl.localInstances do
      if ← c.id.isAssignedOrDelayedAssigned then throwError "instance already assigned at creation"
      let replay ← inputs file f args term.expr c ci.mctx
      let fixed := replay.goal
      unless (← withTransparency .all (isDefEq fixed goal)) do throwError "native goal differs"
      Meta.check dictionary
      unless ← withTransparency .all (isDefEq (← inferType dictionary) fixed) do
        throwError "native dictionary has a different type"
      if let some reason := replay.unresolvedPredecessor then
        return { base with constraints := replay.constraints, decision := .unknown reason }
      let verdict ← decide (← captureRigidInstance site fixed)
      if verdict.decision matches .noInterpretation then throwError "native completion was omitted"
      if let .coherent witness := verdict.decision then
        unless ← withTransparency .all (isDefEq witness dictionary) do
          throwError "native dictionary differs from the checked result"
      return { base with
        constraints := replay.constraints, decision := verdict.decision
        prerequisiteConflict := verdict.prerequisiteConflict }
  catch ex =>
    if ex.isInterrupt then throw ex
    return { base with decision := .unknown ex.toMessageData }

private structure Kept where
  ci : ContextInfo
  info : TermInfo

private def Report.missing (r : Report) (ref : Syntax) (reason : String) : Report :=
  { r with unresolved := r.unresolved.push (ref, reason) }

private partial def missingRefs (found : Array Syntax.Range) (src : Syntax)
    (acc : Array (Syntax × String)) : Array (Syntax × String) := Id.run do
  let mut acc := acc
  if src.isOfKind ``Parser.Term.app && ((sourceParts? src).isSome || isExplicitApp src) then
    if let some range := src.getRange? (canonicalOnly := true) then
      unless found.contains range do acc := acc.push (src, "missing retained native application")
  for arg in src.getArgs do acc := missingRefs found arg acc
  return acc

/-- Read native application argument traces and retained source term infos for one command.
Enable `trace.Elab.app.args` and info collection when elaborating the original command.
Missing, discarded or unsupported paths never acquire a coherence verdict. -/
def observe (fileName : String) (file : FileMap) (command : Syntax) (state : Command.State) :
    CommandElabM Report := do
  if state.messages.hasErrors then return { unresolved := #[(command, "command reported errors")] }
  let mut origins := #[]
  for batch in #[state.messages.reported, state.messages.unreported] do
    for msg in batch do
      if msg.fileName == fileName then origins := origins ++ (← creations msg.data)
  let mut terms : Array Kept := #[]
  let sites := locations command
  let locate := fun (src : Syntax) => sites.find? fun (stx, _) =>
    stx == src && stx.getRange? == src.getRange?
  let mut failed := false
  for tree in state.infoState.trees do
    let (more, bad) := tree.foldInfo (init := (#[], false)) fun ci i (ts, bad) =>
      match i with
      | .ofTermInfo t =>
        if (t.elaborator == `Lean.Elab.Term.elabApp &&
            ((sourceParts? t.stx).isSome || isExplicitApp t.stx)) ||
            (t.elaborator == `Lean.Elab.Term.elabIdent && (locate t.stx).isSome) then
          (ts.push ⟨ci, t⟩, bad)
        else (ts, bad)
      | .ofPartialTermInfo _ | .ofChoiceInfo _ => (ts, true)
      | _ => (ts, bad)
    terms := terms ++ more
    failed := failed || bad
  let mut result : Report := {}
  let mut found := #[]
  for t in terms do
    let src := t.info.stx
    let some range := src.getRange? (canonicalOnly := true) | continue
    unless (command.find? fun stx => stx == src && stx.getRange? == some range).isSome do continue
    found := found.push range
    let arguments ← try t.ci.runMetaM t.info.lctx <| binderArguments t.info.expr catch ex =>
      if ex.isInterrupt then throw ex
      result := result.missing src "native telescope unavailable"
      continue
    let unique := (terms.filter fun i => i.info.stx.getRange? == some range).size == 1 && !failed
    let committed? := do
      guard (needsTrace command)
      if command.isOfKind `lemma then
        guard ((macroAttribute.getEntries t.ci.env `lemma).map (·.declName) == [`expandLemma] &&
          (commandElabAttribute.getEntries t.ci.env `lemma).isEmpty)
      let (_, loc) ← locate src
      let decl ← state.env.checked.get.find? (← t.ci.parentDecl?)
      guard (decl matches .thmInfo _ | .defnInfo _)
      return (decl, loc)
    if isExplicitApp src then
      try
        unless unique do throwError "non-unique or failed term info"
        t.ci.runMetaM t.info.lctx <| checkExplicit file t.info committed?
      catch ex =>
        if ex.isInterrupt then throw ex
        result := result.missing src (← ex.toMessageData.toString)
      continue
    for arg in t.info.expr.getAppArgs, slot in *...t.info.expr.getAppNumArgs do
      let some native := arguments[slot]? | continue
      unless native.binder.isInstImplicit do continue
      let item : NativeSlot := {
        ref := src, startByte := range.start.byteIdx, endByte := range.stop.byteIdx, slot
        parentDecl? := t.ci.parentDecl?, mvarId? := if arg.isMVar then some arg.mvarId! else none
        dictionary := native.value }
      unless result.slots.any (fun old => old.startByte == item.startByte &&
          old.endByte == item.endByte && old.slot == slot) do
        result := { result with slots := result.slots.push item }
      unless unique do
        result := result.missing src "non-unique or failed term info"
        continue
      let .mvar id := arg |
        result := result.missing src "native instance ID unavailable"
        continue
      let some decl := t.ci.mctx.findDecl? id |
        result := result.missing src "missing final metavariable"
        continue
      let #[origin] := origins.filter (·.id == id) |
        result := result.missing src "missing or duplicate allocation"
        continue
      unless origin.successful && origin.slot == slot && sameCreation origin.decl decl &&
          !origin.ctx.mctx.eAssignment.contains id && !origin.ctx.mctx.dAssignment.contains id &&
          sameLocals origin.ctx.lctx origin.decl.lctx do
        result := result.missing src "allocation does not match retained slot"
        continue
      let row ← t.ci.runMetaM t.info.lctx <| check file src t.ci t.info origin committed?
      result := { result with observations := result.observations.push row }
  for (src, _) in sites do
    if src.isIdent && !found.any (some · == src.getRange?) then
      result := result.missing src "missing retained native identifier"
  result := { result with unresolved := missingRefs found command result.unresolved }
  return result

private def rendered (e : Expr) : MetaM String := do return (← ppExpr e).pretty

private def premiseJson (p : PrerequisiteOutcome) : MetaM Json := do
  let path := p.path.map fun (key, index) =>
    let (kind, name) := match key with
      | .inl n => ("global", n)
      | .inr f => ("local", f.name)
    Json.mkObj [("kind", toJson kind), ("name", toJson name.toString), ("index", toJson index)]
  return Json.mkObj [("path", toJson path), ("value", toJson (← rendered p.value)),
    ("type", toJson (← rendered p.type)), ("open_arguments", toJson p.openArguments)]

private def branchJson (o : ChoiceOutcome) : MetaM Json := do
  return Json.mkObj [("route", toJson (o.route.map Name.toString)),
    ("value", toJson (← rendered o.value)), ("type", toJson (← rendered o.type)),
    ("prerequisites", .arr (← o.prerequisites.mapM premiseJson))]

/-- Render a typed observation in its creation environment. Source and slot identity, original
and fixed class goals, native result, written constraints and any two ambiguity witnesses are
reported separately. An unknown status carries the reason; it never counts as acceptance. -/
def evidence (file : FileMap) (o : Observation) : CommandElabM Json := liftCoreM <| MetaM.run' do
  let opts := ([`pp.explicit, `pp.fullNames, `pp.proofs] : List Name).foldl
    (fun opts n => opts.setBool n true) (o.origin.opts.setBool `pp.notation false)
  withEnv o.origin.env <| withOptions (fun _ => opts.setBool `pp.mvars.anonymous false) <|
      withMCtx o.origin.mctx <| withLCtx o.original.lctx o.original.localInstances do
    let locals := o.original.localInstances.map fun i => Json.mkObj [
      ("id", toJson i.fvar.fvarId!.name.toString), ("class", toJson i.className.toString)]
    let args ← o.constraints.mapM fun a => do
      let some r := a.ref.getRange? (canonicalOnly := true) | throwError "missing argument span"
      unless originalIdent file a.ref do throwError "written argument differs from source"
      return Json.mkObj [("start", toJson r.start.byteIdx), ("end", toJson r.stop.byteIdx),
        ("written", toJson (String.Pos.Raw.extract file.source r.start r.stop)),
        ("hole", toJson a.hole.name.toString), ("type", toJson (← rendered a.type))]
    let (status, diagnostic, witnesses) ← match o.decision with
      | .coherent _ => pure ("coherent", Json.null, #[])
      | .noInterpretation => pure ("no-interpretation", toJson "no admissible instance", #[])
      | .unknown reason => pure ("unknown", toJson (← reason.toString), #[])
      | .ambiguous a b => pure ("ambiguous", toJson "definitionally distinct dictionary choices",
        #[← branchJson a, ← branchJson b])
    let conflict ← o.prerequisiteConflict.mapM fun (a, b) => do
      return Json.arr #[← premiseJson a, ← premiseJson b]
    return Json.mkObj [("instance_hole", toJson o.mvarId.name.toString), ("slot", toJson o.slot),
      ("exporting", toJson o.origin.env.isExporting),
      ("original_goal", toJson (← rendered o.original.type)),
      ("fixed_goal", toJson (← rendered o.goal)),
      ("native_dictionary", toJson (← rendered o.dictionary)),
      ("local_instances", .arr locals), ("later_arguments", .arr args), ("status", toJson status),
      ("diagnostic", diagnostic), ("witnesses", .arr witnesses),
      ("prerequisite_conflict", toJson conflict)]

end Mathlib.Elab.PriorityIndependent.NativeApplications
