/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Lean.Elab.Term
public meta import Lean.Elab.SyntheticMVars
meta import Lean.Meta.Check
meta import Lean.Util.Sorry
import Mathlib.Init

/-!
# Priority-independent rational casts

This audit covers an outer type ascription on a local rational value with a rigid local type as
its target. It elaborates the type and operand in place, enumerates `CoeT` branches in the same
scope, and compares the resulting cast values. A cutoff or unsupported choice cannot certify
coherence. The capture and verdict belong to the same live elaboration occurrence.
-/

public meta section

namespace Mathlib.Elab.PriorityIndependent

open Lean Meta Elab Term

/-- An ascription before Lean inserts the outer coercion. Its key is local to this audit run. -/
structure CastSite where
  key : Name
  ref : Syntax
  operand : Expr
  source : Expr
  target : Expr

/-- Elaborate the type and operand once, following Lean's type ascription elaborator. -/
def prepareCast (stx : Syntax) : TermElabM CastSite := withRef stx <| withoutErrToSorry do
  let `(($operand : $target)) := stx | throwError "expected a type ascription"
  unless operand.raw.isIdent do
    throwError "priority-independent coercion: expected a local value identifier"
  let target ← withSynthesize (postpone := .yes) <| elabType target
  let operand ← instantiateMVars (← elabTerm operand target)
  return ⟨← mkFreshId, stx, operand, ← instantiateMVars (← inferType operand),
    ← instantiateMVars target⟩

/-- An admissible coercion and the complete cast value it produces. -/
structure CastOutcome where
  route : List Name
  /-- The full application of `CoeT.coe`, including the completed dictionary. -/
  value : Expr

/-- Branch evidence captured in the live elaboration context of the ascription. -/
structure CastCapture where
  site : CastSite
  outcomes : Array CastOutcome
  incomplete : Option MessageData

private structure SearchState where
  visited : Nat := 0
  outcomes : Array CastOutcome := #[]
  incomplete : Option MessageData := none

private def recordIncomplete (reason : MessageData) : StateRefT SearchState MetaM Unit :=
  modify fun state => { state with incomplete := state.incomplete.orElse fun _ => some reason }

private def coercionClasses : List Name :=
  [``CoeT, ``CoeHTCT, ``CoeHTC, ``CoeOTC, ``CoeTC, ``CoeDep, ``CoeHead, ``CoeTail, ``Coe]

private def complete (e : Expr) : Bool := !e.hasMVar && !e.hasSorry

private def compareValues (first second : Expr) : MetaM (Option Bool) := do
  unless complete first && complete second do return none
  try
    return some (← withoutModifyingState <| withNewMCtxDepth <|
      withTransparency .all <| isDefEq first second)
  catch ex =>
    if ex.isInterrupt then throw ex
    return none

private def rigidContext : MetaM Bool := do
  for decl in ← getLCtx do
    unless complete (← instantiateMVars decl.type) do return false
    if let some value := decl.value? then
      unless complete (← instantiateMVars value) do return false
  return true

private def getCandidates (type : Expr) : MetaM (Array (SynthInstance.Instance × Bool)) := do
  let indexed ← SynthInstance.getInstances type
  -- Use the class head for discovery. Check each candidate against the full constraint below.
  let (entries, _) ← (← getGlobalInstancesIndex).getMatchLiberal type
  let erased ← getErasedInstances
  let env ← getEnv
  let entries := entries.insertionSort fun first second => first.priority < second.priority
  let extraGlobals ← entries.filterMapM fun entry => do
    let .const name levels := entry.val | throwError "invalid instance entry for {type}"
    if erased.contains name || (env.isExporting && !env.contains name) then return none
    if indexed.any (fun inst => inst.val.constName? == some name) then return none
    let levels ← levels.mapM fun _ => mkFreshLevelMVar
    return some ({ val := mkConst name levels, synthOrder := entry.synthOrder }, false)
  return extraGlobals ++ indexed.map (·, true)

private def hasNonPatternApplication (e : Expr) : Bool :=
  (e.find? fun subterm =>
    if subterm.isApp && subterm.getAppFn.isMVar then
      let args := subterm.getAppArgs
      !args.all Expr.isBVar || args.toList.eraseDups.length != args.size
    else false).isSome

-- An inductive class head cannot match distinct rigid inputs at positions the candidate
-- equates. This also admits exclusions against an independently fixed candidate argument.
private def hasRigidConflict (goal head : Expr) : MetaM Bool := do
  let some className := goal.getAppFn.constName? | return false
  unless head.getAppFn.isConstOf className do return false
  let .inductInfo _ ← getConstInfo className | return false
  let inputs := goal.getAppArgs
  let patterns := head.getAppArgs
  unless inputs.size == patterns.size do return false
  for pattern in patterns, i in *...patterns.size do
    if (← compareValues inputs[i]! pattern) == some false then return true
    for j in *...i do
      if pattern == patterns[j]! && (← compareValues inputs[i]! inputs[j]!) == some false then
        return true
  return false

private partial def explore (site : CastSite) (root : Expr) (route : List Name)
    (pending : List (Expr × Nat)) : StateRefT SearchState MetaM Unit := do
  match pending with
  | [] =>
    let dictionary ← instantiateMVars root
    unless complete dictionary do
      return ← recordIncomplete "a coercion branch has unresolved arguments"
    let levels := [← getLevel site.source, ← getLevel site.target]
    let value := mkApp4 (mkConst ``CoeT.coe levels) site.source site.operand site.target dictionary
    Meta.check value
    modify fun state => { state with
      outcomes := state.outcomes.push ⟨route.reverse, value⟩ }
  | (premise, depth) :: rest =>
    let goal ← instantiateMVars premise
    let type ← instantiateMVars (← inferType goal)
    unless goal.isMVar do
      -- Unification with a rigid input can fix one of the premises to a local dictionary.
      if goal.isFVar then
        return ← explore site root route rest
      return ← recordIncomplete m!"unaccounted assignment for {type}"
    if depth >= 24 || (← get).visited >= 4096 then
      return ← recordIncomplete m!"coercion search limit at {type}"
    if (← whnf type).isForall then
      return ← recordIncomplete m!"higher-rank instance premise {type}"
    modify fun state => { state with visited := state.visited + 1 }
    Core.checkInterrupted
    let instances ← getCandidates type
    for (candidate, indexed) in instances.reverse do
      try
        let resolved ← (withoutModifyingState <| SynthInstance.tryResolve goal candidate : MetaM _)
        if indexed || resolved.isSome then
          let (_, _, head) ← forallMetaTelescopeReducing (← inferType candidate.val)
          let higherOrder := hasNonPatternApplication head || hasNonPatternApplication type
          if (higherOrder || resolved.isNone) && !(← hasRigidConflict type head) then
            -- A failed unifier call in the supported search is not by itself an exclusion.
            if higherOrder then
              recordIncomplete m!"higher-order matching at {type}"
            else
              recordIncomplete m!"could not exclude {candidate.val} at {type}"
        if let some (context, subgoals) := resolved then
          let route ← if type.getAppFn.constName?.any coercionClasses.contains then do
            let name ← match candidate.val with
              | .fvar _ => pure (← getFVarLocalDecl candidate.val).userName
              | e => pure e.getAppFn.constName!
            pure (name :: route)
          else
            pure route
          withMCtx context <|
            explore site root route (subgoals.map (·, depth + 1) ++ rest)
      catch ex =>
        if ex.isInterrupt then throw ex
        recordIncomplete m!"could not resolve a candidate for {type}"

/-- Capture complete `CoeT` branches and record any limit of the search. -/
def captureCast (site : CastSite) : MetaM CastCapture := do
  -- A rigid local target cannot trigger the function or monadic coercion paths.
  unless site.operand.isFVar && site.source.isConstOf ``Rat && site.target.isFVar &&
      !(← getFVarLocalDecl site.target).isLet &&
      #[site.operand, site.source, site.target].all complete do
    return ⟨site, #[], some "expected a local rational value and a rigid local target type"⟩
  unless ← rigidContext do
    return ⟨site, #[], some "the local context contains unresolved or recovered terms"⟩
  let goal := mkApp3 (mkConst ``CoeT [← getLevel site.source, ← getLevel site.target])
    site.source site.operand site.target
  try
    let (_, state) ← withoutModifyingState <| withNewMCtxDepth <|
      withOptions (fun opts => maxSynthPendingDepth.set opts 0) <| withIncSynthPending <|
      withConfig (fun cfg => { cfg with
        transparency := .instances
        isDefEqStuckEx := true
        foApprox := false
        ctxApprox := false
        constApprox := false
        univApprox := false }) do
        let root ← mkFreshExprMVar goal
        (explore site root [] [(root, 0)]).run {}
    return ⟨site, state.outcomes, state.incomplete⟩
  catch ex =>
    if ex.isInterrupt then throw ex
    return ⟨site, #[], some "could not finish coercion search"⟩

/-- The four decisions made from the evidence for a cast. -/
inductive CastDecision where
  | coherent (value : Expr)
  | noInterpretation
  | ambiguous (first second : CastOutcome)
  | unknown (reason : MessageData)

/-- A decision attached to the same key as its capture. -/
structure CastVerdict where
  key : Name
  decision : CastDecision

/-- Compare the completed cast values with the original environment's visibility. -/
def decideCast (capture : CastCapture) : MetaM CastVerdict := do
  let mut incomplete := capture.incomplete
  for first in capture.outcomes, i in *...capture.outcomes.size do
    for second in capture.outcomes[i + 1:] do
      match ← compareValues first.value second.value with
      | some false => return ⟨capture.site.key, .ambiguous first second⟩
      | some true => pure ()
      | none => incomplete := some "could not compare the completed coercions"
  if let some reason := incomplete then return ⟨capture.site.key, .unknown reason⟩
  let decision := capture.outcomes[0]?.elim .noInterpretation fun outcome => .coherent outcome.value
  return ⟨capture.site.key, decision⟩

private def describe (outcome : CastOutcome) : MessageData :=
  MessageData.joinSep (outcome.route.map MessageData.ofName) " → "

/-- Require a capture and a verdict for this occurrence before returning the native cast. -/
def acceptCast (site : CastSite) (capture : Option CastCapture) (verdict : Option CastVerdict) :
    TermElabM Expr := withRef site.ref <| withoutErrToSorry do
  unless capture.any (·.site.key == site.key) do
    throwError "priority-independent coercion: missing capture for this ascription"
  let some verdict := verdict.filter (·.key == site.key) |
    throwError "priority-independent coercion: missing verdict for this ascription"
  match verdict.decision with
  | .noInterpretation => throwError "priority-independent coercion: no admissible cast"
  | .ambiguous first second =>
    if first.route == second.route then
      withOptions (fun opts => pp.explicit.set (pp.notation.set opts false) true) do
        let firstValue := (← expandCoe first.value).1
        let secondValue := (← expandCoe second.value).1
        throwError "priority-independent coercion: definitionally distinct casts through \
          {describe first}{indentExpr firstValue}{indentExpr secondValue}"
    throwError "priority-independent coercion: definitionally distinct casts\
      \n  {describe first}\n  {describe second}"
  | .unknown reason => throwError "priority-independent coercion: incomplete evidence: {reason}"
  | .coherent value =>
    let native ← instantiateMVars (← Term.ensureHasType site.target site.operand)
    unless (← compareValues native value) == some true do
      throwError "priority-independent coercion: the native cast does not match the checked result"
    return native

/-- Check a rational cast at an explicitly selected ascription site. -/
def elabCast (stx : Syntax) : TermElabM Expr := do
  let site ← prepareCast stx
  let capture ← captureCast site
  let verdict ← decideCast capture
  acceptCast site (some capture) (some verdict)

end Mathlib.Elab.PriorityIndependent
