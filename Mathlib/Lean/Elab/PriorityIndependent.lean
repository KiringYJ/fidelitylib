/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Lean.Elab.Term
public meta import Lean.Elab.SyntheticMVars
meta import Lean.Meta.Check
meta import Lean.Meta.GetUnfoldableConst
meta import all Lean.Meta.SynthInstance
meta import Lean.Util.Sorry
import Mathlib.Init

/-!
# Priority-independent instance and coercion choices

This audit covers an outer type ascription on a local rational value with a rigid local type as
its target. It elaborates the type and operand in place, explores `CoeT` branches in the same
scope, and compares the resulting cast values. The strict audit requires evidence for exclusions
in the liberal instance index. A separate audit is limited to the registered native search
routes and their checked matches. The capture and verdict belong to the same live occurrence.

The same branch search checks an explicitly selected instance query, including the instance data
and its inferred class type. Corresponding premises of completed branches must also agree,
including dictionaries unused by the outer instance. A fresh output hole is considered
independently in each branch.
-/

public meta section

namespace Mathlib.Elab.PriorityIndependent

open Lean Meta Elab Term

/-- An occurrence in the current elaboration. Its key is local to this audit run. -/
structure ChoiceSite where
  /-- The identifier shared by the capture and verdict within this elaboration. -/
  key : Name
  /-- The syntax at which the choice was requested. -/
  ref : Syntax

/-- An ascription before Lean inserts the outer coercion. -/
structure CastSite extends ChoiceSite where
  /-- The elaborated operand before the outer coercion is inserted. -/
  operand : Expr
  /-- The inferred type of the operand before coercion. -/
  source : Expr
  /-- The specified type to which the operand is to be coerced. -/
  target : Expr

/-- Elaborate the type and operand once, following Lean's type ascription elaborator. -/
def prepareCast (stx : Syntax) : TermElabM CastSite := withRef stx <| withoutErrToSorry do
  let `(($operand : $target)) := stx | throwError "expected a type ascription"
  unless operand.raw.isIdent do
    throwError "priority-independent coercion: expected a local value identifier"
  let target ← withSynthesize (postpone := .yes) <| elabType target
  let operand ← instantiateMVars (← elabTerm operand target)
  return {
    key := ← mkFreshId
    ref := stx
    operand
    source := ← instantiateMVars (← inferType operand)
    target := ← instantiateMVars target }

/-- A prerequisite dictionary in a completed branch. -/
structure PrerequisiteOutcome where
  /-- Ancestor candidates and their premise indices, from the root to this prerequisite.
  Global declaration names and local dictionary identifiers occupy separate namespaces. -/
  path : List (Sum Name FVarId × Nat)
  /-- The dictionary after solving every constraint in the branch. -/
  value : Expr
  /-- The inferred class type of the dictionary. -/
  type : Expr
  /-- Arguments that were bare metavariables before this premise was selected. -/
  openArguments : Array Nat

/-- A completed interpretation and the instance path that produced it. -/
structure ChoiceOutcome where
  /-- The recorded candidate names along the branch, in selection order. -/
  route : List Name
  /-- The resulting value after branch-local constraints have been solved. -/
  value : Expr
  /-- The inferred type after branch-local constraints have been solved. -/
  type : Expr
  /-- Recursive dictionaries from this same jointly completed branch. -/
  prerequisites : Array PrerequisiteOutcome := #[]

/-- Branch evidence captured in the live elaboration context of a choice. -/
structure ChoiceCapture where
  /-- The occurrence and syntax shared by all branches in this capture. -/
  site : ChoiceSite
  /-- The interpretations whose search branches completed. -/
  outcomes : Array ChoiceOutcome
  /-- The first reason an exclusion, branch completion, or search bound remains unresolved. -/
  incomplete : Option MessageData

private structure SearchState where
  visited : Nat := 0
  outcomes : Array ChoiceOutcome := #[]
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
  -- The liberal lookup uses the root key (class name and arity) of the application.
  -- Check each candidate against the full constraint below.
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

private inductive RigidTypeHead where
  | constant (name : Name)
  | localVariable (id : FVarId)
  | function
  | sort
  deriving BEq

private def rigidTypeHead (e : Expr) (mode : TransparencyMode) (strictCast : Bool) :
    MetaM (Option RigidTypeHead) := do
  let reduced ← withoutModifyingState <| withNewMCtxDepth <| withTransparency mode <| whnf e
  -- Substitution for unresolved inputs cannot change an outer Pi binder.
  if reduced.isForall then return some .function
  if strictCast then
    match reduced.getAppFn with
    | .sort _ => return some .sort
    | .fvar id => return if (← id.getDecl).isLet then none else some (.localVariable id)
    | _ => pure ()
  let some name := reduced.getAppFn.constName? | return none
  let info ← getConstInfo name
  match info with
  | .inductInfo _ => return some (.constant name)
  | .quotInfo _ => return if name == ``Quot then some (.constant name) else none
  | .defnInfo _ =>
    if strictCast || (← withTransparency mode (canUnfold info)) then return none
    return some (.constant name)
  | _ => return none

-- An inductive class head cannot match distinct rigid inputs at positions the candidate
-- equates. This also admits exclusions against an independently fixed candidate argument.
private def hasRigidConflict (goal head : Expr) (mode : TransparencyMode) (strictCast : Bool) :
    MetaM Bool := do
  let (goal, head) ← if strictCast then
      withoutModifyingState <| withNewMCtxDepth <| withTransparency .all do
        return (← whnf goal, ← whnf head)
    else pure (goal, head)
  let some className := goal.getAppFn.constName? | return false
  unless head.getAppFn.isConstOf className do return false
  let .inductInfo _ ← getConstInfo className | return false
  let inputs := goal.getAppArgs
  let patterns := head.getAppArgs
  unless inputs.size == patterns.size do return false
  for pattern in patterns, i in *...patterns.size do
    if (← compareValues inputs[i]! pattern) == some false then return true
    if pattern.hasMVar then
      -- A type parameter in the original telescope cannot become an inductive
      -- application (e.g. Units α) by assigning the candidate's metavariables.
      -- Use full visible reduction here so that an alias may still expose a hole.
      if let .fvar id := inputs[i]! then
        let decl ← id.getDecl
        if !decl.isLet && decl.type.isSort then
          match ← rigidTypeHead pattern .all true with
          | some (.constant _) | some .function => return true
          | _ => pure ()
      if let some left ← rigidTypeHead inputs[i]! mode strictCast then
        if let some right ← rigidTypeHead pattern mode strictCast then
          if left != right then return true
    for j in *...i do
      if pattern == patterns[j]! && (← compareValues inputs[i]! inputs[j]!) == some false then
        return true
  return false

private abbrev Premise := Expr × List (Sum Name FVarId × Nat)

private structure SelectedPremise where
  premise : Premise
  openArguments : Array Nat

private inductive SearchMode where
  | instanceQuery
  | strictCast
  | registeredCast
  deriving BEq

-- A type synonym can make a registration invisible to both native matchers. For a
-- class query or strict cast, an identity step on the same class can be contracted in
-- every finite derivation. The liberal lookup above visits the entire class key, plus
-- the native local instances, independently of the spelling of its arguments.
-- Require each argument (including outputs) and the dictionary itself to be unchanged
-- for *arbitrary rigid* parameters. The premise is the original query again, so this
-- neither supplies a witness nor discards a distinct prerequisite or a constraint.
private def identityTransport (goal : Expr) (candidate : SynthInstance.Instance) : MetaM Bool := do
  let some cls := goal.getAppFn.constName? | return false
  let .inductInfo _ ← getConstInfo cls | return false
  unless isClass (← getEnv) cls do return false
  let .const name _ := candidate.val | return false
  let .defnInfo info ← getConstInfo name | return false
  unless info.safety == .safe && !info.value.hasSorry do return false
  let fn ← mkConstWithLevelParams name
  forallTelescope info.type fun xs target => do
    let some witness := xs.back? | return false
    let params := xs.pop
    unless (← witness.fvarId!.getBinderInfo).isInstImplicit &&
        candidate.synthOrder == #[params.size] && goal.getAppNumArgs == params.size do
      return false
    for param in params do
      if (← param.fvarId!.getBinderInfo).isInstImplicit then return false
    let premise ← inferType witness
    unless premise.isAppOf cls && premise.getAppArgs == params &&
        target.getAppFn == premise.getAppFn && target.getAppNumArgs == params.size do
      return false
    for x in params, y in target.getAppArgs do
      unless (← compareValues x y) == some true do return false
    unless (← compareValues premise target) == some true do return false
    return (← compareValues (mkAppN fn xs) witness) == some true

-- A fixed query may return to exactly itself through two single-premise rules,
-- e.g. OfNat α 1 → One α → OfNat α 1. Check *both* composites on arbitrary
-- dictionaries. Checking only the outer composite could hide a choice at the
-- intermediate class. This removes a redundant derivation, never creates a base case.
private def inversePremiseSteps (root goal : Expr) (child : MetavarContext)
    (subgoals : List Expr) : MetaM Bool := do
  let [leaf] := subgoals | return false
  unless leaf.isMVar && goal.isMVar do return false
  let rootType ← inferType root
  let midType ← instantiateMVars (← inferType goal)
  -- The local telescope is fixed throughout the search. The round trips below
  -- must be identities for arbitrary dictionaries over those same parameters.
  unless complete rootType && complete midType &&
      !(← isProp rootType) && !(← isProp midType) do return false
  let outer ← instantiateMVars root
  let (inner, leafType, pending) ← withMCtx child do
    return (← instantiateMVars goal, ← instantiateMVars (← inferType leaf),
      ← instantiateMVars leaf)
  unless pending == leaf && leafType.equal rootType && outer.isApp && inner.isApp &&
      outer.appArg! == goal && inner.appArg! == leaf &&
      complete outer.appFn! && complete inner.appFn! do return false
  let check := fun type f g => withLocalDeclD `d type fun d => do
    let term := mkApp f (mkApp g d)
    Meta.check term
    return (← compareValues term d) == some true
  return (← check rootType outer.appFn! inner.appFn!) &&
    (← check midType inner.appFn! outer.appFn!)

private partial def explore (finish : Expr → MetaM (Option Expr)) (recordStep : Name → Bool)
    (mode : SearchMode) (root : Expr) (route : List Name) (chosen : List SelectedPremise)
    (pending : List Premise) : StateRefT SearchState MetaM Unit := do
  match pending with
  | [] =>
    let dictionary ← instantiateMVars root
    unless complete dictionary do
      return ← recordIncomplete "an instance branch has unresolved arguments"
    let some value ← finish dictionary | return ()
    Meta.check value
    let type ← instantiateMVars (← inferType value)
    unless complete type do
      return ← recordIncomplete "an instance result has an unresolved type"
    let prerequisites ← chosen.reverse.toArray.mapM fun ⟨(premise, path), openArguments⟩ => do
      let witness ← instantiateMVars premise
      let type ← instantiateMVars (← inferType witness)
      return (⟨path.reverse, witness, type, openArguments⟩ : PrerequisiteOutcome)
    modify fun state => { state with
      outcomes := state.outcomes.push ⟨route.reverse, value, type, prerequisites⟩ }
  | (premise, path) :: rest =>
    let goal ← instantiateMVars premise
    let type ← instantiateMVars (← inferType goal)
    let reduced ← whnf type
    let openArguments := reduced.getAppArgs.zipIdx.filterMap fun (arg, i) =>
      if arg.isMVar then some i else none
    let chosen := if path.isEmpty then chosen else ⟨(premise, path), openArguments⟩ :: chosen
    unless goal.isMVar do
      -- Unification with a rigid input can fix one of the premises to a local dictionary.
      if goal.isFVar then
        return ← explore finish recordStep mode root route chosen rest
      return ← recordIncomplete m!"unaccounted assignment for {type}"
    if path.length >= 24 || (← get).visited >= 4096 then
      return ← recordIncomplete m!"instance search limit at {type}"
    if reduced.isForall then
      return ← recordIncomplete m!"higher-rank instance premise {type}"
    modify fun state => { state with visited := state.visited + 1 }
    Core.checkInterrupted
    let instances ← getCandidates type
    for (candidate, indexed) in instances.reverse do
      try
        let resolved ← (withoutModifyingState <| SynthInstance.tryResolve goal candidate : MetaM _)
        if mode == .instanceQuery && !indexed && resolved.isNone then
          if ← identityTransport type candidate then continue
        else if !indexed && resolved.isNone then
          -- A miss in the discriminant index and in the strict matcher can still hide a
          -- route under stock Lean's approximations. This probe can only block certification.
          let approximate ← (withoutModifyingState <| withConfig
            (fun cfg => { cfg with foApprox := true, ctxApprox := true }) <|
              SynthInstance.tryResolve goal candidate : MetaM _)
          if approximate.isSome then
            recordIncomplete m!"native unification approximations could match {candidate.val} \
              at {type}"
          else if mode == .strictCast && (← identityTransport type candidate) then
            continue
        if mode != .registeredCast || indexed || resolved.isSome then
          let (_, _, head) ← forallMetaTelescopeReducing (← inferType candidate.val)
          let higherOrder := hasNonPatternApplication head || hasNonPatternApplication type
          -- For extra registrations from the broad class-head lookup, an opaque type head
          -- at the native instance transparency can rule out selection. An indexed candidate
          -- requires the stronger rigid-constraint comparison.
          let strictCast := mode == .strictCast
          let transparency := if strictCast || indexed || resolved.isSome then .all else .instances
          if (higherOrder || resolved.isNone) &&
              !(← hasRigidConflict type head transparency strictCast) then
            -- A failed unifier call in the supported search is not by itself an exclusion.
            if higherOrder then
              recordIncomplete m!"higher-order matching at {type}"
            else
              recordIncomplete m!"could not exclude {candidate.val} at {type}"
        if let some (context, subgoals) := resolved then
          if mode == .instanceQuery && path.length == 1 && chosen.length == 1 && rest.isEmpty &&
              (← inversePremiseSteps root goal context subgoals) then
            continue
          let route ← if type.getAppFn.constName?.any recordStep then do
            let name ← match candidate.val with
              | .fvar _ => pure (← getFVarLocalDecl candidate.val).userName
              | e => pure e.getAppFn.constName!
            pure (name :: route)
          else
            pure route
          let owner := match candidate.val with
            | .fvar id => Sum.inr id
            | value => Sum.inl value.getAppFn.constName!
          let pending := (subgoals.zip candidate.synthOrder.toList).map (fun (premise, index) =>
            (premise, (owner, index) :: path)) ++ rest
          withMCtx context <| explore finish recordStep mode root route chosen pending
      catch ex =>
        if ex.isInterrupt then throw ex
        recordIncomplete m!"could not resolve a candidate for {type}"

private def search (site : ChoiceSite) (prepare : MetaM Expr)
    (finish : Expr → MetaM (Option Expr)) (recordStep : Name → Bool)
    (mode : SearchMode := .instanceQuery) : MetaM ChoiceCapture := do
  unless ← rigidContext do
    return ⟨site, #[], some "the local context contains unresolved or recovered terms"⟩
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
        let root ← mkFreshExprMVar (← prepare)
        (explore finish recordStep mode root [] [] [(root, [])]).run {}
    return ⟨site, state.outcomes, state.incomplete⟩
  catch ex =>
    if ex.isInterrupt then throw ex
    return ⟨site, #[], some "could not finish instance search"⟩

private def captureCastCore (site : CastSite) (mode : SearchMode) : MetaM ChoiceCapture := do
  -- A rigid local target cannot trigger the function or monadic coercion paths.
  let unsupported : ChoiceCapture := ⟨site.toChoiceSite, #[],
    some "expected a local rational value and a rigid local target type"⟩
  let .fvar target := site.target | return unsupported
  let some decl := (← getLCtx).find? target | return unsupported
  unless site.operand.isFVar && site.source.isConstOf ``Rat && !decl.isLet &&
      #[site.operand, site.source, site.target].all complete do return unsupported
  let levels := [← getLevel site.source, ← getLevel site.target]
  let goal := mkApp3 (mkConst ``CoeT levels) site.source site.operand site.target
  search site.toChoiceSite (pure goal) (fun dictionary => do
    let value := mkApp4 (mkConst ``CoeT.coe levels) site.source site.operand site.target dictionary
    return some value)
    coercionClasses.contains mode

/-- Explore the cast and require rigid evidence for excluding liberal candidates. A surviving
unresolved candidate or a search bound gives incomplete evidence. -/
def captureCast (site : CastSite) : MetaM ChoiceCapture :=
  captureCastCore site .strictCast

/-- Explore registered native cast routes and check successful liberal matches. A liberal-only
registration missed by both native matchers is outside this bounded audit. A coherent verdict here
describes the checked native routes and cannot establish ambient cast coherence. -/
def captureRegisteredCast (site : CastSite) : MetaM ChoiceCapture :=
  captureCastCore site .registeredCast

/-- The four decisions made from the evidence for a choice. -/
inductive ChoiceDecision where
  | coherent (value : Expr)
  | noInterpretation
  | ambiguous (first second : ChoiceOutcome)
  | unknown (reason : MessageData)

/-- A decision attached to the same key as its capture. -/
structure ChoiceVerdict where
  private mk ::
  /-- The occurrence identifier from the checked capture. -/
  key : Name
  /-- The result of validating and comparing the outcomes in that capture. -/
  decision : ChoiceDecision
  /-- The disagreeing prerequisites when they witness the ambiguity. -/
  prerequisiteConflict : Option (PrerequisiteOutcome × PrerequisiteOutcome)
  private outcomes : Array ChoiceOutcome
  private wasIncomplete : Bool

/-- Compare the identities of captured branches, including the recursive evidence. -/
def ChoiceOutcome.sameEvidence (a b : ChoiceOutcome) : Bool :=
  a.route == b.route && a.value.equal b.value && a.type.equal b.type &&
    a.prerequisites.size == b.prerequisites.size &&
    (a.prerequisites.zip b.prerequisites).all fun (x, y) =>
      x.path == y.path && x.value.equal y.value && x.type.equal y.type &&
        x.openArguments == y.openArguments

private def ChoiceVerdict.matchesCapture (v : ChoiceVerdict) (c : ChoiceCapture) : Bool :=
  v.key == c.site.key && v.wasIncomplete == c.incomplete.isSome &&
    v.outcomes.size == c.outcomes.size && (v.outcomes.zip c.outcomes).all fun (a, b) =>
      a.sameEvidence b

-- A producer-supplied type is evidence to check, including for a singleton capture.
private def validateWitness (value type : Expr) : MetaM Bool := do
  let lctx ← getLCtx
  unless #[value, type].all (fun e => complete e && !e.hasLooseBVars &&
      !e.hasAnyFVar fun id => !lctx.contains id) do return false
  try
    withoutModifyingState <| withNewMCtxDepth <| withTransparency .all do
      Meta.check type
      unless (← whnf (← inferType type)).isSort do return false
      Meta.check value
      isDefEq (← inferType value) type
  catch ex =>
    if ex.isInterrupt then throw ex
    return false

private def compareWitnesses (firstValue firstType secondValue secondType : Expr) :
    MetaM (Option Bool) := do
  match ← compareValues firstType secondType with
  | some true => compareValues firstValue secondValue
  | other => pure other

private def instanceOutputPositions (goal : Expr) : MetaM (Array Nat) := do
  let some className := goal.getAppFn.constName? |
    throwError "expected a class application"
  let ordinary := (getOutParamPositions? (← getEnv) className).getD #[]
  forallTelescopeReducing (← inferType goal.getAppFn) fun params _ => do
    let mut positions := ordinary
    for param in params, i in *...params.size do
      if (← inferType param).isSemiOutParam then
        positions := positions.push i
    return positions

private def comparePrerequisites (first second : PrerequisiteOutcome) : MetaM (Option Bool) := do
  match ← compareValues first.type second.type with
  | some true => compareValues first.value second.value
  | none => return none
  | some false =>
    -- A dependent premise can receive different inputs in two branches. Only an
    -- output left open in both branches can differ at the same query.
    try
      withoutModifyingState <| withNewMCtxDepth <| withTransparency .all do
        let left ← whnf first.type
        let right ← whnf second.type
        unless (← compareValues left.getAppFn right.getAppFn) == some true &&
            left.getAppNumArgs == right.getAppNumArgs do return none
        let outputs ← instanceOutputPositions left
        for (a, b) in left.getAppArgs.zip right.getAppArgs, i in *...left.getAppNumArgs do
          if outputs.contains i && first.openArguments.contains i && second.openArguments.contains i
          then continue
          unless (← compareValues a b) == some true do return none
        return some false
    catch ex =>
      if ex.isInterrupt then throw ex
      return none

/-- Compare the completed results and their corresponding prerequisites in the original scope. -/
def decide (capture : ChoiceCapture) : MetaM ChoiceVerdict := do
  let verdict := fun decision conflict =>
    ChoiceVerdict.mk capture.site.key decision conflict capture.outcomes capture.incomplete.isSome
  unless ← withoutModifyingState <| withNewMCtxDepth rigidContext do
    return verdict (.unknown "the local context contains unresolved or recovered terms") none
  let mut incomplete := capture.incomplete
  let mut valid : Array ChoiceOutcome := #[]
  for second in capture.outcomes do
    unless (← validateWitness second.value second.type) &&
        (← second.prerequisites.allM fun premise => validateWitness premise.value premise.type) do
      incomplete := incomplete.orElse fun _ =>
        some m!"unresolved or invalid outcome: {second.route}"
      continue
    for first in valid do
      match ← compareWitnesses first.value first.type second.value second.type with
      | some false => return verdict (.ambiguous first second) none
      | none => incomplete := incomplete.orElse fun _ => some "could not compare the outcomes"
      | some true => pure ()
      for left in first.prerequisites do
        let some right := second.prerequisites.find? (·.path == left.path) | continue
        match ← comparePrerequisites left right with
        | some false => return verdict (.ambiguous first second) (some (left, right))
        | some true => pure ()
        | none =>
          incomplete := incomplete.orElse fun _ => some "could not compare prerequisite instances"
    valid := valid.push second
  if let some reason := incomplete then return verdict (.unknown reason) none
  return verdict (valid[0]?.elim .noInterpretation fun outcome => .coherent outcome.value) none

private def describe (outcome : ChoiceOutcome) : MessageData :=
  MessageData.joinSep (outcome.route.map MessageData.ofName) " → "

/-- Show the two dictionaries at an ambiguous prerequisite site. -/
def describePrerequisites (conflict : PrerequisiteOutcome × PrerequisiteOutcome) : MessageData :=
  m!"\n  {conflict.1.value} : {conflict.1.type}\n  {conflict.2.value} : {conflict.2.type}"

private def isOutcomeOfCast (site : CastSite) (value : Expr) : Bool := Id.run do
  let value := value.consumeMData
  unless value.getAppFn.isConstOf ``CoeT.coe do return false
  let #[source, operand, target, _] := value.getAppArgs | return false
  return source.equal site.source && operand.equal site.operand && target.equal site.target

/-- Require a capture and a verdict for this occurrence before returning the native cast. -/
def acceptCast (site : CastSite) (capture : Option ChoiceCapture) (verdict : Option ChoiceVerdict) :
    TermElabM Expr := withRef site.ref <| withoutErrToSorry do
  let some capture := capture.filter (fun c => c.site.key == site.key && c.site.ref == site.ref) |
    throwError "priority-independent coercion: missing capture for this ascription"
  let some verdict := verdict.filter (·.key == site.key) |
    throwError "priority-independent coercion: missing verdict for this ascription"
  unless verdict.matchesCapture capture do
    throwError "priority-independent coercion: verdict does not match the captured evidence"
  match verdict.decision with
  | .noInterpretation => throwError "priority-independent coercion: no admissible cast"
  | .ambiguous first second =>
    unless isOutcomeOfCast site first.value && isOutcomeOfCast site second.value do
      throwError "priority-independent coercion: the witnesses belong to a different choice"
    if let some conflict := verdict.prerequisiteConflict then
      withOptions (fun opts => pp.explicit.set opts true) do
        throwError "priority-independent coercion: definitionally distinct prerequisite instances\
          {describePrerequisites conflict}"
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
    unless isOutcomeOfCast site value do
      throwError "priority-independent coercion: the witness belongs to a different choice"
    let native ← instantiateMVars (← Term.ensureHasType site.target site.operand)
    unless (← compareValues native value) == some true do
      throwError "priority-independent coercion: the native cast does not match the checked result"
    return native

/-- Check a rational cast at an explicitly selected ascription site. -/
def elabCast (stx : Syntax) : TermElabM Expr := do
  let site ← prepareCast stx
  let capture ← captureCast site
  let verdict ← decide capture
  acceptCast site (some capture) (some verdict)

/-- Check a rational cast against the bounded family explored by `captureRegisteredCast`. -/
def elabRegisteredCast (stx : Syntax) : TermElabM Expr := do
  let site ← prepareCast stx
  let capture ← captureRegisteredCast site
  let verdict ← decide capture
  acceptCast site (some capture) (some verdict)

-- Only bare output holes introduced while elaborating this explicit query can be
-- varied. Ambient metavariables can carry independent constraints outside the query.
private def instanceOutputHoles (before : MetavarContext) (goal : Expr) :
    MetaM (Array (Nat × MVarId)) := do
  unless !goal.hasLevelMVar && !goal.hasSorry && goal.getAppFn.isConst do
    throwError "expected a class application with known universes"
  let positions ← instanceOutputPositions goal
  let mut holes := #[]
  for arg in goal.getAppArgs, i in *...goal.getAppNumArgs do
    if arg.hasMVar then
      let .mvar id := arg | throwError "a class argument contains an unresolved term"
      unless positions.contains i && (before.findDecl? id).isNone do
        throwError "a class argument is unresolved outside a fresh output position"
      unless complete (← instantiateMVars (← id.getType)) do
        throwError "an output hole has an unresolved type"
      holes := holes.push (i, id)
  return holes

private def instanceSearchType (goal : Expr) (holes : Array (Nat × MVarId)) : MetaM Expr := do
  let mut args := goal.getAppArgs
  let mut clones : Array (MVarId × Expr) := #[]
  for (i, id) in holes do
    let clone ← match clones.find? (·.1 == id) with
      | some (_, clone) => pure clone
      | none => mkFreshExprMVar (← instantiateMVars (← id.getType))
    clones := clones.push (id, clone)
    args := args.set! i clone
  -- Lean widens outParams for discovery. Completed branches are then tested against
  -- the original constraints, including fixed output values and repeated holes.
  Lean.Meta.preprocessOutParam (mkAppN goal.getAppFn args)

private def instanceAssignments (goal : Expr) (holes : Array (Nat × MVarId)) (witness : Expr) :
    MetaM (Option (Array (MVarId × Expr))) := do
  let type ← instantiateMVars (← inferType witness)
  unless complete type do throwError "a completed instance has an unresolved type"
  let actual ← whnf type
  unless actual.getAppFn.constName? == goal.getAppFn.constName? &&
      actual.getAppNumArgs == goal.getAppNumArgs do
    throwError "a completed instance has an unexpected class head"
  let mut args := goal.getAppArgs
  let mut assignments : Array (MVarId × Expr) := #[]
  for (i, id) in holes do
    let value := actual.getArg! i
    if let some (_, prior) := assignments.find? (·.1 == id) then
      match ← compareValues value prior with
      | some false => return none
      | none => throwError "could not compare a repeated output"
      | some true => pure ()
    else
      assignments := assignments.push (id, value)
    args := args.set! i value
  match ← compareValues (mkAppN goal.getAppFn args) type with
  | some true => return some assignments
  | some false => return none
  | none => throwError "could not check the original instance constraints"

/--
Capture a class query whose inputs are already fixed by independent constraints.
The caller supplies the original visibility and local context. This routine does not establish
that a query taken after native elaboration had independent inputs.
-/
def captureRigidInstance (site : ChoiceSite) (goal : Expr) : MetaM ChoiceCapture := do
  let goal ← instantiateMVars goal
  unless complete goal && goal.getAppFn.isConst && (← isClass? goal).isSome do
    return ⟨site, #[], some "expected a fixed class query"⟩
  search site (instanceSearchType goal #[])
    (fun witness => return (← instanceAssignments goal #[] witness).map fun _ => witness)
    (fun _ => true)

private def checkInstance (site : ChoiceSite) (goal : Expr) (holes : Array (Nat × MVarId))
    (expectedType? : Option Expr) : MetaM Expr := do
  let capture ← search site (instanceSearchType goal holes)
    (fun witness => do
      if let some expected := expectedType? then
        match ← compareValues expected (← inferType witness) with
        | some false => return none
        | none => throwError "could not compare the expected instance type"
        | some true => pure ()
      return (← instanceAssignments goal holes witness).map fun _ => witness)
    (fun _ => true)
  let verdict ← decide capture
  match verdict.decision with
  | .noInterpretation =>
    throwError "priority-independent instance: no admissible instance for {goal}"
  | .ambiguous first second =>
    withOptions (fun opts => pp.explicit.set opts true) do
      if let some conflict := verdict.prerequisiteConflict then
        throwError "priority-independent instance: definitionally distinct prerequisite instances\
          {describePrerequisites conflict}"
      throwError "priority-independent instance: definitionally distinct instances\
        \n  {describe first} : {first.type}\n  {describe second} : {second.type}"
  | .unknown reason => throwError "priority-independent instance: incomplete evidence: {reason}"
  | .coherent witness =>
    let some assignments ← instanceAssignments goal holes witness |
      throwError "priority-independent instance: could not restore the output constraints"
    for (id, value) in assignments do
      id.assign value
    return witness

-- Application elaboration can fill a class argument immediately, before it registers any
-- pending synthesis. Inspect the new metavariable declarations even when none is pending.
private def insertedInstanceInType (before : MetavarContext) : MetaM Bool := do
  for (id, decl) in (← getMCtx).decls do
    if before.findDecl? id |>.isNone then
      if decl.kind matches .synthetic then
        let classGoal ← withoutModifyingState <| id.withContext do
          isClass? (← instantiateMVars decl.type)
        if classGoal.isSome then return true
  return false

/--
Check an explicit instance query with an optional independently known expected type. Only a
coherent result can assign the query's fresh output holes.
-/
def elabInstance (stx : Syntax) (expectedType? : Option Expr := none) : TermElabM Expr :=
    withRef stx <| withoutErrToSorry do
  let expectedType? ← expectedType?.mapM instantiateMVars
  unless expectedType?.all complete do
    throwError "priority-independent instance: incomplete evidence: unresolved expected type"
  let before ← getMCtx
  let goal ← instantiateMVars (← elabType stx)
  if ← insertedInstanceInType before then
    throwError "priority-independent instance: incomplete evidence: implicit instance \
      in the query type"
  let holes ← try
    instanceOutputHoles before goal
  catch ex =>
    if ex.isInterrupt then throw ex
    throwError "priority-independent instance: incomplete evidence: {ex.toMessageData}"
  checkInstance ⟨← mkFreshId, stx⟩ goal holes expectedType?

/--
Check an explicitly selected natural-number literal before Lean's defaulting step. An
independently known carrier determines the `OfNat` goal. A missing or unresolved carrier
provides insufficient evidence, even when the native default search would return a value.
-/
def elabNumeral (stx : Syntax) (expectedType? : Option Expr) : TermElabM Expr :=
    withRef stx <| withoutErrToSorry do
  let some n := stx.isNatLit? | throwError "expected a natural-number literal"
  let some carrier ← expectedType?.mapM instantiateMVars |
    throwError "priority-independent numeral: incomplete evidence: no independently known type"
  unless complete carrier do
    throwError "priority-independent numeral: incomplete evidence: unresolved expected type"
  let number := mkRawNatLit n
  let goal ← mkAppM ``OfNat #[carrier, number]
  let dictionary ← checkInstance ⟨← mkFreshId, stx⟩ goal #[] none
  let value := mkApp3 (mkConst ``OfNat.ofNat goal.getAppFn.constLevels!) carrier number dictionary
  let native ← instantiateMVars (← elabTermEnsuringType stx (some carrier))
  unless (← compareValues native value) == some true do
    throwError "priority-independent numeral: the native literal does not match the checked result"
  return native

/--
Check the relation used by an explicitly selected `termination_by` measure. For a closed
measure type with no local instances, Lean's well-founded elaborator synthesizes
`WellFoundedRelation` for this same type. The relation is the outcome of the choice.
-/
def elabTerminationMeasure (stx : Syntax) : TermElabM Expr := withRef stx <| withoutErrToSorry do
  let measure ← withSynthesize (postpone := .no) <| elabTermEnsuringType stx none
  let measure ← instantiateMVars measure
  let carrier ← instantiateMVars (← inferType measure)
  unless complete measure && complete carrier && !carrier.hasFVar &&
      (← getLocalInstances).isEmpty do
    throwError "priority-independent termination: incomplete evidence: expected a closed \
      measure type with no local instances"
  let goal ← mkAppM ``WellFoundedRelation #[carrier]
  let projection := mkApp (mkConst ``WellFoundedRelation.rel goal.getAppFn.constLevels!) carrier
  let site : ChoiceSite := ⟨← mkFreshId, stx⟩
  let capture ← search site (pure goal) (fun witness => return some (mkApp projection witness))
    (fun _ => true)
  let verdict ← decide capture
  match verdict.decision with
  | .noInterpretation =>
    throwError "priority-independent termination: no admissible relation"
  | .ambiguous first second =>
    if let some conflict := verdict.prerequisiteConflict then
      withOptions (fun opts => pp.explicit.set opts true) do
        throwError "priority-independent termination: definitionally distinct prerequisite \
          instances{describePrerequisites conflict}"
    throwError "priority-independent termination: definitionally distinct relations\
      \n  {describe first}\n  {describe second}"
  | .unknown reason => throwError "priority-independent termination: incomplete evidence: {reason}"
  | .coherent relation =>
    let native ← synthInstance goal
    unless (← compareValues (mkApp projection native) relation) == some true do
      throwError "priority-independent termination: the native relation does not match the \
        checked result"
    return measure

end Mathlib.Elab.PriorityIndependent
