/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Lean.Elab.Term.TermElabM
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Defs
public meta import Mathlib.Lean.Elab.PriorityIndependent

/-! # End-to-end priority-independence checks for instance synthesis -/

open Lean Elab Term Mathlib.Elab.PriorityIndependent

local elab (name := auditInstanceTerm) "audit_instance% " goal:term:max : term => elabInstance goal

local syntax (name := auditExpectedInstanceTerm) "audit_expected_instance% " term:max : term

@[local term_elab auditExpectedInstanceTerm]
meta def elabExpectedInstance : TermElab
  | `(audit_expected_instance% $goal), expectedType? => elabInstance goal expectedType?
  | _, _ => throwUnsupportedSyntax

section FunctionHeads

class FamilyChoice (F : Nat → Type) (T : Type) where
  tag : Nat

local instance baseline : FamilyChoice (fun _ => Nat → Nat) (Nat → Nat) := ⟨0⟩

section

-- Matching the family fixes the type of its value at zero. It may itself be a function.
local instance sameFamily (F : Nat → Type) : FamilyChoice F (F 0) := ⟨1⟩

/-- error: priority-independent instance: definitionally distinct instances -/
#guard_msgs (substring := true) in
example : FamilyChoice (fun _ => Nat → Nat) (Nat → Nat) :=
  audit_instance% (FamilyChoice (fun _ => Nat → Nat) (Nat → Nat))

end

-- Even an unknown family cannot make the outer Option constructor a function space.
local instance differentHead (F : Nat → Type) : FamilyChoice F (Option (F 0)) := ⟨1⟩

example : (audit_instance% (FamilyChoice (fun _ => Nat → Nat) (Nat → Nat))).tag = 0 := rfl

end FunctionHeads

namespace RigidCarriers

class Tag (α : Type) where
  n : Nat

local instance optionTag {α : Type} : Tag (Option α) := ⟨1⟩
local instance functionTag {α : Type} : Tag (α → Nat) := ⟨2⟩

-- A type parameter is fixed in this telescope. Neither candidate can change its head.
example {α : Type} [t : Tag α] : (audit_instance% (Tag α)).n = t.n := rfl

-- A local abbreviation can expose a competing head.
/-- error: priority-independent instance: definitionally distinct instances -/
#guard_msgs (substring := true) in
example {α : Type} [Tag (Option α)] : Tag (Option α) :=
  let β := Option α
  audit_instance% (Tag β)

-- The inverse conversions through OfNat and the identity transport through Id
-- preserve the local dictionary. They cannot create one without a base case.
example {α : Type u} [z : Zero α] : (audit_instance% (Zero α)) = z := rfl

/-- error: priority-independent instance: no admissible instance -/
#guard_msgs (substring := true) in
example {α : Type u} : Zero α := audit_instance% (Zero α)

end RigidCarriers

section CaptureValidation

open Lean.Meta

run_meta do
  let site : ChoiceSite := ⟨← mkFreshId, ← getRef⟩
  let nat := Lean.mkConst ``Nat
  let zero : ChoiceOutcome := { route := [`zero], value := mkNatLit 0, type := nat }
  let one : ChoiceOutcome := { route := [`one], value := mkNatLit 1, type := nat }
  let hole ← mkFreshExprMVar nat
  let unresolved := { zero with value := hole }
  let unresolvedPrerequisite :=
    { zero with prerequisites := #[⟨[(.inl `parent, 0)], hole, nat, #[]⟩] }
  let mistyped := { zero with type := Lean.mkConst ``Bool }
  let illFormed := { zero with value := mkApp (Lean.mkConst ``Nat.succ) (Lean.mkConst ``Bool.true) }
  let invalidCaptures :=
    #[#[unresolved], #[mistyped, zero], #[illFormed, one], #[unresolvedPrerequisite]]
  for outcomes in invalidCaptures do
    let verdict ← decide ⟨site, outcomes, none⟩
    unless verdict.key == site.key && verdict.decision matches .unknown _ do
      throwError "expected unknown for an invalid or unfinished witness"
  let verdict ← decide ⟨site, #[mistyped, zero, unresolved, one], none⟩
  let .ambiguous first second := verdict.decision | throwError "missing the two valid witnesses"
  unless first.route == zero.route && second.route == one.route do
    throwError "invalid evidence was used to witness ambiguity"
  if ← hole.mvarId!.isAssigned then throwError "checking evidence assigned the original hole"

local elab "mismatched_capture% " stx:term:max : term => do
  let site ← prepareCast stx
  let outcome : ChoiceOutcome :=
    { route := [`original], value := site.operand, type := site.source }
  let original : ChoiceCapture := ⟨site.toChoiceSite, #[outcome], none⟩
  let different := { original with outcomes := #[{ outcome with route := [`different] }] }
  acceptCast site (some different) (some (← decide original))

/-- error: priority-independent coercion: verdict does not match the captured evidence -/
#guard_msgs in
example (q : Rat) : Rat := mismatched_capture% (q : Rat)

local elab "foreign_cast_outcomes% " stx:term:max : term => do
  let site ← prepareCast stx
  let nat := Lean.mkConst ``Nat
  let outcomes : Array ChoiceOutcome :=
    #[{ route := [`zero], value := mkNatLit 0, type := nat },
      { route := [`one], value := mkNatLit 1, type := nat }]
  let capture : ChoiceCapture := ⟨site.toChoiceSite, outcomes, none⟩
  acceptCast site (some capture) (some (← decide capture))

/-- error: priority-independent coercion: the witnesses belong to a different choice -/
#guard_msgs in
example (q : Rat) : Rat := foreign_cast_outcomes% (q : Rat)

end CaptureValidation

section LiberalCoercionCandidates

open Lean.Meta

class CastLookupGate (α : Type) where
  tag : Nat

@[instance_reducible] def applyCastLookupType (f : Type → Type) (α : Type) := f α

local instance castLookupViaApplication {f : Type → Type} :
    CastLookupGate (applyCastLookupType f Nat) := ⟨1⟩

class LookupCastValues (K : Type) where
  preferred : K
  alternative : K

local instance preferredLookupCast {K : Type} [values : LookupCastValues K] {q : Rat} :
    CoeT Rat q K := ⟨values.preferred⟩

local instance castViaLookupGate {K : Type} [values : LookupCastValues K]
    [CastLookupGate (Option Nat)] {q : Rat} : CoeT Rat q K := ⟨values.alternative⟩

run_meta do
  let type := mkApp (mkConst ``CastLookupGate) (mkApp (mkConst ``Option [.zero]) (mkConst ``Nat))
  let isCandidate := fun value : Expr => value.isConstOf ``castLookupViaApplication
  if (← SynthInstance.getInstances type).any (isCandidate ·.val) then
    throwError "the candidate should be absent from the exact instance index"
  let tree ← getGlobalInstancesIndex
  let (headOnly, _) ← tree.getMatchLiberal type.getAppFn
  if headOnly.any (isCandidate ·.val) then
    throwError "the bare class head should miss the application key"
  let (broad, _) ← tree.getMatchLiberal type
  let some candidate := broad.find? (isCandidate ·.val) |
    throwError "the candidate should be present after liberal lookup"
  withConfig (fun cfg => { cfg with
      transparency := .instances, foApprox := true, ctxApprox := true }) do
    let goal ← mkFreshExprMVar type
    let some (ctx, []) ← SynthInstance.tryResolve goal
        { val := candidate.val, synthOrder := candidate.synthOrder } |
      throwError "stock Lean unification should match the candidate"
    withMCtx ctx do
      let witness ← instantiateMVars goal
      unless isCandidate witness.getAppFn && !witness.hasMVar do
        throwError "expected a completed matching instance"

example {K : Type} [LookupCastValues K] (q : Rat) : CoeT Rat q K :=
  @castViaLookupGate K inferInstance (castLookupViaApplication (f := Option)) q

local elab "audit_lookup_cast% " cast:term:max : term => elabCast cast

/-- error: priority-independent coercion: incomplete evidence: native unification approximations -/
#guard_msgs (substring := true) in
example {K : Type} [LookupCastValues K] (q : Rat) : K := audit_lookup_cast% (q : K)

local elab "audit_registered_lookup_cast% " cast:term:max : term => elabRegisteredCast cast

-- Erasure leaves the preferred cast among the registered native routes.
attribute [-instance] castLookupViaApplication in
example {K : Type} [values : LookupCastValues K] (q : Rat) :
    audit_registered_lookup_cast% (q : K) = values.preferred := by with_unfolding_all rfl

end LiberalCoercionCandidates

section RegularAliasCandidate

open Lean.Meta

class RegularCastGate (α : Type) where
  tag : Nat

def RegularCastInput := Option Nat

local instance regularAliasGate : RegularCastGate RegularCastInput := ⟨1⟩

class RegularCastValues (K : Type) where
  preferred : K
  zero : K

local instance preferredRegularCast {K : Type} [values : RegularCastValues K] {q : Rat} :
    CoeT Rat q K := ⟨values.preferred⟩

local instance zeroViaRegularAlias {K : Type} [values : RegularCastValues K]
    [RegularCastGate (Option Nat)] {q : Rat} : CoeT Rat q K := ⟨values.zero⟩

example (q : Rat) :
    @CoeT.coe Rat q Nat (@zeroViaRegularAlias Nat ⟨1, 0⟩ regularAliasGate q) = 0 := rfl
example (q : Rat) : @CoeT.coe Rat q Nat (@preferredRegularCast Nat ⟨1, 0⟩ q) = 1 := rfl

run_meta do
  let type := mkApp (mkConst ``RegularCastGate) (mkApp (mkConst ``Option [.zero]) (mkConst ``Nat))
  let isCandidate := fun value : Expr => value.isConstOf ``regularAliasGate
  if (← SynthInstance.getInstances type).any (isCandidate ·.val) then
    throwError "regular alias should be absent from the exact instance index"
  let (broad, _) ← (← getGlobalInstancesIndex).getMatchLiberal type
  let some candidate := broad.find? (isCandidate ·.val) | throwError "missing liberal candidate"
  let registered : SynthInstance.Instance :=
    { val := candidate.val, synthOrder := candidate.synthOrder }
  for approx in #[false, true] do
    withConfig (fun cfg => { cfg with
        transparency := .instances, foApprox := approx, ctxApprox := approx }) do
      let goal ← mkFreshExprMVar type
      if (← SynthInstance.tryResolve goal registered).isSome then
        throwError "instance transparency should leave the regular alias unresolved"
  withTransparency .all do
    let goal ← mkFreshExprMVar type
    unless (← SynthInstance.tryResolve goal registered).isSome do
      throwError "the regular alias should match under full visible transparency"

local elab "assert_unsettled_regular_cast% " cast:term:max : term => do
  let site ← prepareCast cast
  unless (← decide (← captureRegisteredCast site)).decision matches .coherent _ do
    throwError "expected agreement among the registered native routes"
  let capture ← captureCast site
  unless capture.outcomes.any (fun outcome => outcome.route.contains ``preferredRegularCast) do
    throwError "expected a complete preferred cast"
  match (← decide capture).decision with
  | .unknown _ | .ambiguous .. => return mkConst ``True.intro
  | _ => throwError "the regular alias must prevent a coherent verdict"

example {K : Type} [RegularCastValues K] (q : Rat) : True :=
  assert_unsettled_regular_cast% (q : K)

local instance zeroRegularCast {K : Type} [values : RegularCastValues K] {q : Rat} :
    CoeT Rat q K := ⟨values.zero⟩

local elab "audit_ambient_regular_cast% " cast:term:max : term => elabCast cast

/-- error: priority-independent coercion: definitionally distinct casts -/
#guard_msgs (substring := true) in
example {K : Type} [RegularCastValues K] (q : Rat) : K := audit_ambient_regular_cast% (q : K)

end RegularAliasCandidate

namespace IdentityTransport

def Tag (α : Type) := α
def OtherTag (α : Type) := Tag α

class Gate (α : Type) where
  bit : Bool

class Values (K : Type) where
  value : K

local instance viaGate {K : Type} [v : Values K] [Gate K] {q : Rat} : CoeT Rat q K :=
  ⟨v.value⟩

local instance transport {α : Type} [g : Gate α] : Gate (Tag α) := g
local instance nested {α : Type} [g : Gate α] : Gate (OtherTag α) := g

local elab "strict_transport% " cast:term:max : term => elabCast cast

-- Identity steps do not supply a missing base case.
/-- error: priority-independent coercion: no admissible cast -/
#guard_msgs in
example {K : Type} [Values K] (q : Rat) : K := strict_transport% (q : K)

example {K : Type} [v : Values K] [Gate K] (q : Rat) :
    strict_transport% (q : K) = v.value := rfl

attribute [local instance 2000] transport in
example {K : Type} [v : Values K] [Gate K] (q : Rat) :
    strict_transport% (q : K) = v.value := rfl

section

-- A second dictionary choice matters even when the cast ignores the gate value.
local instance off (α : Type) : Gate α := ⟨false⟩
local instance onBit (α : Type) : Gate α := ⟨true⟩

/-- error: priority-independent coercion: definitionally distinct prerequisite instances -/
#guard_msgs (substring := true) in
example {K : Type} [Values K] (q : Rat) : K := strict_transport% (q : K)

end

section

local instance flip {α : Type} [g : Gate α] : Gate (Tag α) := ⟨!g.bit⟩

/-- error: priority-independent coercion: incomplete evidence: could not exclude -/
#guard_msgs (substring := true) in
example {K : Type} [Values K] [Gate K] (q : Rat) : K := strict_transport% (q : K)

end

section

-- The result is identical, but the additional premise has its own evidence obligation.
class Extra (α : Type) where
  choice : Nat

local instance extra {α : Type} [Extra α] [g : Gate α] : Gate (Tag α) := g

/-- error: priority-independent coercion: incomplete evidence: could not exclude -/
#guard_msgs (substring := true) in
example {K : Type} [Values K] [Gate K] (q : Rat) : K := strict_transport% (q : K)

end

end IdentityTransport

section Recursive

class Choice (α : Type) where
  tag : Nat

local instance (priority := high) choiceHigh : Choice Unit := ⟨0⟩
local instance (priority := low) choiceLow : Choice Unit := ⟨1⟩

class Result (α : Type) where
  tag : Nat

local instance resultOfChoice {α : Type} [choice : Choice α] : Result α := ⟨choice.tag⟩

-- The outer declaration is unique. Its two completions disagree on the inner dictionary.
/-- error: priority-independent instance: definitionally distinct instances -/
#guard_msgs (substring := true) in
example : Result Unit := audit_instance% (Result Unit)

example : @Result.tag Unit (resultOfChoice (choice := choiceHigh)) = 0 := rfl
example : @Result.tag Unit (resultOfChoice (choice := choiceLow)) = 1 := rfl

example [choice : Choice Bool] : (audit_instance% (Choice Bool)).tag = choice.tag := rfl

local instance choiceBool : Choice Bool := ⟨0⟩

/-- error: priority-independent instance: definitionally distinct instances -/
#guard_msgs (substring := true) in
example [Choice Bool] : Choice Bool := audit_instance% (Choice Bool)

class Gate (tag : Nat) : Prop where
  valid : True

class GatedResult (α : Type) where
  tag : Nat

local instance gatedResult {α : Type} [choice : Choice α] [Gate choice.tag] : GatedResult α :=
  ⟨choice.tag⟩

class GatedConstant (α : Type) where
  tag : Nat

local instance gatedConstant {α : Type} [choice : Choice α] [Gate choice.tag] : GatedConstant α :=
  ⟨7⟩

section

local instance gateOne : Gate 1 := ⟨trivial⟩

-- The dependent premise admits only the lower-priority inner dictionary.
example : (audit_instance% (GatedResult Unit)).tag = 1 := rfl
example : (audit_instance% (GatedConstant Unit)).tag = 7 := rfl

end

section

local instance gateTwo : Gate 2 := ⟨trivial⟩

/-- error: priority-independent instance: no admissible instance -/
#guard_msgs (substring := true) in
example : GatedResult Unit := audit_instance% (GatedResult Unit)

end

section

local instance gateZeroForBoth : Gate 0 := ⟨trivial⟩
local instance gateOneForBoth : Gate 1 := ⟨trivial⟩

-- The data choice comes before the conditional `Gate` proofs.
/--
error: priority-independent instance: definitionally distinct prerequisite instances
  choiceHigh : Choice Unit
  choiceLow : Choice Unit
-/
#guard_msgs in
example : GatedConstant Unit := audit_instance% (GatedConstant Unit)

end

section

class OtherGate (tag : Nat) : Prop where
  valid : True

local instance gateZero : Gate 0 := ⟨trivial⟩
local instance otherGateOne : OtherGate 1 := ⟨trivial⟩
local instance otherGatedConstant {α : Type} [choice : Choice α] [OtherGate choice.tag] :
    GatedConstant α := ⟨7⟩

-- The same argument position of two different parent candidates denotes two different choices.
example : (audit_instance% (GatedConstant Unit)).tag = 7 := rfl

end

class Diamond (α : Type) where
  tag : Nat

local instance diamondOfChoice {α : Type} [Choice α] : Diamond α := ⟨7⟩
local instance diamondDirect {α : Type} : Diamond α := ⟨7⟩

-- The outer result agrees, but two completed branches select different prerequisite dictionaries.
example : @diamondOfChoice Unit choiceHigh = @diamondOfChoice Unit choiceLow := rfl

/-- error: priority-independent instance: definitionally distinct prerequisite instances -/
#guard_msgs (substring := true) in
example : Diamond Unit := audit_instance% (Diamond Unit)

class UsesDiamond where
  tag : Nat

local instance usesDiamond [Diamond Unit] : UsesDiamond := ⟨8⟩

/-- error: priority-independent instance: definitionally distinct prerequisite instances -/
#guard_msgs (substring := true) in
example : UsesDiamond := audit_instance% UsesDiamond

local instance choiceNatOne : Choice Nat := ⟨5⟩
local instance choiceNatTwo : Choice Nat := ⟨5⟩

example : (audit_instance% (Diamond Nat)).tag = 7 := rfl

end Recursive

section Outputs

class Output (α : Type) (β : outParam Type) where
  value : β

local instance (priority := high) outputNat : Output Unit Nat := ⟨2⟩
local instance (priority := low) outputBool : Output Unit Bool := ⟨true⟩
local instance outputUnique : Output Bool Nat := ⟨3⟩

example : (audit_instance% (Output Unit Nat)).value = 2 := rfl
example : (audit_instance% (Output Unit Bool)).value = true := rfl

example : (audit_expected_instance% (Output Unit _) : Output Unit Bool).value = true := rfl

/-- error: priority-independent instance: definitionally distinct instances -/
#guard_msgs (substring := true) in
example : Unit := let _ := audit_instance% (Output Unit _); ()

example : (let inferred := audit_instance% (Output Bool _); inferred.value) = 3 := rfl

/-- error: priority-independent instance: incomplete evidence -/
#guard_msgs (substring := true) in
example : Unit := let _ := audit_instance% (Output Unit (Option _)); ()

class SemiOutput (α : Type) (β : semiOutParam Type) where
  value : β

local instance (priority := high) semiOutputNat : SemiOutput Unit Nat := ⟨2⟩
local instance (priority := low) semiOutputBool : SemiOutput Unit Bool := ⟨true⟩
local instance semiOutputUnique : SemiOutput Bool Nat := ⟨3⟩

example : (audit_instance% (SemiOutput Unit Nat)).value = 2 := rfl
example : (audit_instance% (SemiOutput Unit Bool)).value = true := rfl

/-- error: priority-independent instance: definitionally distinct instances -/
#guard_msgs (substring := true) in
example : Unit := let _ := audit_instance% (SemiOutput Unit _); ()

example : (let inferred := audit_instance% (SemiOutput Bool _); inferred.value) = 3 := rfl

class PairedOutput (α : Type) (first second : outParam Nat) where
  tag : Nat

local instance (priority := high) differentOutputs : PairedOutput Unit 0 1 := ⟨1⟩
local instance (priority := low) identicalOutputs : PairedOutput Unit 2 2 := ⟨2⟩

example : (audit_instance% (PairedOutput Unit ?index ?index)).tag = 2 := rfl

class Flexible (index : outParam Nat) where
  tag : Nat

local instance flexibleZero : Flexible 0 := ⟨5⟩
local instance flexibleOne : Flexible 1 := ⟨5⟩

class UsesFlexible where
  tag : Nat

local instance usesFlexible {index : Nat} [Flexible index] : UsesFlexible := ⟨7⟩

/-- error: priority-independent instance: definitionally distinct prerequisite instances -/
#guard_msgs (substring := true) in
example : UsesFlexible := audit_instance% UsesFlexible

end Outputs

section InstanceArgumentsInType

class InputChoice (α : Type) where
  tag : Nat

instance lowInput : InputChoice Unit := ⟨0⟩

class IndexedInstance (α : Type) [InputChoice α] where
  value : Nat

instance fromInput {α : Type} [input : InputChoice α] : IndexedInstance α :=
  ⟨input.tag⟩

variable [input : InputChoice Unit]

-- Elaboration of the class application itself can select a dictionary before the search.
/--
error: priority-independent instance: incomplete evidence: implicit instance in the query type
-/
#guard_msgs in
example : Unit := let _ := audit_instance% (IndexedInstance Unit); ()

/--
error: priority-independent instance: incomplete evidence: implicit instance in the query type
-/
#guard_msgs in
example : Unit := let _ := audit_instance% (@IndexedInstance Unit inferInstance); ()

example : @IndexedInstance.value Unit lowInput (@fromInput Unit lowInput) = 0 := rfl
example : @IndexedInstance.value Unit input (@fromInput Unit input) = input.tag := rfl

example : (audit_instance% (@IndexedInstance Unit input)).value = input.tag := rfl

end InstanceArgumentsInType

section ProofRelevance

inductive DecisionProposition : Prop where
  | holds

opaque hiddenDecision : Decidable DecisionProposition := isTrue .holds

local instance decisionDirect : Decidable DecisionProposition := isTrue .holds
local instance decisionHidden : Decidable DecisionProposition := hiddenDecision

example : decisionDirect = decisionHidden := Subsingleton.elim _ _

/-- error: priority-independent instance: definitionally distinct instances -/
#guard_msgs (substring := true) in
example : Decidable DecisionProposition := audit_instance% (Decidable DecisionProposition)

class ProofOnly : Prop where
  valid : True

theorem proofOne : ProofOnly := ⟨trivial⟩
theorem proofTwo : ProofOnly := ⟨trivial⟩

attribute [local instance] proofOne proofTwo

example : audit_instance% ProofOnly = proofOne := rfl

class UsesProof where
  witness : Nat

local instance usesProof [ProofOnly] : UsesProof := ⟨7⟩

example : (audit_instance% UsesProof).witness = 7 := rfl

end ProofRelevance

section FintypePrerequisite

inductive FiniteCarrier where
  | point
  deriving DecidableEq

local instance directEnumeration : Fintype FiniteCarrier :=
  ⟨{FiniteCarrier.point}, fun x => by cases x; simp⟩

opaque hiddenEnumeration : Fintype FiniteCarrier := directEnumeration

attribute [local instance] hiddenEnumeration

class UsesFintype where
  witness : Nat

local instance usesFintype [Fintype FiniteCarrier] : UsesFintype := ⟨7⟩

example : directEnumeration = hiddenEnumeration := Subsingleton.elim _ _
example : @usesFintype directEnumeration = @usesFintype hiddenEnumeration := rfl

/-- error: priority-independent instance: definitionally distinct prerequisite instances -/
#guard_msgs (substring := true) in
example : UsesFintype := audit_instance% UsesFintype

end FintypePrerequisite

section IncompleteSearch

class Unbounded (α : Type) where
  tag : Nat

local instance (priority := low) unboundedStep {α : Type} [Unbounded (Option α)] : Unbounded α :=
  ⟨0⟩

/-- error: priority-independent instance: incomplete evidence -/
#guard_msgs (substring := true) in
example : Unbounded Unit := audit_instance% (Unbounded Unit)

local instance unboundedOne : Unbounded Unit := ⟨1⟩

/-- error: priority-independent instance: incomplete evidence -/
#guard_msgs (substring := true) in
example : Unbounded Unit := audit_instance% (Unbounded Unit)

local instance unboundedTwo : Unbounded Unit := ⟨2⟩

/-- error: priority-independent instance: definitionally distinct instances -/
#guard_msgs (substring := true) in
example : Unbounded Unit := audit_instance% (Unbounded Unit)

end IncompleteSearch

namespace InverseSteps

class Original where
  n : Nat

class Renamed where
  n : Nat

local instance forward [d : Original] : Renamed := ⟨d.n⟩
local instance backward [d : Renamed] : Original := ⟨d.n⟩

-- Inverse conversions do not manufacture a dictionary.
run_meta do
  let cap ← captureRigidInstance ⟨← mkFreshId, ← getRef⟩ (mkConst ``Original)
  unless (← decide cap).decision matches .noInterpretation do
    throwError "the cycle alone must have no finite completion"

local instance source : Original := ⟨7⟩

example : (audit_instance% Original).n = 7 := rfl
example : (audit_instance% Renamed).n = 7 := rfl

section

-- The outer round trip preserves n but the inner one loses the Boolean. There
-- is no evidence that it is safe to contract the intermediate dictionary.
attribute [-instance] backward

class WithFlag where
  n : Nat
  flag : Bool

local instance addFlag [d : Original] : WithFlag := ⟨d.n, false⟩
local instance forgetFlag [d : WithFlag] : Original := ⟨d.n⟩

run_meta do
  let cap ← captureRigidInstance ⟨← mkFreshId, ← getRef⟩ (mkConst ``Original)
  unless (← decide cap).decision matches .unknown _ do
    throwError "one-sided conversion should not discharge an unresolved cycle"

end

end InverseSteps

namespace Visibility

public class VisibleChoice where
  tag : Nat

public def hiddenTagOne : Nat := 4
public def hiddenTagTwo : Nat := 4

@[expose, implicit_reducible] public def visibleChoiceOne : VisibleChoice := ⟨hiddenTagOne⟩
@[expose, implicit_reducible] public def visibleChoiceTwo : VisibleChoice := ⟨hiddenTagTwo⟩

attribute [local instance] visibleChoiceOne visibleChoiceTwo

example : (audit_instance% VisibleChoice).tag = 4 := by with_unfolding_all rfl

/-- error: priority-independent instance: definitionally distinct instances -/
#guard_msgs (substring := true) in
@[expose, implicit_reducible] public def exportedChoice : VisibleChoice :=
  audit_instance% VisibleChoice

end Visibility

section Numerals

local syntax (name := auditNumeralToken) "audit_numeral% " num : term

@[local term_elab auditNumeralToken]
private meta def elabAuditNumeral : TermElab := fun stx expectedType? => do
  let `(audit_numeral% $n:num) := stx | throwUnsupportedSyntax
  elabNumeral n expectedType?

structure NumeralValue where
  value : Nat

local instance numeralOne : OfNat NumeralValue 17 := ⟨⟨1⟩⟩

example : (audit_numeral% 17 : NumeralValue).value = 1 := rfl
example : (audit_numeral% 17 : Nat) = 17 := rfl

-- The unannotated native numeral defaults to Nat, which does not settle its intended type.
example : (let n := 17; n) = (17 : Nat) := rfl

/-- error: priority-independent numeral: incomplete evidence: unresolved expected type -/
#guard_msgs in
example : Unit := let _ := audit_numeral% 17; ()

local instance numeralTwo : OfNat NumeralValue 17 := ⟨⟨2⟩⟩

/-- error: priority-independent instance: definitionally distinct instances -/
#guard_msgs (substring := true) in
example : NumeralValue := audit_numeral% 17

end Numerals

section TerminationMeasure

local elab (name := auditTerminationMeasureTerm) "audit_measure% " measure:term:max : term =>
  elabTerminationMeasure measure

private def AuditMeasure := Nat

private def auditMeasure (n : Nat) : AuditMeasure := n

local instance (priority := high) smaller : WellFoundedRelation AuditMeasure :=
  measure fun n ↦ (n : Nat)

local instance (priority := low) smallerAgain : WellFoundedRelation AuditMeasure where
  rel := smaller.rel
  wf := smaller.wf

attribute [-instance] sizeOfWFRel in
private def count : Nat → Nat
  | 0 => 0
  | n + 1 => count n + 1
termination_by n => audit_measure% (auditMeasure n)
decreasing_by exact Nat.lt_succ_self _

example : count 3 = 3 := by simp [count]

local instance (priority := low) doubled : WellFoundedRelation AuditMeasure :=
  measure fun n ↦ Nat.mul 2 (show Nat from n)

/-- error: priority-independent termination: definitionally distinct relations -/
#guard_msgs (substring := true) in
attribute [-instance] sizeOfWFRel in
private def countAmbiguous : Nat → Nat
  | 0 => 0
  | n + 1 => countAmbiguous n + 1
termination_by n => audit_measure% (auditMeasure n)
decreasing_by exact Nat.lt_succ_self _

end TerminationMeasure
