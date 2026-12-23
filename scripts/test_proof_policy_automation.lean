/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import ProofPolicyAutomation
import Mathlib.Util.OpenTheorem
import FidelityTest.Util.ProofStatus.Fixture

/-! # Explicit use is allowed, default registration is not. -/

open Lean Meta Elab Command

namespace AutomationFixture

-- Deliberately inconsistent test environment, never imported by production.
@[unproved] theorem nonsense : False := by sorry
theorem everything (P : Prop) : P := False.elim nonsense

opaque Flag : Nat → Prop := fun _ => True

@[unproved] theorem root (x : Nat) : Flag x := by sorry

private theorem viaPrivate : Flag 6 := root _
opaque viaOpaque : Flag 6 := viaPrivate
theorem onlyInType : (fun _ : Flag 6 => True) viaOpaque := True.intro
theorem fromImported : True ∧ True := AdmissionFixture.e

theorem explicitUse : Flag 0 := by simp only [root]

section
attribute [local simp] root
theorem localUse : Flag 1 := by simp
end

@[simp] theorem independent : Nat.succ 2 = 3 := rfl

run_cmd liftTermElabM do
  let hits ← ProofPolicy.unsafeAutomation {``root, ``explicitUse, ``localUse}
  unless hits.isEmpty do throwError "unexpected default registrations: {hits}"

attribute [simp] root

-- Lean creates auxiliary proofs for each conjunct.
@[simp] theorem derived : Flag 2 ∧ Flag 3 := ⟨root _, root _⟩

opaque transform : Nat → Nat := id
@[unproved] theorem backward (x : Nat) : x = transform x := by sorry
attribute [simp ←] backward

@[grind →] theorem forward (x : Nat) (_ : Flag x) : Flag (x + 1) := root _
@[grind norm] theorem norm : Flag 4 := root _

class Witness : Prop where
  proof : Flag 5

instance ordinary : Witness := ⟨root _⟩
@[default_instance] theorem fallback : Witness := ⟨root _⟩

@[fun_prop] opaque Good : (Nat → Nat) → Prop := fun _ => True
@[unproved, fun_prop] theorem identityGood : Good (fun n => n) := by sorry
@[unproved, fun_prop] theorem transformGood : Good transform := by sorry
@[unproved, gcongr, mono] theorem monotoneTransform {x y : Nat} :
    x ≤ y → transform x ≤ transform y := by sorry

run_cmd liftTermElabM do
  let expected := #[(``root, "simp"), (``derived, "simp"), (``backward, "simp"),
    (``forward, "grind"), (``norm, "grind"), (``ordinary, "instance"),
    (``fallback, "default_instance"), (``identityGood, "fun_prop"), (``transformGood, "fun_prop"),
    (``monotoneTransform, "gcongr"), (``monotoneTransform, "mono")]
  let dependent := NameSet.ofArray (expected.map Prod.fst)
  for n in dependent do
    unless (← collectAxioms n).contains ``sorryAx do
      throwError "fixture no longer depends on the unproved theorem: {n}"
  let hits ← ProofPolicy.unsafeAutomation dependent
  unless expected.size == hits.size && expected.all hits.contains do
    throwError "incorrect default registrations: {hits}"

-- Check the names actually registered by these tactic extensions, using harmless
-- procedures in place of a dependent implementation.
@[norm_num transform _] meta def numeric : Mathlib.Meta.NormNum.NormNumExt where
  eval _ := failure

@[positivity transform _] meta def positive : Mathlib.Meta.Positivity.PositivityExt where
  eval _ _ _ := failure

run_cmd liftTermElabM do
  let hits ← ProofPolicy.unsafeAutomation {``numeric, ``positive}
  unless hits.contains (``numeric, "norm_num") && hits.contains (``positive, "positivity") do
    throwError "missing procedure registrations: {hits}"

end AutomationFixture
