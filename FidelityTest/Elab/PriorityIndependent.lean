/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Lean.Elab.Term.TermElabM
import Mathlib.Algebra.Algebra.Field
import Mathlib.Algebra.Algebra.Rat
meta import Mathlib.Algebra.Algebra.Defs
public meta import Mathlib.Lean.Elab.PriorityIndependent.CastEvidence

/-! # End-to-end priority-independence checks for rational casts -/

open Lean Elab Term Mathlib.Elab.PriorityIndependent

local elab (name := auditCastTerm) "audit_cast% " cast:term:max : term => elabCast cast
local elab (name := auditRegisteredCastTerm) "audit_registered_cast% " cast:term:max : term =>
  elabRegisteredCast cast

assert_not_exists Algebra.cast algebraMap.coeHTCT

section LiveInterface

variable {K : Type} [DivisionRing K] [CharZero K] [Algebra ℚ K] (q : ℚ)

example : audit_cast% (q : K) = Rat.cast (K := K) q := by with_unfolding_all rfl

example : audit_registered_cast% (q : K) = Rat.cast (K := K) q := by with_unfolding_all rfl

section

open scoped algebraMap

attribute [local term_elab Lean.Parser.Term.typeAscription] elabRecordedRationalCast in
example : (q : K) = Rat.cast (K := K) q := by with_unfolding_all rfl

example : algebraMap ℚ K q = audit_registered_cast% (q : K) := Rat.algebraMap_eq_cast q

end

variable {R A : Type} [CommSemiring R] [Semiring A] [Algebra R A] (r : R)

open scoped algebraMap in
/--
error: Type mismatch
  r
has type
  R
but is expected to have type
  A
-/
#guard_msgs in
example : A := (r : A)

example : A := algebraMap R A r

-- The module instance must use the supplied action even when the two actions agree
-- only propositionally by `Algebra.smul_def`.
example (x : A) :
    (inferInstance : Module R A).toSMul.smul r x = (inferInstance : Algebra R A).toSMul.smul r x :=
  rfl

example : (algebraMap R A : R → A) = fun s => s • (1 : A) :=
  funext Algebra.algebraMap_eq_smul_one

/-- info: 42 -/
#guard_msgs in
#eval (@Algebra.toModule Nat Nat _ _ (Algebra.id Nat)).toSMul.smul 6 7

run_cmd do
  let env ← getEnv
  let some entry := (Meta.instanceExtension.getState env).instanceNames.find? ``Algebra.toModule |
    throwError "missing Algebra.toModule"
  unless entry.priority == 200 && entry.attrKind == .global &&
      getReducibilityStatusCore env ``Algebra.toModule == .instanceReducible do
    throwError "changed Algebra.toModule registration"

end LiveInterface

section ExplicitTheoremInterface

local instance (priority := high) zeroRatCast : RatCast ℚ := ⟨fun _ ↦ 0⟩

-- The locally preferred cast changes the value of the same input used in the next example.
example : Rat.cast (K := ℚ) (1 : ℚ) = 0 := rfl

example : algebraMap ℚ ℚ (1 : ℚ) = 1 := Rat.algebraMap_eq_cast 1

end ExplicitTheoremInterface

section

variable {K : Type} [DivisionRing K] [CharZero K] (q : ℚ)

example : audit_registered_cast% (q : K) = algebraMap ℚ K q := by with_unfolding_all rfl

local elab (name := auditCompositeCast) "audit_composite_cast% " cast:term:max : term => do
  let site ← prepareCast cast
  let capture ← captureRegisteredCast site
  unless capture.outcomes.any (fun outcome =>
      outcome.route.contains ``instCoeHTCTOfCoeTailOfCoeHTC) do
    throwError "expected a completed coercion through CoeTail"
  acceptCast site (some capture) (some (← decide capture))

example : audit_composite_cast% (q : K) = Rat.cast (K := K) q := by with_unfolding_all rfl

local elab (name := castWithoutCapture) "cast_without_capture% " cast:term:max : term => do
  let site ← prepareCast cast
  let verdict ← decide (← captureCast site)
  acceptCast site none (some verdict)

/-- error: priority-independent coercion: missing capture for this ascription -/
#guard_msgs in
example : K := cast_without_capture% (q : K)

local elab (name := castWithoutVerdict) "cast_without_verdict% " cast:term:max : term => do
  let site ← prepareCast cast
  let capture ← captureCast site
  acceptCast site (some capture) none

/-- error: priority-independent coercion: missing verdict for this ascription -/
#guard_msgs in
example : K := cast_without_verdict% (q : K)

end

/-- error: priority-independent coercion: no admissible cast -/
#guard_msgs in
example {K : Type} (q : ℚ) : K := audit_cast% (q : K)

/-- error: priority-independent coercion: no admissible cast -/
#guard_msgs in
example {K : Type} (q : ℚ) : K := audit_registered_cast% (q : K)

section HigherOrder

class CastGate (α : Type) where
  witness : Nat

local instance gateViaConstructor {f : Type → Type} : CastGate (f Nat) := ⟨0⟩

local instance (priority := low) castViaGate {K : Type} [Inhabited K] [CastGate (Option Nat)]
    {q : ℚ} : CoeT ℚ q K where
  coe := default

variable {K : Type} [DivisionRing K] [CharZero K] [Inhabited K] (q : ℚ)

-- Lean can complete this alternative even though it requires higher-order matching.
example : CoeT ℚ q K := castViaGate

attribute [local instance 3000] castViaGate in
example : (q : K) = (default : K) := rfl

/--
error: priority-independent coercion: incomplete evidence: higher-order matching at CastGate (Option ℕ)
-/
#guard_msgs in
example : K := audit_cast% (q : K)

/--
error: priority-independent coercion: incomplete evidence: higher-order matching at CastGate (Option ℕ)
-/
#guard_msgs in
example : K := audit_registered_cast% (q : K)

end HigherOrder

section DependentCoercions

variable {K : Type} [DivisionRing K] [CharZero K] (q : ℚ)

example :
    (letI : CoeDep ℚ q K := ⟨Rat.cast q⟩
     audit_registered_cast% (q : K)) = Rat.cast q := by
  with_unfolding_all rfl

/-- error: priority-independent coercion: definitionally distinct casts -/
#guard_msgs (substring := true) in
example (value : K) : K :=
  letI : CoeDep ℚ q K := ⟨value⟩
  audit_cast% (q : K)

end DependentCoercions

section DiscardedPrerequisite

private class CastParameter where
  tag : Nat

local instance (priority := high) firstParameter : CastParameter := ⟨1⟩
local instance (priority := low) secondParameter : CastParameter := ⟨2⟩

local instance castWithIgnoredChoice {K : Type} [DivisionRing K] [CharZero K] [CastParameter]
    {q : ℚ} : CoeT ℚ q K := ⟨Rat.cast q⟩

/-- error: priority-independent coercion: definitionally distinct prerequisite instances -/
#guard_msgs (substring := true) in
attribute [local term_elab Lean.Parser.Term.typeAscription] elabRecordedRationalCast in
example {K : Type} [DivisionRing K] [CharZero K] (q : ℚ) : K := (q : K)

end DiscardedPrerequisite
