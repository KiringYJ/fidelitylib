/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Lean.Elab.Term.TermElabM
public import Mathlib.Algebra.Algebra.Field
import Mathlib.Algebra.Algebra.Rat
public meta import Mathlib.Lean.Elab.PriorityIndependent.CastEvidence

/-!
# Historical ambiguity between the rational cast and the algebra map

The reproduction restores the former scoped algebra coercion in this test fixture. Raising its
priority changes the native interpretation. A supplied rational algebra structure can yield a
different term even though the maps are propositionally equal.

The observer reports the registered comparison at the marked ascriptions separately from the
strict ambient verdict. The canonical example can therefore elaborate while the ambient comparison
remains incomplete.
-/

open Lean Elab Term Mathlib.Elab.PriorityIndependent

public section

namespace HistoricalAlgebraMap

/-- The reducible function used by the former scoped algebra coercion. -/
@[coe, reducible]
def cast {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] : R → A :=
  algebraMap R A

scoped instance coeHTCT (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] :
    CoeHTCT R A :=
  ⟨cast⟩

end HistoricalAlgebraMap

end

open scoped HistoricalAlgebraMap

section

variable {K : Type} [DivisionRing K] [CharZero K] [Algebra ℚ K] (q : ℚ)

example : (q : K) = Rat.cast (K := K) q := by with_unfolding_all rfl

/--
error: priority-independent coercion: definitionally distinct casts
  instCoeTOfCoeHTCT → instCoeHTCTRatOfRatCast
  instCoeTOfCoeHTCT → HistoricalAlgebraMap.coeHTCT
-/
#guard_msgs in
attribute [local term_elab Lean.Parser.Term.typeAscription] elabRecordedRationalCast in
example : K := (q : K)

example : Rat.cast (K := K) q = algebraMap ℚ K q := by
  fail_if_success with_unfolding_all rfl
  exact (Rat.algebraMap_eq_cast q).symm

attribute [local instance 2000] HistoricalAlgebraMap.coeHTCT

local elab (name := requireAmbiguousCast) "require_ambiguous_cast% " cast:term:max : term => do
  let site ← prepareCast cast
  let verdict ← decide (← captureRegisteredCast site)
  let .ambiguous .. := verdict.decision | throwError "expected the rational cast to remain ambiguous"
  Term.ensureHasType site.target site.operand

example : require_ambiguous_cast% (q : K) = algebraMap ℚ K q := by with_unfolding_all rfl

end

attribute [local term_elab Lean.Parser.Term.typeAscription] elabRecordedRationalCast in
example {K : Type} [DivisionRing K] [CharZero K] (q : ℚ) :
    (q : K) = algebraMap ℚ K q := by with_unfolding_all rfl
