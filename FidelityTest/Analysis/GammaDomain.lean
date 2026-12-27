/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Analysis.Meromorphic.Complex

/-!
# Scalar Gamma and its poles

Ordinary values require regularity. Residues and the zeros of the entire reciprocal
are specified without assigning an ordinary value at a pole.
-/

open Filter Set TopologicalSpace MeromorphicSection
open scoped Topology Real

example : (∀ n : ℕ, (0 : ℂ) ≠ -n) → False := fun h ↦ h 0 (by simp)
example : (∀ n : ℕ, (-1 : ℂ) ≠ -n) → False := fun h ↦ h 1 (by simp)
example : (∀ n : ℕ, (-2 : ℂ) ≠ -n) → False := fun h ↦ h 2 (by simp)
example : (∀ n : ℕ, (0 : ℝ) ≠ -n) → False := fun h ↦ h 0 (by simp)
example : (∀ n : ℕ, (-1 : ℝ) ≠ -n) → False := fun h ↦ h 1 (by simp)

/-- info: Unknown constant `Complex.Gamma_zero` -/
#guard_msgs in
#check_failure Complex.Gamma_zero

/-- info: Unknown constant `Real.Gamma_neg_nat_eq_zero` -/
#guard_msgs in
#check_failure Real.Gamma_neg_nat_eq_zero

/--
error: Type mismatch
  Complex.Gamma 0
has type
  (∀ (n : ℕ), 0 ≠ -↑n) → ℂ
but is expected to have type
  ℂ
-/
#guard_msgs in
example : ℂ := Complex.Gamma 0

/--
error: Type mismatch
  Real.Gamma (-1)
has type
  (∀ (n : ℕ), -1 ≠ -↑n) → ℝ
but is expected to have type
  ℝ
-/
#guard_msgs in
example : ℝ := Real.Gamma (-1)

example : Complex.Gamma 1 (Complex.Gamma_regular_of_re_pos (by simp)) = 1 :=
  Complex.Gamma_one

example (x : ℝ) (hx : 0 ≤ x) (hreg : ∀ n : ℕ, x ≠ -n) : 0 < Real.Gamma x hreg := by
  positivity

private lemma negativeHalf (n : ℕ) : (-1 / 2 : ℝ) ≠ -n := by
  cases n with
  | zero => norm_num
  | succ n =>
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]

example :
    Real.Gamma (-1 / 2 + 1) (Real.Gamma_regular_add_one negativeHalf) =
      (-1 / 2) * Real.Gamma (-1 / 2) negativeHalf :=
  Real.Gamma_add_one negativeHalf

open Complex in
example : DifferentiableAt ℂ GammaOn
    ⟨((-1 / 2 : ℝ) : ℂ), Gamma_regular_ofReal negativeHalf⟩ Subtype.val :=
  differentiableAt_Gamma _ (Gamma_regular_ofReal negativeHalf)

open Complex in
example : (germ (⟨-2, mem_univ _⟩ : (⊤ : Opens ℂ)) meromorphicGamma).order = ↑(-1 : ℤ) := by
  simpa using order_meromorphicGamma_neg_nat 2

open Complex in
example : (⟨-2, mem_univ _⟩ : (⊤ : Opens ℂ)) ∉ regularLocus meromorphicGamma := by
  rw [mem_regularLocus_meromorphicGamma_iff]
  exact fun h ↦ h 2 (by simp)

open Complex in
example : Tendsto (fun s : GammaDomain ↦ (s.val + 2) * GammaOn s)
    (comap Subtype.val (𝓝 (-2 : ℂ))) (𝓝 (1 / 2)) := by
  simpa [Nat.factorial] using tendsto_add_nat_mul_Gamma_nhds_neg_nat 2

open Complex in
example : reciprocalGamma (-2) = 0 ∧ deriv reciprocalGamma (-2) = 2 := by
  simpa [Nat.factorial] using
    And.intro (reciprocalGamma_neg_nat 2) (deriv_reciprocalGamma_neg_nat 2)

open Complex in
example (n : ℕ) (v : ℂ) :
    ¬ Tendsto GammaOn (comap Subtype.val (𝓝 (-(n : ℂ)))) (𝓝 v) :=
  not_tendsto_Gamma_nhds_neg_nat n v
