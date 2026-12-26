/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies, Yi-Jing Tseng
-/
module

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.Variance

/-! # Variance of a binomial random variable -/

public section

open MeasureTheory
open scoped ProbabilityTheory unitInterval

namespace ProbabilityTheory

variable {Ω : Type*} {m : SigmaAlgebra Ω} {P : Measure Ω} {n : ℕ} {p : I} {X : Ω → ℝ}

lemma varianceExists_id_binomial : VarianceExists id Bin(ℝ, n, p) :=
  .of_memLp ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2
    (integrable_map_cast_binomial _))

/-- **Variance of a binomial random variable**. -/
theorem variance_of_hasLaw_binomial (hX : HasLaw X Bin(ℝ, n, p) P) :
    variance X P (hX.varianceExists varianceExists_id_binomial) = p * (1 - p) * n := by
  have hmean (k : ℕ) : integral Bin(ℝ, k, p) id
      (integrable_map_cast_binomial id).bochnerIntegralExists = p.val * k :=
    integral_of_hasLaw_binomial HasLaw.id
  rw [hX.variance_eq varianceExists_id_binomial, variance_eq_sub varianceExists_id_binomial.memLp]
  simp only [hmean, id_eq]
  cases n with
  | zero => simp [integral_dirac]
  | succ n =>
    -- Weighting by the number of successes selects one trial and leaves n independent trials.
    have hsq : integral Bin(ℝ, n + 1, p) (fun x ↦ x ^ 2)
        (integrable_map_cast_binomial _).bochnerIntegralExists = p.val * (n + 1 : ℕ) *
        integral Bin(ℝ, n, p) (id + fun _ ↦ 1)
          (integrable_map_cast_binomial _).bochnerIntegralExists := by
      simp only [integral_map_cast_binomial, ← Nat.range_succ_eq_Iic, smul_eq_mul,
        Pi.add_apply, id_eq]
      rw [Finset.sum_range_succ', Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
        mul_zero, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h := congrArg (Nat.cast : ℕ → ℝ) (Nat.add_one_mul_choose_eq n k)
      push_cast at h ⊢
      rw [Nat.succ_monus_succ, pow_succ]
      linear_combination -p.val * p.val ^ k * (1 - p.val) ^ (n ∸ k) * (k + 1) * h
    rw [hsq, integral_add (integrable_map_cast_binomial id).bochnerIntegralExists
      (integrable_const (1 : ℝ)).bochnerIntegralExists, hmean]
    simp only [integral_const, probReal_univ, one_smul, Nat.cast_add, Nat.cast_one]
    ring

end ProbabilityTheory
