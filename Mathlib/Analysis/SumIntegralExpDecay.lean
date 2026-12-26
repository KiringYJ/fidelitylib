/-
Copyright (c) 2025 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Pietro Monticone
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SumIntegralComparisons

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Bounds for sums and integrals of `x ^ k * exp (-c * x)`

We bound the integral and sums of `x ^ k * exp (-c * x)` by `k ! / c ^ (k + 1)`,
using the Gamma function.
-/

open scoped Nat
open Real MeasureTheory Set Filter

public section

lemma intervalIntegral_pow_mul_exp_neg_le {k : ℕ} {M c : ℝ} (hM : 0 ≤ M) (hc : 0 < c) :
    intervalIntegral (fun x ↦ x ^ k * rexp (-(c * x))) 0 M volume
      (by exact (Continuous.intervalIntegrable (by fun_prop) _ _).intervalIntegralExists) ≤
        (k ! : ℝ) / c ^ (k + 1) := by
  have hk : (0 : ℝ) < ↑k + 1 := by positivity
  have h : HasBochnerIntegral (fun x : ℝ ↦ x ^ k * rexp (-(c * x)))
      ((k ! : ℝ) / c ^ (k + 1)) (volume.restrict (Ioi 0)) := by
    convert! hasBochnerIntegral_rpow_mul_exp_neg_mul_Ioi hk hc using 1
    · simp only [add_sub_cancel_right, rpow_natCast]
    · simp only [Gamma_nat_eq_factorial, div_eq_inv_mul₀, mul_one, inv_rpow hc.le,
        ← rpow_natCast, Nat.cast_add, Nat.cast_one]
  have hi : IntervalIntegrable (fun x ↦ x ^ k * rexp (-(c * x))) volume 0 M :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_of_le hM hi.intervalIntegralExists]
  refine (setIntegral_mono_set h.bochnerIntegralExists ?_ Ioc_subset_Ioi_self.eventuallySubset
    hi.1.bochnerIntegralExists).trans_eq h.integral_eq
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact mul_nonneg (pow_nonneg hx.le _) (exp_nonneg _)

lemma sum_Ico_pow_mul_exp_neg_le {k : ℕ} {M : ℕ} {c : ℝ} (hc : 0 < c) :
    ∑ i ∈ Finset.Ico 0 M, i ^ k * rexp (- (c * i)) ≤ rexp c * k ! / c ^ (k + 1) := calc
  ∑ i ∈ Finset.Ico 0 M, i ^ k * rexp (- (c * i))
  _ ≤ intervalIntegral (fun x ↦ x ^ k * rexp (-(c * (x - 1)))) (0 : ℕ) M volume
      (by exact (Continuous.intervalIntegrable (by fun_prop) _ _).intervalIntegralExists) := by
    apply sum_mul_Ico_le_integral_of_monotone_antitone
      (f := fun x ↦ x ^ k) (g := fun x ↦ rexp (- (c * x)))
    · exact Nat.zero_le M
    · intro x hx y hy hxy
      apply pow_le_pow_left₀ (by simpa using hx.1) hxy
    · intro x hx y hy hxy
      apply exp_monotone
      simp only [neg_le_neg_iff]
      gcongr
    · simp
    · apply exp_nonneg
  _ ≤ ((k ! : ℝ) / c ^ (k + 1)) * rexp c := by
    have hi : IntervalIntegrable (fun x ↦ x ^ k * rexp (-(c * x))) volume 0 M :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hshift : IntervalIntegrable
        (fun x ↦ x ^ k * rexp (-(c * (x - 1)))) volume 0 M :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [Nat.cast_zero]
    refine (intervalIntegral.integral_congr
      (g := fun x ↦ x ^ k * rexp (-(c * x)) * rexp c) ?_
      hshift.intervalIntegralExists).le.trans ?_
    · intro x _
      simp only [show -(c * (x - 1)) = -(c * x) + c by ring, Real.exp_add, mul_assoc]
    rw [intervalIntegral.integral_mul_const _ _ hi.intervalIntegralExists]
    exact mul_le_mul_of_nonneg_right
      (intervalIntegral_pow_mul_exp_neg_le (by positivity) hc) (exp_nonneg _)
  _ = _ := by ring

lemma sum_Iic_pow_mul_exp_neg_le {k : ℕ} {M : ℕ} {c : ℝ} (hc : 0 < c) :
    ∑ i ∈ Finset.Iic M, i ^ k * rexp (- (c * i)) ≤ rexp c * k ! / c ^ (k + 1) :=
  sum_Ico_pow_mul_exp_neg_le (M := M + 1) hc

lemma sum_Iic_pow_mul_two_pow_neg_le {k : ℕ} {M : ℕ} {c : ℝ} (hc : 0 < c) :
    ∑ i ∈ Finset.Iic M, i ^ k * (2 : ℝ) ^ (- (c * i)) ≤
      (2 : ℝ) ^ c * k ! / (Real.log 2 * c) ^ (k + 1) := by
  have A (i : ℕ) : (2 : ℝ) ^ (- (c * i)) = rexp (- (Real.log 2 * c) * i) := by
    conv_lhs => rw [← exp_log zero_lt_two, ← exp_mul]
    congr 1
    ring
  simp only [A, neg_mul]
  apply (sum_Iic_pow_mul_exp_neg_le (by positivity)).trans_eq
  rw [exp_mul, exp_log zero_lt_two]

end
