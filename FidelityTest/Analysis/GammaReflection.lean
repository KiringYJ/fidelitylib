/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

/-! Tests for the Euler approximants, the joint domain of reflection and the entire reciprocal. -/

open scoped Real
open Complex

noncomputable section

-- Slash can recover exactly the denominator witness visible in the noninteger hypothesis.
example (z : ℂ) (hz : ∀ k : ℤ, z ≠ k) :
    Gamma z (Gamma_regular_of_not_int hz) * Gamma (1 - z) (Gamma_regular_one_sub_of_not_int hz) =
      (π : ℂ) / sin (π * z) :=
  Gamma_mul_Gamma_one_sub z hz

example (s : ℝ) (hs : ∀ k : ℤ, s ≠ k) :
    Real.Gamma s (Real.Gamma_regular_of_not_int hs) *
      Real.Gamma (1 - s) (Real.Gamma_regular_one_sub_of_not_int hs) = π / Real.sin (π * s) :=
  Real.Gamma_mul_Gamma_one_sub s hs

/--
error: could not synthesize default value for parameter 'hb' using tactics
---
error: an invertibility proof is required
z : ℂ
⊢ IsUnit (sin (↑π * z))
-/
#guard_msgs in
example (z : ℂ) : ℂ := (π : ℂ) / sin (π * z)

-- The first factor has a pole at zero. The reflected factor has one at one.
example : ¬ ((∀ n : ℕ, (0 : ℂ) ≠ -n) ∧ (∀ n : ℕ, (1 : ℂ) - 0 ≠ -n)) :=
  fun h ↦ h.1 0 (by simp)

example : ¬ ((∀ n : ℕ, (1 : ℂ) ≠ -n) ∧ (∀ n : ℕ, (1 : ℂ) - 1 ≠ -n)) :=
  fun h ↦ h.2 0 (by simp)

/--
error: Tactic `assumption` failed

⊢ ∀ (k : ℤ), 0 ≠ ↑k
-/
#guard_msgs in
example := Gamma_mul_Gamma_one_sub 0 (by assumption)

/--
error: Tactic `assumption` failed

⊢ ∀ (k : ℤ), 1 ≠ ↑k
-/
#guard_msgs in
example := Real.Gamma_mul_Gamma_one_sub 1 (by assumption)

example : ∃ h : ∀ k : ℤ, (1 / 2 : ℂ) ≠ k,
    Gamma (1 / 2) (Gamma_regular_of_not_int h) *
      Gamma (1 - 1 / 2) (Gamma_regular_one_sub_of_not_int h) = π := by
  have hs : sin ((π : ℂ) * (1 / 2)) = 1 := by rw [mul_one_div₀, sin_pi_div_two]
  have h := sin_pi_mul_ne_zero_iff_not_int.mp (hs.trans_ne one_ne_zero)
  refine ⟨h, (Gamma_mul_Gamma_one_sub _ h).trans ?_⟩
  rw [div_eq_iff, hs, mul_one]

example : ∃ h : ∀ k : ℤ, (-(1 / 2) : ℂ) ≠ k,
    Gamma (-(1 / 2)) (Gamma_regular_of_not_int h) *
      Gamma (1 - -(1 / 2)) (Gamma_regular_one_sub_of_not_int h) = -(π : ℂ) := by
  have hs : sin ((π : ℂ) * -(1 / 2)) = -1 := by
    rw [mul_neg, mul_one_div₀, sin_neg, sin_pi_div_two]
  have h := sin_pi_mul_ne_zero_iff_not_int.mp (hs.trans_ne (neg_ne_zero.mpr one_ne_zero))
  refine ⟨h, (Gamma_mul_Gamma_one_sub _ h).trans ?_⟩
  rw [div_eq_iff, hs, mul_neg_one, neg_neg]

example : ∃ h : ∀ k : ℤ, (1 / 2 : ℝ) ≠ k,
    Real.Gamma (1 / 2) (Real.Gamma_regular_of_not_int h) *
      Real.Gamma (1 - 1 / 2) (Real.Gamma_regular_one_sub_of_not_int h) = π := by
  have hs : Real.sin (π * (1 / 2)) = 1 := by rw [mul_one_div₀, Real.sin_pi_div_two]
  have h := Real.sin_pi_mul_ne_zero_iff_not_int.mp (hs.trans_ne one_ne_zero)
  refine ⟨h, (Real.Gamma_mul_Gamma_one_sub _ h).trans ?_⟩
  rw [div_eq_iff, hs, mul_one]

example : ∃ h : ∀ k : ℤ, (-(1 / 2) : ℝ) ≠ k,
    Real.Gamma (-(1 / 2)) (Real.Gamma_regular_of_not_int h) *
      Real.Gamma (1 - -(1 / 2)) (Real.Gamma_regular_one_sub_of_not_int h) = -π := by
  have hs : Real.sin (π * -(1 / 2)) = -1 := by
    rw [mul_neg, mul_one_div₀, Real.sin_neg, Real.sin_pi_div_two]
  have h := Real.sin_pi_mul_ne_zero_iff_not_int.mp (hs.trans_ne (neg_ne_zero.mpr one_ne_zero))
  refine ⟨h, (Real.Gamma_mul_Gamma_one_sub _ h).trans ?_⟩
  rw [div_eq_iff, hs, mul_neg_one, neg_neg]

private lemma noninteger_I : ∀ k : ℤ, I ≠ k := by
  intro k h
  simpa using congrArg im h

-- At index one, negative half is admissible and even a later pole is admissible.
example : GammaSeq (-(1 / 2)) 1 (.inl one_ne_zero) (by
    intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> norm_num) = -4 := by
  norm_num [GammaSeq, Finset.prod_range_succ, div_eq_iff]

example : Real.GammaSeq (-(1 / 2)) 1 (.inl one_ne_zero) (by
    intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> norm_num) = -4 := by
  norm_num [Real.GammaSeq, Finset.prod_range_succ, div_eq_iff]

example : GammaSeq (-2) 1 (.inl one_ne_zero) (by
    intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> norm_num) = 1 / 2 := by
  norm_num [GammaSeq, Finset.prod_range_succ, div_eq_div_iff]

-- Index zero is available only on the right half-plane or positive real axis.
open Filter Topology in
example {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun x : ℝ ↦ Checked.div ((x : ℂ) ^ s) s
      (show s ≠ 0 by simpa using Gamma_regular_of_re_pos hs 0).isUnit)
      (𝓝[>] 0) (𝓝 (GammaSeq s 0 (.inr hs) (fun n _ ↦ Gamma_regular_of_re_pos hs n))) := by
  have h : s ≠ 0 := by simpa using Gamma_regular_of_re_pos hs 0
  have ht := (continuousAt_ofReal_cpow_const 0 s (.inl hs)).tendsto.div_const₀ s (hy := h.isUnit)
  rw [GammaSeq_zero hs]
  simpa only [ofReal_zero, zero_cpow h, zero_div] using ht.mono_left nhdsWithin_le_nhds

open Filter Topology in
example {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x : ℝ ↦ Checked.div (x ^ s) s hs.ne'.isUnit)
      (𝓝[>] 0) (𝓝 (Real.GammaSeq s 0 (.inr hs) (fun n _ ↦ Real.Gamma_regular_of_pos hs n))) := by
  have ht := (Real.continuousAt_rpow_const 0 s (.inr hs.le)).tendsto.div_const₀ s
    (hy := hs.ne'.isUnit)
  rw [Real.GammaSeq_zero hs]
  simpa only [Real.zero_rpow hs.ne', zero_div] using ht.mono_left nhdsWithin_le_nhds

example : GammaSeq 1 0 (.inr (by simp)) (fun n _ ↦ Gamma_regular_of_re_pos (by simp) n) = 0 :=
  GammaSeq_zero (by simp)

example : Real.GammaSeq 1 0 (.inr zero_lt_one) (fun n _ ↦ Real.Gamma_regular_of_pos zero_lt_one n) =
    0 :=
  Real.GammaSeq_zero zero_lt_one

example : ¬ ((0 : ℕ) ≠ 0 ∨ 0 < (-(1 / 2) : ℂ).re) := by norm_num
example : ¬ ((0 : ℕ) ≠ 0 ∨ 0 < (-(1 / 2) : ℝ)) := by norm_num
example : ¬ ((0 : ℕ) ≠ 0 ∨ 0 < I.re) := by simp

/--
error: Tactic `assumption` failed

⊢ 0 ≠ 0 ∨ 0 < I.re
-/
#guard_msgs in
example : ℂ := GammaSeq I 0 (by assumption) (fun n _ ↦ Gamma_regular_of_not_int noninteger_I n)

/--
error: Tactic `assumption` failed

⊢ 0 ≠ 0 ∨ 0 < -(1 / 2)
-/
#guard_msgs in
example : ℝ := Real.GammaSeq (-(1 / 2)) 0 (by assumption)
  (by
    intro j hj
    obtain rfl : j = 0 := by omega
    norm_num)

/--
error: Tactic `assumption` failed

⊢ ∀ j ≤ 1, -1 ≠ -↑j
-/
#guard_msgs in
example : ℂ := GammaSeq (-1) 1 (.inl one_ne_zero) (by assumption)

/--
error: Tactic `assumption` failed

⊢ ∀ j ≤ 1, -1 ≠ -↑j
-/
#guard_msgs in
example : ℝ := Real.GammaSeq (-1) 1 (.inl one_ne_zero) (by assumption)

private lemma sinh_pi_ne_zero : sinh (π : ℂ) ≠ 0 := by
  have h := sin_pi_mul_ne_zero_iff_not_int.mpr noninteger_I
  rw [sin_mul_I, mul_ne_zero_iff] at h
  exact h.1

example : Gamma I (Gamma_regular_of_not_int noninteger_I) *
    Gamma (1 - I) (Gamma_regular_one_sub_of_not_int noninteger_I) =
      Checked.div (-I * π) (sinh (π : ℂ)) sinh_pi_ne_zero.isUnit := by
  rw [Gamma_mul_Gamma_one_sub I noninteger_I, div_eq_div_iff, sin_mul_I]
  calc
    _ = -(I * I) * (π * sinh (π : ℂ)) := by rw [I_mul_I, neg_neg, one_mul]
    _ = _ := by ring

-- The reciprocal formula retains the zeros coming from either factor.
example : reciprocalGamma (-1) * reciprocalGamma (1 - -1) = 0 := by
  rw [reciprocalGamma_mul_reciprocalGamma_one_sub, mul_neg_one, sin_neg, sin_pi, neg_zero,
    zero_div]

example : reciprocalGamma 2 * reciprocalGamma (1 - 2) = 0 := by
  rw [reciprocalGamma_mul_reciprocalGamma_one_sub, mul_comm (π : ℂ), sin_two_pi, zero_div]

private lemma reciprocalGamma_deriv_zero : HasDerivAt reciprocalGamma 1 0 := by
  simpa using hasDerivAt_reciprocalGamma_neg_nat 0

example : HasDerivAt (fun z : ℂ ↦ reciprocalGamma z * reciprocalGamma (1 - z)) 1 0 := by
  have hd := (differentiable_reciprocalGamma (1 - 0)).hasDerivAt.comp (0 : ℂ)
    ((hasDerivAt_id (0 : ℂ)).const_sub 1)
  simpa [Function.comp_def] using reciprocalGamma_deriv_zero.fun_mul hd

example : HasDerivAt (fun z : ℂ ↦ reciprocalGamma z * reciprocalGamma (1 - z)) (-1) 1 := by
  have hd : HasDerivAt reciprocalGamma 1 ((1 : ℂ) - 1) := by
    simpa using reciprocalGamma_deriv_zero
  have hc := hd.comp (1 : ℂ) ((hasDerivAt_id (1 : ℂ)).const_sub 1)
  simpa [Function.comp_def] using (differentiable_reciprocalGamma 1).hasDerivAt.fun_mul hc

-- At 3/2 the tangent is undefined but the cotangent vanishes.
example : ∃ h : ∀ k : ℤ, (3 / 2 : ℂ) ≠ k,
    digamma (1 - 3 / 2) (Gamma_regular_one_sub_of_not_int h) =
      digamma (3 / 2) (Gamma_regular_of_not_int h) := by
  have he : (π : ℂ) * (3 / 2) = (π : ℂ) / 2 + π := by ring
  have hsin : sin ((π : ℂ) * (3 / 2)) ≠ 0 := by
    rw [he, sin_add_pi, sin_pi_div_two]
    exact neg_ne_zero.mpr one_ne_zero
  have hcos : cos ((π : ℂ) * (3 / 2)) = 0 := by rw [he, cos_add_pi, cos_pi_div_two, neg_zero]
  have h := sin_pi_mul_ne_zero_iff_not_int.mp hsin
  refine ⟨h, ?_⟩
  rw [digamma_one_sub h, cot_eq_cos_div_sin, hcos, zero_div, mul_zero, add_zero]

-- A nonzero cotangent distinguishes the sign of the reflected term.
example : ∃ h : ∀ k : ℤ, ((1 / 4 : ℝ) : ℂ) ≠ k,
    digamma (1 - ((1 / 4 : ℝ) : ℂ)) (Gamma_regular_one_sub_of_not_int h) -
      digamma ((1 / 4 : ℝ) : ℂ) (Gamma_regular_of_not_int h) = π := by
  have he : (π : ℂ) * ↑(1 / 4 : ℝ) = ↑(π / 4 : ℝ) := by push_cast; ring
  have hsin : sin ((π : ℂ) * ↑(1 / 4 : ℝ)) ≠ 0 := by
    rw [he, ← ofReal_sin, ofReal_ne_zero, Real.sin_pi_div_four]
    positivity
  have hc : cos ((π : ℂ) * ↑(1 / 4 : ℝ)) = sin ((π : ℂ) * ↑(1 / 4 : ℝ)) := by
    rw [he, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have h := sin_pi_mul_ne_zero_iff_not_int.mp hsin
  refine ⟨h, ?_⟩
  rw [digamma_one_sub h, cot_eq_cos_div_sin, hc, div_self, mul_one, add_sub_cancel_left]

-- The inner function may take pole values away from the point of differentiation.
example : logDeriv GammaOn ⟨1, Gamma_regular_of_re_pos (by simp)⟩ Subtype.val
    ((differentiableAt_Gamma 1 (Gamma_regular_of_re_pos (by simp))).existsUnique_hasDerivAt
      isOpen_GammaDomain.isOpenEmbedding_subtypeVal)
    (Gamma_ne_zero (Gamma_regular_of_re_pos (by simp))).isUnit =
    -Real.eulerMascheroniConstant := by
  have hs : ∀ n : ℕ, (1 : ℂ) ≠ -n := Gamma_regular_of_re_pos (by simp)
  exact ((hasDerivAt_id (1 : ℂ)).logDeriv_Gamma hs).trans ((one_mul _).trans digamma_one)
