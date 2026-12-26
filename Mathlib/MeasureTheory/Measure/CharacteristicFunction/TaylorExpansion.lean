/-
Copyright (c) 2024 Thomas Zhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Zhu, Etienne Marion
-/
module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Probability.Notation

/-!
# Taylor expansion of the characteristic function

This file provides the Taylor expansion of the characteristic function of a measure at `0`.

## Main statements

* `taylorWithinEval_charFun_zero`: If a finite measure `μ` over `ℝ` admits a moment of order `n`,
  then the Taylor expansion of its characteristic function at `0` at order `n` is given by
  `t ↦ ∑ k ∈ Finset.range (n + 1), (k ! : ℂ)⁻¹ * (t * I) ^ k * ∫ x, x ^ k ∂μ`.

## Tags

characteristic function, Taylor expansion
-/

public section


open Complex Set VectorFourier

open scoped ENNReal ProbabilityTheory Nat RealInnerProductSpace Topology

namespace MeasureTheory

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SigmaAlgebra E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure E} [IsFiniteMeasure μ]

/-- The bilinear pairing for the characteristic function, in the normalization of
`Real.fourierChar`. -/
private noncomputable def charFunPairing : E →L[ℝ] E →L[ℝ] ℝ :=
  (-(2 * Real.pi)⁻¹ : ℝ) • innerSL ℝ

omit [SigmaAlgebra E] [BorelSpace E] [SecondCountableTopology E] in
private lemma fourierChar_charFunPairing (x t : E) :
    (Real.fourierChar (-charFunPairing x t) : ℂ) = exp (⟪x, t⟫ * I) := by
  simp only [charFunPairing, smul_apply, smul_eq_mul, neg_mul, neg_neg,
    Real.fourierChar_apply', Circle.coe_exp, ofReal_mul, ofReal_ofNat,
    ofReal_inv]
  have hc : IsUnit (2 * (Real.pi : ℂ)) :=
    (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)).isUnit
  rw [← mul_assoc, mul_inv_cancel₀ (ha := hc), one_mul]
  rfl

omit [SecondCountableTopology E] in
private lemma hasFourierIntegral_charFun (t : E) :
    HasFourierIntegral Real.fourierChar μ charFunPairing.toLinearMap₁₂ 1 t (charFun μ t) := by
  refine HasBochnerIntegral.congr (hasBochnerIntegral_charFun t) (.of_forall fun x ↦ ?_)
  simp only [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, Circle.smul_def,
    fourierChar_charFunPairing, Pi.one_apply, smul_eq_mul, mul_one]

omit [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
private lemma charFun_moment {n : ℕ} (h : MemLp id n μ) :
    Integrable (fun y ↦ ‖y‖ ^ n * ‖(1 : E → ℂ) y‖) μ := by
  simpa using h.integrable_norm_pow'

private lemma fourierIntegralExists_charFun_moment {n : ℕ} (h : MemLp id n μ) (t : E) :
    FourierIntegralExists Real.fourierChar μ charFunPairing.toLinearMap₁₂
      (fun y ↦ fourierPowSMulRight charFunPairing (1 : E → ℂ) y n) t :=
  (fourierIntegral_convergent_iff Real.continuous_fourierChar
    (L := charFunPairing.toLinearMap₁₂) charFunPairing.continuous₂ t).mpr
    (integrable_fourierPowSMulRight _ (charFun_moment h) (by fun_prop))

/-- A moment of order `n` ensures continuous differentiability of order `n`. -/
@[fun_prop]
theorem contDiff_charFun {n : ℕ} (hint : MemLp id n μ) :
    ContDiff ℝ n (fun t ↦ charFun μ t) := by
  have h (k : ℕ) (hk : k ≤ (n : ℕ∞)) : MemLp id k μ :=
    hint.mono_exponent (by simpa using hk)
  exact contDiff_fourierIntegral charFunPairing (N := n)
    (fun k hk ↦ charFun_moment (h k hk)) hasFourierIntegral_charFun
    (fun k hk ↦ fourierIntegralExists_charFun_moment (h k hk))

/-- The characteristic function is smooth if all moments exist. -/
@[fun_prop]
theorem contDiff_charFun' {n : ℕ∞} (hint : ∀ (k : ℕ), MemLp id k μ) :
    ContDiff ℝ n (fun t ↦ charFun μ t) :=
  contDiff_fourierIntegral charFunPairing (N := n)
    (fun k _ ↦ charFun_moment (hint k)) hasFourierIntegral_charFun
    (fun k _ ↦ fourierIntegralExists_charFun_moment (hint k))

@[fun_prop]
lemma continuous_charFun : Continuous (fun t ↦ charFun μ t) := by
  refine contDiff_zero.1 (contDiff_charFun ?_)
  simpa using by fun_prop

lemma hasBochnerIntegral_iteratedFDeriv_charFun {n : ℕ} {t : E} (hint : MemLp id n μ)
    (x : Fin n → E) :
    HasBochnerIntegral (fun y ↦ (I ^ n) * ((∏ i, ⟪y, x i⟫) * exp (⟪y, t⟫ * I)))
      (iteratedFDeriv ℝ n (fun t ↦ charFun μ t) t x) μ := by
  have h (k : ℕ) (hk : k ≤ (n : ℕ∞)) : MemLp id k μ :=
    hint.mono_exponent (by simpa using hk)
  have hd := iteratedFDeriv_fourierIntegral charFunPairing (N := n)
    (fun k hk ↦ charFun_moment (h k hk)) hasFourierIntegral_charFun
    (fun k hk ↦ fourierIntegralExists_charFun_moment (h k hk)) (n := n) le_rfl t
  have he := hd.continuousLinearMap (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ E) ℂ x)
  refine he.congr (.of_forall fun y ↦ ?_)
  change (Real.fourierChar (-charFunPairing y t) •
    fourierPowSMulRight charFunPairing (1 : E → ℂ) y n) x = _
  rw [Circle.smul_def, smul_apply, fourierChar_charFunPairing,
    fourierPowSMulRight_apply]
  simp only [charFunPairing, smul_apply, smul_eq_mul,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, real_smul,
    Pi.one_apply, ofReal_mul, ofReal_pow, ofReal_neg, ofReal_inv, ofReal_ofNat, mul_one]
  have hc : IsUnit (2 * (Real.pi : ℂ)) :=
    (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)).isUnit
  rw [← mul_assoc ((-(2 * (Real.pi : ℂ) * I)) ^ n), ← mul_pow]
  have heq : -(2 * (Real.pi : ℂ) * I) * -(2 * (Real.pi : ℂ))⁻¹ = I := by
    rw [neg_mul_neg, mul_right_comm, mul_inv_cancel₀ (ha := hc), one_mul]
  rw [heq, mul_left_comm, mul_comm (exp _)]
  rfl

lemma integrable_inner_prod_mul_exp {n : ℕ} (hint : MemLp id n μ) (t : E) (x : Fin n → E) :
    Integrable (fun y ↦ (∏ i, ⟪y, x i⟫) * exp (⟪y, t⟫ * I)) μ := by
  have h := hasBochnerIntegral_iteratedFDeriv_charFun (t := t) hint x
  have hc : IsUnit (I ^ n) := (pow_ne_zero _ I_ne_zero).isUnit
  simpa only [← mul_assoc, inv_mul_cancel₀ (ha := hc), one_mul] using
    h.integrable.const_mul (I ^ n)⁻¹

theorem iteratedFDeriv_charFun {n : ℕ} {t : E} (hint : MemLp id n μ) (x : Fin n → E) :
    iteratedFDeriv ℝ n (fun t ↦ charFun μ t) t x = I ^ n *
      integral μ (fun y ↦ (∏ i, ⟪y, x i⟫) * exp (⟪y, t⟫ * I))
        (integrable_inner_prod_mul_exp hint t x).bochnerIntegralExists :=
  (hasBochnerIntegral_iteratedFDeriv_charFun hint x).unique
    ((hasBochnerIntegral_integral
      (integrable_inner_prod_mul_exp hint t x).bochnerIntegralExists).smul_of_comm (I ^ n))

end InnerProductSpace

section Real

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

lemma integrable_pow_mul_cexp {n : ℕ} (hint : MemLp id n μ) (t : ℝ) :
    Integrable (fun x : ℝ ↦ x ^ n * exp (t * x * I)) μ := by
  simpa using integrable_inner_prod_mul_exp hint t (fun _ ↦ (1 : ℝ))

theorem iteratedDeriv_charFun {n : ℕ} {t : ℝ} (hint : MemLp id n μ) :
    iteratedDeriv n (fun t ↦ charFun μ t) t = I ^ n *
      integral μ (fun x : ℝ ↦ x ^ n * exp (t * x * I))
        (integrable_pow_mul_cexp hint t).bochnerIntegralExists := by
  rw [iteratedDeriv, iteratedFDeriv_charFun hint]
  simp

lemma integrable_pow_id {n : ℕ} (hint : MemLp id n μ) :
    Integrable (fun x : ℝ ↦ x ^ n) μ := by
  apply (integrable_norm_iff (by fun_prop)).mp
  simpa [norm_pow] using hint.integrable_norm_pow'

theorem iteratedDeriv_charFun_zero {n : ℕ} (hint : MemLp id n μ) :
    iteratedDeriv n (fun t ↦ charFun μ t) 0 = I ^ n *
      integral μ (fun x : ℝ ↦ x ^ n) (integrable_pow_id hint).bochnerIntegralExists := by
  rw [iteratedDeriv_charFun hint, ← integral_complex_ofReal (integrable_pow_id hint)]
  simp

lemma taylorWithinEval_charFun_zero {n : ℕ} (hint : MemLp id n μ) (t : ℝ) :
    taylorWithinEval (fun t ↦ charFun μ t) n univ 0 t =
      ∑ k : Fin (n + 1), ((k.val)! : ℂ)⁻¹ * (t * I) ^ k.val *
        integral μ (fun x : ℝ ↦ x ^ k.val)
          (integrable_pow_id (hint.mono_exponent (by
            exact_mod_cast Nat.le_of_lt_succ k.isLt))).bochnerIntegralExists := by
  simp_rw [taylor_within_apply, sub_zero, RCLike.real_smul_eq_coe_mul]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast
  have hint' : MemLp id (k.val : ℝ≥0∞) μ := hint.mono_exponent
    (by exact_mod_cast Nat.le_of_lt_succ k.isLt)
  rw [iteratedDerivWithin_univ, iteratedDeriv_charFun_zero hint', mul_pow]
  ac_rfl

variable {Ω : Type*} {mΩ : SigmaAlgebra Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ}

lemma taylorWithinEval_charFun_two_zero (hint : MemLp X 2 P) (t : ℝ) :
    taylorWithinEval (fun t ↦ charFun (P.map X hint.aemeasurable) t) 2 univ 0 t =
      1 + (integral P X (hint.integrable one_le_two).bochnerIntegralExists) * t * I -
        (integral P (fun x ↦ X x ^ 2) hint.integrable_sq.bochnerIntegralExists) * t ^ 2 / 2 := by
  have hm : MemLp id 2 (P.map X hint.aemeasurable) :=
    (memLp_map_measure_iff hint.aemeasurable aestronglyMeasurable_id).mpr hint
  rw [taylorWithinEval_charFun_zero hm]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Nat.reduceAdd, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one, integral_const,
    probReal_univ, smul_eq_mul, ofReal_one, Nat.factorial_one, pow_one, Nat.factorial_two,
    Nat.cast_ofNat, add_zero]
  rw [integral_map (g := fun x : ℝ ↦ x) hint.aemeasurable (by fun_prop)
    (hint.integrable one_le_two).bochnerIntegralExists,
    integral_map (g := fun x : ℝ ↦ x ^ 2) hint.aemeasurable (by fun_prop)
      hint.integrable_sq.bochnerIntegralExists]
  simp [field, sub_eq_add_neg, Function.comp_def]
  linear_combination ((t : ℂ) ^ 2 *
    ↑(integral P (fun x ↦ X x ^ 2) hint.integrable_sq.bochnerIntegralExists)) * I_sq

lemma taylorWithinEval_charFun_two_zero' (h0 : HasBochnerIntegral X 0 P)
    (h1 : HasBochnerIntegral (X ^ 2) 1 P) (t : ℝ) :
    taylorWithinEval (fun t ↦ charFun (P.map X h0.integrable.aemeasurable) t) 2 univ 0 t =
      1 - t ^ 2 / 2 := by
  have hint := (memLp_two_iff_integrable_sq h0.integrable.aestronglyMeasurable).mpr h1.integrable
  have he : integral P (fun x ↦ X x ^ 2) hint.integrable_sq.bochnerIntegralExists = 1 :=
    h1.integral_eq
  rw [taylorWithinEval_charFun_two_zero hint, h0.integral_eq, he]
  simp

lemma taylor_charFun_two (h0 : HasBochnerIntegral X 0 P) (h1 : HasBochnerIntegral (X ^ 2) 1 P) :
    (fun t ↦ charFun (P.map X h0.integrable.aemeasurable) t - (1 - t ^ 2 / 2)) =o[𝓝 0]
      fun t ↦ t ^ 2 := by
  simp_rw [← taylorWithinEval_charFun_two_zero' h0 h1]
  convert! taylor_isLittleO_univ ?_
  · simp
  exact contDiff_charFun ((memLp_map_measure_iff h0.integrable.aemeasurable
    aestronglyMeasurable_id).mpr
      ((memLp_two_iff_integrable_sq h0.integrable.aestronglyMeasurable).mpr h1.integrable))

end Real

end MeasureTheory
