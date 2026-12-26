/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Sinc
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Integrals of characteristic functions

This file contains results about integrals of characteristic functions, and lemmas
relating the measure of some sets to integrals of characteristic functions.

## Main statements

* `integral_charFun_Icc`: `∫ t in -r..r, charFun μ t = 2 * r * ∫ x, sinc (r * x) ∂μ`
* `measureReal_abs_gt_le_integral_charFun`: bound on the measure of the set
  `{x | r < |x|}` in terms of the integral of the characteristic function of `μ`, for `μ` a
  probability measure on `ℝ`:
  `μ.real {x | r < |x|} ≤ 2⁻¹ * r * ‖∫ t in (-2 * r⁻¹)..(2 * r⁻¹), 1 - charFun μ t‖`
* `measureReal_abs_dual_gt_le_integral_charFunDual`: an application of the previous lemma in a
  normed space `E`, which gives for all `L : Dual ℝ E`,
  `μ.real {x | r < |L x|} ≤ 2⁻¹ * r * ‖∫ t in -2 * r⁻¹..2 * r⁻¹, 1 - charFunDual μ (t • L)‖`
* `measureReal_abs_inner_gt_le_integral_charFun`: an application in an inner product space,
  which gives for all `a`,
  `μ.real {x | r < |⟪a, x⟫|} ≤ 2⁻¹ * r * ‖∫ t in -2 * r⁻¹..2 * r⁻¹, 1 - charFun μ (t • a)‖`

-/

public section

open Real Complex NormedSpace

open scoped RealInnerProductSpace

namespace MeasureTheory

section Real

variable {μ : Measure ℝ} {r : ℝ}

lemma integrable_sinc_const_mul [IsFiniteMeasure μ] (r : ℝ) :
    Integrable (fun x ↦ sinc (r * x)) μ :=
  (integrable_map_measure (by fun_prop) stronglyMeasurable_sinc.aestronglyMeasurable).mp
    integrable_sinc

private lemma hasIntervalIntegral_cexp_mul (r y : ℝ) :
    HasIntervalIntegral (fun x : ℝ ↦ cexp (x * y * I))
      (2 * (r : ℂ) * sinc (r * y)) volume (-r) r := by
  by_cases hy : y = 0
  · subst y
    simp only [ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, sinc_zero, ofReal_one, mul_one]
    refine (intervalIntegral_eq_iff_hasIntervalIntegral
      (hasIntervalIntegral_const (1 : ℂ)).intervalIntegralExists).mp ?_
    rw [intervalIntegral.integral_const, sub_neg_eq_add, real_smul]
    push_cast
    ring
  have hh := (intervalIntegral_eq_iff_hasIntervalIntegral
    (f := fun x : ℝ ↦ cexp (x * I)) (μ := volume) (a := -(r * y)) (b := r * y)
    (by interval_integral_exists)).mp (integral_exp_mul_I_eq_sinc (r * y))
  rw [← neg_mul] at hh
  have he := hh.comp_mul_right hy
  rw [real_smul, ofReal_inv] at he
  have heq : (y : ℂ)⁻¹ * (2 * ↑(r * y) * (sinc (r * y) : ℂ)) = 2 * r * sinc (r * y) := by
    push_cast
    field_simp
  rw [heq] at he
  simpa only [ofReal_mul] using he

lemma integral_charFun_Icc [IsFiniteMeasure μ] (hr : 0 < r) :
    intervalIntegral (fun t ↦ charFun μ t) (-r) r volume
      intervalIntegrable_charFun.intervalIntegralExists =
      2 * (r : ℂ) * integral μ (fun x ↦ sinc (r * x))
        (integrable_sinc_const_mul r).bochnerIntegralExists := by
  let F : ℝ × ℝ → ℂ := fun p ↦ cexp (p.1 * p.2 * I)
  let ν := volume.restrict (Set.Ioc (-r) r)
  have hf : Integrable F (ν.productBySections μ) := by
    apply (integrable_norm_iff (by unfold F; fun_prop)).mp
    simp [F, Complex.norm_exp]
  have hg : HasBochnerSectionIntegrals F (fun t ↦ charFun μ t) ν μ := by
    refine ae_of_all _ fun t ↦ (hasBochnerIntegral_charFun t).congr ?_
    exact .of_forall fun y ↦ by simp [F]
  have hk : HasBochnerSectionIntegrals (F ∘ Prod.swap)
      (fun y ↦ 2 * (r : ℂ) * sinc (r * y)) μ ν := by
    exact ae_of_all _ fun y ↦ (hasIntervalIntegral_iff_of_le (neg_le_self hr.le)).mp
      (hasIntervalIntegral_cexp_mul r y)
  apply (intervalIntegral_eq_iff_hasIntervalIntegral _).mpr
  apply (hasIntervalIntegral_iff_of_le (neg_le_self hr.le)).mpr
  apply (hg.swap_iff hk hf).mpr
  have hi := integrable_sinc_const_mul (μ := μ) r
  rw [← integral_complex_ofReal hi]
  exact (hasBochnerIntegral_integral hi.ofReal.bochnerIntegralExists).smul_of_comm (2 * (r : ℂ))

lemma intervalIntegrable_one_sub_charFun [IsFiniteMeasure μ] (a b : ℝ) :
    IntervalIntegrable (fun t ↦ 1 - charFun μ t) volume a b :=
  intervalIntegrable_const.sub intervalIntegrable_charFun

/-- A bound on the measure of the set `{x | r < |x|}` in terms of the integral of
the characteristic function, for a probability measure on `ℝ`. -/
lemma measureReal_abs_gt_le_integral_charFun [IsProbabilityMeasure μ] (hr : 0 < r) :
    μ.real {x | r < |x|} ≤ 2⁻¹ * r * ‖intervalIntegral (fun t ↦ 1 - charFun μ t)
      (-2 * r⁻¹) (2 * r⁻¹) volume
      (intervalIntegrable_one_sub_charFun _ _).intervalIntegralExists‖ := by
  let s := {x : ℝ | 2 < |2 * r⁻¹ * x|}
  let f := fun x : ℝ ↦ 1 - sinc (2 * r⁻¹ * x)
  have hi : Integrable f μ := (integrable_const _).sub (integrable_sinc_const_mul _)
  have hfi : BochnerIntegralExists f μ := hi.bochnerIntegralExists
  have hsi : BochnerIntegralExists f (μ.restrict s) := hi.integrableOn.bochnerIntegralExists
  calc μ.real {x | r < |x|}
  _ = μ.real {x | 2 < |2 * r⁻¹ * x|} := by
    congr 1 with x
    simp only [Set.mem_ofPred_eq, abs_mul, Nat.abs_ofNat]
    rw [abs_of_nonneg (a := r⁻¹) (by positivity), mul_assoc, ← inv_mul_lt_iff₀ (by positivity),
      inv_mul_cancel₀ (ha := (two_ne_zero : (2 : ℝ) ≠ 0).isUnit), lt_inv_mul_iff₀ hr, mul_one]
  _ = 2 * integral (μ.restrict s) (fun _ ↦ (2 : ℝ)⁻¹)
      (integrable_const _).bochnerIntegralExists := by
    simp only [integral_const, measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter,
      smul_eq_mul, s]
    ring
  _ ≤ 2 * integral (μ.restrict s) f hsi := by
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    refine setIntegral_mono_on (integrable_const _).bochnerIntegralExists hsi ?_ fun x hx ↦ ?_
    · exact MeasurableSet.preimage measurableSet_Ioi (by fun_prop)
    · change (2 : ℝ)⁻¹ ≤ 1 - sinc (2 * r⁻¹ * x)
      change 2 < |2 * r⁻¹ * x| at hx
      have hx_ne : 2 * r⁻¹ * x ≠ 0 := by
        intro hx0
        simp only [hx0, abs_zero] at hx
        linarith
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
      norm_num
      rw [one_div₀ (2 : ℝ)]
      refine (sinc_le_inv_abs hx_ne).trans ?_
      exact (inv_le_inv₀ (abs_pos.2 hx_ne) zero_lt_two).mpr (le_of_lt hx)
  _ ≤ 2 * integral μ f hfi := by
    gcongr
    exact setIntegral_le_integral hfi (.of_forall fun x ↦ sub_nonneg.mpr (sinc_le_one _)) hsi
  _ ≤ 2 * ‖integral μ f hfi‖ := by
    gcongr
    exact Real.le_norm_self _
  _ = 2⁻¹ * r *
      ‖2 * (r : ℂ)⁻¹ + 2 * r⁻¹ - 2 * (2 * r⁻¹) *
        integral μ (fun x ↦ sinc (2 * r⁻¹ * x))
          (integrable_sinc_const_mul _).bochnerIntegralExists‖ := by
    have hcast : ((r⁻¹ : ℝ) : ℂ) = (r : ℂ)⁻¹ := by rw [ofReal_inv]
    rw [← hcast]
    norm_cast
    rw [← two_mul, mul_assoc 2, ← mul_sub, norm_mul, Real.norm_ofNat, ← mul_assoc,
      ← mul_one_sub, norm_mul, Real.norm_of_nonneg (r := 2 * r⁻¹) (by positivity), ← mul_assoc]
    congr
    · ring_nf
      rw [mul_inv_cancel₀ (ha := hr.ne'.isUnit), one_mul]
    · exact ((hasBochnerIntegral_const (μ := μ) (1 : ℝ)).sub
        (hasBochnerIntegral_integral (integrable_sinc_const_mul _).bochnerIntegralExists)
        ).integral_eq.trans (by simp)
  _ = 2⁻¹ * r * ‖intervalIntegral (fun t ↦ 1 - charFun μ t)
      (-2 * r⁻¹) (2 * r⁻¹) volume
      (intervalIntegrable_one_sub_charFun _ _).intervalIntegralExists‖ := by
    rw [intervalIntegral.integral_sub (hasIntervalIntegral_const _).intervalIntegralExists
      intervalIntegrable_charFun.intervalIntegralExists]
    simp only [neg_mul, intervalIntegral.integral_const]
    rw [integral_charFun_Icc (μ := μ) (r := 2 * r⁻¹) (by positivity)]
    simp

end Real

lemma intervalIntegrable_one_sub_charFunDual_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {mE : SigmaAlgebra E} [OpensSigmaAlgebra E]
    {μ : Measure E} [IsFiniteMeasure μ] (L : StrongDual ℝ E) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ 1 - charFunDual μ (t • L)) volume a b := by
  simpa only [charFun_map_eq_charFunDual_smul] using
    intervalIntegrable_one_sub_charFun (μ := μ.map L) a b

/-- A bound on the measure of the set where the norm of a linear form exceeds a threshold,
in terms of the integral of the characteristic function. -/
lemma measureReal_abs_dual_gt_le_integral_charFunDual {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {mE : SigmaAlgebra E} [OpensSigmaAlgebra E]
    {μ : Measure E} [IsProbabilityMeasure μ] (L : StrongDual ℝ E) {r : ℝ} (hr : 0 < r) :
    μ.real {x | r < |L x|} ≤ 2⁻¹ * r * ‖intervalIntegral (fun t : ℝ ↦ 1 - charFunDual μ (t • L))
      (-2 * r⁻¹) (2 * r⁻¹) volume
      (intervalIntegrable_one_sub_charFunDual_smul L _ _).intervalIntegralExists‖ := by
  have h := measureReal_abs_gt_le_integral_charFun (μ := μ.map L) hr
  simp only [charFun_map_eq_charFunDual_smul] at h
  refine le_trans (le_of_eq ?_) h
  · rw [map_measureReal_apply (by fun_prop)]
    · simp
    · exact MeasurableSet.preimage measurableSet_Ioi (by fun_prop)

lemma charFun_map_real_inner {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {mE : SigmaAlgebra E} [OpensSigmaAlgebra E] {μ : Measure E} [IsFiniteMeasure μ]
    (a : E) (t : ℝ) : charFun (μ.map (fun x ↦ ⟪a, x⟫)) t = charFun μ (t • a) := by
  have ha : AEMeasurable (fun x ↦ ⟪a, x⟫) μ := by fun_prop
  have h := (hasBochnerIntegral_charFun (μ := μ.map _ ha) t).comp_aemeasurable ha
  refine (h.congr ?_).unique (hasBochnerIntegral_charFun (μ := μ) (t • a))
  exact .of_forall fun x ↦ by simp [inner_smul_right, real_inner_comm a]

lemma intervalIntegrable_one_sub_charFun_smul {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {mE : SigmaAlgebra E} [OpensSigmaAlgebra E]
    {μ : Measure E} [IsFiniteMeasure μ] (z : E) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ 1 - charFun μ (t • z)) volume a b := by
  simpa only [charFun_map_real_inner] using
    intervalIntegrable_one_sub_charFun (μ := μ.map (fun x ↦ ⟪z, x⟫)) a b

/-- A bound on the measure of the set where the absolute inner product exceeds a threshold,
in terms of the integral of the characteristic function. -/
lemma measureReal_abs_inner_gt_le_integral_charFun {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {mE : SigmaAlgebra E} [OpensSigmaAlgebra E]
    {μ : Measure E} [IsProbabilityMeasure μ] {a : E} {r : ℝ} (hr : 0 < r) :
    μ.real {x | r < |⟪a, x⟫|} ≤ 2⁻¹ * r * ‖intervalIntegral (fun t : ℝ ↦ 1 - charFun μ (t • a))
      (-2 * r⁻¹) (2 * r⁻¹) volume
      (intervalIntegrable_one_sub_charFun_smul a _ _).intervalIntegralExists‖ := by
  have h := measureReal_abs_gt_le_integral_charFun (μ := μ.map (fun x ↦ ⟪a, x⟫)) hr
  simp only [charFun_map_real_inner] at h
  refine le_trans (le_of_eq ?_) h
  · rw [map_measureReal_apply (by fun_prop)]
    · simp
    · exact MeasurableSet.preimage measurableSet_Ioi (by fun_prop)

end MeasureTheory
