/-
Copyright (c) 2026 Yuval Filmus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuval Filmus
-/
module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Chebyshev polynomials over the reals: orthogonality

Chebyshev T polynomials are orthogonal with respect to `√(1 - x ^ 2)⁻¹`.

## Main statements

* `integrable_measureT`: continuous functions are integrable with respect to Lebesgue measure
  scaled by `√(1 - x ^ 2)⁻¹` and restricted to `(-1, 1)`.
* `integral_eval_T_real_mul_evalT_real_measureT_of_ne`:
  if `n ≠ m` then the integral of `T_n * T_m` equals `0`.
* `integral_eval_T_real_mul_self_measureT_zero`:
  if `n = m = 0` then the integral equals `π`.
* `integral_eval_T_real_mul_self_measureT_of_ne_zero`:
  if `n = m ≠ 0` then the integral equals `π / 2`.

## TODO

* Prove that Chebyshev U polynomials are orthogonal with respect to `√(1 - x ^ 2)`
* Bundle Chebyshev T polynomials into a HilbertBasis for MeasureTheory.Lp ℝ 2 measureT

-/
public section

namespace Polynomial.Chebyshev

open Real intervalIntegral MeasureTheory

open scoped NNReal ENNReal

open Set

/-- The Chebyshev weight on the open interval where its denominator is positive. -/
noncomputable def weightT (x : Ioo (-1 : ℝ) 1) : ℝ≥0 :=
  let hp := sqrt_pos.mpr
    (sub_pos.mpr ((sq_lt_one_iff_abs_lt_one x.val).mpr (abs_lt.mpr x.property)))
  ⟨Checked.inv √(1 - x.val ^ 2) hp.ne'.isUnit, (inv_pos.mpr hp).le⟩

private theorem coe_weightT (x : Ioo (-1 : ℝ) 1) : (weightT x : ℝ) = deriv arcsin x := by
  simp [deriv_arcsin, x.property, weightT]
  rfl

private theorem measurable_weightT : Measurable weightT := by
  change Measurable (fun x : Ioo (-1 : ℝ) 1 ↦ weightT x)
  apply Measurable.subtype_mk
  change Measurable (fun x : Ioo (-1 : ℝ) 1 ↦ (weightT x : ℝ))
  simp_rw [coe_weightT]
  exact (measurable_deriv arcsin).comp measurable_subtype_coe

/-- Lebesgue measure on the open interval, weighted by `1 / √(1 - x ^ 2)` and mapped into ℝ. -/
noncomputable def measureT : Measure ℝ :=
  ((volume.comap (Subtype.val : Ioo (-1 : ℝ) 1 → ℝ)).withDensity
    (fun x ↦ (weightT x : ℝ≥0∞))).map Subtype.val measurable_subtype_coe.aemeasurable

theorem hasBochnerIntegral_measureT_iff {f : ℝ → ℝ} {v : ℝ} :
    HasBochnerIntegral f v measureT ↔
      HasBochnerIntegral (fun x : Ioo (-1 : ℝ) 1 ↦ f x * (weightT x : ℝ)) v
        (volume.comap Subtype.val) := by
  rw [measureT, (MeasurableEmbedding.subtype_coe measurableSet_Ioo).hasBochnerIntegral_map_iff,
    hasBochnerIntegral_withDensity_iff measurable_weightT.aemeasurable]
  simp [NNReal.smul_def, mul_comm]

theorem integral_measureT (f : ℝ → ℝ) (hf : BochnerIntegralExists f measureT) :
    (∫ x, f x ∂measureT) = integral (volume.comap Subtype.val)
      (fun x : Ioo (-1 : ℝ) 1 ↦ f x * (weightT x : ℝ))
      (hasBochnerIntegral_measureT_iff.mp hf.choose_spec).bochnerIntegralExists :=
  (hasBochnerIntegral_measureT_iff.mp (hasBochnerIntegral_integral hf)).integral_eq.symm

private theorem intervalIntegrable_deriv_arcsin :
    IntervalIntegrable (fun x ↦ deriv arcsin x) volume (-1) 1 := by
  rw [intervalIntegrable_iff, uIoc_of_le (by norm_num)]
  apply integrableOn_deriv_of_nonneg continuous_arcsin.continuousOn
  · exact fun x hx ↦ (differentiableAt_arcsin.mpr ⟨hx.1.ne', hx.2.ne⟩).hasDerivAt
  · intro x hx
    rw [← coe_weightT ⟨x, hx⟩]
    exact (weightT ⟨x, hx⟩).property

theorem intervalIntegrable_sqrt_one_sub_sq_inv :
    Integrable (fun x : Ioo (-1 : ℝ) 1 ↦ (weightT x : ℝ)) (volume.comap Subtype.val) := by
  simp_rw [coe_weightT]
  apply (integrableOn_iff_comap_subtypeVal (f := fun x ↦ deriv arcsin x id) measurableSet_Ioo).mp
  exact (intervalIntegrable_deriv_arcsin.1).mono_set Ioo_subset_Ioc_self

@[fun_prop]
theorem integrable_measureT {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1)) :
    Integrable f measureT := by
  rw [measureT, (MeasurableEmbedding.subtype_coe measurableSet_Ioo).integrable_map_iff,
    integrable_withDensity_iff_integrable_coe_smul measurable_weightT]
  simp only [smul_eq_mul, coe_weightT, Function.comp_apply, mul_comm]
  apply (integrableOn_iff_comap_subtypeVal (f := fun x ↦ f x * deriv arcsin x id)
    measurableSet_Ioo).mp
  have hfc : ContinuousOn f (uIcc (-1) 1) := by
    simpa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hf
  exact (intervalIntegrable_deriv_arcsin.continuousOn_mul hfc).1.mono_set Ioo_subset_Ioc_self

/-- The Chebyshev measure is the image of the angular measure. This equivalence transports
both the existence and the value of the integral, even for discontinuous integrands. -/
theorem hasBochnerIntegral_measureT_iff_intervalIntegral_cos {f : ℝ → ℝ} {v : ℝ} :
    HasBochnerIntegral f v measureT ↔
      HasIntervalIntegral (fun θ ↦ f (cos θ)) v volume 0 π := by
  let g (θ : ℝ) := f (cos θ)
  have hd : ∀ x ∈ Ioo (min 1 (-1 : ℝ)) (max 1 (-1 : ℝ)),
      HasDerivAt arccos (-(deriv arcsin x)) x := by
    intro x hx
    have hi : x ∈ Ioo (-1 : ℝ) 1 := by simpa using hx
    simpa only [deriv_arcsin] using hasDerivAt_arccos hi.1.ne' hi.2.ne
  have hn : ∀ x ∈ Ioo (min 1 (-1 : ℝ)) (max 1 (-1 : ℝ)), -(deriv arcsin x) ≤ 0 := by
    intro x hx
    have hi : x ∈ Ioo (-1 : ℝ) 1 := by simpa using hx
    rw [← coe_weightT ⟨x, hi⟩]
    exact neg_nonpos.mpr (weightT ⟨x, hi⟩).property
  let p (x : ℝ) := (g ∘ arccos) x * -(deriv arcsin x)
  have he : HasBochnerIntegral f v measureT ↔ HasIntervalIntegral p v volume 1 (-1) := by
    rw [hasBochnerIntegral_measureT_iff, hasIntervalIntegral_iff_of_ge (by norm_num),
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← hasBochnerIntegral_subtype_comap_iff measurableSet_Ioo]
    have hfun : (fun x : Ioo (-1 : ℝ) 1 ↦ p x.val) =
        -(fun x : Ioo (-1 : ℝ) 1 ↦ f x * (weightT x : ℝ)) := by
      funext x
      simp only [p, g, Function.comp_apply, Pi.neg_apply, coe_weightT,
        cos_arccos x.2.1.le x.2.2.le, mul_neg]
    rw [hfun]
    exact ⟨fun h ↦ h.neg, fun h ↦ by simpa using h.neg⟩
  have hsub : ∀ {y : ℝ}, HasIntervalIntegral g y volume 0 π →
      HasIntervalIntegral p y volume 1 (-1) := by
    intro y hy
    exact hasIntervalIntegral_comp_mul_deriv_of_deriv_nonpos (g := g)
      continuous_arccos.continuousOn hd hn (by simpa using hy)
  rw [he]
  refine ⟨fun hv ↦ ?_, hsub⟩
  have hi : IntervalIntegrable g volume 0 π := by
    simpa using (integrable_comp_mul_deriv_iff_of_deriv_nonpos (g := g)
      continuous_arccos.continuousOn hd hn).mp hv.intervalIntegrable
  rw [hv.unique (hsub hi.hasIntervalIntegral)]
  exact hi.hasIntervalIntegral

theorem integral_measureT_eq_integral_cos {f : ℝ → ℝ} (hf : BochnerIntegralExists f measureT) :
    (∫ x, f x ∂measureT) = intervalIntegral (fun θ ↦ f (cos θ)) 0 π volume
      (hasBochnerIntegral_measureT_iff_intervalIntegral_cos.mp hf.choose_spec
        ).intervalIntegralExists :=
  (hasBochnerIntegral_measureT_iff_intervalIntegral_cos.mp
    (hasBochnerIntegral_integral hf)).intervalIntegral_eq.symm

theorem integral_eval_T_real_measureT_zero :
    ∫ x, (T ℝ 0).eval x ∂measureT = π := by
  apply HasBochnerIntegral.integral_eq
  rw [hasBochnerIntegral_measureT_iff_intervalIntegral_cos]
  simpa using hasIntervalIntegral_intervalIntegral
    (hasIntervalIntegral_const (μ := volume) (a := 0) (b := π) (1 : ℝ)).intervalIntegralExists

theorem integral_eval_T_real_measureT_of_ne_zero {n : ℤ} (hn : n ≠ 0) :
    ∫ x, (T ℝ n).eval x ∂measureT = 0 := by
  have hn' : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  apply HasBochnerIntegral.integral_eq
  rw [hasBochnerIntegral_measureT_iff_intervalIntegral_cos]
  simp_rw [T_real_cos]
  have h : HasIntervalIntegral cos 0 volume (n * 0) (n * π) := by
    simpa using hasIntervalIntegral_of_hasDerivAt
      (fun x _ ↦ hasDerivAt_sin x) (continuous_cos.intervalIntegrable (n * 0) (n * π))
  simpa only [smul_zero] using h.comp_mul_left hn'

theorem integral_eval_T_real_mul_eval_T_real_measureT (n m : ℤ) :
    MeasureTheory.integral measureT (fun x ↦ (T ℝ n).eval x * (T ℝ m).eval x)
      (integrable_measureT (by fun_prop)).bochnerIntegralExists =
    ((∫ x, (T ℝ (n + m)).eval x ∂measureT) +
     (∫ x, (T ℝ (n - m)).eval x ∂measureT)) / 2 := by
  have ha := hasBochnerIntegral_integral ((integrable_measureT (f := fun x ↦
    (T ℝ (n + m)).eval x) (by fun_prop)).bochnerIntegralExists)
  have hb := hasBochnerIntegral_integral ((integrable_measureT (f := fun x ↦
    (T ℝ (n - m)).eval x) (by fun_prop)).bochnerIntegralExists)
  apply HasBochnerIntegral.integral_eq
  rw [div_eq_inv_mul₀, ← smul_eq_mul]
  refine ((ha.add hb).smul ((2 : ℝ)⁻¹)).congr (.of_forall fun x ↦ ?_)
  have h := congrArg (fun p : ℝ[X] ↦ p.eval x) (T_mul_T ℝ n m)
  simp only [eval_add, eval_mul, eval_ofNat] at h
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [← h]
  ring

theorem integral_eval_T_real_mul_eval_T_real_measureT_of_ne {n m : ℕ} (h : n ≠ m) :
    MeasureTheory.integral measureT (fun x ↦ (T ℝ n).eval x * (T ℝ m).eval x)
      (integrable_measureT (by fun_prop)).bochnerIntegralExists = 0 := by
  rw [integral_eval_T_real_mul_eval_T_real_measureT,
    integral_eval_T_real_measureT_of_ne_zero (by grind),
    integral_eval_T_real_measureT_of_ne_zero (by grind)]
  simp

theorem integral_eval_T_real_mul_self_measureT_zero :
    MeasureTheory.integral measureT (fun x ↦ (T ℝ 0).eval x * (T ℝ 0).eval x)
      (integrable_measureT (by fun_prop)).bochnerIntegralExists = π := by
  simpa only [T_zero, eval_one, mul_one] using integral_eval_T_real_measureT_zero

theorem integral_T_real_mul_self_measureT_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    MeasureTheory.integral measureT (fun x ↦ (T ℝ n).eval x * (T ℝ n).eval x)
      (integrable_measureT (by fun_prop)).bochnerIntegralExists = π / 2 := by
  rw [integral_eval_T_real_mul_eval_T_real_measureT,
    integral_eval_T_real_measureT_of_ne_zero (by grind), zero_add]
  simp only [sub_self, integral_eval_T_real_measureT_zero]

end Polynomial.Chebyshev
