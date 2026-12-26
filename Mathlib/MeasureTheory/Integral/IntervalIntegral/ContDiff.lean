/-
Copyright (c) 2025 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Fundamental theorem of calculus for `C^1` functions

We give versions of the second fundamental theorem of calculus under the strong assumption
that the function is `C^1` on the interval. This is restrictive, but satisfied in many situations.
-/

public section

noncomputable section

open MeasureTheory Set Filter Function

open scoped Topology ENNReal Interval NNReal

variable {𝕜 E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E} {a b : ℝ}

namespace intervalIntegral

theorem hasIntervalIntegral_deriv_of_contDiffOn_Icc (h : ContDiffOn ℝ 1 f (Icc a b))
    (hab : a ≤ b) :
    HasIntervalIntegral (deriv f) (f b - f a) volume a b := by
  rcases hab.eq_or_lt with rfl | h'ab
  · simp
  apply hasIntervalIntegral_of_hasDerivAt_of_le hab h.continuousOn
  · intro x hx
    apply DifferentiableAt.hasDerivAt
    apply ((h x ⟨hx.1.le, hx.2.le⟩).differentiableWithinAt one_ne_zero).differentiableAt
    exact Icc_mem_nhds hx.1 hx.2
  · have := (h.derivWithin (m := 0) (uniqueDiffOn_Icc h'ab) (by simp)).continuousOn
    apply (this.intervalIntegrable_of_Icc (μ := volume) hab).congr_ae
    rw [uIoc_of_le hab, ← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
    exact derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)

theorem integral_deriv_of_contDiffOn_Icc (h : ContDiffOn ℝ 1 f (Icc a b))
    (hab : a ≤ b) :
    intervalIntegral (deriv f) a b volume
      (hasIntervalIntegral_deriv_of_contDiffOn_Icc h hab).intervalIntegralExists =
        f b - f a :=
  (hasIntervalIntegral_deriv_of_contDiffOn_Icc h hab).intervalIntegral_eq

theorem hasIntervalIntegral_derivWithin_Icc_of_contDiffOn_Icc (h : ContDiffOn ℝ 1 f (Icc a b))
    (hab : a ≤ b) :
    HasIntervalIntegral (derivWithin f (Icc a b)) (f b - f a) volume a b := by
  apply (hasIntervalIntegral_deriv_of_contDiffOn_Icc h hab).congr_ae
  rw [uIoc_of_le hab, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
  exact (derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)).symm

theorem integral_derivWithin_Icc_of_contDiffOn_Icc (h : ContDiffOn ℝ 1 f (Icc a b))
    (hab : a ≤ b) :
    intervalIntegral (derivWithin f (Icc a b)) a b volume
      (hasIntervalIntegral_derivWithin_Icc_of_contDiffOn_Icc h hab).intervalIntegralExists =
        f b - f a :=
  (hasIntervalIntegral_derivWithin_Icc_of_contDiffOn_Icc h hab).intervalIntegral_eq

theorem hasIntervalIntegral_deriv_of_contDiffOn_uIcc (h : ContDiffOn ℝ 1 f (uIcc a b)) :
    HasIntervalIntegral (deriv f) (f b - f a) volume a b := by
  rcases le_total a b with hab | hab
  · simp only [uIcc_of_le hab] at h
    exact hasIntervalIntegral_deriv_of_contDiffOn_Icc h hab
  · simp only [uIcc_of_ge hab] at h
    simpa only [neg_sub] using (hasIntervalIntegral_deriv_of_contDiffOn_Icc h hab).symm

theorem integral_deriv_of_contDiffOn_uIcc (h : ContDiffOn ℝ 1 f (uIcc a b)) :
    intervalIntegral (deriv f) a b volume
      (hasIntervalIntegral_deriv_of_contDiffOn_uIcc h).intervalIntegralExists =
        f b - f a :=
  (hasIntervalIntegral_deriv_of_contDiffOn_uIcc h).intervalIntegral_eq

theorem hasIntervalIntegral_derivWithin_uIcc_of_contDiffOn_uIcc (h : ContDiffOn ℝ 1 f (uIcc a b)) :
    HasIntervalIntegral (derivWithin f (uIcc a b)) (f b - f a) volume a b := by
  rcases le_total a b with hab | hab
  · simp only [uIcc_of_le hab] at h ⊢
    exact hasIntervalIntegral_derivWithin_Icc_of_contDiffOn_Icc h hab
  · simp only [uIcc_of_ge hab] at h ⊢
    simpa only [neg_sub] using (hasIntervalIntegral_derivWithin_Icc_of_contDiffOn_Icc h hab).symm

theorem integral_derivWithin_uIcc_of_contDiffOn_uIcc (h : ContDiffOn ℝ 1 f (uIcc a b)) :
    intervalIntegral (derivWithin f (uIcc a b)) a b volume
      (hasIntervalIntegral_derivWithin_uIcc_of_contDiffOn_uIcc h).intervalIntegralExists =
        f b - f a :=
  (hasIntervalIntegral_derivWithin_uIcc_of_contDiffOn_uIcc h).intervalIntegral_eq

end intervalIntegral

open intervalIntegral

theorem enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc (h : ContDiffOn ℝ 1 f (Icc a b))
    (hab : a ≤ b) :
    ‖f b - f a‖ₑ ≤ ∫⁻ x in Icc a b, ‖deriv f x‖ₑ := by
  have hI := (hasIntervalIntegral_iff_of_le hab).mp
    (hasIntervalIntegral_deriv_of_contDiffOn_Icc h hab)
  rw [← restrict_Ioc_eq_restrict_Icc]
  have hb := enorm_le_iff_norm_le.mpr hI.norm_le
  rwa [Integrable.enorm_toL1] at hb

theorem enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc (h : ContDiffOn ℝ 1 f (Icc a b))
    (hab : a ≤ b) :
    ‖f b - f a‖ₑ ≤ ∫⁻ x in Icc a b, ‖derivWithin f (Icc a b) x‖ₑ := by
  apply (enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc h hab).trans_eq
  apply lintegral_congr_ae
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
