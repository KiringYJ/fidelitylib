/-
Copyright (c) 2022 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov, Louis (Yiyang) Liu, Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integral average over an interval

In this file we introduce notation `⨍ x in a..b, f x` for the average of `f`
over the interval `Ι a b = Set.Ioc (min a b) (max a b)` w.r.t. the Lebesgue measure, then prove
formulas for this average when the endpoints are distinct and the integral exists in the target.

* `interval_average_eq`: `⨍ x in a..b, f x = (b - a)⁻¹ • ∫ x in a..b, f x`;
* `interval_average_eq_div`: `⨍ x in a..b, f x = (∫ x in a..b, f x) / (b - a)`;
* `exists_eq_interval_average_of_measure`:
    `∃ c ∈ Ι a b, f c = ⨍ x in Ι a b, f x ∂μ`.
* `exists_eq_interval_average_of_nullSingletonClass`:
    `∃ c ∈ uIoo a b, f c = ⨍ x in Ι a b, f x ∂μ`.
* `exists_eq_interval_average`:
    `∃ c ∈ uIoo a b, f c = ⨍ x in a..b, f x`.

We also prove that `⨍ x in a..b, f x = ⨍ x in b..a, f x`, see `interval_average_symm`.

## Notation

`⨍ x in a..b, f x`: average of `f` over the interval `Ι a b` w.r.t. the Lebesgue measure.

-/

public section


open MeasureTheory Set intervalIntegral

open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `⨍ x in a..b, f x` uses Lebesgue measure even in the presence of a local measure space.
For a specified measure use `⨍ x in Ι a b, f x ∂μ`. -/
notation3 (prettyPrint := false) "⨍ "(...)" in "a".."b",
  "r:60:(scoped f =>
    average (Measure.restrict (@MeasureTheory.volume ℝ Real.measureSpace) (uIoc a b)) f) => r

theorem averageExists_interval_iff {f : ℝ → E} {a b : ℝ} :
    AverageExists f (volume.restrict (Ι a b)) ↔ a ≠ b ∧ IntervalIntegralExists f volume a b := by
  constructor
  · intro h
    refine ⟨fun he ↦ h.mass_ne_zero ?_, intervalIntegralExists_iff.mpr h.integralExists⟩
    simp [he]
  · rintro ⟨hab, hf⟩
    refine .restrict ?_ (by simp [Real.volume_uIoc]) hf.bochnerIntegralExists
    rw [Real.volume_uIoc]
    exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr hab.symm))).ne'

theorem MeasureTheory.IntervalIntegralExists.averageExists {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegralExists f volume a b) (hab : a ≠ b) :
    AverageExists f (volume.restrict (Ι a b)) :=
  averageExists_interval_iff.mpr ⟨hab, hf⟩

macro_rules
  | `(tactic| average_exists) => `(tactic|
    exact MeasureTheory.IntervalIntegralExists.averageExists
      (by interval_integral_exists) (by assumption))

theorem interval_average_symm (f : ℝ → E) (a b : ℝ)
    (h : AverageExists f (volume.restrict (Ι a b)) := by average_exists) :
    average (volume.restrict (Ι a b)) f h =
      average (volume.restrict (Ι b a)) f (by rwa [uIoc_comm b a]) := by
  congr 2
  exact uIoc_comm a b

theorem interval_average_eq (f : ℝ → E) (a b : ℝ) (hab : a ≠ b)
    (hf : IntervalIntegralExists f volume a b := by interval_integral_exists) :
    average (volume.restrict (Ι a b)) f (hf.averageExists hab) =
      (b - a)⁻¹ • intervalIntegral f a b volume hf := by
  have hba : IsUnit (b - a) := (sub_ne_zero.mpr hab.symm).isUnit
  have hmass : IsUnit ((volume : Measure ℝ).real (Ι a b)) := by
    simpa only [measureReal_restrict_apply_univ] using (hf.averageExists hab).mass_pos.ne'.isUnit
  rw [setAverage_eq volume f (Ι a b) (hf.averageExists hab) hmass,
    intervalIntegral_eq_integral_uIoc f a b volume hf]
  have hv : (volume : Measure ℝ).real (Ι a b) = |b - a| := by
    rw [uIoc, Real.volume_real_Ioc_of_le inf_le_sup, max_sub_min_eq_abs]
  rcases lt_or_gt_of_ne hab with h | h
  · simp only [hv, abs_of_pos (sub_pos.mpr h), ite_eq_left h.le, one_smul]
  · have hab' : IsUnit (a - b) := (sub_ne_zero.mpr hab).isUnit
    have hneg : (a - b)⁻¹ = -(b - a)⁻¹ := by
      simpa only [neg_sub] using (inv_neg₀ (a := b - a) (ha := (IsUnit.neg_iff _).2 hba))
    simp only [hv, abs_of_neg (sub_neg.mpr h), neg_sub, ite_eq_right h.not_ge, neg_one_smul,
      smul_neg, ← neg_smul, hneg]

theorem interval_average_eq_div (f : ℝ → ℝ) (a b : ℝ) (hab : a ≠ b)
    (hf : IntervalIntegralExists f volume a b := by interval_integral_exists) :
    average (volume.restrict (Ι a b)) f (hf.averageExists hab) =
      intervalIntegral f a b volume hf / (b - a) := by
  rw [interval_average_eq f a b hab hf, smul_eq_mul, div_eq_inv_mul₀]

theorem intervalAverage_congr_codiscreteWithin {a b : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf : f₁ =ᶠ[Filter.codiscreteWithin (Ι a b)] f₂)
    (h : AverageExists f₁ (volume.restrict (Ι a b)) := by average_exists) :
    average (volume.restrict (Ι a b)) f₁ h = average (volume.restrict (Ι a b)) f₂
      (h.congr (ae_restrict_le_codiscreteWithin measurableSet_uIoc hf)) :=
  average_congr (ae_restrict_le_codiscreteWithin measurableSet_uIoc hf) h

variable {f : ℝ → ℝ} {a b : ℝ} {μ : Measure ℝ}

theorem ContinuousOn.averageExists_uIoc (hf : ContinuousOn f (uIcc a b))
    (hμfin : μ (Ι a b) ≠ ⊤) (hμ0 : μ (Ι a b) ≠ 0) :
    AverageExists f (μ.restrict (Ι a b)) :=
  .restrict hμ0 hμfin (hf.integrableOn_of_subset_isCompact
    isCompact_uIcc measurableSet_uIoc uIoc_subset_uIcc hμfin).bochnerIntegralExists

/-- If `f : ℝ → ℝ` is continuous on `uIcc a b`, the interval has finite and nonzero `μ`-measure,
then `∃ c ∈ Ι a b, f c = ⨍ x in Ι a b, f x ∂μ`. -/
theorem exists_eq_interval_average_of_measure
    (hf : ContinuousOn f (uIcc a b)) (hμfin : μ (Ι a b) ≠ ⊤) (hμ0 : μ (Ι a b) ≠ 0) :
    ∃ c ∈ Ι a b, f c = average (μ.restrict (Ι a b)) f
      (hf.averageExists_uIoc hμfin hμ0) :=
  exists_eq_setAverage ⟨nonempty_of_measure_ne_zero hμ0, isPreconnected_Ioc⟩
    (hf.mono uIoc_subset_uIcc) (hf.integrableOn_of_subset_isCompact
    isCompact_uIcc measurableSet_uIoc uIoc_subset_uIcc hμfin) hμfin hμ0

/-- If `f : ℝ → ℝ` is continuous on `uIcc a b`, the interval has finite and nonzero `μ`-measure,
and `μ` has value zero on singletons, then `∃ c ∈ uIoo a b, f c = ⨍ x in Ι a b, f x ∂μ`. -/
theorem exists_eq_interval_average_of_nullSingletonClass
    [NullSingletonClass μ] (hf : ContinuousOn f (uIcc a b)) (hμfin : μ (Ι a b) ≠ ⊤)
    (hμ0 : μ (Ι a b) ≠ 0) : ∃ c ∈ uIoo a b, f c = average (μ.restrict (Ι a b)) f
      (hf.averageExists_uIoc hμfin hμ0) := by
  have hint : IntegrableOn f (Ι a b) μ := hf.integrableOn_of_subset_isCompact
    isCompact_uIcc measurableSet_uIoc uIoc_subset_uIcc hμfin
  have h : a ≠ b := by intro hab; simp [hab] at hμ0
  let s := uIoo a b
  have hs' : s ⊆ Ι a b := by intro x hx; rcases hx with ⟨h1, h2⟩; grind
  have hs_ev : s =ᵐ[μ] Ι a b := by simpa using! Ioo_ae_eq_Ioc
  have hμ0' : μ s ≠ 0 := by
    have hμ : μ s = μ (Ι a b) := by rw [measure_congr hs_ev]
    rwa [hμ]
  obtain ⟨c, hc, heq⟩ := exists_eq_setAverage (isConnected_uIoo h) (hf.mono uIoo_subset_uIcc_self)
    (hint.mono_set hs') (measure_ne_top_of_subset hs' hμfin) hμ0'
  have hm : AverageExists f (μ.restrict s) :=
    .restrict hμ0' (measure_ne_top_of_subset hs' hμfin) (hint.mono_set hs').bochnerIntegralExists
  exact ⟨c, hc, heq.trans (setAverage_congr hs_ev hm)⟩

theorem exists_eq_interval_average (hab : a ≠ b) (hf : ContinuousOn f (uIcc a b)) :
    ∃ c ∈ uIoo a b, f c = average (volume.restrict (Ι a b)) f
      (hf.averageExists_uIoc (by simp) (by simpa using sub_ne_zero.mpr hab.symm)) :=
  exists_eq_interval_average_of_nullSingletonClass hf (by simp)
    (by simpa using sub_ne_zero.mpr hab.symm)
