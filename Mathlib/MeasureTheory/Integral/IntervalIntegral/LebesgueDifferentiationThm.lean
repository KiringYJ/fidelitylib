/-
Copyright (c) 2025 Yizheng Zhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yizheng Zhu
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Covering.OneDim
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Lebesgue differentiation for interval primitives

An interval primitive in a normed space need only exist near the point of differentiation.
In a complete target a locally integrable function supplies a global primitive.
-/

public section

open MeasureTheory Set Filter Function IsUnifLocDoublingMeasure
open scoped Topology Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma slope_error {P f : ℝ → E} {x y c : ℝ} (h : x ≠ y)
    (hx : HasIntervalIntegral f (P x) volume c x)
    (hy : HasIntervalIntegral f (P y) volume c y) :
    ‖slope P x y h - f x‖ₑ ≤
      ENNReal.divInf (∫⁻ t in uIcc x y, ‖f t - f x‖ₑ) (volume (uIcc x y)) := by
  have hc : HasIntervalIntegral (fun _ ↦ f x) ((y - x) • f x) volume x y := by
    simpa only [intervalIntegral.integral_const] using
      (hasIntervalIntegral_intervalIntegral
        (hasIntervalIntegral_const (μ := volume) (a := x) (b := y) (f x)).intervalIntegralExists)
  have hd := (hy.right_of_trans hx).sub hc
  unfold HasIntervalIntegral at hd
  have he := enorm_le_iff_norm_le.mpr hd.norm_le
  rw [Integrable.enorm_toL1] at he
  split_ifs at he <;> simp only [enorm_neg, Pi.sub_apply] at he
  all_goals
    have hu : IsUnit (y - x) := (sub_ne_zero.mpr h.symm).isUnit
    rw [slope, vsub_eq_sub,
      show (y - x)⁻¹ • (P y - P x) - f x =
          (y - x)⁻¹ • (P y - P x - (y - x) • f x) by
            rw [smul_sub _ (P y - P x), inv_smul_smul₀],
      enorm_smul, enorm_inv, ENNReal.divInf, mul_comm]
    rw [uIoc, Measure.restrict_congr_set Ioc_ae_eq_Icc] at he
    rw [show volume (uIcc x y) = ‖y - x‖ₑ by
      rw [uIcc, Real.volume_Icc, max_sub_min_eq_abs, ← Real.norm_eq_abs, ofReal_norm] ]
    exact mul_le_mul_left he _

theorem LocallyIntegrable.ae_hasDerivAt_of_hasIntervalIntegral {f : ℝ → E}
    (hf : LocallyIntegrable f volume) :
    ∀ᵐ x, ∀ (c : ℝ) (P : ℝ → E),
      (∀ᶠ y in 𝓝 x, HasIntervalIntegral f (P y) volume c y) → HasDerivAt P (f x) x := by
  filter_upwards [(vitaliFamily volume 1).ae_tendsto_lintegral_enorm_sub_div hf] with x hx
  intro c P hP
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · have hv : Tendsto (Subtype.val : Iio x → ℝ) (comap Subtype.val (𝓝 x)) (𝓝[<] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_comap, .of_forall fun y ↦ y.2⟩
    rw [tendsto_iff_enorm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((hx.comp x.tendsto_Icc_vitaliFamily_left).comp hv) (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [(hv.mono_right nhdsWithin_le_nhds).eventually hP] with y hy
    simpa only [Function.comp_apply, uIcc_of_ge y.property.le] using
      slope_error y.property.ne' hP.self_of_nhds hy
  · have hv : Tendsto (Subtype.val : Ioi x → ℝ) (comap Subtype.val (𝓝 x)) (𝓝[>] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_comap, .of_forall fun y ↦ y.2⟩
    rw [tendsto_iff_enorm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((hx.comp x.tendsto_Icc_vitaliFamily_right).comp hv) (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [(hv.mono_right nhdsWithin_le_nhds).eventually hP] with y hy
    simpa only [Function.comp_apply, uIcc_of_le y.property.le] using
      slope_error y.property.ne hP.self_of_nhds hy

theorem LocallyIntegrable.ae_hasDerivAt_integral [CompleteSpace E] {f : ℝ → E}
    (hf : LocallyIntegrable f volume) :
    ∀ᵐ x, ∀ c, HasDerivAt (fun y ↦ intervalIntegral f c y volume
      (intervalIntegrable_iff.mpr ((hf.integrableOn_isCompact isCompact_uIcc).mono_set
        uIoc_subset_uIcc)).intervalIntegralExists) (f x) x := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_of_hasIntervalIntegral hf] with x hx
  exact fun c ↦ hx c _ (Eventually.of_forall fun _ ↦ hasIntervalIntegral_intervalIntegral _)

theorem IntervalIntegrable.ae_hasDerivAt_integral {f : ℝ → E} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    ∀ᵐ x, x ∈ uIcc a b → ∀ c ∈ uIcc a b, ∀ P : ℝ → E,
      (∀ y ∈ uIcc a b, HasIntervalIntegral f (P y) volume c y) → HasDerivAt P (f x) x := by
  classical
  let g := (uIcc a b).indicator f
  have hg : LocallyIntegrable g volume :=
    (((intervalIntegrable_iff' (by simp)).mp hf).integrable_indicator
      measurableSet_uIcc).locallyIntegrable
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_of_hasIntervalIntegral hg,
    Measure.ae_ne volume (min a b), Measure.ae_ne volume (max a b)] with x hx h₁ h₂
  intro hx' c hc P hP
  rw [← show g x = f x from indicator_of_mem hx' _]
  apply hx c P
  filter_upwards [Icc_mem_nhds (lt_of_le_of_ne hx'.1 h₁.symm)
    (lt_of_le_of_ne hx'.2 h₂)] with y hy
  refine (hP y hy).congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ ?_)
  exact (indicator_of_mem (uIcc_subset_Icc hc hy (uIoc_subset_uIcc ht)) f).symm
