/-
Copyright (c) 2025 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu, Joris Roos
-/
module

public import Mathlib.MeasureTheory.Measure.Prod

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Primitive

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mean value theorems for interval integrals

For a continuous weight and a nonnegative integrable function, the weighted integral
equals the weight at some point times the integral. For a monotone nonnegative weight,
the second mean value theorem uses a partial interval ending at a point of the interval.
The vector estimate below uses separate evidence for those partial integrals.
-/

public section

open MeasureTheory Set intervalIntegral
open scoped Interval

variable {a b : ℝ} {f g : ℝ → ℝ}

section First

variable {μ : Measure ℝ}

theorem exists_eq_const_mul_intervalIntegral_of_ae_nonneg
    (hf : ContinuousOn f (uIcc a b)) (hg : IntervalIntegrable g μ a b)
    (hg0 : ∀ᵐ x ∂(μ.restrict (Ι a b)), 0 ≤ g x) :
    ∃ c ∈ uIcc a b, intervalIntegral (fun x ↦ f x * g x) a b μ
      (hg.continuousOn_mul hf).intervalIntegralExists = f c * (∫ x in a..b, g x ∂μ) := by
  obtain ⟨u, hu, hlo⟩ := isCompact_uIcc.exists_isMinOn nonempty_uIcc hf
  obtain ⟨v, hv, hhi⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc hf
  have hg' := hg.intervalIntegralExists
  have hi := (hg.continuousOn_mul hf).intervalIntegralExists
  have hG := hasBochnerIntegral_integral hg'.bochnerIntegralExists
  have hI := hasBochnerIntegral_integral hi.bochnerIntegralExists
  have hl := (hG.smul_of_comm (f u)).mono hI (by
    filter_upwards [hg0, ae_restrict_mem measurableSet_uIoc] with x hx hx'
    exact mul_le_mul_of_nonneg_right (hlo (uIoc_subset_uIcc hx')) hx)
  have hr := hI.mono (hG.smul_of_comm (f v)) (by
    filter_upwards [hg0, ae_restrict_mem measurableSet_uIoc] with x hx hx'
    exact mul_le_mul_of_nonneg_right (hhi (uIoc_subset_uIcc hx')) hx)
  obtain ⟨c, hc, he⟩ := isPreconnected_uIcc.intermediate_value hu hv
    (hf.mul (continuousOn_const (c := integral _ _ hg'.bochnerIntegralExists)))
    (show integral _ _ hi.bochnerIntegralExists ∈ Icc _ _ from ⟨hl, hr⟩)
  refine ⟨c, hc, ?_⟩
  rw [intervalIntegral_eq_integral_uIoc _ _ _ _ hi,
    intervalIntegral_eq_integral_uIoc _ _ _ _ hg']
  change f c * integral _ _ hg'.bochnerIntegralExists = _ at he
  rw [← he, smul_eq_mul, smul_eq_mul, mul_left_comm]

theorem exists_eq_const_mul_intervalIntegral_of_nonneg
    (hf : ContinuousOn f (uIcc a b)) (hg : IntervalIntegrable g μ a b)
    (hg0 : ∀ x ∈ Ι a b, 0 ≤ g x) :
    ∃ c ∈ uIcc a b, intervalIntegral (fun x ↦ f x * g x) a b μ
      (hg.continuousOn_mul hf).intervalIntegralExists = f c * (∫ x in a..b, g x ∂μ) :=
  exists_eq_const_mul_intervalIntegral_of_ae_nonneg hf hg
    ((ae_restrict_mem measurableSet_uIoc).mono hg0)

end First

section Second

theorem antitoneOn_smul_intervalIntegrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} (hab : a ≤ b) (hf : AntitoneOn f (Icc a b)) (hu : IntervalIntegrable u volume a b) :
    IntervalIntegrable (fun x ↦ f x • u x) volume a b :=
  intervalIntegrable_iff.mpr <| hu.def'.smul_of_top_right <|
    (hf.memLp_isCompact isCompact_Icc).mono_measure <|
      Measure.restrict_mono_set volume (uIcc_of_le hab ▸ uIoc_subset_uIcc)

theorem monotoneOn_smul_intervalIntegrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} (hab : a ≤ b) (hf : MonotoneOn f (Icc a b)) (hu : IntervalIntegrable u volume a b) :
    IntervalIntegrable (fun x ↦ f x • u x) volume a b :=
  intervalIntegrable_iff.mpr <| hu.def'.smul_of_top_right <|
    (hf.memLp_isCompact isCompact_Icc).mono_measure <|
      Measure.restrict_mono_set volume (uIcc_of_le hab ▸ uIoc_subset_uIcc)

/-- Second mean value theorem for an antitone weight. -/
theorem exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn
    (hab : a ≤ b) (hf : 0 ≤ f b) (hf_mon : AntitoneOn f (Icc a b))
    (hg : IntervalIntegrable g volume a b) :
    ∃ ξ ∈ Icc a b, ∃ w, HasIntervalIntegral g w volume a ξ ∧
      intervalIntegral (fun x ↦ f x * g x) a b volume
        (antitoneOn_smul_intervalIntegrable hab hf_mon hg).intervalIntegralExists = f a * w := by
  let F (x r : ℝ) := ({y | r ≤ f y}.indicator g) x
  have hfg : IntervalIntegrable (fun x ↦ f x * g x) volume a b :=
    antitoneOn_smul_intervalIntegrable hab hf_mon hg
  obtain ⟨G, hGc, hG⟩ := exists_continuousOn_primitive
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hg) a (left_mem_Icc.mpr hab)
  have hsub : Ι a b ⊆ Icc a b := uIcc_of_le hab ▸ uIoc_subset_uIcc
  have hf_nonneg x (hx : x ∈ Icc a b) : 0 ≤ f x := hf.trans (hf_mon.mapsTo_Icc hx).1
  have hfa := hf_nonneg a (left_mem_Icc.mpr hab)
  have hsections (r : ℝ) (hr : r ∈ Icc 0 (f a)) :
      ∃ w, HasIntervalIntegral (fun x ↦ F x r) w volume a b ∧ ∃ ξ ∈ Icc a b, G ξ = w := by
    let S := {x | x ∈ Icc a b ∧ r ≤ f x}
    have hS := isLUB_csSup (s := S) ⟨a, ⟨⟨le_rfl, hab⟩, hr.2⟩⟩ ⟨b, fun _ h ↦ h.1.2⟩
    have hc : sSup S ∈ Icc a b :=
      ⟨hS.1 ⟨⟨le_rfl, hab⟩, hr.2⟩, hS.2 fun _ h ↦ h.1.2⟩
    -- We use a.e. here because `f` may have a jump discontinuity at the interval endpoint `sSup S`
    have hc_eq : ∀ᵐ x ∂volume.restrict (Ι a b), (r ≤ f x ↔ x ≤ sSup S) := by
      filter_upwards [Measure.ae_ne _ _, ae_restrict_mem measurableSet_uIoc] with x hxne hxI
      have hxIcc := hsub hxI
      constructor <;> intro hx
      · exact hS.1 ⟨hxIcc, hx⟩
      · obtain ⟨y, hy, hxy⟩ := (lt_isLUB_iff hS).1 (lt_of_le_of_ne hx hxne)
        exact hy.2.trans (hf_mon hxIcc hy.1 hxy.le)
    refine ⟨G (sSup S), ?_, sSup S, hc, rfl⟩
    refine ((hG _ hc).indicator hc).congr_ae ?_
    filter_upwards [hc_eq] with x hx
    simp [F, hx, indicator_apply]
  choose! H hH hHG using hsections
  -- The region under the graph of `f` is null measurable because `f` is antitone
  have hmeas : NullMeasurableSet {p : ℝ × ℝ | p.2 ≤ f p.1}
      ((volume.restrict (uIoc a b)).prod (volume.restrict (uIoc 0 (f a)))) := by
    rw [Measure.prod_eq_productBySections (volume.restrict (uIoc a b))
      (volume.restrict (uIoc 0 (f a)))]
    exact nullMeasurableSet_le measurable_snd.aemeasurable
      (aemeasurable_restrict_of_antitoneOn measurableSet_uIoc (hf_mon.mono hsub)).comp_fst
  have : IsFiniteMeasure (volume.restrict (uIoc 0 (f a))) := Real.isFiniteMeasure_restrict_Ioc _ _
  have h_int : Integrable ({p : ℝ × ℝ | p.2 ≤ f p.1}.indicator fun p ↦ g p.1)
      ((volume.restrict (uIoc a b)).prod (volume.restrict (uIoc 0 (f a)))) := by
    rw [Measure.prod_eq_productBySections (volume.restrict (uIoc a b))
      (volume.restrict (uIoc 0 (f a)))] at hmeas ⊢
    exact (hg.def'.comp_fst _).indicator₀ hmeas
  have h_int_iterated := h_int
  rw [Measure.prod_eq_productBySections (volume.restrict (uIoc a b))
    (volume.restrict (uIoc 0 (f a)))] at h_int_iterated
  have hleft : ∀ᵐ x ∂volume.restrict (Ι a b),
      HasIntervalIntegral (F x) (f x * g x) volume 0 (f a) := by
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    have hfx : f x ∈ Icc 0 (f a) := ⟨hf_nonneg x (hsub hx), (hf_mon.mapsTo_Icc (hsub hx)).2⟩
    have hconst : HasIntervalIntegral (fun _ ↦ g x) (f x * g x) volume 0 (f x) := by
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
        (intervalIntegrable_const (μ := volume) (c := g x) (a := 0) (b := f x)).hasIntervalIntegral
    refine (hconst.indicator hfx).congr_ae (ae_of_all _ fun r ↦ ?_)
    simp [F, Set.indicator_apply]
  have hright : ∀ᵐ r ∂volume.restrict (Ι 0 (f a)),
      HasIntervalIntegral (fun x ↦ F x r) (H r) volume a b :=
    (ae_restrict_mem measurableSet_uIoc).mono fun r hr ↦ hH r
      (uIcc_of_le hfa ▸ uIoc_subset_uIcc hr)
  have hrect : IntegrableOn F.uncurry (Ι a b ×ˢ Ι 0 (f a)) := by
    rw [IntegrableOn, Measure.volume_eq_productBySections ℝ ℝ, ← Measure.productBySections_restrict]
    exact h_int_iterated
  have hswap := (hasIntervalIntegral_intervalIntegral_swap_iff hrect hleft hright).mp
    hfg.hasIntervalIntegral
  have hH_int := hswap.intervalIntegrable
  have hfub : (∫ x in a..b, f x * g x) = ∫ r in 0..f a, H r :=
    hswap.intervalIntegral_eq.symm
  rcases hfa.eq_or_lt with hfa | hfa
  · have ha := hG a (left_mem_Icc.mpr hab)
    refine ⟨a, left_mem_Icc.mpr hab, _, ha, ?_⟩
    rw [hfub, (hasIntervalIntegral_self_iff.mp ha), mul_zero]
    exact HasIntervalIntegral.unique hH_int.hasIntervalIntegral (by rw [← hfa]; exact .refl)
  obtain ⟨ξmin, hξmin, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hGc
  obtain ⟨ξmax, hξmax, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hGc
  have hH_bounds r (hr : r ∈ Icc 0 (f a)) : G ξmin ≤ H r ∧ H r ≤ G ξmax := by
    obtain ⟨ξ, hξ, he⟩ := hHG r hr
    rw [← he]
    exact ⟨hmin hξ, hmax hξ⟩
  -- Finally, integrate over `r`, divide by `f a` and apply the intermediate value theorem
  have hy_mem : (∫ x in a..b, f x * g x) / f a ∈ Icc (G ξmin) (G ξmax) := by
    rw [mem_Icc, le_div_iff₀ hfa, div_le_iff₀ hfa, hfub]
    constructor
    · simpa [mul_comm] using intervalIntegral.integral_mono_on hfa.le
        intervalIntegrable_const hH_int fun r hr ↦ (hH_bounds r hr).1
    · simpa [mul_comm] using intervalIntegral.integral_mono_on hfa.le hH_int
        intervalIntegrable_const fun r hr ↦ (hH_bounds r hr).2
  obtain ⟨ξ, hξ, hGξ⟩ := (isPreconnected_Icc.intermediate_value hξmin hξmax hGc) hy_mem
  exact ⟨ξ, hξ, G ξ, hG ξ hξ, (eq_div_iff.mp hGξ).symm.trans (mul_comm _ _)⟩

theorem exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn
    (hab : a ≤ b) (hf : 0 ≤ f a) (hf_mon : MonotoneOn f (Icc a b))
    (hg : IntervalIntegrable g volume a b) :
    ∃ ξ ∈ Icc a b, ∃ w, HasIntervalIntegral g w volume ξ b ∧
      intervalIntegral (fun x ↦ f x * g x) a b volume
        (monotoneOn_smul_intervalIntegrable hab hf_mon hg).intervalIntegralExists = f b * w := by
  have hm : AntitoneOn (fun x ↦ f (-x)) (Icc (-b) (-a)) := by
    intro x hx y hy hxy
    exact hf_mon (by grind) (by grind) (neg_le_neg hxy)
  have hi : IntervalIntegrable (fun x ↦ g (-x)) volume (-b) (-a) :=
    (IntervalIntegrable.iff_comp_neg).mp hg.symm
  obtain ⟨ξ, hξ, w, hw, he⟩ :=
    exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn (neg_le_neg hab) (by simpa)
      hm hi
  have hfg : HasIntervalIntegral (fun x ↦ f (-x) * g (-x)) (f b * w) volume (-b) (-a) := by
    simpa using (intervalIntegral_eq_iff_hasIntervalIntegral _).mp he
  have hw' : HasIntervalIntegral g w volume (-ξ) b := by
    have ht := HasIntervalIntegral.comp_neg (f := fun x ↦ g (-x)) (a := -ξ) (b := b) (v := w)
      (by simpa using hw)
    simpa using ht
  exact ⟨-ξ, by grind, w, hw', (show HasIntervalIntegral
    (fun x ↦ f x * g x) (f b * w) volume a b by simpa using hfg.comp_neg).intervalIntegral_eq⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E}

/-- The vector estimate uses a target-valued weighted integral and a target-valued
partial integral at each possible intermediate point. -/
theorem exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_antitoneOn
    (hab : a ≤ b) (hf : 0 ≤ f b) (hf_mon : AntitoneOn f (Icc a b))
    (hg : IntervalIntegrable g volume a b)
    (hfg : IntervalIntegralExists (fun x ↦ f x • g x) volume a b)
    (hp : ∀ t ∈ Icc a b, IntervalIntegralExists g volume a t) :
    ∃ ξ ∈ Icc a b, ∃ w, HasIntervalIntegral g w volume a ξ ∧
      ‖∫ x in a..b, f x • g x‖ ≤ f a * ‖w‖ := by
  have hbase := hf.trans (hf_mon.mapsTo_Icc (left_mem_Icc.mpr hab)).1
  obtain ⟨L, hL, hLI⟩ := exists_dual_vector'' ℝ (∫ x in a..b, f x • g x)
  have hi := intervalIntegrable_iff.mpr (L.integrable_comp hg.def')
  obtain ⟨ξ, hξ, w, hw, he⟩ :=
    exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn hab hf hf_mon hi
  have hw' := hasIntervalIntegral_intervalIntegral (hp ξ hξ)
  have hLw := hw.unique (hw'.continuousLinearMap L)
  have hLfg := (hasIntervalIntegral_intervalIntegral hfg).continuousLinearMap L
  have hLfg' : HasIntervalIntegral (fun x ↦ f x * L (g x))
      (L (∫ x in a..b, f x • g x)) volume a b := by
    simpa only [Function.comp_def, map_smul, smul_eq_mul] using hLfg
  refine ⟨ξ, hξ, _, hw', ?_⟩
  change L (∫ x in a..b, f x • g x) = ‖∫ x in a..b, f x • g x‖ at hLI
  rw [← hLI, ← hLfg'.intervalIntegral_eq, he, hLw]
  have hbound := L.le_of_opNorm_le hL (intervalIntegral g a ξ volume (hp ξ hξ))
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by simpa using hbound)) hbase

/-- The vector estimate uses a target-valued weighted integral and a target-valued
partial integral at each possible intermediate point. -/
theorem exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_monotoneOn
    (hab : a ≤ b) (hf : 0 ≤ f a) (hf_mon : MonotoneOn f (Icc a b))
    (hg : IntervalIntegrable g volume a b)
    (hfg : IntervalIntegralExists (fun x ↦ f x • g x) volume a b)
    (hp : ∀ t ∈ Icc a b, IntervalIntegralExists g volume t b) :
    ∃ ξ ∈ Icc a b, ∃ w, HasIntervalIntegral g w volume ξ b ∧
      ‖∫ x in a..b, f x • g x‖ ≤ f b * ‖w‖ := by
  have hbase := hf.trans (hf_mon (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab)
  obtain ⟨L, hL, hLI⟩ := exists_dual_vector'' ℝ (∫ x in a..b, f x • g x)
  have hi := intervalIntegrable_iff.mpr (L.integrable_comp hg.def')
  obtain ⟨ξ, hξ, w, hw, he⟩ :=
    exists_eq_const_mul_intervalIntegral_of_nonneg_of_monotoneOn hab hf hf_mon hi
  have hw' := hasIntervalIntegral_intervalIntegral (hp ξ hξ)
  have hLw := hw.unique (hw'.continuousLinearMap L)
  have hLfg := (hasIntervalIntegral_intervalIntegral hfg).continuousLinearMap L
  have hLfg' : HasIntervalIntegral (fun x ↦ f x * L (g x))
      (L (∫ x in a..b, f x • g x)) volume a b := by
    simpa only [Function.comp_def, map_smul, smul_eq_mul] using hLfg
  refine ⟨ξ, hξ, _, hw', ?_⟩
  change L (∫ x in a..b, f x • g x) = ‖∫ x in a..b, f x • g x‖ at hLI
  rw [← hLI, ← hLfg'.intervalIntegral_eq, he, hLw]
  have hbound := L.le_of_opNorm_le hL (intervalIntegral g ξ b volume (hp ξ hξ))
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by simpa using hbound)) hbase

end Second
