/-
Copyright (c) 2023 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Integrals against peak functions

A sequence of peak functions is a sequence of functions with average one concentrating around
a point `x₀`. Given such a sequence `φₙ`, then `∫ φₙ g` tends to `g x₀` in many situations, with
a whole zoo of possible assumptions on `φₙ` and `g`. This file is devoted to such results. Such
functions are also called approximations of unity, or approximations of identity.

The convergence results specify the weighted integral values only eventually. A choice of values
away from this filter has no effect on the limit. In particular, a shrinking support does not
require target-valued integrals on every neighborhood separately.

## Main results

* `tendsto_setIntegral_peak_smul_of_integrableOn_of_tendsto`: If a sequence of peak
  functions `φᵢ` converges uniformly to zero away from a point `x₀`, and
  `g` is integrable and continuous at `x₀`, then `∫ φᵢ • g` converges to `g x₀`.
* `tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn`:
  If a continuous function `c` realizes its maximum at a unique point `x₀` in a compact set `s`,
  then the sequence of functions `(c x) ^ n / ∫ (c x) ^ n` is a sequence of peak functions
  concentrating around `x₀`. Therefore, `∫ (c x) ^ n * g / ∫ (c x) ^ n` converges to `g x₀`
  if `g` is continuous on `s`.
* `tendsto_integral_comp_smul_smul_of_integrable`:
  If a nonnegative function `φ` has integral one and decays quickly enough at infinity,
  then its renormalizations `x ↦ c ^ d * φ (c • x)` form a sequence of peak functions as `c → ∞`.
  Therefore, `∫ (c ^ d * φ (c • x)) • g x` converges to `g 0` as `c → ∞` if `g` is continuous
  at `0` and integrable.

Note that there are related results about convolution with respect to peak functions in the file
`Mathlib/Analysis/Convolution.lean`, such as `MeasureTheory.convolution_tendsto_right` there.
-/

public section

open Set Filter MeasureTheory MeasureTheory.Measure TopologicalSpace Metric

open scoped Topology ENNReal

/-!
### General convergent result for integrals against a sequence of peak functions
-/

open Set

variable {α E ι : Type*} {hm : SigmaAlgebra α} {μ : Measure α} [TopologicalSpace α]
  [BorelSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] {g : α → E} {l : Filter ι} {x₀ : α}
  {s t : Set α} {φ : ι → α → ℝ} {a : E}

/-- If a sequence of peak functions `φᵢ` converges uniformly to zero away from a point `x₀`, and
`g` is integrable and has a limit at `x₀`, then `φᵢ • g` is eventually integrable. -/
theorem integrableOn_peak_smul_of_integrableOn_of_tendsto
    (hs : MeasurableSet s) (h'st : t ∈ 𝓝[s] x₀)
    (hlφ : ∀ u : Set α, IsOpen u → x₀ ∈ u → TendstoUniformlyOn φ 0 l (s \ u))
    (hiφ : ∀ᶠ i in l, IntegrableOn (φ i) t μ)
    (h'iφ : ∀ᶠ i in l, AEStronglyMeasurable (φ i) (μ.restrict s))
    (hmg : IntegrableOn g s μ) (hcg : Tendsto g (𝓝[s] x₀) (𝓝 a)) :
    ∀ᶠ i in l, IntegrableOn (fun x => φ i x • g x) s μ := by
  obtain ⟨u, u_open, x₀u, ut, hu⟩ :
      ∃ u, IsOpen u ∧ x₀ ∈ u ∧ s ∩ u ⊆ t ∧ ∀ x ∈ u ∩ s, g x ∈ ball a 1 := by
    rcases mem_nhdsWithin.1 (Filter.inter_mem h'st (hcg (ball_mem_nhds _ zero_lt_one)))
      with ⟨u, u_open, x₀u, hu⟩
    refine ⟨u, u_open, x₀u, ?_, hu.trans inter_subset_right⟩
    rw [inter_comm]
    exact hu.trans inter_subset_left
  filter_upwards [tendstoUniformlyOn_iff.1 (hlφ u u_open x₀u) 1 zero_lt_one,
    hiφ, h'iφ] with i hi I h''i
  have A : IntegrableOn (fun x => φ i x • g x) (s \ u) μ := by
    refine Integrable.smul_of_top_right (hmg.mono sdiff_subset le_rfl) ?_
    apply memLp_top_of_bound (h''i.mono_set sdiff_subset) 1
    filter_upwards [self_mem_ae_restrict (hs.diff u_open.measurableSet)] with x hx
    simpa only [Pi.zero_apply, dist_zero_left] using (hi x hx).le
  have B : IntegrableOn (fun x => φ i x • g x) (s ∩ u) μ := by
    apply Integrable.smul_of_top_left
    · exact IntegrableOn.mono_set I ut
    · apply
        memLp_top_of_bound (hmg.mono_set inter_subset_left).aestronglyMeasurable (‖a‖ + 1)
      filter_upwards [self_mem_ae_restrict (hs.inter u_open.measurableSet)] with x hx
      rw [inter_comm] at hx
      exact (norm_lt_of_mem_ball (hu x hx)).le
  convert! A.union B
  simp only [sdiff_union_inter]

section Local

omit [BorelSpace α]

variable {m : ι → ℝ} {V : ι → E}

/-- A single integrable majorant on the whole set avoids assuming that the vector
integrals also exist on a neighborhood and its complement separately. -/
theorem tendsto_setIntegral_peak_smul_of_integrableOn_of_tendsto_aux
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hts : t ⊆ s) (h'ts : t ∈ 𝓝[s] x₀)
    (hnφ : ∀ᶠ i in l, ∀ x ∈ s, 0 ≤ φ i x)
    (hlφ : ∀ u : Set α, IsOpen u → x₀ ∈ u → TendstoUniformlyOn φ 0 l (s \ u))
    (hiφ : ∀ᶠ i in l, HasBochnerIntegral (φ i) (m i) (μ.restrict t))
    (hm : Tendsto m l (𝓝 1)) (hmg : IntegrableOn g s μ) (hcg : Tendsto g (𝓝[s] x₀) (𝓝 0))
    (hV : ∀ᶠ i in l, HasBochnerIntegral (fun x ↦ φ i x • g x) (V i) (μ.restrict s)) :
    Tendsto V l (𝓝 0) := by
  have hG := hasBochnerIntegral_integral (Integrable.bochnerIntegralExists hmg.norm)
  let B := integral _ _ (Integrable.bochnerIntegralExists hmg.norm)
  refine Metric.tendsto_nhds.mpr fun ε εpos ↦ ?_
  obtain ⟨δ, hδ, δpos⟩ : ∃ δ : ℝ, δ * B + δ * 2 < ε ∧ 0 < δ := by
    have A : Tendsto (fun δ ↦ δ * B + δ * 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
      simpa using (h.mul_const B).add (h.mul_const 2)
    exact (((tendsto_order.mp A).2 ε εpos).and self_mem_nhdsWithin).exists
  obtain ⟨u, u_open, x₀u, ut, hu⟩ :
      ∃ u, IsOpen u ∧ x₀ ∈ u ∧ s ∩ u ⊆ t ∧ ∀ x ∈ u ∩ s, g x ∈ ball 0 δ := by
    rcases mem_nhdsWithin.1 (Filter.inter_mem h'ts (hcg (ball_mem_nhds _ δpos)))
      with ⟨u, u_open, x₀u, hu⟩
    refine ⟨u, u_open, x₀u, ?_, hu.trans inter_subset_right⟩
    rw [inter_comm]
    exact hu.trans inter_subset_left
  filter_upwards [tendstoUniformlyOn_iff.mp (hlφ u u_open x₀u) δ δpos,
    (tendsto_order.mp hm).2 2 one_lt_two, hnφ, hiφ, hV] with i hi hm' hpos hI h
  have hI' : HasBochnerIntegral (t.indicator (φ i)) (m i) (μ.restrict s) := by
    apply HasBochnerIntegral.indicator _ ht
    rw [Measure.restrict_restrict ht, inter_eq_left.mpr hts]
    exact hI
  have hM := (hG.smul δ).add (hI'.smul δ)
  have hbound : ∀ᵐ x ∂μ.restrict s,
      ‖φ i x • g x‖ ≤ δ * ‖g x‖ + δ * t.indicator (φ i) x := by
    filter_upwards [ae_restrict_mem hs] with x hx
    have hp := hpos x hx
    rw [norm_smul, Real.norm_of_nonneg hp]
    by_cases hx' : x ∈ u
    · rw [indicator_of_mem (ut ⟨hx, hx'⟩), mul_comm]
      exact (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp (hu x ⟨hx', hx⟩)).le hp).trans
        (le_add_of_nonneg_left (mul_nonneg δpos.le (norm_nonneg _)))
    · have hsmall : φ i x ≤ δ := by
        simpa only [Pi.zero_apply, dist_zero_left, Real.norm_of_nonneg hp] using
          (hi x ⟨hx, hx'⟩).le
      have hn : 0 ≤ t.indicator (φ i) x := by by_cases h : x ∈ t <;> simp [h, hp]
      exact (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _)).trans
        (le_add_of_nonneg_right (mul_nonneg δpos.le hn))
  have he := norm_integral_le_of_norm_le hM.integrable hbound h.bochnerIntegralExists
  rw [h.integral_eq, hM.integral_eq] at he
  rw [dist_zero_right]
  exact he.trans_lt ((add_le_add_right (mul_le_mul_of_nonneg_left hm'.le δpos.le) (δ * B)
    ).trans_lt hδ)

/-- The mass of a nonnegative peak tends to one. Any eventual values of the weighted
integrals therefore converge to the limiting value of the function at the peak. -/
theorem tendsto_setIntegral_peak_smul_of_integrableOn_of_tendsto
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hts : t ⊆ s) (h'ts : t ∈ 𝓝[s] x₀)
    (h't : μ t ≠ ∞) (hnφ : ∀ᶠ i in l, ∀ x ∈ s, 0 ≤ φ i x)
    (hlφ : ∀ u : Set α, IsOpen u → x₀ ∈ u → TendstoUniformlyOn φ 0 l (s \ u))
    (hiφ : ∀ᶠ i in l, HasBochnerIntegral (φ i) (m i) (μ.restrict t))
    (hm : Tendsto m l (𝓝 1)) (hmg : IntegrableOn g s μ) (hcg : Tendsto g (𝓝[s] x₀) (𝓝 a))
    (hV : ∀ᶠ i in l, HasBochnerIntegral (fun x ↦ φ i x • g x) (V i) (μ.restrict s)) :
    Tendsto V l (𝓝 a) := by
  let h := g - t.indicator (fun _ ↦ a)
  have hi : IntegrableOn h s μ := by
    apply hmg.sub
    simp only [integrableOn_indicator_iff ht, integrableOn_const_iff (C := a)]
    exact Or.inr ((measure_mono inter_subset_left).trans_lt h't.lt_top)
  have hc : Tendsto h (𝓝[s] x₀) (𝓝 0) := by
    rw [← sub_self a]
    apply Tendsto.sub hcg
    exact tendsto_const_nhds.congr' (Filter.mem_of_superset h'ts
      fun x hx ↦ (indicator_of_mem hx _).symm)
  have hsub : ∀ᶠ i in l, HasBochnerIntegral (fun x ↦ φ i x • h x)
      (V i - m i • a) (μ.restrict s) := by
    filter_upwards [hiφ, hV] with i hi hVi
    have hI : HasBochnerIntegral (t.indicator (φ i)) (m i) (μ.restrict s) := by
      apply HasBochnerIntegral.indicator _ ht
      rw [Measure.restrict_restrict ht, inter_eq_left.mpr hts]
      exact hi
    refine (hVi.sub (hI.continuousLinearMap (ContinuousLinearMap.toSpanSingleton ℝ a))).congr ?_
    exact ae_of_all _ fun x ↦ by by_cases hx : x ∈ t <;> simp [h, hx, smul_sub]
  have he := tendsto_setIntegral_peak_smul_of_integrableOn_of_tendsto_aux
    hs ht hts h'ts hnφ hlφ hiφ hm hi hc hsub
  simpa using he.add (hm.smul (tendsto_const_nhds (x := a)))

theorem tendsto_integral_peak_smul_of_integrable_of_tendsto
    (ht : MeasurableSet t) (h'ts : t ∈ 𝓝 x₀)
    (h't : μ t ≠ ∞) (hnφ : ∀ᶠ i in l, ∀ x, 0 ≤ φ i x)
    (hlφ : ∀ u : Set α, IsOpen u → x₀ ∈ u → TendstoUniformlyOn φ 0 l uᶜ)
    (hiφ : ∀ᶠ i in l, HasBochnerIntegral (φ i) (m i) (μ.restrict t))
    (hm : Tendsto m l (𝓝 1)) (hmg : Integrable g μ) (hcg : Tendsto g (𝓝 x₀) (𝓝 a))
    (hV : ∀ᶠ i in l, HasBochnerIntegral (fun x ↦ φ i x • g x) (V i) μ) :
    Tendsto V l (𝓝 a) :=
  tendsto_setIntegral_peak_smul_of_integrableOn_of_tendsto MeasurableSet.univ ht (subset_univ _)
    (x₀ := x₀) (by simpa [nhdsWithin_univ]) h't (by simpa)
    (by simpa [← compl_eq_univ_sdiff] using hlφ) hiφ hm (by simpa)
    (by simpa [nhdsWithin_univ]) (by simpa)

end Local

lemma setIntegral_pow_pos_of_measure_nhdsWithin_pos
    [MetrizableSpace α] [IsLocallyFiniteMeasure μ] (hs : IsCompact s)
    (hμ : ∀ u, IsOpen u → x₀ ∈ u → 0 < μ (u ∩ s)) {c : α → ℝ} (hc : ContinuousOn c s)
    (hnc : ∀ x ∈ s, 0 ≤ c x) (hnc₀ : 0 < c x₀) (h₀ : x₀ ∈ s) (n : ℕ) :
    0 < integral (μ.restrict s) (fun x ↦ c x ^ n)
      ((hc.pow n).integrableOn_compact hs).bochnerIntegralExists := by
  have hnonneg : 0 ≤ᵐ[μ.restrict s] fun x : α ↦ c x ^ n := by
    filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
    exact pow_nonneg (hnc x hx) n
  refine (setIntegral_pos_iff_support_of_nonneg_ae hnonneg
    ((hc.pow n).integrableOn_compact hs)).2 ?_
  obtain ⟨u, hu, hx, hpos⟩ : ∃ u : Set α, IsOpen u ∧ x₀ ∈ u ∧ u ∩ s ⊆ c ⁻¹' Ioi 0 :=
    continuousOn_iff.1 hc x₀ h₀ (Ioi (0 : ℝ)) isOpen_Ioi hnc₀
  refine (hμ u hu hx).trans_le (measure_mono fun x hx ↦ ?_)
  exact ⟨(pow_pos (hpos hx) n).ne', hx.2⟩

omit [BorelSpace α] in
/-- Positive mass on nonempty opens gives positive mass on intersections of open neighborhoods
with a set whenever the point is in the closure of its interior. -/
lemma measure_inter_pos_of_mem_closure_interior [IsOpenPosMeasure μ]
    {u : Set α} (h₀ : x₀ ∈ closure (interior s)) (hu : IsOpen u) (hx : x₀ ∈ u) :
    0 < μ (u ∩ s) := by
  refine ((hu.inter isOpen_interior).measure_pos μ (mem_closure_iff.1 h₀ u hu hx)).trans_le
    (measure_mono (inter_subset_inter_right _ interior_subset))

/-- A point in the closure of the interior of a compact set gives a positive powered integral
when the function is nonnegative and is positive at that point. -/
lemma setIntegral_pow_pos_of_mem_closure_interior
    [MetrizableSpace α] [IsLocallyFiniteMeasure μ] [IsOpenPosMeasure μ] (hs : IsCompact s)
    {c : α → ℝ} (hc : ContinuousOn c s) (hnc : ∀ x ∈ s, 0 ≤ c x) (hnc₀ : 0 < c x₀)
    (h₀ : x₀ ∈ closure (interior s)) (n : ℕ) : 0 < integral (μ.restrict s) (fun x ↦ c x ^ n)
      ((hc.pow n).integrableOn_compact hs).bochnerIntegralExists :=
  setIntegral_pow_pos_of_measure_nhdsWithin_pos hs
    (fun _ hu hx ↦ measure_inter_pos_of_mem_closure_interior h₀ hu hx) hc hnc hnc₀
    (closure_minimal interior_subset hs.isClosed h₀) n

/-- If a continuous function `c` realizes its maximum at a unique point `x₀` in a compact set `s`,
then the sequence of functions `(c x) ^ n / ∫ (c x) ^ n` is a sequence of peak functions
concentrating around `x₀`. Therefore, `∫ (c x) ^ n * g / ∫ (c x) ^ n` converges to `g x₀` if `g` is
integrable on `s` and continuous at `x₀`.

Version assuming that `μ` gives positive mass to all neighborhoods of `x₀` within `s`.
For a less precise but more usable version, see
`tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn`.
-/
theorem tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_measure_nhdsWithin_pos
    [MetrizableSpace α] [IsLocallyFiniteMeasure μ] (hs : IsCompact s)
    (hμ : ∀ u, IsOpen u → x₀ ∈ u → 0 < μ (u ∩ s)) {c : α → ℝ} (hc : ContinuousOn c s)
    (h'c : ∀ y ∈ s, y ≠ x₀ → c y < c x₀) (hnc : ∀ x ∈ s, 0 ≤ c x) (hnc₀ : 0 < c x₀) (h₀ : x₀ ∈ s)
    (hmg : IntegrableOn g s μ) (hcg : ContinuousWithinAt g s x₀)
    {V : ℕ → E} (hV : ∀ᶠ n in atTop,
      HasBochnerIntegral (fun x ↦ c x ^ n • g x) (V n) (μ.restrict s)) :
    Tendsto (fun n : ℕ ↦ Checked.inv (integral (μ.restrict s) (fun x ↦ c x ^ n)
      ((hc.pow n).integrableOn_compact hs).bochnerIntegralExists)
      (setIntegral_pow_pos_of_measure_nhdsWithin_pos hs hμ hc hnc hnc₀ h₀ n).ne'.isUnit •
      V n)
      atTop (𝓝 (g x₀)) := by
  /- We apply the general result
    `tendsto_setIntegral_peak_smul_of_integrableOn_of_continuousWithinAt` to the sequence of
    peak functions `φₙ = (c x) ^ n / ∫ (c x) ^ n`. The only nontrivial bit is to check that this
    sequence converges uniformly to zero on any set `s \ u` away from `x₀`. By compactness, the
    function `c` is bounded by `t < c x₀` there. Consider `t' ∈ (t, c x₀)`, and a neighborhood `v`
    of `x₀` where `c x ≥ t'`, by continuity. Then `∫ (c x) ^ n` is bounded below by `t' ^ n μ v`.
    It follows that, on `s \ u`, then `φₙ x ≤ t ^ n / (t' ^ n μ v)`,
    which tends (exponentially fast) to zero with `n`. -/
  have P := setIntegral_pow_pos_of_measure_nhdsWithin_pos hs hμ hc hnc hnc₀ h₀
  have I : ∀ n : ℕ, IntegrableOn (fun x ↦ c x ^ n) s μ :=
    fun n ↦ (hc.pow n).integrableOn_compact hs
  let W := fun n ↦ integral (μ.restrict s) (fun x ↦ c x ^ n) (I n).bochnerIntegralExists
  let φ (n : ℕ) (x : α) := Checked.inv (W n) (P n).ne'.isUnit * c x ^ n
  have hnφ (n : ℕ) (x : α) (hx : x ∈ s) : 0 ≤ φ n x :=
    mul_nonneg (inv_nonneg.2 (P n).le) (pow_nonneg (hnc x hx) _)
  have J : ∀ n : ℕ, 0 ≤ᵐ[μ.restrict s] fun x : α ↦ c x ^ n := by
    intro n
    filter_upwards [ae_restrict_mem hs.measurableSet] with x hx
    exact pow_nonneg (hnc x hx) n
  have hiφ (n : ℕ) : HasBochnerIntegral (φ n) 1 (μ.restrict s) := by
    have hu := (P n).ne'.isUnit
    have h := (hasBochnerIntegral_integral (I n).bochnerIntegralExists).smul
      (Checked.inv (W n) hu)
    change HasBochnerIntegral (φ n) (Checked.inv (W n) hu * W n) (μ.restrict s) at h
    rwa [inv_mul_cancel₀] at h
  have A : ∀ u : Set α, IsOpen u → x₀ ∈ u → TendstoUniformlyOn φ 0 atTop (s \ u) := by
    intro u u_open x₀u
    obtain ⟨t, t_pos, tx₀, ht⟩ : ∃ t, 0 ≤ t ∧ t < c x₀ ∧ ∀ x ∈ s \ u, c x ≤ t := by
      rcases eq_empty_or_nonempty (s \ u) with (h | h)
      · exact
          ⟨0, le_rfl, hnc₀, by simp only [h, mem_empty_iff_false, IsEmpty.forall_iff, imp_true_iff]⟩
      obtain ⟨x, hx, h'x⟩ : ∃ x ∈ s \ u, ∀ y ∈ s \ u, c y ≤ c x :=
        IsCompact.exists_isMaxOn (hs.diff u_open) h (hc.mono sdiff_subset)
      refine ⟨c x, hnc x hx.1, h'c x hx.1 ?_, h'x⟩
      rintro rfl
      exact hx.2 x₀u
    obtain ⟨t', tt', t'x₀⟩ : ∃ t', t < t' ∧ t' < c x₀ := exists_between tx₀
    have t'_pos : 0 < t' := t_pos.trans_lt tt'
    obtain ⟨v, v_open, x₀_v, hv⟩ : ∃ v : Set α, IsOpen v ∧ x₀ ∈ v ∧ v ∩ s ⊆ c ⁻¹' Ioi t' :=
      _root_.continuousOn_iff.1 hc x₀ h₀ (Ioi t') isOpen_Ioi t'x₀
    have hvol : 0 < μ.real (v ∩ s) := ENNReal.toReal_pos (hμ v v_open x₀_v).ne'
      ((measure_mono inter_subset_right).trans_lt hs.measure_lt_top).ne
    have M : ∀ n, ∀ x ∈ s \ u, φ n x ≤ (μ.real (v ∩ s))⁻¹ * (t / t') ^ n := by
      intro n x hx
      have B : t' ^ n * μ.real (v ∩ s) ≤ W n := by
        have hm : MeasurableSet (v ∩ s) := v_open.measurableSet.inter hs.measurableSet
        have : IsFiniteMeasure (μ.restrict (v ∩ s)) :=
          isFiniteMeasure_restrict.mpr ((measure_mono inter_subset_right).trans_lt
            hs.measure_lt_top).ne
        have hlo := hasBochnerIntegral_const (μ := μ.restrict (v ∩ s)) (t' ^ n)
        rw [measureReal_restrict_apply_univ, smul_eq_mul, mul_comm] at hlo
        have hi := ((I n).mono_set (s := v ∩ s) inter_subset_right).bochnerIntegralExists
        refine (hlo.mono (hasBochnerIntegral_integral hi) ?_).trans
          (setIntegral_mono_set (I n).bochnerIntegralExists (J n)
            (Eventually.of_forall inter_subset_right) hi)
        exact (ae_restrict_mem hm).mono fun x hx ↦ pow_le_pow_left₀ t'_pos.le (hv hx).le _
      have hden : 0 < t' ^ n * μ.real (v ∩ s) := mul_pos (pow_pos t'_pos n) hvol
      calc
        φ n x ≤ (t' ^ n * μ.real (v ∩ s))⁻¹ * t ^ n := by
          exact mul_le_mul ((inv_le_inv₀ (P n) hden).mpr B)
            (pow_le_pow_left₀ (hnc x hx.1) (ht x hx) _) (pow_nonneg (hnc x hx.1) _)
            (inv_nonneg.2 hden.le)
        _ = (μ.real (v ∩ s))⁻¹ * (t / t') ^ n := by
          rw [mul_inv_rev₀, div_pow₀, div_eq_mul_inv₀]
          ring
    have N :
      Tendsto (fun n => (μ.real (v ∩ s))⁻¹ * (t / t') ^ n) atTop
        (𝓝 ((μ.real (v ∩ s))⁻¹ * 0)) := by
      apply Tendsto.mul tendsto_const_nhds _
      apply tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg t_pos t'_pos.le)
      exact (div_lt_one t'_pos).2 tt'
    rw [mul_zero] at N
    refine tendstoUniformlyOn_iff.2 fun ε εpos => ?_
    filter_upwards [(tendsto_order.1 N).2 ε εpos] with n hn x hx
    simp only [Pi.zero_apply, dist_zero_left, Real.norm_of_nonneg (hnφ n x hx.1)]
    exact (M n x hx).trans_lt hn
  refine tendsto_setIntegral_peak_smul_of_integrableOn_of_tendsto hs.measurableSet
    hs.measurableSet Subset.rfl self_mem_nhdsWithin hs.measure_lt_top.ne
    (Eventually.of_forall hnφ) A (Eventually.of_forall hiφ) tendsto_const_nhds hmg hcg ?_
  filter_upwards [hV] with n hn
  simpa only [φ, mul_smul, Pi.smul_def, W] using!
    hn.smul (Checked.inv (W n) (P n).ne'.isUnit)

theorem tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_integrableOn
    [MetrizableSpace α] [IsLocallyFiniteMeasure μ] [IsOpenPosMeasure μ] (hs : IsCompact s)
    {c : α → ℝ} (hc : ContinuousOn c s) (h'c : ∀ y ∈ s, y ≠ x₀ → c y < c x₀)
    (hnc : ∀ x ∈ s, 0 ≤ c x) (hnc₀ : 0 < c x₀) (h₀ : x₀ ∈ closure (interior s))
    (hmg : IntegrableOn g s μ) (hcg : ContinuousWithinAt g s x₀)
    {V : ℕ → E} (hV : ∀ᶠ n in atTop,
      HasBochnerIntegral (fun x ↦ c x ^ n • g x) (V n) (μ.restrict s)) :
    Tendsto (fun n : ℕ ↦ Checked.inv (integral (μ.restrict s) (fun x ↦ c x ^ n)
      ((hc.pow n).integrableOn_compact hs).bochnerIntegralExists)
      (setIntegral_pow_pos_of_mem_closure_interior hs hc hnc hnc₀ h₀ n).ne'.isUnit •
      V n) atTop
      (𝓝 (g x₀)) := by
  exact tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_measure_nhdsWithin_pos hs
    (fun _ hu hx ↦ measure_inter_pos_of_mem_closure_interior h₀ hu hx) hc h'c hnc hnc₀
    (closure_minimal interior_subset hs.isClosed h₀) hmg hcg hV

/-- If a continuous function `c` realizes its maximum at a unique point `x₀` in a compact set `s`,
then the sequence of functions `(c x) ^ n / ∫ (c x) ^ n` is a sequence of peak functions
concentrating around `x₀`. Therefore, `∫ (c x) ^ n * g / ∫ (c x) ^ n` converges to `g x₀` if `g` is
continuous on `s`. -/
theorem tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn
    [MetrizableSpace α] [IsLocallyFiniteMeasure μ] [IsOpenPosMeasure μ] (hs : IsCompact s)
    {c : α → ℝ} (hc : ContinuousOn c s) (h'c : ∀ y ∈ s, y ≠ x₀ → c y < c x₀)
    (hnc : ∀ x ∈ s, 0 ≤ c x) (hnc₀ : 0 < c x₀) (h₀ : x₀ ∈ closure (interior s))
    (hmg : ContinuousOn g s)
    {V : ℕ → E} (hV : ∀ᶠ n in atTop,
      HasBochnerIntegral (fun x ↦ c x ^ n • g x) (V n) (μ.restrict s)) :
    Tendsto (fun n : ℕ ↦ Checked.inv (integral (μ.restrict s) (fun x ↦ c x ^ n)
      ((hc.pow n).integrableOn_compact hs).bochnerIntegralExists)
      (setIntegral_pow_pos_of_mem_closure_interior hs hc hnc hnc₀ h₀ n).ne'.isUnit •
      V n) atTop (𝓝 (g x₀)) :=
  have hx : x₀ ∈ s := closure_minimal interior_subset hs.isClosed h₀
  tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_integrableOn hs hc h'c hnc hnc₀ h₀
    (hmg.integrableOn_compact hs) (hmg x₀ hx) hV

/-!
### Peak functions of the form `x ↦ c ^ dim * φ (c x)`
-/

open Module Bornology
open scoped Pointwise

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [SigmaAlgebra F] [BorelSpace F] {μ : Measure F} [IsAddHaarMeasure μ]

/-- Consider a nonnegative function `φ` with integral one, decaying quickly enough at infinity.
Then suitable renormalizations of `φ` form a sequence of peak functions around the origin:
`∫ (c ^ d * φ (c • x)) • g x` converges to `g 0` as `c → ∞` if `g` is continuous at `0`
and integrable. -/
theorem tendsto_integral_comp_smul_smul_of_integrable
    {φ : F → ℝ} (hφ : ∀ x, 0 ≤ φ x) (h'φ : HasBochnerIntegral φ 1 μ)
    (h : Tendsto (fun x ↦ ‖x‖ ^ finrank ℝ F * φ x) (cobounded F) (𝓝 0))
    {g : F → E} (hg : Integrable g μ) (h'g : ContinuousAt g 0)
    {V : ℝ → E} (hV : ∀ᶠ c in atTop, HasBochnerIntegral
      (fun x ↦ (c ^ finrank ℝ F * φ (c • x)) • g x) (V c) μ) :
    Tendsto V atTop (𝓝 (g 0)) := by
  let m := fun c : ℝ ↦ integral (μ.restrict (closedBall 0 c)) φ
    h'φ.integrable.integrableOn.bochnerIntegralExists
  have hm : Tendsto m atTop (𝓝 1) :=
    (aecover_closedBall tendsto_id).integral_tendsto_of_countably_generated h'φ
      (Eventually.of_forall fun _ ↦ hasBochnerIntegral_integral _)
  refine tendsto_integral_peak_smul_of_integrable_of_tendsto
    (φ := fun c x ↦ c ^ finrank ℝ F * φ (c • x)) (t := closedBall 0 1) (x₀ := 0)
    isClosed_closedBall.measurableSet (closedBall_mem_nhds _ zero_lt_one)
    (isCompact_closedBall 0 1).measure_ne_top ?_ ?_ ?_ hm hg h'g hV
  · filter_upwards [Ici_mem_atTop 0] with c (hc : 0 ≤ c) x using mul_nonneg (by positivity) (hφ _)
  · intro u u_open hu
    apply tendstoUniformlyOn_iff.2 (fun ε εpos ↦ ?_)
    obtain ⟨δ, δpos, h'u⟩ : ∃ δ > 0, ball 0 δ ⊆ u := Metric.isOpen_iff.1 u_open _ hu
    obtain ⟨M, Mpos, hM⟩ : ∃ M > 0, ∀ ⦃x : F⦄, x ∈ (closedBall 0 M)ᶜ →
        ‖x‖ ^ finrank ℝ F * φ x < δ ^ finrank ℝ F * ε := by
      rcases (hasBasis_cobounded_compl_closedBall (0 : F)).eventually_iff.1
        ((tendsto_order.1 h).2 (δ ^ finrank ℝ F * ε) (by positivity)) with ⟨M, -, hM⟩
      refine ⟨max M 1, zero_lt_one.trans_le (le_max_right _ _), fun x hx ↦ hM ?_⟩
      simp only [mem_compl_iff, mem_closedBall, dist_zero_right, le_max_iff, not_or, not_le] at hx
      simpa using hx.1
    filter_upwards [Ioi_mem_atTop (M / δ)] with c (hc : M / δ < c) x hx
    have cpos : 0 < c := lt_trans (by positivity) hc
    suffices c ^ finrank ℝ F * φ (c • x) < ε by simpa [abs_of_nonneg (hφ _), abs_of_nonneg cpos.le]
    have hδx : δ ≤ ‖x‖ := by
      have : x ∈ (ball 0 δ)ᶜ := fun h ↦ hx (h'u h)
      simpa only [mem_compl_iff, mem_ball, dist_zero_right, not_lt]
    suffices δ ^ finrank ℝ F * (c ^ finrank ℝ F * φ (c • x)) < δ ^ finrank ℝ F * ε by
      rwa [mul_lt_mul_iff_of_pos_left (by positivity)] at this
    calc
      δ ^ finrank ℝ F * (c ^ finrank ℝ F * φ (c • x))
      _ ≤ ‖x‖ ^ finrank ℝ F * (c ^ finrank ℝ F * φ (c • x)) := by
        gcongr; exact mul_nonneg (by positivity) (hφ _)
      _ = ‖c • x‖ ^ finrank ℝ F * φ (c • x) := by
        simp [norm_smul, abs_of_pos cpos, mul_pow]; ring
      _ < δ ^ finrank ℝ F * ε := by
        apply hM
        rw [div_lt_iff₀ δpos] at hc
        simp only [mem_compl_iff, mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg cpos.le, not_le]
        exact hc.trans_le (by gcongr)
  · filter_upwards [Ioi_mem_atTop 0] with c (hc : 0 < c)
    have hp : 0 < c ^ finrank ℝ F := by positivity
    have A : MeasurableEmbedding (fun x : F ↦ c • x) :=
      (Homeomorph.smul (Units.mk0 c hc.ne')).isClosedEmbedding.measurableEmbedding
    have hC : HasBochnerIntegral φ (m c) (μ.restrict ((fun x : F ↦ c • x) '' closedBall 0 1)) := by
      change HasBochnerIntegral φ (m c) (μ.restrict (c • closedBall 0 1))
      rw [_root_.smul_closedBall _ _ zero_le_one]
      simpa only [smul_zero, Real.norm_eq_abs, abs_of_pos hc, mul_one] using!
        (show HasBochnerIntegral φ (m c) (μ.restrict (closedBall 0 c)) from
          hasBochnerIntegral_integral _)
    have hD := hC.smul_measure
      (c := ENNReal.ofReal |(c ^ finrank ℝ F)⁻¹|) ENNReal.ofReal_ne_top
    rw [← Measure.restrict_smul, ← map_addHaar_smul μ hc.ne', A.restrict_map,
      preimage_image_eq _ A.injective, ENNReal.toReal_ofReal (abs_nonneg _),
      abs_of_pos (inv_pos.mpr hp)] at hD
    have hscaled := (A.hasBochnerIntegral_map_iff.mp hD).smul (c ^ finrank ℝ F)
    rw [smul_inv_smul₀] at hscaled
    exact hscaled

/-- The same estimate after translating the peak to an arbitrary point. -/
theorem tendsto_integral_comp_smul_smul_of_integrable'
    {φ : F → ℝ} (hφ : ∀ x, 0 ≤ φ x) (h'φ : HasBochnerIntegral φ 1 μ)
    (h : Tendsto (fun x ↦ ‖x‖ ^ finrank ℝ F * φ x) (cobounded F) (𝓝 0))
    {g : F → E} {x₀ : F} (hg : Integrable g μ) (h'g : ContinuousAt g x₀)
    {V : ℝ → E} (hV : ∀ᶠ c in atTop, HasBochnerIntegral
      (fun x ↦ (c ^ finrank ℝ F * φ (c • (x₀ - x))) • g x) (V c) μ) :
    Tendsto V atTop (𝓝 (g x₀)) := by
  let f := fun x ↦ g (x₀ - x)
  have hi : Integrable f μ := by
    simpa [f, sub_eq_add_neg] using (hg.comp_add_left x₀).comp_neg
  have hc : ContinuousAt f 0 := by
    have hs : ContinuousAt g (x₀ - 0) := by simpa using h'g
    exact hs.comp (by fun_prop)
  have hV' : ∀ᶠ c in atTop, HasBochnerIntegral
      (fun x ↦ (c ^ finrank ℝ F * φ (c • x)) • f x) (V c) μ := by
    filter_upwards [hV] with c hc
    simpa only [Function.comp_def, sub_sub_cancel, f] using!
      hc.comp_measurePreserving (measurePreserving_sub_left μ x₀)
  simpa only [f, sub_zero] using!
    tendsto_integral_comp_smul_smul_of_integrable hφ h'φ h hi hc hV'
