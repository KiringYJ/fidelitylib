/-
Copyright (c) 2019 Zhouhang Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhouhang Zhou, Yury Kudryashov, Patrick Massot, Louis (Yiyang) Liu, Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Continuity
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.IsUniformGroup.Order

/-!
# Dominated convergence for target-valued integrals

For a nontrivial countably generated filter, dominated convergence gives convergence of
specified target values exactly when the limiting integral has that value in the target.
Only eventual values are needed. The series and oriented interval versions likewise work
in incomplete spaces.

The primitive and parameter theorems take the integral relation on the set or neighborhood
where continuity is asserted. In particular the integral on a whole interval alone supplies
no values on its subintervals.
-/

public section

open MeasureTheory Metric Set Filter TopologicalSpace ENNReal
open scoped Topology Interval

namespace MeasureTheory

variable {α E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m : SigmaAlgebra α} {μ : Measure α} {f : α → E} {F : ι → α → E}
  {v : E} {V : ι → E} {l : Filter ι}

/-- A dominated family with eventually specified integrals converges to a given vector
precisely when that vector is the integral of the limiting function. -/
theorem hasBochnerIntegral_iff_tendsto_filter_of_dominated_convergence [l.IsCountablyGenerated]
    [l.NeBot] (bound : α → ℝ) (hF : ∀ᶠ i in l, HasBochnerIntegral (F i) (V i) μ)
    (hb : Integrable bound μ) (hbound : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖F i x‖ ≤ bound x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ F i x) l (𝓝 (f x))) :
    HasBochnerIntegral f v μ ↔ Tendsto V l (𝓝 v) := by
  refine ⟨fun h ↦ h.tendsto_of_dominated_convergence hF hb hbound hlim, fun h ↦ ?_⟩
  obtain ⟨u, hu⟩ := Filter.exists_seq_tendsto l
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hu.eventually (hF.and hbound))
  have hu' : Tendsto (fun i ↦ u (i + n)) atTop l := by rwa [tendsto_add_atTop_iff_nat]
  refine (hasBochnerIntegral_iff_tendsto_of_dominated_convergence
    (fs := fun i ↦ F (u (i + n))) (vs := fun i ↦ V (u (i + n)))
    (fun i ↦ (hn _ (Nat.le_add_left n i)).1) hb
    (fun i ↦ (hn _ (Nat.le_add_left n i)).2) ?_).mpr (h.comp hu')
  exact hlim.mono fun _ hx ↦ hx.comp hu'

theorem tendsto_integral_filter_of_dominated_convergence [l.IsCountablyGenerated]
    (bound : α → ℝ) (hF : ∀ᶠ i in l, HasBochnerIntegral (F i) (V i) μ)
    (hbound : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖F i x‖ ≤ bound x) (hb : Integrable bound μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ F i x) l (𝓝 (f x))) (hf : HasBochnerIntegral f v μ) :
    Tendsto V l (𝓝 v) :=
  hf.tendsto_of_dominated_convergence hF hb hbound hlim

theorem tendsto_integral_of_dominated_convergence {F : ℕ → α → E} (bound : α → ℝ)
    (hF : ∀ n, BochnerIntegralExists (F n) μ) (hb : Integrable bound μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ bound x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x))) (hf : BochnerIntegralExists f μ) :
    Tendsto (fun n ↦ integral μ (F n) (hF n)) atTop (𝓝 (integral μ f hf)) :=
  (hasBochnerIntegral_integral hf).tendsto_of_dominated_convergence
    (Eventually.of_forall fun i ↦ hasBochnerIntegral_integral (hF i)) hb
    (Eventually.of_forall hbound) hlim

theorem tendsto_integral_filter_of_norm_le_const [l.IsCountablyGenerated] [IsFiniteMeasure μ]
    (hF : ∀ᶠ i in l, HasBochnerIntegral (F i) (V i) μ)
    (hbound : ∃ C, ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖F i x‖ ≤ C)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ F i x) l (𝓝 (f x))) (hf : HasBochnerIntegral f v μ) :
    Tendsto V l (𝓝 v) := by
  obtain ⟨C, hC⟩ := hbound
  exact hf.tendsto_of_dominated_convergence hF (integrable_const C) hC hlim

section Series

variable [Countable ι]

/-- A sum of dominating functions controls the finite partial sums. This gives both
directions of the target-valued sum criterion. -/
theorem hasBochnerIntegral_iff_hasSum_of_dominated_convergence (bound : ι → α → ℝ)
    (hF : ∀ i, HasBochnerIntegral (F i) (V i) μ)
    (hbound : ∀ i, ∀ᵐ x ∂μ, ‖F i x‖ ≤ bound i x)
    {b : α → ℝ} (hsum : ∀ᵐ x ∂μ, HasSum (fun i ↦ bound i x) (b x)) (hb : Integrable b μ)
    (hlim : ∀ᵐ x ∂μ, HasSum (fun i ↦ F i x) (f x)) :
    HasBochnerIntegral f v μ ↔ HasSum V v := by
  rw [HasSum, SummationFilter.unconditional_filter]
  refine hasBochnerIntegral_iff_tendsto_filter_of_dominated_convergence
    (F := fun s : Finset ι ↦ ∑ i ∈ s, F i) b
    (Eventually.of_forall fun _ ↦ HasBochnerIntegral.sum fun i _ ↦ hF i) hb ?_ ?_
  · filter_upwards with s
    filter_upwards [ae_all_iff.mpr hbound, hsum] with x hx h
    rw [Finset.sum_apply]
    exact (norm_sum_le_of_le _ fun i _ ↦ hx i).trans
      (sum_le_hasSum _ (fun i _ ↦ (norm_nonneg _).trans (hx i)) h)
  · simpa only [Finset.sum_apply, HasSum, SummationFilter.unconditional_filter] using hlim

theorem hasSum_integral_of_dominated_convergence (bound : ι → α → ℝ)
    (hF : ∀ i, HasBochnerIntegral (F i) (V i) μ)
    (hbound : ∀ i, ∀ᵐ x ∂μ, ‖F i x‖ ≤ bound i x)
    {b : α → ℝ} (hsum : ∀ᵐ x ∂μ, HasSum (fun i ↦ bound i x) (b x)) (hb : Integrable b μ)
    (hlim : ∀ᵐ x ∂μ, HasSum (fun i ↦ F i x) (f x)) (hf : HasBochnerIntegral f v μ) :
    HasSum V v :=
  (hasBochnerIntegral_iff_hasSum_of_dominated_convergence bound hF hbound hsum hb hlim).mp hf

theorem hasBochnerIntegral_iff_hasSum_of_lintegral_norm
    (hF : ∀ i, HasBochnerIntegral (F i) (V i) μ)
    (hfin : ∑' i, ∫⁻ x, ‖F i x‖ₑ ∂μ ≠ ∞)
    (hlim : ∀ᵐ x ∂μ, HasSum (fun i ↦ F i x) (f x)) :
    HasBochnerIntegral f v μ ↔ HasSum V v := by
  have hm i : AEMeasurable (‖F i ·‖ₑ) μ := (hF i).integrable.aestronglyMeasurable.enorm
  rw [← lintegral_tsum hm] at hfin
  have hs := AEMeasurable.tsum (L := .unconditional ι) hm
  refine hasBochnerIntegral_iff_hasSum_of_dominated_convergence
    (fun i x ↦ ‖F i x‖) hF (fun _ ↦ ae_of_all _ fun _ ↦ le_rfl)
    ?_ (integrable_toReal_of_lintegral_ne_top hs hfin) hlim
  filter_upwards [ae_lt_top' hs hfin] with x hx
  simpa using ENNReal.hasSum_toReal hx.ne

theorem hasSum_integral (hF : ∀ i, HasBochnerIntegral (F i) (V i) μ)
    (hfin : ∑' i, ∫⁻ x, ‖F i x‖ₑ ∂μ ≠ ∞) (hlim : ∀ᵐ x ∂μ, HasSum (fun i ↦ F i x) (f x))
    (hf : HasBochnerIntegral f v μ) : HasSum V v :=
  (hasBochnerIntegral_iff_hasSum_of_lintegral_norm hF hfin hlim).mp hf

lemma hasSum_integral_of_summable_integral_norm (hF : ∀ i, BochnerIntegralExists (F i) μ)
    (hs : Summable fun i ↦ integral μ (fun x ↦ ‖F i x‖)
      (hF i).integrable.norm.bochnerIntegralExists)
    (hlim : ∀ᵐ x ∂μ, HasSum (fun i ↦ F i x) (f x)) (hf : BochnerIntegralExists f μ) :
    HasSum (fun i ↦ integral μ (F i) (hF i)) (integral μ f hf) := by
  refine hasSum_integral (fun i ↦ hasBochnerIntegral_integral (hF i)) ?_ hlim
    (hasBochnerIntegral_integral hf)
  have e (i : ι) : (∫⁻ x, ‖F i x‖ₑ ∂μ) =
      ‖integral μ (fun x ↦ ‖F i x‖) (hF i).integrable.norm.bochnerIntegralExists‖ₑ := by
    rw [← ofReal_norm, Real.norm_of_nonneg
      (integral_nonneg (fun _ ↦ norm_nonneg _) (hF i).integrable.norm.bochnerIntegralExists)]
    exact (ofReal_integral_norm_eq_lintegral_enorm (hF i).integrable).symm
  refine ne_of_eq_of_ne (tsum_congr (hg := ENNReal.summable.hasUniqueSum) e) ?_
  exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 hs.abs)

lemma integral_tsum_of_summable_integral_norm (hF : ∀ i, BochnerIntegralExists (F i) μ)
    (hs : Summable fun i ↦ integral μ (fun x ↦ ‖F i x‖)
      (hF i).integrable.norm.bochnerIntegralExists)
    (hlim : ∀ᵐ x ∂μ, HasSum (fun i ↦ F i x) (f x)) (hf : BochnerIntegralExists f μ) :
    tsum (fun i ↦ integral μ (F i) (hF i))
      (h := (hasSum_integral_of_summable_integral_norm hF hs hlim hf).hasUniqueSum) =
        integral μ f hf :=
  (hasSum_integral_of_summable_integral_norm hF hs hlim hf).tsum_eq

end Series

theorem _root_.Antitone.tendsto_setIntegral {s : ℕ → Set α} {z : ℕ → E}
    (hm : ∀ i, MeasurableSet (s i)) (ha : Antitone s)
    (hi : ∀ᶠ i in atTop, HasBochnerIntegral f (z i) (μ.restrict (s i)))
    (h : HasBochnerIntegral f v (μ.restrict (⋂ i, s i))) : Tendsto z atTop (𝓝 v) :=
  tendsto_setIntegral_of_antitone hm ha h hi

end MeasureTheory

namespace intervalIntegral

section DCT

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : ℝ} {f : ℝ → E} {μ : Measure ℝ} {v : E} {F : ι → ℝ → E} {V : ι → E}

/-- The orientation sign is fixed throughout a dominated family of interval integrals. -/
theorem tendsto_integral_filter_of_dominated_convergence {l : Filter ι}
    [l.IsCountablyGenerated] (bound : ℝ → ℝ)
    (hF : ∀ᶠ i in l, HasIntervalIntegral (F i) (V i) μ a b)
    (hbound : ∀ᶠ i in l, ∀ᵐ x ∂μ.restrict (Ι a b), ‖F i x‖ ≤ bound x)
    (hb : IntervalIntegrable bound μ a b)
    (hlim : ∀ᵐ x ∂μ.restrict (Ι a b), Tendsto (fun i ↦ F i x) l (𝓝 (f x)))
    (hf : HasIntervalIntegral f v μ a b) : Tendsto V l (𝓝 v) := by
  unfold HasIntervalIntegral at hf hF
  by_cases hab : a ≤ b
  · simp only [hab, ite_true] at hF hf
    exact hf.tendsto_of_dominated_convergence hF hb.def' hbound hlim
  · simp only [hab, ite_false] at hF hf
    have h := hf.tendsto_of_dominated_convergence (V := fun i ↦ -V i) hF hb.def' hbound hlim
    simpa using h.neg

theorem _root_.TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
    {l : Filter ι} [l.IsCountablyGenerated] [IsLocallyFiniteMeasure μ]
    (hcont : ∀ᶠ i in l, ContinuousOn (F i) [[a, b]])
    (hlim : TendstoUniformlyOn F f l [[a, b]])
    (hF : ∀ᶠ i in l, HasIntervalIntegral (F i) (V i) μ a b)
    (hf : HasIntervalIntegral f v μ a b) : Tendsto V l (𝓝 v) := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  obtain ⟨C, hC⟩ := isCompact_uIcc.bddAbove_image (hlim.continuousOn hcont.frequently).norm
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C + 1) hF ?_
    intervalIntegrable_const ?_ hf
  · have h := uniformContinuous_norm.comp_tendstoUniformlyOn hlim
      |>.eventually_forall_le (show C < C + 1 by simp) (by simpa [upperBounds] using hC)
    exact h.mono fun _ hi ↦ ae_restrict_of_forall_mem measurableSet_uIoc
      fun x hx ↦ hi x (uIoc_subset_uIcc hx)
  · exact ae_restrict_of_forall_mem measurableSet_uIoc
      fun _ hx ↦ hlim.tendsto_at (uIoc_subset_uIcc hx)

theorem hasIntervalIntegral_iff_hasSum_of_dominated_convergence [Countable ι]
    (bound : ι → ℝ → ℝ) (hF : ∀ i, HasIntervalIntegral (F i) (V i) μ a b)
    (hbound : ∀ i, ∀ᵐ x ∂μ.restrict (Ι a b), ‖F i x‖ ≤ bound i x)
    {B : ℝ → ℝ} (hsum : ∀ᵐ x ∂μ.restrict (Ι a b), HasSum (fun i ↦ bound i x) (B x))
    (hb : IntervalIntegrable B μ a b)
    (hlim : ∀ᵐ x ∂μ.restrict (Ι a b), HasSum (fun i ↦ F i x) (f x)) :
    HasIntervalIntegral f v μ a b ↔ HasSum V v := by
  unfold HasIntervalIntegral at hF ⊢
  by_cases hab : a ≤ b
  · simp only [hab, ite_true] at hF ⊢
    exact hasBochnerIntegral_iff_hasSum_of_dominated_convergence bound hF hbound hsum hb.def' hlim
  · simp only [hab, ite_false] at hF ⊢
    rw [hasBochnerIntegral_iff_hasSum_of_dominated_convergence
      (V := fun i ↦ -V i) bound hF hbound hsum hb.def' hlim]
    exact ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

theorem hasSum_integral_of_dominated_convergence [Countable ι]
    (bound : ι → ℝ → ℝ) (hF : ∀ i, HasIntervalIntegral (F i) (V i) μ a b)
    (hbound : ∀ i, ∀ᵐ x ∂μ.restrict (Ι a b), ‖F i x‖ ≤ bound i x)
    {B : ℝ → ℝ} (hsum : ∀ᵐ x ∂μ.restrict (Ι a b), HasSum (fun i ↦ bound i x) (B x))
    (hb : IntervalIntegrable B μ a b)
    (hlim : ∀ᵐ x ∂μ.restrict (Ι a b), HasSum (fun i ↦ F i x) (f x))
    (hf : HasIntervalIntegral f v μ a b) : HasSum V v :=
  (hasIntervalIntegral_iff_hasSum_of_dominated_convergence bound hF hbound hsum hb hlim).mp hf

omit [NormedSpace ℝ E] in
private theorem norm_le_restrict (u : C(ℝ, E)) {x : ℝ} (hx : x ∈ Ι a b) :
    ‖u x‖ ≤ ‖u.restrict (⟨uIcc a b, isCompact_uIcc⟩ : Compacts ℝ)‖ := by
  let K : Compacts ℝ := ⟨uIcc a b, isCompact_uIcc⟩
  exact ContinuousMap.norm_coe_le_norm (u.restrict K) (⟨x, uIoc_subset_uIcc hx⟩ : ↥K)

theorem hasSum_intervalIntegral_of_summable_bound [Countable ι] {C : ι → ℝ}
    (hs : Summable C) (hb : ∀ i, ∀ x ∈ Ι a b, ‖F i x‖ ≤ C i)
    (hlim : ∀ᵐ x ∂volume.restrict (Ι a b), HasSum (fun i ↦ F i x) (f x))
    (hF : ∀ i, HasIntervalIntegral (F i) (V i) volume a b)
    (hf : HasIntervalIntegral f v volume a b) : HasSum V v := by
  obtain ⟨c, hc⟩ := hs
  exact hasSum_integral_of_dominated_convergence (fun i _ ↦ C i) hF
    (fun i ↦ ae_restrict_of_forall_mem measurableSet_uIoc (hb i))
    (B := fun _ ↦ c) (ae_of_all _ fun _ ↦ hc) intervalIntegrable_const hlim hf

theorem hasSum_intervalIntegral_of_summable_norm [Countable ι] {u : ι → C(ℝ, E)}
    (hs : Summable fun i ↦ ‖(u i).restrict (⟨uIcc a b, isCompact_uIcc⟩ : Compacts ℝ)‖)
    (hlim : ∀ᵐ x ∂volume.restrict (Ι a b), HasSum (fun i ↦ u i x) (f x))
    (hu : ∀ i, IntervalIntegralExists (u i) volume a b) (hf : IntervalIntegralExists f volume a b) :
    HasSum (fun i ↦ intervalIntegral (u i) a b volume (hu i))
      (intervalIntegral f a b volume hf) :=
  hasSum_intervalIntegral_of_summable_bound (F := fun i ↦ ⇑(u i)) hs
    (fun i _ hx ↦ norm_le_restrict (u i) hx) hlim
    (fun i ↦ hasIntervalIntegral_intervalIntegral (hu i)) (hasIntervalIntegral_intervalIntegral hf)

theorem tsum_intervalIntegral_eq_of_summable_norm [Countable ι] {u : ι → C(ℝ, E)}
    (hs : Summable fun i ↦ ‖(u i).restrict (⟨uIcc a b, isCompact_uIcc⟩ : Compacts ℝ)‖)
    (hlim : ∀ᵐ x ∂volume.restrict (Ι a b), HasSum (fun i ↦ u i x) (f x))
    (hu : ∀ i, IntervalIntegralExists (u i) volume a b) (hf : IntervalIntegralExists f volume a b) :
    tsum (fun i ↦ intervalIntegral (u i) a b volume (hu i))
      (h := (hasSum_intervalIntegral_of_summable_norm hs hlim hu hf).hasUniqueSum) =
        intervalIntegral f a b volume hf :=
  (hasSum_intervalIntegral_of_summable_norm hs hlim hu hf).tsum_eq

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
  {U : X → ℝ → E} {W : X → E} {x₀ : X} {bound : ℝ → ℝ}

theorem continuousWithinAt_of_dominated_interval {s : Set X}
    (h₀ : HasIntervalIntegral (U x₀) (W x₀) μ a b)
    (hU : ∀ᶠ x in 𝓝[s] x₀, HasIntervalIntegral (U x) (W x) μ a b)
    (hbound : ∀ᶠ x in 𝓝[s] x₀, ∀ᵐ t ∂μ.restrict (Ι a b), ‖U x t‖ ≤ bound t)
    (hb : IntervalIntegrable bound μ a b)
    (hc : ∀ᵐ t ∂μ.restrict (Ι a b), ContinuousWithinAt (fun x ↦ U x t) s x₀) :
    ContinuousWithinAt W s x₀ :=
  tendsto_integral_filter_of_dominated_convergence bound hU hbound hb hc h₀

theorem continuousAt_of_dominated_interval
    (hU : ∀ᶠ x in 𝓝 x₀, HasIntervalIntegral (U x) (W x) μ a b)
    (hbound : ∀ᶠ x in 𝓝 x₀, ∀ᵐ t ∂μ.restrict (Ι a b), ‖U x t‖ ≤ bound t)
    (hb : IntervalIntegrable bound μ a b)
    (hc : ∀ᵐ t ∂μ.restrict (Ι a b), ContinuousAt (fun x ↦ U x t) x₀) :
    ContinuousAt W x₀ :=
  tendsto_integral_filter_of_dominated_convergence bound hU hbound hb hc hU.self_of_nhds

theorem continuous_of_dominated_interval
    (hU : ∀ x, HasIntervalIntegral (U x) (W x) μ a b)
    (hbound : ∀ x, ∀ᵐ t ∂μ.restrict (Ι a b), ‖U x t‖ ≤ bound t)
    (hb : IntervalIntegrable bound μ a b)
    (hc : ∀ᵐ t ∂μ.restrict (Ι a b), Continuous fun x ↦ U x t) : Continuous W :=
  continuous_iff_continuousAt.mpr fun _ ↦ continuousAt_of_dominated_interval
    (Eventually.of_forall hU) (Eventually.of_forall hbound) hb
    (hc.mono fun _ h ↦ h.continuousAt)

end DCT

section ContinuousPrimitive

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  {a b b₀ b₁ b₂ : ℝ} {μ : Measure ℝ} {f : ℝ → E} {V : ℝ → E}

/-- The difference of two half-line indicators encodes both orientations without
requiring either half-line to have an integral. -/
private theorem primitive_integrand {s : Set ℝ} {v : E}
    (h : HasIntervalIntegral f v μ a b) (hs : Ι a b ⊆ s) :
    HasBochnerIntegral ((Iic b).indicator f - (Iic a).indicator f) v (μ.restrict s) := by
  have h' : HasIntervalIntegral f v (μ.restrict s) a b := by
    unfold HasIntervalIntegral
    rw [Measure.restrict_restrict measurableSet_uIoc, inter_eq_left.mpr hs]
    exact h
  rcases le_total a b with hab | hba
  · refine (((hasIntervalIntegral_iff_of_le hab).mp h').indicator measurableSet_Ioc).congr ?_
    filter_upwards with t
    simp only [Pi.sub_apply, indicator_apply, mem_Ioc, mem_Iic]
    split_ifs <;> simp <;> grind
  · have hi := (((hasIntervalIntegral_iff_of_le hba).mp h'.symm).indicator measurableSet_Ioc).neg
    rw [neg_neg] at hi
    refine hi.congr ?_
    filter_upwards with t
    simp only [Pi.neg_apply, Pi.sub_apply, indicator_apply, mem_Ioc, mem_Iic]
    split_ifs <;> simp <;> grind

private theorem tendsto_primitive_of_dominated {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {p : ι → ℝ} {u : ι → E} {F : ι → ℝ → E} {v : E}
    {bound : ℝ → ℝ} {s : Set ℝ} (h₀ : HasIntervalIntegral f v μ a b)
    (h : ∀ᶠ i in l, HasIntervalIntegral (F i) (u i) μ a (p i))
    (hs₀ : Ι a b ⊆ s) (hs : ∀ᶠ i in l, Ι a (p i) ⊆ s)
    (hb : IntegrableOn bound s μ)
    (hbound : ∀ᶠ i in l, ∀ᵐ t ∂μ.restrict s, ‖F i t‖ ≤ bound t)
    (hlim : ∀ᵐ t ∂μ.restrict s, Tendsto (fun i ↦ F i t) l (𝓝 (f t)))
    (hp : Tendsto p l (𝓝 b)) (hb₀ : μ {b} = 0) : Tendsto u l (𝓝 v) := by
  refine (primitive_integrand h₀ hs₀).tendsto_of_dominated_convergence
    (F := fun i ↦ (Iic (p i)).indicator (F i) - (Iic a).indicator (F i))
    ((h.and hs).mono fun _ hi ↦ primitive_integrand hi.1 hi.2) hb ?_ ?_
  · filter_upwards [hbound] with i hi
    filter_upwards [hi] with t ht
    have hpos := (norm_nonneg _).trans ht
    simp only [Pi.sub_apply, indicator_apply]
    split_ifs <;> simp [ht, hpos]
  · have hne : ∀ᵐ t ∂μ, t ≠ b := compl_mem_ae_iff.mpr hb₀
    filter_upwards [hlim, ae_restrict_of_ae hne] with t ht ht'
    have he : ∀ᶠ i in l, t ≤ p i ↔ t ≤ b := by
      rcases ht'.lt_or_gt with hlt | hgt
      · exact (hp.eventually (Ioi_mem_nhds hlt : ∀ᶠ b' in 𝓝 b, t < b')).mono
          fun _ hi ↦ iff_of_true hi.le hlt.le
      · exact (hp.eventually (Iio_mem_nhds hgt : ∀ᶠ b' in 𝓝 b, b' < t)).mono
          fun _ hi ↦ iff_of_false hi.not_ge hgt.not_ge
    simp only [Pi.sub_apply, indicator_apply, mem_Iic]
    refine Tendsto.sub ?_ ?_
    · have he' : Tendsto (fun i ↦ if t ≤ b then F i t else 0) l
          (𝓝 (if t ≤ b then f t else 0)) := by
        by_cases h : t ≤ b <;> simp [h, ht, tendsto_const_nhds]
      refine he'.congr' ?_
      filter_upwards [he] with i hi
      simp only [hi]
    · by_cases h : t ≤ a <;> simp [h, ht, tendsto_const_nhds]

theorem continuousWithinAt_primitive (hb₀ : μ {b₀} = 0)
    (h : ∀ b ∈ Icc b₁ b₂, HasIntervalIntegral f (V b) μ a b) :
    ContinuousWithinAt V (Icc b₁ b₂) b₀ := by
  by_cases h₀ : b₀ ∈ Icc b₁ b₂
  · have hle := h₀.1.trans h₀.2
    have hsub (b : ℝ) (hb : b ∈ Icc b₁ b₂) : Ι a b ⊆ Ι a b₁ ∪ Ι a b₂ := by
      intro t ht
      simp only [mem_union, mem_Icc, mem_uIoc] at *
      grind
    have hi := ((h b₁ (left_mem_Icc.mpr hle)).intervalIntegrable.def'.union
      (h b₂ (right_mem_Icc.mpr hle)).intervalIntegrable.def').norm
    exact tendsto_primitive_of_dominated (F := fun _ ↦ f) (p := id) (h _ h₀)
      (eventually_mem_nhdsWithin.mono h) (hsub _ h₀) (eventually_mem_nhdsWithin.mono hsub)
      hi (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ le_rfl)
      (ae_of_all _ fun _ ↦ tendsto_const_nhds) nhdsWithin_le_nhds hb₀
  · apply continuousWithinAt_of_notMem_closure
    rwa [closure_Icc]

theorem continuousAt_parametric_primitive_of_dominated [FirstCountableTopology X]
    {F : X → ℝ → E} {W : X × ℝ → E} (bound : ℝ → ℝ) (a b : ℝ)
    {a₀ b₀ : ℝ} {x₀ : X}
    (h : ∀ᶠ p in 𝓝 (x₀, b₀), HasIntervalIntegral (F p.1) (W p) μ a₀ p.2)
    (hbound : ∀ᶠ x in 𝓝 x₀, ∀ᵐ t ∂μ.restrict (Ι a b), ‖F x t‖ ≤ bound t)
    (hb : IntervalIntegrable bound μ a b)
    (hc : ∀ᵐ t ∂μ.restrict (Ι a b), ContinuousAt (fun x ↦ F x t) x₀) (ha₀ : a₀ ∈ Ioo a b)
    (hb₀ : b₀ ∈ Ioo a b) (hμb₀ : μ {b₀} = 0) : ContinuousAt W (x₀, b₀) := by
  have hsub (x : ℝ) (hx : x ∈ Ioo a b) : Ι a₀ x ⊆ Ι a b :=
    (ordConnected_Ioo.uIoc_subset ha₀ hx).trans (Ioo_subset_Ioc_self.trans Ioc_subset_uIoc)
  have hfst : Tendsto Prod.fst (𝓝 (x₀, b₀)) (𝓝 x₀) := continuousAt_fst
  have hsnd : Tendsto Prod.snd (𝓝 (x₀, b₀)) (𝓝 b₀) := continuousAt_snd
  have ht : ∀ᶠ x in 𝓝 b₀, x ∈ Ioo a b := Ioo_mem_nhds hb₀.1 hb₀.2
  exact tendsto_primitive_of_dominated (F := fun p : X × ℝ ↦ F p.1) (u := W)
    (p := Prod.snd) (f := F x₀) h.self_of_nhds h (hsub _ hb₀)
    (hsnd.eventually (ht.mono hsub))
    hb.def' (hfst.eventually hbound) (hc.mono fun _ ht ↦ ht.tendsto.comp (f := Prod.fst) hfst)
    hsnd hμb₀

variable [NullSingletonClass μ]

theorem continuousOn_primitive
    (h : ∀ x ∈ Icc a b, HasBochnerIntegral f (V x) (μ.restrict (Ioc a x))) :
    ContinuousOn V (Icc a b) := by
  intro x _
  exact continuousWithinAt_primitive (a := a) (measure_singleton x)
    (fun y hy ↦ (hasIntervalIntegral_iff_of_le hy.1).mpr (h y hy))

theorem continuousOn_primitive_Icc
    (h : ∀ x ∈ Icc a b, HasBochnerIntegral f (V x) (μ.restrict (Icc a x))) :
    ContinuousOn V (Icc a b) :=
  continuousOn_primitive fun y hy ↦ (h y hy).congr_set Ioc_ae_eq_Icc.symm

theorem continuousOn_primitive_interval'
    (h : ∀ b ∈ [[b₁, b₂]], HasIntervalIntegral f (V b) μ a b) :
    ContinuousOn V [[b₁, b₂]] :=
  fun x _ ↦ continuousWithinAt_primitive (measure_singleton x) h

theorem continuousOn_primitive_interval
    (h : ∀ x ∈ [[a, b]], HasIntervalIntegral f (V x) μ a x) : ContinuousOn V [[a, b]] :=
  continuousOn_primitive_interval' h

theorem continuousOn_primitive_interval_left
    (h : ∀ x ∈ [[a, b]], HasIntervalIntegral f (V x) μ x b) : ContinuousOn V [[a, b]] := by
  have h' : ContinuousOn (fun x ↦ -V x) [[a, b]] :=
    continuousOn_primitive_interval' (a := b) fun x hx ↦ (h x hx).symm
  exact h'.neg.congr fun x _ ↦ (neg_neg (V x)).symm

theorem continuous_primitive (h : ∀ b, HasIntervalIntegral f (V b) μ a b) : Continuous V := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨y, hy⟩ := exists_lt x
  obtain ⟨z, hz⟩ := exists_gt x
  exact (continuousWithinAt_primitive (b₁ := y) (b₂ := z) (measure_singleton x)
    (fun b _ ↦ h b)).continuousAt (Icc_mem_nhds hy hz)

theorem _root_.MeasureTheory.Integrable.continuous_primitive [CompleteSpace E]
    (h : Integrable f μ) (a : ℝ) :
    Continuous fun b ↦ intervalIntegral f a b μ h.intervalIntegrable.intervalIntegralExists :=
  intervalIntegral.continuous_primitive (a := a) fun _ ↦ h.intervalIntegrable.hasIntervalIntegral

variable [IsLocallyFiniteMeasure μ] {f : X → ℝ → E} {W : X × ℝ → E}

omit [NullSingletonClass μ] [IsLocallyFiniteMeasure μ] in
private theorem norm_le_const_of_subset {g : ℝ → E} {v : E} {C : ℝ} {s : Set ℝ}
    (hi : HasIntervalIntegral g v μ a b) (hC : 0 ≤ C) (hs : μ s < ∞)
    (hsub : Ι a b ⊆ s) (hb : ∀ x ∈ s, ‖g x‖ ≤ C) : ‖v‖ ≤ C * μ.real s := by
  have h : HasBochnerIntegral g (if a ≤ b then v else -v) (μ.restrict (Ι a b)) := hi
  have he := h.norm_restrict_le_of_norm_le_const_ae (measure_mono hsub |>.trans_lt hs)
    (ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ hb t (hsub ht))
  have h' := he.trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub hs.ne) hC)
  split_ifs at h' <;> simpa using h'

/-- Joint continuity of all specified interval integrals. The parameter space need not
be first countable. Uniform control on compact intervals handles the parameter, and
atomlessness controls the variation of the endpoint. -/
theorem continuous_parametric_primitive_of_continuous
    {a₀ : ℝ} (hf : Continuous f.uncurry)
    (h : ∀ p : X × ℝ, HasIntervalIntegral (f p.1) (W p) μ a₀ p.2) : Continuous W := by
  -- We will prove continuity at a point `(q, b₀)`.
  rw [continuous_iff_continuousAt]
  rintro ⟨q, b₀⟩
  apply Metric.continuousAt_iff'.2 (fun ε εpos ↦ ?_)
  -- choose `a` and `b` such that `(a, b)` contains both `a₀` and `b₀`. We will use uniform
  -- estimates on a neighborhood of the compact set `{q} × [a, b]`.
  obtain ⟨a, a_lt⟩ := exists_lt (min a₀ b₀)
  obtain ⟨b, lt_b⟩ := exists_gt (max a₀ b₀)
  rw [lt_min_iff] at a_lt
  rw [max_lt_iff] at lt_b
  have : IsCompact ({q} ×ˢ (Icc a b)) := isCompact_singleton.prod isCompact_Icc
  -- let `M` be a bound for `f` on the compact set `{q} × [a, b]`.
  obtain ⟨M, hM⟩ := this.bddAbove_image hf.norm.continuousOn
  -- let `δ` be small enough to satisfy several properties that will show up later.
  obtain ⟨δ, δpos, hδ, h'δ, h''δ⟩ : ∃ (δ : ℝ), 0 < δ ∧ δ < 1 ∧ Icc (b₀ - δ) (b₀ + δ) ⊆ Icc a b ∧
      (M + 1) * μ.real (Icc (b₀ - δ) (b₀ + δ)) + δ * μ.real (Icc a b) < ε := by
    have A : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
    have B : ∀ᶠ δ in 𝓝 0, Icc (b₀ - δ) (b₀ + δ) ⊆ Icc a b := by
      have I : Tendsto (fun δ ↦ b₀ - δ) (𝓝 0) (𝓝 (b₀ - 0)) := tendsto_const_nhds.sub tendsto_id
      have J : Tendsto (fun δ ↦ b₀ + δ) (𝓝 0) (𝓝 (b₀ + 0)) := tendsto_const_nhds.add tendsto_id
      simp only [sub_zero, add_zero] at I J
      filter_upwards [(tendsto_order.1 I).1 _ a_lt.2, (tendsto_order.1 J).2 _ lt_b.2] with δ hδ h'δ
      exact Icc_subset_Icc hδ.le h'δ.le
    have C : ∀ᶠ δ in 𝓝 0,
        (M + 1) * μ.real (Icc (b₀ - δ) (b₀ + δ)) + δ * μ.real (Icc a b) < ε := by
      suffices Tendsto
        (fun δ ↦ (M + 1) * μ.real (Icc (b₀ - δ) (b₀ + δ)) + δ * μ.real (Icc a b))
          (𝓝 0) (𝓝 ((M + 1) * (0 : ℝ≥0∞).toReal + 0 * μ.real (Icc a b))) by
        simp only [toReal_zero, mul_zero, zero_mul, add_zero] at this
        exact (tendsto_order.1 this).2 _ εpos
      apply Tendsto.add (Tendsto.mul tendsto_const_nhds _)
        (Tendsto.mul tendsto_id tendsto_const_nhds)
      exact (tendsto_toReal zero_ne_top).comp (tendsto_measure_Icc _ _)
    rcases (A.and ((B.and C).filter_mono nhdsWithin_le_nhds)).exists with ⟨δ, hδ, h'δ, h''δ⟩
    exact ⟨δ, hδ.1, hδ.2, h'δ, h''δ⟩
  -- By compactness of `[a, b]` and continuity of `f` there, if `p` is close enough to `q`
  -- then `f p x` is `δ`-close to `f q x`, uniformly in `x ∈ [a, b]`.
  -- (Note in particular that this implies a bound `M + δ ≤ M + 1` for `f p x`).
  obtain ⟨v, v_mem, hv⟩ : ∃ v ∈ 𝓝[univ] q, ∀ p ∈ v, ∀ x ∈ Icc a b, dist (f p x) (f q x) < δ :=
    IsCompact.mem_uniformity_of_prod isCompact_Icc hf.continuousOn (mem_univ _)
      (dist_mem_uniformity δpos)
  -- for `p` in this neighborhood and `s` which is `δ`-close to `b₀`, we will show that the
  -- integrals are `ε`-close.
  have : v ×ˢ (Ioo (b₀ - δ) (b₀ + δ)) ∈ 𝓝 (q, b₀) := by
    rw [nhdsWithin_univ] at v_mem
    simp only [prod_mem_nhds_iff, v_mem, true_and]
    apply Ioo_mem_nhds <;> linarith
  filter_upwards [this]
  rintro ⟨p, s⟩ ⟨hp : p ∈ v, hs : s ∈ Ioo (b₀ - δ) (b₀ + δ)⟩
  simp only [dist_eq_norm] at hv ⊢
  have hM' (t : ℝ) (ht : t ∈ Icc a b) : ‖f q t‖ ≤ M :=
    hM (mem_image_of_mem _ (show (q, t) ∈ {q} ×ˢ Icc a b from ⟨rfl, ht⟩))
  have hM₀ := (norm_nonneg _).trans (hM' b₀ ⟨a_lt.2.le, lt_b.2.le⟩)
  calc
    ‖W (p, s) - W (q, b₀)‖ ≤ ‖W (p, s) - W (p, b₀)‖ + ‖W (p, b₀) - W (q, b₀)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (M + 1) * μ.real (Icc (b₀ - δ) (b₀ + δ)) + δ * μ.real (Icc a b) := by
      apply add_le_add
      · refine norm_le_const_of_subset ((h (p, s)).right_of_trans (h (p, b₀)))
          (by positivity) measure_Icc_lt_top
          (uIoc_subset_uIcc.trans (uIcc_subset_Icc ?_ ⟨hs.1.le, hs.2.le⟩)) ?_
        · simp [δpos.le]
        · intro t ht
          have htp := h'δ ht
          calc
            ‖f p t‖ = ‖f q t + (f p t - f q t)‖ := by congr 1; abel
            _ ≤ _ := (norm_add_le _ _).trans
              (add_le_add (hM' t htp) ((hv p hp t htp).trans hδ).le)
      · refine norm_le_const_of_subset ((h (p, b₀)).sub (h (q, b₀))) δpos.le
          measure_Icc_lt_top (uIoc_subset_uIcc.trans (uIcc_subset_Icc
            ⟨a_lt.1.le, lt_b.1.le⟩ ⟨a_lt.2.le, lt_b.2.le⟩)) ?_
        exact fun t ht ↦ (hv p hp t ht).le
    _ < ε := h''δ

/-- For a moving upper endpoint it suffices to have target values along that path.
We can study the other endpoints in the completion. -/
theorem continuous_parametric_intervalIntegral_of_continuous {a₀ : ℝ}
    (hf : Continuous f.uncurry) {s : X → ℝ} (hs : Continuous s) {u : X → E}
    (h : ∀ x, HasIntervalIntegral (f x) (u x) μ a₀ (s x)) : Continuous u := by
  let j : E →L[ℝ] UniformSpace.Completion E := UniformSpace.Completion.toComplL
  let F := fun x ↦ j ∘ f x
  have hF : Continuous F.uncurry := j.continuous.comp hf
  have hi (p : X × ℝ) : IntervalIntegralExists (F p.1) μ a₀ p.2 :=
    ((hF.uncurry_left p.1).intervalIntegrable _ _).intervalIntegralExists
  let w := fun p : X × ℝ ↦ intervalIntegral (F p.1) a₀ p.2 μ (hi p)
  have hw : Continuous w := continuous_parametric_primitive_of_continuous hF
    (fun p ↦ hasIntervalIntegral_intervalIntegral (hi p))
  apply (UniformSpace.Completion.isUniformInducing_coe E).isInducing.continuous_iff.mpr
  refine (hw.comp₂ continuous_id hs).congr fun x ↦ ?_
  have hx : HasIntervalIntegral (F x) (j (u x)) μ a₀ (s x) := by
    have hx := h x
    unfold HasIntervalIntegral at hx ⊢
    split_ifs at hx ⊢ <;> simpa only [map_neg, F] using hx.continuousLinearMap j
  exact hx.intervalIntegral_eq

omit [NullSingletonClass μ] in
/-- With fixed endpoints, local finiteness suffices even when the measure has atoms. -/
theorem continuous_parametric_intervalIntegral_of_continuous' {a₀ b₀ : ℝ}
    (hf : Continuous f.uncurry) {u : X → E}
    (h : ∀ x, HasIntervalIntegral (f x) (u x) μ a₀ b₀) : Continuous u := by
  refine continuous_iff_continuousAt.mpr fun q ↦ Metric.continuousAt_iff'.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt hε (μ.real [[a₀, b₀]])
  obtain ⟨v, hv, hv'⟩ : ∃ v ∈ 𝓝[univ] q, ∀ p ∈ v, ∀ t ∈ [[a₀, b₀]], dist (f p t) (f q t) < δ :=
    IsCompact.mem_uniformity_of_prod isCompact_uIcc hf.continuousOn (mem_univ _)
      (dist_mem_uniformity hδ)
  rw [nhdsWithin_univ] at hv
  filter_upwards [hv] with p hp
  rw [dist_eq_norm]
  rw [mul_comm] at hδε
  refine lt_of_le_of_lt (norm_le_const_of_subset ((h p).sub (h q)) hδ.le
    isCompact_uIcc.measure_lt_top uIoc_subset_uIcc ?_) hδε
  intro t ht
  simpa only [dist_eq_norm, Pi.sub_apply] using (hv' p hp t ht).le

end ContinuousPrimitive

end intervalIntegral

namespace MeasureTheory.IntegrableOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure ℝ}
  {f : ℝ → E} {V : ℝ → E} {a₀ a : ℝ}

private theorem continuousWithinAt_Ioi (hf : IntegrableOn f (Ioi a₀) μ)
    (ha : a ∈ Ici a₀) (hatom : a = a₀ ∨ μ {a} = 0)
    (h : ∀ b ∈ Ici a₀, HasBochnerIntegral f (V b) (μ.restrict (Ioi b))) :
    ContinuousWithinAt V (Ici a₀) a := by
  refine ((h a ha).indicator measurableSet_Ioi).tendsto_of_dominated_convergence
    (F := fun b ↦ (Ioi b).indicator f) ?_
    ((integrable_indicator_iff measurableSet_Ioi).mpr hf.norm) ?_ ?_
  · exact eventually_mem_nhdsWithin.mono fun b hb ↦ (h b hb).indicator measurableSet_Ioi
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact ae_of_all _ fun x ↦ by
      rw [norm_indicator_eq_indicator_norm]
      exact indicator_le_indicator_of_subset (Ioi_subset_Ioi hb) (fun _ ↦ norm_nonneg _) x
  · have hne : ∀ᵐ t ∂μ, t ≠ a ∨ a = a₀ := by
      rcases hatom with rfl | hzero
      · exact ae_of_all _ fun _ ↦ Or.inr rfl
      · exact (show ∀ᵐ t ∂μ, t ≠ a from compl_mem_ae_iff.mpr hzero).mono fun _ h ↦ Or.inl h
    filter_upwards [hne] with t ht
    apply tendsto_const_nhds.congr'
    rcases lt_trichotomy t a with hlt | rfl | hgt
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlt)] with b hb
      simp [not_lt.mpr hlt.le, not_lt.mpr (show t < b from hb).le]
    · have ht' := ht.resolve_left (not_not.mpr rfl)
      subst a₀
      filter_upwards [self_mem_nhdsWithin] with b hb
      simp [not_lt.mpr (show t ≤ b from hb)]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hgt)] with b hb
      simp [hgt, show b < t from hb]

theorem continuousWithinAt_Ici_primitive_Ioi (hf : IntegrableOn f (Ioi a₀) μ)
    (h : ∀ b ∈ Ici a₀, HasBochnerIntegral f (V b) (μ.restrict (Ioi b))) :
    ContinuousWithinAt V (Ici a₀) a₀ :=
  hf.continuousWithinAt_Ioi le_rfl (.inl rfl) h

theorem continuousOn_Ici_primitive_Ioi [NullSingletonClass μ] (hf : IntegrableOn f (Ioi a₀) μ)
    (h : ∀ b ∈ Ici a₀, HasBochnerIntegral f (V b) (μ.restrict (Ioi b))) :
    ContinuousOn V (Ici a₀) :=
  fun x hx ↦ hf.continuousWithinAt_Ioi hx (.inr (measure_singleton x)) h

theorem continuousOn_Ici_primitive_Ici [NullSingletonClass μ] (hf : IntegrableOn f (Ici a₀) μ)
    (h : ∀ b ∈ Ici a₀, HasBochnerIntegral f (V b) (μ.restrict (Ici b))) :
    ContinuousOn V (Ici a₀) :=
  (hf.mono_set Ioi_subset_Ici_self).continuousOn_Ici_primitive_Ioi
    fun b hb ↦ (h b hb).congr_set Ioi_ae_eq_Ici.symm

private theorem continuousWithinAt_Iio (hf : IntegrableOn f (Iio a₀) μ)
    (ha : a ∈ Iic a₀) (hatom : a = a₀ ∨ μ {a} = 0)
    (h : ∀ b ∈ Iic a₀, HasBochnerIntegral f (V b) (μ.restrict (Iio b))) :
    ContinuousWithinAt V (Iic a₀) a := by
  refine ((h a ha).indicator measurableSet_Iio).tendsto_of_dominated_convergence
    (F := fun b ↦ (Iio b).indicator f) ?_
    ((integrable_indicator_iff measurableSet_Iio).mpr hf.norm) ?_ ?_
  · exact eventually_mem_nhdsWithin.mono fun b hb ↦ (h b hb).indicator measurableSet_Iio
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact ae_of_all _ fun x ↦ by
      rw [norm_indicator_eq_indicator_norm]
      exact indicator_le_indicator_of_subset (Iio_subset_Iio hb) (fun _ ↦ norm_nonneg _) x
  · have hne : ∀ᵐ t ∂μ, t ≠ a ∨ a = a₀ := by
      rcases hatom with rfl | hzero
      · exact ae_of_all _ fun _ ↦ Or.inr rfl
      · exact (show ∀ᵐ t ∂μ, t ≠ a from compl_mem_ae_iff.mpr hzero).mono fun _ h ↦ Or.inl h
    filter_upwards [hne] with t ht
    apply tendsto_const_nhds.congr'
    rcases lt_trichotomy t a with hlt | rfl | hgt
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlt)] with b hb
      simp [hlt, show t < b from hb]
    · have ht' := ht.resolve_left (not_not.mpr rfl)
      subst a₀
      filter_upwards [self_mem_nhdsWithin] with b hb
      simp [not_lt.mpr (show b ≤ t from hb)]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hgt)] with b hb
      simp [not_lt.mpr hgt.le, not_lt.mpr (show b < t from hb).le]

theorem continuousWithinAt_Iic_primitive_Iio (hf : IntegrableOn f (Iio a₀) μ)
    (h : ∀ b ∈ Iic a₀, HasBochnerIntegral f (V b) (μ.restrict (Iio b))) :
    ContinuousWithinAt V (Iic a₀) a₀ :=
  hf.continuousWithinAt_Iio le_rfl (.inl rfl) h

theorem continuousOn_Iic_primitive_Iio [NullSingletonClass μ] (hf : IntegrableOn f (Iio a₀) μ)
    (h : ∀ b ∈ Iic a₀, HasBochnerIntegral f (V b) (μ.restrict (Iio b))) :
    ContinuousOn V (Iic a₀) :=
  fun x hx ↦ hf.continuousWithinAt_Iio hx (.inr (measure_singleton x)) h

theorem continuousOn_Iic_primitive_Iic [NullSingletonClass μ] (hf : IntegrableOn f (Iic a₀) μ)
    (h : ∀ b ∈ Iic a₀, HasBochnerIntegral f (V b) (μ.restrict (Iic b))) :
    ContinuousOn V (Iic a₀) :=
  (hf.mono_set Iio_subset_Iic_self).continuousOn_Iic_primitive_Iio
    fun b hb ↦ (h b hb).congr_set Iio_ae_eq_Iic.symm

end MeasureTheory.IntegrableOn
