/-
Copyright (c) 2020 Zhouhang Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhouhang Zhou, Yury Kudryashov, Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Restriction
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Continuity
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-!
# Set integral

The finite restriction identities and indicator equivalence are in
`Mathlib.MeasureTheory.Integral.Bochner.Restriction`. This file treats countable unions,
monotone convergence, change of variables, order and continuity on the domains where the
corresponding target-valued integrals exist.
-/

@[expose] public section

assert_not_exists InnerProductSpace

open Filter Function MeasureTheory RCLike Set TopologicalSpace Topology
open scoped ENNReal NNReal Finset

variable {X Y E F : Type*}

namespace MeasureTheory

variable {mX : SigmaAlgebra X}

section NormedAddCommGroup

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : X → E} {s t : Set X} {μ : Measure X}
  {v : E}

/-- Increasing events give convergence of the specified integrals. A target value
is required on the union and eventually on the approximating events. -/
theorem tendsto_setIntegral_of_monotone₀ {ι : Type*} [Preorder ι]
    [(atTop : Filter ι).IsCountablyGenerated] {s : ι → Set X} {z : ι → E}
    (hm : ∀ i, NullMeasurableSet (s i) μ) (hmono : Monotone s)
    (h : HasBochnerIntegral f v (μ.restrict (⋃ i, s i)))
    (hi : ∀ᶠ i in atTop, HasBochnerIntegral f (z i) (μ.restrict (s i))) :
    Tendsto z atTop (𝓝 v) := by
  refine .of_neBot_imp fun hne ↦ ?_
  have := (atTop_neBot_iff.mp hne).2
  have hS : NullMeasurableSet (⋃ i, s i) μ := MeasurableSet.iUnion_of_monotone hmono hm
  have hU := (hasBochnerIntegral_indicator_iff₀ hS).mpr h
  refine hU.tendsto_of_dominated_convergence
    (F := fun i ↦ (s i).indicator f) ?_ hU.integrable.norm ?_ ?_
  · exact hi.mono fun i h ↦ (hasBochnerIntegral_indicator_iff₀ (hm i)).mpr h
  · refine .of_forall fun i ↦ ae_of_all _ fun x ↦ ?_
    by_cases hx : x ∈ s i
    · rw [indicator_of_mem hx, indicator_of_mem (mem_iUnion.mpr ⟨i, hx⟩)]
    · simp [hx]
  · refine ae_of_all _ fun x ↦ tendsto_const_nhds.congr' ?_
    by_cases hx : x ∈ ⋃ i, s i
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      filter_upwards [eventually_ge_atTop i] with j hj
      rw [indicator_of_mem hx, indicator_of_mem (hmono hj hxi)]
    · exact .of_forall fun i ↦ by
        have hi : x ∉ s i := fun h ↦ hx (mem_iUnion.mpr ⟨i, h⟩)
        simp [hx, hi]

theorem tendsto_setIntegral_of_monotone {ι : Type*} [Preorder ι]
    [(atTop : Filter ι).IsCountablyGenerated] {s : ι → Set X} {z : ι → E}
    (hm : ∀ i, MeasurableSet (s i)) (hmono : Monotone s)
    (h : HasBochnerIntegral f v (μ.restrict (⋃ i, s i)))
    (hi : ∀ᶠ i in atTop, HasBochnerIntegral f (z i) (μ.restrict (s i))) :
    Tendsto z atTop (𝓝 v) :=
  tendsto_setIntegral_of_monotone₀ (fun i ↦ (hm i).nullMeasurableSet) hmono h hi

theorem tendsto_setIntegral_of_antitone {ι : Type*} [Preorder ι]
    [(atTop : Filter ι).IsCountablyGenerated] {s : ι → Set X} {z : ι → E}
    (hm : ∀ i, MeasurableSet (s i)) (ha : Antitone s)
    (h : HasBochnerIntegral f v (μ.restrict (⋂ i, s i)))
    (hi : ∀ᶠ i in atTop, HasBochnerIntegral f (z i) (μ.restrict (s i))) :
    Tendsto z atTop (𝓝 v) := by
  refine .of_neBot_imp fun hne ↦ ?_
  have := (atTop_neBot_iff.mp hne).2
  obtain ⟨i, hii⟩ := hi.exists
  have hI := h.indicator (MeasurableSet.iInter_of_antitone ha hm)
  refine hI.tendsto_of_dominated_convergence
    (F := fun i ↦ (s i).indicator f) ?_ (hii.indicator (hm i)).integrable.norm ?_ ?_
  · exact hi.mono fun j h ↦ h.indicator (hm j)
  · filter_upwards [eventually_ge_atTop i] with j hj
    refine ae_of_all _ fun x ↦ ?_
    by_cases hx : x ∈ s j
    · rw [indicator_of_mem hx, indicator_of_mem (ha hj hx)]
    · simp [hx]
  · refine ae_of_all _ fun x ↦ tendsto_const_nhds.congr' ?_
    by_cases hx : x ∈ ⋂ i, s i
    · exact .of_forall fun j ↦ by simp [hx, mem_iInter.mp hx j]
    · obtain ⟨k, hk⟩ := not_forall.mp (mt mem_iInter.mpr hx)
      filter_upwards [eventually_ge_atTop k] with j hj
      have hjx : x ∉ s j := fun h ↦ hk (ha hj h)
      simp [hx, hjx]

variable {ι : Type*}

theorem hasBochnerIntegral_iUnion_iff [Countable ι] {s : ι → Set X} {z : ι → E}
    (hm : ∀ i, NullMeasurableSet (s i) μ) (hd : Pairwise (AEDisjoint μ on s))
    (hf : IntegrableOn f (⋃ i, s i) μ)
    (hi : ∀ i, HasBochnerIntegral f (z i) (μ.restrict (s i))) :
    HasBochnerIntegral f v (μ.restrict (⋃ i, s i)) ↔ HasSum z v := by
  rw [IntegrableOn, Measure.restrict_iUnion_ae hd hm] at hf
  rw [Measure.restrict_iUnion_ae hd hm]
  exact hf.hasBochnerIntegral_sum_iff hi

theorem hasSum_integral_iUnion_ae [Countable ι] {s : ι → Set X}
    (hm : ∀ i, NullMeasurableSet (s i) μ) (hd : Pairwise (AEDisjoint μ on s))
    (h : BochnerIntegralExists f (μ.restrict (⋃ i, s i)))
    (hi : ∀ i, BochnerIntegralExists f (μ.restrict (s i))) :
    HasSum (fun i ↦ integral (μ.restrict (s i)) f (hi i)) (integral _ f h) :=
  (hasBochnerIntegral_iUnion_iff hm hd h.integrable
    (fun i ↦ hasBochnerIntegral_integral (hi i))).mp (hasBochnerIntegral_integral h)

theorem hasSum_integral_iUnion [Countable ι] {s : ι → Set X}
    (hm : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Disjoint on s))
    (h : BochnerIntegralExists f (μ.restrict (⋃ i, s i)))
    (hi : ∀ i, BochnerIntegralExists f (μ.restrict (s i))) :
    HasSum (fun i ↦ integral (μ.restrict (s i)) f (hi i)) (integral _ f h) :=
  hasSum_integral_iUnion_ae (fun i ↦ (hm i).nullMeasurableSet)
    (hd.mono fun _ _ a ↦ a.aedisjoint) h hi

theorem summable_integral_iUnion_ae [Countable ι] {s : ι → Set X}
    (hm : ∀ i, NullMeasurableSet (s i) μ) (hd : Pairwise (AEDisjoint μ on s))
    (h : BochnerIntegralExists f (μ.restrict (⋃ i, s i)))
    (hi : ∀ i, BochnerIntegralExists f (μ.restrict (s i))) :
    Summable (fun i ↦ integral (μ.restrict (s i)) f (hi i)) :=
  (hasSum_integral_iUnion_ae hm hd h hi).summable

theorem integral_iUnion [Countable ι] {s : ι → Set X}
    (hm : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Disjoint on s))
    (h : BochnerIntegralExists f (μ.restrict (⋃ i, s i)))
    (hi : ∀ i, BochnerIntegralExists f (μ.restrict (s i))) :
    integral _ f h = tsum _ _ (hasSum_integral_iUnion hm hd h hi).hasUniqueSum :=
  (hasSum_integral_iUnion hm hd h hi).tsum_eq.symm

theorem integral_iUnion_ae [Countable ι] {s : ι → Set X}
    (hm : ∀ i, NullMeasurableSet (s i) μ) (hd : Pairwise (AEDisjoint μ on s))
    (h : BochnerIntegralExists f (μ.restrict (⋃ i, s i)))
    (hi : ∀ i, BochnerIntegralExists f (μ.restrict (s i))) :
    integral _ f h = tsum _ _ (hasSum_integral_iUnion_ae hm hd h hi).hasUniqueSum :=
  (hasSum_integral_iUnion_ae hm hd h hi).tsum_eq.symm

/-- When the restricting set is arbitrary, a pointwise assertion on it need not hold
almost everywhere for the restricted measure without measurability of the predicate. -/
theorem hasBochnerIntegral_zero_restrict_of_ae (ht_eq : ∀ᵐ x ∂μ, x ∈ t → f x = 0)
    (hf : AEStronglyMeasurable f (μ.restrict t)) : HasBochnerIntegral f 0 (μ.restrict t) := by
  refine HasBochnerIntegral.zero.congr ?_
  rw [EventuallyEq, ae_restrict_iff₀ (aestronglyMeasurable_zero.nullMeasurableSet_eq_fun hf)]
  filter_upwards [ht_eq] with x hx hxt using (hx hxt).symm

theorem setIntegral_eq_zero_of_ae_eq_zero (ht_eq : ∀ᵐ x ∂μ, x ∈ t → f x = 0)
    (hf : BochnerIntegralExists f (μ.restrict t) := by bochner_integral_exists) :
    integral (μ.restrict t) f hf = 0 :=
  (hasBochnerIntegral_zero_restrict_of_ae ht_eq hf.integrable.aestronglyMeasurable).integral_eq

theorem setIntegral_eq_zero_of_forall_eq_zero (ht_eq : ∀ x ∈ t, f x = 0)
    (hf : BochnerIntegralExists f (μ.restrict t) := by bochner_integral_exists) :
    integral (μ.restrict t) f hf = 0 :=
  setIntegral_eq_zero_of_ae_eq_zero (Eventually.of_forall ht_eq) hf

theorem frequently_ae_ne_zero_of_setIntegral_ne_zero {hf : BochnerIntegralExists f (μ.restrict t)}
    (hU : integral (μ.restrict t) f hf ≠ 0) :
    ∃ᶠ x in ae (μ.restrict t), f x ≠ 0 :=
  frequently_ae_ne_zero_of_integral_ne_zero hU

theorem exists_ne_zero_of_setIntegral_ne_zero {hf : BochnerIntegralExists f (μ.restrict t)}
    (hU : integral (μ.restrict t) f hf ≠ 0) : ∃ x, x ∈ t ∧ f x ≠ 0 := by
  contrapose! hU
  exact setIntegral_eq_zero_of_forall_eq_zero hU hf

private theorem hasBochnerIntegral_restrict_iff_aux (hts : s ⊆ t)
    (h't : ∀ᵐ x ∂μ, x ∈ t \ s → f x = 0) (hf : AEStronglyMeasurable f (μ.restrict t)) :
    HasBochnerIntegral f v (μ.restrict t) ↔ HasBochnerIntegral f v (μ.restrict s) := by
  let g := hf.mk f
  have hm : StronglyMeasurable g := hf.stronglyMeasurable_mk
  let k := g ⁻¹' {0}
  have hk : MeasurableSet k := by borelize E; exact hm.measurable (measurableSet_singleton _)
  have H (u : Set X) (hu : u ⊆ t) :
      HasBochnerIntegral f v (μ.restrict u) ↔ HasBochnerIntegral g v (μ.restrict (u \ k)) := by
    have he : f =ᵐ[μ.restrict u] g :=
      ae_restrict_of_ae_restrict_of_subset hu hf.ae_eq_mk
    have hz : HasBochnerIntegral g 0 (μ.restrict (u ∩ k)) :=
      hasBochnerIntegral_zero_restrict_of_ae
        (Eventually.of_forall fun _ h ↦ h.2) hm.aestronglyMeasurable
    constructor
    · intro h
      have h' := h.congr he
      rw [← Measure.restrict_inter_add_sdiff u hk] at h'
      simpa only [sub_zero] using h'.right_of_add_measure hz
    · intro h
      have h' := hz.add_measure h
      rw [Measure.restrict_inter_add_sdiff u hk, zero_add] at h'
      exact h'.congr he.symm
  rw [H t le_rfl, H s hts]
  have he : t \ k =ᵐ[μ] s \ k := by
    filter_upwards [h't, ae_imp_of_ae_restrict hf.ae_eq_mk] with x hx h'x
    simp only [eq_iff_iff, and_congr_left_iff, Set.mem_sdiff]
    intro hxk
    refine ⟨fun hxt ↦ ?_, fun hxs ↦ hts hxs⟩
    by_contra hxs
    exact hxk ((h'x hxt).symm.trans (hx ⟨hxt, hxs⟩))
  rw [Measure.restrict_congr_set he]

theorem hasBochnerIntegral_union_iff_of_ae (ht_eq : ∀ᵐ x ∂μ.restrict t, f x = 0) :
    HasBochnerIntegral f v (μ.restrict (s ∪ t)) ↔ HasBochnerIntegral f v (μ.restrict s) := by
  have he : ∀ᵐ x ∂μ, x ∈ (s ∪ t) \ s → f x = 0 := by
    filter_upwards [ae_imp_of_ae_restrict ht_eq] with x hx h
    exact hx (h.1.resolve_left h.2)
  refine ⟨fun h ↦ (hasBochnerIntegral_restrict_iff_aux subset_union_left he
      h.integrable.aestronglyMeasurable).mp h, fun h ↦ ?_⟩
  have ht : IntegrableOn f t μ :=
    integrableOn_zero.congr_fun_ae (show f =ᵐ[μ.restrict t] 0 from ht_eq).symm
  exact (hasBochnerIntegral_restrict_iff_aux subset_union_left he
    (integrableOn_union.mpr ⟨h.integrable, ht⟩).aestronglyMeasurable).mpr h

theorem integral_union_eq_left_of_ae (ht_eq : ∀ᵐ x ∂μ.restrict t, f x = 0)
    (hs : BochnerIntegralExists f (μ.restrict s) := by bochner_integral_exists) :
    integral (μ.restrict (s ∪ t)) f
      ((hasBochnerIntegral_union_iff_of_ae ht_eq).mpr hs.choose_spec).bochnerIntegralExists =
      integral (μ.restrict s) f hs :=
  ((hasBochnerIntegral_union_iff_of_ae ht_eq).mpr (hasBochnerIntegral_integral hs)).integral_eq

theorem integral_union_eq_left_of_forall₀ (ht : NullMeasurableSet t μ)
    (h : ∀ x ∈ t, f x = 0)
    (hf : BochnerIntegralExists f (μ.restrict s) := by bochner_integral_exists) :
    integral (μ.restrict (s ∪ t)) f
      ((hasBochnerIntegral_union_iff_of_ae ((ae_restrict_iff'₀ ht).2 (.of_forall h))).mpr
        hf.choose_spec).bochnerIntegralExists = integral _ f hf :=
  integral_union_eq_left_of_ae ((ae_restrict_iff'₀ ht).2 (.of_forall h)) hf

theorem integral_union_eq_left_of_forall (ht : MeasurableSet t)
    (h : ∀ x ∈ t, f x = 0)
    (hf : BochnerIntegralExists f (μ.restrict s) := by bochner_integral_exists) :
    integral (μ.restrict (s ∪ t)) f
      ((hasBochnerIntegral_union_iff_of_ae ((ae_restrict_iff' ht).2 (.of_forall h))).mpr
        hf.choose_spec).bochnerIntegralExists = integral _ f hf :=
  integral_union_eq_left_of_ae ((ae_restrict_iff' ht).2 (.of_forall h)) hf

theorem HasBochnerIntegral.of_ae_sdiff_eq_zero (h : HasBochnerIntegral f v (μ.restrict s))
    (ht : NullMeasurableSet t μ) (hts : s ⊆ t) (he : ∀ᵐ x ∂μ, x ∈ t \ s → f x = 0) :
    HasBochnerIntegral f v (μ.restrict t) := by
  have hi : IntegrableOn f s μ := h.integrable
  exact (hasBochnerIntegral_restrict_iff_aux hts he
    (hi.of_ae_sdiff_eq_zero ht he).aestronglyMeasurable).mpr h

theorem setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (ht : NullMeasurableSet t μ) (hts : s ⊆ t)
    (he : ∀ᵐ x ∂μ, x ∈ t \ s → f x = 0)
    (hf : BochnerIntegralExists f (μ.restrict s) := by bochner_integral_exists) :
    integral (μ.restrict t) f (hf.choose_spec.of_ae_sdiff_eq_zero ht hts he).bochnerIntegralExists =
      integral _ f hf :=
  ((hasBochnerIntegral_integral hf).of_ae_sdiff_eq_zero ht hts he).integral_eq

theorem setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (ht : MeasurableSet t)
    (hts : s ⊆ t) (he : ∀ x ∈ t \ s, f x = 0)
    (hf : BochnerIntegralExists f (μ.restrict s) := by bochner_integral_exists) :
    integral (μ.restrict t) f (hf.choose_spec.of_ae_sdiff_eq_zero ht.nullMeasurableSet hts
      (.of_forall he)).bochnerIntegralExists = integral _ f hf :=
  setIntegral_eq_of_subset_of_ae_sdiff_eq_zero ht.nullMeasurableSet hts (.of_forall he) hf

theorem HasBochnerIntegral.restrict_of_ae_compl_eq_zero (hf : HasBochnerIntegral f v μ)
    (h : ∀ᵐ x ∂μ, x ∉ s → f x = 0) : HasBochnerIntegral f v (μ.restrict s) := by
  have hu := HasBochnerIntegral.univ_iff.mpr hf
  exact (hasBochnerIntegral_restrict_iff_aux (subset_univ s)
    (h.mono fun _ hx hx' ↦ hx hx'.2) hu.integrable.aestronglyMeasurable).mp hu

theorem setIntegral_eq_integral_of_ae_compl_eq_zero (h : ∀ᵐ x ∂μ, x ∉ s → f x = 0)
    (hf : BochnerIntegralExists f μ := by bochner_integral_exists) :
    integral (μ.restrict s) f
        (hf.choose_spec.restrict_of_ae_compl_eq_zero h).bochnerIntegralExists = integral μ f hf :=
  ((hasBochnerIntegral_integral hf).restrict_of_ae_compl_eq_zero h).integral_eq

theorem setIntegral_eq_integral_of_forall_compl_eq_zero (h : ∀ x, x ∉ s → f x = 0)
    (hf : BochnerIntegralExists f μ := by bochner_integral_exists) :
    integral (μ.restrict s) f
        (hf.choose_spec.restrict_of_ae_compl_eq_zero (.of_forall h)).bochnerIntegralExists =
      integral μ f hf :=
  setIntegral_eq_integral_of_ae_compl_eq_zero (.of_forall h) hf

theorem HasBochnerIntegral.nonpos_set_of_neg_set [PartialOrder E]
    (hf : HasBochnerIntegral f v (μ.restrict {x | f x < 0})) (hm : AEStronglyMeasurable f μ) :
    HasBochnerIntegral f v (μ.restrict {x | f x ≤ 0}) := by
  have h_union : {x | f x ≤ 0} = {x | f x < 0} ∪ {x | f x = 0} := by
    simp_rw [le_iff_lt_or_eq, ofPred_or]
  rw [h_union]
  have B : NullMeasurableSet {x | f x = 0} μ :=
    hm.nullMeasurableSet_eq_fun aestronglyMeasurable_zero
  exact (hasBochnerIntegral_union_iff_of_ae (ae_restrict_mem₀ B)).mpr hf

theorem setIntegral_neg_eq_setIntegral_nonpos [PartialOrder E] (hm : AEStronglyMeasurable f μ)
    (h : BochnerIntegralExists f (μ.restrict {x | f x < 0}) := by bochner_integral_exists) :
    integral _ f h = integral (μ.restrict {x | f x ≤ 0}) f
      (h.choose_spec.nonpos_set_of_neg_set hm).bochnerIntegralExists :=
  ((hasBochnerIntegral_integral h).nonpos_set_of_neg_set hm).integral_eq.symm

theorem integral_norm_eq_pos_sub_neg {f : X → ℝ} (hf : Integrable f μ) :
    integral μ (fun x ↦ ‖f x‖) hf.norm.bochnerIntegralExists =
      integral (μ.restrict {x | 0 ≤ f x}) f hf.restrict.bochnerIntegralExists -
      integral (μ.restrict {x | f x ≤ 0}) f hf.restrict.bochnerIntegralExists := by
  let s := {x | 0 ≤ f x}
  have hs : NullMeasurableSet s μ := aestronglyMeasurable_const.nullMeasurableSet_le hf.1
  have hp := hasBochnerIntegral_integral (hf.restrict (s := s)).bochnerIntegralExists
  have hn := hasBochnerIntegral_integral (hf.restrict (s := sᶜ)).bochnerIntegralExists
  have h' : HasBochnerIntegral (fun x ↦ ‖f x‖) (integral (μ.restrict s) f
      hf.restrict.bochnerIntegralExists +
      -integral (μ.restrict sᶜ) f hf.restrict.bochnerIntegralExists) μ := by
    apply HasBochnerIntegral.add_compl₀ hs
    · apply hp.congr
      filter_upwards [ae_restrict_mem₀ hs] with x hx
      exact (Real.norm_of_nonneg hx).symm
    · apply hn.neg.congr
      filter_upwards [ae_restrict_mem₀ hs.compl] with x hx
      exact (Real.norm_of_nonpos (le_of_not_ge hx)).symm
  rw [h'.integral_eq, sub_eq_add_neg]
  congr 1
  have hh : sᶜ = {x | f x < 0} := by ext; simp [s]
  have he := hn
  generalize hq : integral (μ.restrict sᶜ) f (hf.restrict (s := sᶜ)).bochnerIntegralExists = q
    at he ⊢
  rw [hh] at he
  exact congrArg Neg.neg (he.nonpos_set_of_neg_set hf.1).integral_eq.symm

theorem HasBochnerIntegral.of_indicatorConstLp {p : ℝ≥0∞} (ht : MeasurableSet t)
    (hμt : μ t ≠ ∞) (e : E) :
    HasBochnerIntegral (indicatorConstLp p ht hμt e) (μ.real t • e) μ :=
  ((hasBochnerIntegral_const_restrict e hμt).indicator ht).congr indicatorConstLp_coeFn.symm

theorem HasBochnerIntegral.restrict_indicatorConstLp {p : ℝ≥0∞} (s : Set X)
    (ht : MeasurableSet t) (hμt : μ t ≠ ∞) (e : E) :
    HasBochnerIntegral (indicatorConstLp p ht hμt e) (μ.real (t ∩ s) • e) (μ.restrict s) := by
  have h : μ.restrict s t ≠ ∞ := ne_top_of_le_ne_top hμt (Measure.restrict_le_self t)
  rw [← measureReal_restrict_apply ht]
  exact ((hasBochnerIntegral_const_restrict e h).indicator ht).congr
    (ae_restrict_of_ae indicatorConstLp_coeFn.symm)

theorem setIntegral_indicatorConstLp {p : ℝ≥0∞} (s : Set X) (ht : MeasurableSet t)
    (hμt : μ t ≠ ∞) (e : E) :
    integral (μ.restrict s) (indicatorConstLp p ht hμt e)
        (HasBochnerIntegral.restrict_indicatorConstLp s ht hμt e).bochnerIntegralExists =
      μ.real (t ∩ s) • e :=
  (HasBochnerIntegral.restrict_indicatorConstLp s ht hμt e).integral_eq

theorem integral_indicatorConstLp {p : ℝ≥0∞} (ht : MeasurableSet t) (hμt : μ t ≠ ∞) (e : E) :
    integral μ (indicatorConstLp p ht hμt e)
        (HasBochnerIntegral.of_indicatorConstLp ht hμt e).bochnerIntegralExists = μ.real t • e :=
  (HasBochnerIntegral.of_indicatorConstLp ht hμt e).integral_eq

theorem hasBochnerIntegral_restrict_map_iff {Y} [SigmaAlgebra Y] {g : X → Y} {f : Y → E}
    {s : Set Y} (hs : MeasurableSet s) (hg : AEMeasurable g μ)
    (hf : AEStronglyMeasurable f ((μ.map g hg).restrict s)) :
    HasBochnerIntegral f v ((μ.map g hg).restrict s) ↔
      HasBochnerIntegral (f ∘ g) v (μ.restrict (g ⁻¹' s)) := by
  rw [Measure.restrict_map_of_aemeasurable hg hs] at hf ⊢
  exact hasBochnerIntegral_map_iff (hg.mono_measure Measure.restrict_le_self) hf

theorem setIntegral_map {Y} [SigmaAlgebra Y] {g : X → Y} {f : Y → E} {s : Set Y}
    (hs : MeasurableSet s) (hg : AEMeasurable g μ)
    (hf : AEStronglyMeasurable f ((μ.map g hg).restrict s))
    (hi : BochnerIntegralExists (f ∘ g) (μ.restrict (g ⁻¹' s)) := by bochner_integral_exists) :
    integral ((μ.map g hg).restrict s) f
        ((hasBochnerIntegral_restrict_map_iff hs hg hf).mpr hi.choose_spec).bochnerIntegralExists =
      integral _ (f ∘ g) hi :=
  ((hasBochnerIntegral_restrict_map_iff hs hg hf).mpr (hasBochnerIntegral_integral hi)).integral_eq

theorem _root_.MeasurableEmbedding.hasBochnerIntegral_restrict_map_iff
    {Y} [SigmaAlgebra Y] {f : X → Y} (hf : MeasurableEmbedding f) {g : Y → E} {s : Set Y} :
    HasBochnerIntegral g v ((μ.map f hf.measurable.aemeasurable).restrict s) ↔
      HasBochnerIntegral (g ∘ f) v (μ.restrict (f ⁻¹' s)) := by
  rw [hf.restrict_map, hf.hasBochnerIntegral_map_iff]

theorem _root_.MeasurableEmbedding.setIntegral_map {Y} [SigmaAlgebra Y] {f : X → Y}
    (hf : MeasurableEmbedding f) (g : Y → E) (s : Set Y)
    (h : BochnerIntegralExists (g ∘ f) (μ.restrict (f ⁻¹' s)) := by bochner_integral_exists) :
    integral ((μ.map f hf.measurable.aemeasurable).restrict s) g
        (hf.hasBochnerIntegral_restrict_map_iff.mpr h.choose_spec).bochnerIntegralExists =
      integral _ (g ∘ f) h :=
  (hf.hasBochnerIntegral_restrict_map_iff.mpr (hasBochnerIntegral_integral h)).integral_eq

theorem _root_.Topology.IsClosedEmbedding.setIntegral_map [TopologicalSpace X] [BorelSpace X] {Y}
    [SigmaAlgebra Y] [TopologicalSpace Y] [BorelSpace Y] {g : X → Y} {f : Y → E} (s : Set Y)
    (hg : IsClosedEmbedding g)
    (h : BochnerIntegralExists (f ∘ g) (μ.restrict (g ⁻¹' s)) := by bochner_integral_exists) :
    integral ((μ.map g hg.measurable.aemeasurable).restrict s) f
        (hg.measurableEmbedding.hasBochnerIntegral_restrict_map_iff.mpr
          h.choose_spec).bochnerIntegralExists = integral _ (f ∘ g) h :=
  hg.measurableEmbedding.setIntegral_map f s h

theorem MeasurePreserving.setIntegral_preimage_emb {Y} [SigmaAlgebra Y] {f : X → Y} {ν}
    (h₁ : MeasurePreserving f μ ν) (h₂ : MeasurableEmbedding f) (g : Y → E) (s : Set Y)
    (h : BochnerIntegralExists g (ν.restrict s) := by bochner_integral_exists) :
    integral (μ.restrict (f ⁻¹' s)) (g ∘ f)
        (h.choose_spec.comp_measurePreserving
          (h₁.restrict_preimage_emb h₂ s)).bochnerIntegralExists =
      integral _ g h :=
  (h₁.restrict_preimage_emb h₂ s).integral_comp g h

theorem MeasurePreserving.setIntegral_image_emb {Y} [SigmaAlgebra Y] {f : X → Y} {ν}
    (h₁ : MeasurePreserving f μ ν) (h₂ : MeasurableEmbedding f) (g : Y → E) (s : Set X)
    (h : BochnerIntegralExists g (ν.restrict (f '' s)) := by bochner_integral_exists) :
    integral _ g h = integral (μ.restrict s) (g ∘ f)
      (h.choose_spec.comp_measurePreserving (h₁.restrict_image_emb h₂ s)).bochnerIntegralExists :=
  ((h₁.restrict_image_emb h₂ s).integral_comp g h).symm

theorem setIntegral_map_equiv {Y} [SigmaAlgebra Y] (e : X ≃ᵐ Y) (f : Y → E) (s : Set Y)
    (h : BochnerIntegralExists (f ∘ e) (μ.restrict (e ⁻¹' s)) := by bochner_integral_exists) :
    integral ((μ.map e e.measurable.aemeasurable).restrict s) f
        (e.measurableEmbedding.hasBochnerIntegral_restrict_map_iff.mpr
          h.choose_spec).bochnerIntegralExists = integral _ (f ∘ e) h :=
  e.measurableEmbedding.setIntegral_map f s h

theorem HasBochnerIntegral.norm_restrict_le_of_norm_le_const_ae {C : ℝ}
    (h : HasBochnerIntegral f v (μ.restrict s)) (hs : μ s < ∞)
    (hC : ∀ᵐ x ∂μ.restrict s, ‖f x‖ ≤ C) : ‖v‖ ≤ C * μ.real s := by
  have hn : ‖v‖ ≤ integral (μ.restrict s) (fun x ↦ ‖f x‖)
      h.integrable.norm.bochnerIntegralExists := by
    rw [integral_norm_eq_lintegral_enorm h.integrable]
    simpa only [Integrable.norm_toL1_eq_lintegral_norm, ofReal_norm] using h.norm_le
  rw [mul_comm]
  exact hn.trans ((hasBochnerIntegral_integral h.integrable.norm.bochnerIntegralExists).mono
    (hasBochnerIntegral_const_restrict C hs.ne) hC)

theorem norm_setIntegral_le_of_norm_le_const_ae {C : ℝ} (hs : μ s < ∞)
    (hC : ∀ᵐ x ∂μ.restrict s, ‖f x‖ ≤ C)
    (hi : BochnerIntegralExists f (μ.restrict s) := by bochner_integral_exists) :
    ‖integral _ f hi‖ ≤ C * μ.real s :=
  (hasBochnerIntegral_integral hi).norm_restrict_le_of_norm_le_const_ae hs hC

theorem norm_setIntegral_le_of_norm_le_const_ae' {C : ℝ} (hs : μ s < ∞)
    (hC : ∀ᵐ x ∂μ, x ∈ s → ‖f x‖ ≤ C)
    (hi : BochnerIntegralExists f (μ.restrict s) := by bochner_integral_exists) :
    ‖integral _ f hi‖ ≤ C * μ.real s := by
  refine norm_setIntegral_le_of_norm_le_const_ae hs ?_ hi
  apply (ae_restrict_iff₀ ?_).mpr hC
  exact nullMeasurableSet_le hi.integrable.aestronglyMeasurable.norm.aemeasurable aemeasurable_const

theorem norm_setIntegral_le_of_norm_le_const {C : ℝ} (hs : μ s < ∞) (hC : ∀ x ∈ s, ‖f x‖ ≤ C)
    (hi : BochnerIntegralExists f (μ.restrict s) := by bochner_integral_exists) :
    ‖integral _ f hi‖ ≤ C * μ.real s :=
  norm_setIntegral_le_of_norm_le_const_ae' hs (Eventually.of_forall hC) hi

theorem norm_integral_sub_setIntegral_le [IsFiniteMeasure μ] {C : ℝ}
    (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) (hs : MeasurableSet s)
    (h : BochnerIntegralExists f μ) (hi : BochnerIntegralExists f (μ.restrict s)) :
    ‖integral μ f h - integral _ f hi‖ ≤ μ.real sᶜ * C := by
  rw [mul_comm]
  exact ((hasBochnerIntegral_integral h).compl₀ hs.nullMeasurableSet
    (hasBochnerIntegral_integral hi)).norm_restrict_le_of_norm_le_const_ae
      (measure_lt_top _ _) (ae_restrict_of_ae hf)

private theorem setIntegral_eq_zero_iff_aux {f : X → ℝ} (hf : 0 ≤ᵐ[μ] f) (hfi : Integrable f μ) :
    integral μ f hfi.bochnerIntegralExists = 0 ↔ f =ᵐ[μ] 0 := by
  simp_rw [integral_eq_lintegral_of_nonneg_ae hf hfi, ENNReal.toReal_eq_zero_iff,
    ← ENNReal.not_lt_top, ← hasFiniteIntegral_iff_ofReal hf, hfi.2, not_true_eq_false, or_false]
  rw [lintegral_eq_zero_iff']
  · rw [← hf.ge_iff_eq', Filter.EventuallyEq, Filter.EventuallyLE]
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero]
  · exact ENNReal.measurable_ofReal.comp_aemeasurable hfi.1.aemeasurable

theorem setIntegral_eq_zero_iff_of_nonneg_ae {f : X → ℝ} (hf : 0 ≤ᵐ[μ.restrict s] f)
    (hfi : IntegrableOn f s μ) :
    integral _ f hfi.bochnerIntegralExists = 0 ↔ f =ᵐ[μ.restrict s] 0 :=
  setIntegral_eq_zero_iff_aux hf hfi

theorem setIntegral_pos_iff_support_of_nonneg_ae {f : X → ℝ} (hf : 0 ≤ᵐ[μ.restrict s] f)
    (hfi : IntegrableOn f s μ) :
    0 < integral _ f hfi.bochnerIntegralExists ↔ 0 < μ (support f ∩ s) := by
  have hm : NullMeasurableSet (support f) (μ.restrict s) := by
    rw [support_eq_preimage]
    exact hfi.aestronglyMeasurable.aemeasurable.nullMeasurable (measurableSet_singleton 0).compl
  rw [← Measure.restrict_apply₀ hm]
  simp_rw [(integral_nonneg_of_ae hf hfi.bochnerIntegralExists).lt_iff_ne, pos_iff_ne_zero, Ne,
    @eq_comm ℝ 0, setIntegral_eq_zero_iff_aux hf hfi, Filter.EventuallyEq, ae_iff,
    Pi.zero_apply, Function.support]

theorem setIntegral_gt_gt {R : ℝ} {f : X → ℝ} (hR : 0 ≤ R)
    (hfint : IntegrableOn f {x | R < f x} μ) (hμ : μ {x | R < f x} ≠ 0) :
    μ.real {x | R < f x} * R < integral _ f hfint.bochnerIntegralExists := by
  have : IntegrableOn (fun _ => R) {x | ↑R < f x} μ := by
    refine ⟨aestronglyMeasurable_const, lt_of_le_of_lt ?_ hfint.2⟩
    refine setLIntegral_mono_ae hfint.1.enorm <| ae_of_all _ fun x hx => ?_
    simp only [ENNReal.coe_le_coe, Real.nnnorm_of_nonneg hR, enorm_eq_nnnorm,
      Real.nnnorm_of_nonneg (hR.trans <| le_of_lt hx)]
    exact le_of_lt hx
  have hconst : HasBochnerIntegral (fun _ ↦ R) (μ.real {x | R < f x} * R)
      (μ.restrict {x | R < f x}) := by
    rcases eq_or_ne R 0 with rfl | hne
    · rw [mul_zero]
      exact HasBochnerIntegral.zero
    have : IsFiniteMeasure (μ.restrict {x | R < f x}) :=
      (integrable_const_iff_isFiniteMeasure hne).mp this
    simpa only [measureReal_restrict_apply_univ, smul_eq_mul] using
      (hasBochnerIntegral_const (μ := μ.restrict {x | R < f x}) R)
  rw [← sub_pos, ← hconst.integral_eq, ← integral_sub hfint.bochnerIntegralExists
    hconst.bochnerIntegralExists]
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ (hfint.sub this)).mpr
  · rw [← pos_iff_ne_zero] at hμ
    rwa [Set.inter_eq_self_of_subset_right]
    exact fun x hx ↦ Ne.symm (ne_of_lt (sub_pos.mpr hx))
  · rw [Pi.zero_def, EventuallyLE, ae_restrict_iff₀]
    · exact Eventually.of_forall fun _ hx ↦ sub_nonneg.mpr (le_of_lt hx)
    · exact nullMeasurableSet_le aemeasurable_zero (hfint.1.aemeasurable.sub aemeasurable_const)

theorem setIntegral_trim {X} {m m0 : SigmaAlgebra X} {μ : Measure X} (hm : m ≤ m0) {f : X → E}
    (hf : StronglyMeasurable[m] f) {s : Set X} (hs : s ∈ m)
    (hi : BochnerIntegralExists f (μ.restrict s) := by bochner_integral_exists) :
    integral (μ.restrict s) f hi = integral ((μ.trim hm).restrict s) f
      (by rw [restrict_trim hm μ hs]; exact ((hasBochnerIntegral_trim_iff hm hf).mpr
        hi.choose_spec).bochnerIntegralExists) := by
  symm
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  rw [restrict_trim hm μ hs]
  exact (hasBochnerIntegral_trim_iff hm hf).mpr (hasBochnerIntegral_integral hi)
/-! ### Lemmas about adding and removing interval boundaries

The primed lemmas take explicit arguments about the endpoint having zero measure, while the
unprimed ones use `[NullSingletonClass μ]`.
-/

section PartialOrder

variable [PartialOrder X] {x y : X}

theorem integral_Icc_eq_integral_Ioc' (hx : μ {x} = 0)
    (hf : BochnerIntegralExists f (μ.restrict (Icc x y)) := by bochner_integral_exists) :
    integral _ f hf = integral (μ.restrict (Ioc x y)) f (hf.congr_set (Ioc_ae_eq_Icc' hx).symm) :=
  setIntegral_congr_set (Ioc_ae_eq_Icc' hx).symm hf

theorem integral_Icc_eq_integral_Ico' (hy : μ {y} = 0)
    (hf : BochnerIntegralExists f (μ.restrict (Icc x y)) := by bochner_integral_exists) :
    integral _ f hf = integral (μ.restrict (Ico x y)) f (hf.congr_set (Ico_ae_eq_Icc' hy).symm) :=
  setIntegral_congr_set (Ico_ae_eq_Icc' hy).symm hf

theorem integral_Ioc_eq_integral_Ioo' (hy : μ {y} = 0)
    (hf : BochnerIntegralExists f (μ.restrict (Ioc x y)) := by bochner_integral_exists) :
    integral _ f hf = integral (μ.restrict (Ioo x y)) f (hf.congr_set (Ioo_ae_eq_Ioc' hy).symm) :=
  setIntegral_congr_set (Ioo_ae_eq_Ioc' hy).symm hf

theorem integral_Ico_eq_integral_Ioo' (hx : μ {x} = 0)
    (hf : BochnerIntegralExists f (μ.restrict (Ico x y)) := by bochner_integral_exists) :
    integral _ f hf = integral (μ.restrict (Ioo x y)) f (hf.congr_set (Ioo_ae_eq_Ico' hx).symm) :=
  setIntegral_congr_set (Ioo_ae_eq_Ico' hx).symm hf

theorem integral_Icc_eq_integral_Ioo' (hx : μ {x} = 0) (hy : μ {y} = 0)
    (hf : BochnerIntegralExists f (μ.restrict (Icc x y)) := by bochner_integral_exists) :
    integral _ f hf =
      integral (μ.restrict (Ioo x y)) f (hf.congr_set (Ioo_ae_eq_Icc' hx hy).symm) :=
  setIntegral_congr_set (Ioo_ae_eq_Icc' hx hy).symm hf

theorem integral_Iic_eq_integral_Iio' (hx : μ {x} = 0)
    (hf : BochnerIntegralExists f (μ.restrict (Iic x)) := by bochner_integral_exists) :
    integral _ f hf = integral (μ.restrict (Iio x)) f (hf.congr_set (Iio_ae_eq_Iic' hx).symm) :=
  setIntegral_congr_set (Iio_ae_eq_Iic' hx).symm hf

theorem integral_Ici_eq_integral_Ioi' (hx : μ {x} = 0)
    (hf : BochnerIntegralExists f (μ.restrict (Ici x)) := by bochner_integral_exists) :
    integral _ f hf = integral (μ.restrict (Ioi x)) f (hf.congr_set (Ioi_ae_eq_Ici' hx).symm) :=
  setIntegral_congr_set (Ioi_ae_eq_Ici' hx).symm hf

variable [NullSingletonClass μ]

theorem integral_Icc_eq_integral_Ioc
    (hf : BochnerIntegralExists f (μ.restrict (Icc x y)) := by bochner_integral_exists) :
    integral _ f hf = integral (μ.restrict (Ioc x y)) f (hf.congr_set Ioc_ae_eq_Icc.symm) :=
  setIntegral_congr_set Ioc_ae_eq_Icc.symm hf

theorem integral_Icc_eq_integral_Ico
    (hf : BochnerIntegralExists f (μ.restrict (Icc x y)) := by bochner_integral_exists) :
    integral _ f hf = integral (μ.restrict (Ico x y)) f (hf.congr_set Ico_ae_eq_Icc.symm) :=
  setIntegral_congr_set Ico_ae_eq_Icc.symm hf

theorem integral_Ioc_eq_integral_Ioo
    (hf : BochnerIntegralExists f (μ.restrict (Ioc x y)) := by bochner_integral_exists) :
    integral _ f hf = integral (μ.restrict (Ioo x y)) f (hf.congr_set Ioo_ae_eq_Ioc.symm) :=
  setIntegral_congr_set Ioo_ae_eq_Ioc.symm hf

theorem integral_Ico_eq_integral_Ioo
    (hf : BochnerIntegralExists f (μ.restrict (Ico x y)) := by bochner_integral_exists) :
    integral _ f hf = integral (μ.restrict (Ioo x y)) f (hf.congr_set Ioo_ae_eq_Ico.symm) :=
  setIntegral_congr_set Ioo_ae_eq_Ico.symm hf

theorem integral_Icc_eq_integral_Ioo
    (hf : BochnerIntegralExists f (μ.restrict (Icc x y)) := by bochner_integral_exists) :
    integral _ f hf = integral (μ.restrict (Ioo x y)) f (hf.congr_set Ioo_ae_eq_Icc.symm) :=
  setIntegral_congr_set Ioo_ae_eq_Icc.symm hf

theorem integral_Iic_eq_integral_Iio
    (hf : BochnerIntegralExists f (μ.restrict (Iic x)) := by bochner_integral_exists) :
    integral _ f hf = integral (μ.restrict (Iio x)) f (hf.congr_set Iio_ae_eq_Iic.symm) :=
  setIntegral_congr_set Iio_ae_eq_Iic.symm hf

theorem integral_Ici_eq_integral_Ioi
    (hf : BochnerIntegralExists f (μ.restrict (Ici x)) := by bochner_integral_exists) :
    integral _ f hf = integral (μ.restrict (Ioi x)) f (hf.congr_set Ioi_ae_eq_Ici.symm) :=
  setIntegral_congr_set Ioi_ae_eq_Ici.symm hf

theorem integral_Ico_eq_integral_Ioc
    (hf : BochnerIntegralExists f (μ.restrict (Ico x y)) := by bochner_integral_exists) :
    integral _ f hf =
      integral (μ.restrict (Ioc x y)) f (hf.congr_set (Ico_ae_eq_Icc.trans Ioc_ae_eq_Icc.symm)) :=
  setIntegral_congr_set (Ico_ae_eq_Icc.trans Ioc_ae_eq_Icc.symm) hf

end PartialOrder

end NormedAddCommGroup

section Mono

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E]
    [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]
    {μ : Measure X} {f g : X → E} {s t : Set X}

private theorem setIntegral_mono_measure [OrderClosedTopology E] {ν : Measure X}
    (hle : μ ≤ ν) (hf : 0 ≤ᵐ[ν] f) (hμ : BochnerIntegralExists f μ)
    (hν : BochnerIntegralExists f ν) : integral _ f hμ ≤ integral _ f hν := by
  borelize E
  obtain ⟨g, hg, hgn, hfg⟩ := hν.integrable.1.exists_stronglyMeasurable_range_subset
    isClosed_Ici.measurableSet (Set.nonempty_Ici (a := 0)) hf
  have := hg.separableSpace_range_union_singleton (b := 0)
  let u := SimpleFunc.approxOn g hg.measurable (range g ∪ {0}) 0 (by simp)
  have hu : ∀ n, Integrable (u n) ν :=
    SimpleFunc.integrable_approxOn_range hg.measurable (hν.integrable.congr hfg)
  have h₁ := ((hasBochnerIntegral_integral hν).congr hfg).tendsto_of_L1
    (F := fun n ↦ u n) (V := fun n ↦ (u n).integral ν (hu n))
    (.of_forall fun n ↦ (u n).hasBochnerIntegral (hu n))
    (SimpleFunc.tendsto_approxOn_range_L1_enorm hg.measurable (hν.integrable.congr hfg))
  have h₂ := ((hasBochnerIntegral_integral hμ).congr (ae_mono hle hfg)).tendsto_of_L1
    (F := fun n ↦ u n) (V := fun n ↦ (u n).integral μ ((hu n).mono_measure hle))
    (.of_forall fun n ↦ (u n).hasBochnerIntegral ((hu n).mono_measure hle))
    (SimpleFunc.tendsto_approxOn_range_L1_enorm hg.measurable
      (hμ.integrable.congr (ae_mono hle hfg)))
  exact le_of_tendsto_of_tendsto' h₂ h₁ fun n ↦ SimpleFunc.integral_mono_measure
    (Eventually.of_forall (SimpleFunc.approxOn_range_nonneg hgn n)) hle (hu n)

theorem setIntegral_mono_set [OrderClosedTopology E]
    (hi : BochnerIntegralExists f (μ.restrict t)) (hf : 0 ≤ᵐ[μ.restrict t] f)
    (hst : s ≤ᵐ[μ] t) (hs : BochnerIntegralExists f (μ.restrict s) := by bochner_integral_exists) :
    integral _ f hs ≤ integral _ f hi :=
  setIntegral_mono_measure (Measure.restrict_mono_ae hst) hf hs hi

theorem setIntegral_le_integral [OrderClosedTopology E] (hi : BochnerIntegralExists f μ)
    (hf : 0 ≤ᵐ[μ] f) (hs : BochnerIntegralExists f (μ.restrict s) := by bochner_integral_exists) :
    integral _ f hs ≤ integral _ f hi :=
  setIntegral_mono_measure Measure.restrict_le_self hf hs hi

variable [ClosedIciTopology E]

section
variable (hf : BochnerIntegralExists f (μ.restrict s)) (hg : BochnerIntegralExists g (μ.restrict s))

theorem setIntegral_mono_ae_restrict (h : f ≤ᵐ[μ.restrict s] g) :
    integral _ f hf ≤ integral _ g hg :=
  integral_mono_ae hf hg h

theorem setIntegral_mono_ae (h : f ≤ᵐ[μ] g) : integral _ f hf ≤ integral _ g hg :=
  setIntegral_mono_ae_restrict hf hg (ae_restrict_of_ae h)

theorem setIntegral_mono_on (hs : MeasurableSet s) (h : ∀ x ∈ s, f x ≤ g x) :
    integral _ f hf ≤ integral _ g hg :=
  setIntegral_mono_ae_restrict hf hg ((ae_restrict_iff' hs).mpr (.of_forall h))

theorem setIntegral_mono_on_ae (hs : MeasurableSet s) (h : ∀ᵐ x ∂μ, x ∈ s → f x ≤ g x) :
    integral _ f hf ≤ integral _ g hg :=
  setIntegral_mono_ae_restrict hf hg ((ae_restrict_iff' hs).mpr h)

lemma setIntegral_mono_on_ae₀ (hs : NullMeasurableSet s μ) (h : ∀ᵐ x ∂μ, x ∈ s → f x ≤ g x) :
    integral _ f hf ≤ integral _ g hg :=
  setIntegral_mono_ae_restrict hf hg ((ae_restrict_iff'₀ hs).mpr h)

@[gcongr high]
lemma setIntegral_mono_on₀ (hs : NullMeasurableSet s μ) (h : ∀ x ∈ s, f x ≤ g x) :
    integral _ f hf ≤ integral _ g hg :=
  setIntegral_mono_on_ae₀ hf hg hs (Eventually.of_forall h)

theorem setIntegral_mono (h : f ≤ g) : integral _ f hf ≤ integral _ g hg :=
  integral_mono hf hg h

end

theorem setIntegral_ge_of_const_le {c : E} (hs : MeasurableSet s) (hμs : μ s ≠ ∞)
    (hf : ∀ x ∈ s, c ≤ f x) (hi : BochnerIntegralExists f (μ.restrict s)) :
    μ.real s • c ≤ integral _ f hi :=
  (hasBochnerIntegral_const_restrict c hμs).mono (hasBochnerIntegral_integral hi)
    ((ae_restrict_iff' hs).mpr (.of_forall hf))

theorem setIntegral_ge_of_const_le_real {f : X → ℝ} {c : ℝ} (hs : MeasurableSet s) (hμs : μ s ≠ ∞)
    (hf : ∀ x ∈ s, c ≤ f x) (hfint : IntegrableOn f s μ) :
    c * μ.real s ≤ integral _ f hfint.bochnerIntegralExists := by
  simpa [mul_comm] using setIntegral_ge_of_const_le hs hμs hf hfint.bochnerIntegralExists

end Mono

section Nonneg

variable {μ : Measure X} {f : X → ℝ} {s : Set X}

theorem setIntegral_nonneg_of_ae_restrict (hf : 0 ≤ᵐ[μ.restrict s] f)
    (h : IntegrableOn f s μ) : 0 ≤ integral _ f h.bochnerIntegralExists :=
  integral_nonneg_of_ae hf h.bochnerIntegralExists

theorem setIntegral_nonneg_of_ae (hf : 0 ≤ᵐ[μ] f)
    (h : IntegrableOn f s μ) : 0 ≤ integral _ f h.bochnerIntegralExists :=
  setIntegral_nonneg_of_ae_restrict (ae_restrict_of_ae hf) h

theorem setIntegral_nonneg_ae (hs : MeasurableSet s) (hf : ∀ᵐ x ∂μ, x ∈ s → 0 ≤ f x)
    (h : IntegrableOn f s μ) : 0 ≤ integral _ f h.bochnerIntegralExists :=
  setIntegral_nonneg_of_ae_restrict ((ae_restrict_iff' hs).mpr hf) h

theorem setIntegral_nonneg (hs : MeasurableSet s) (hf : ∀ x ∈ s, 0 ≤ f x)
    (h : IntegrableOn f s μ) : 0 ≤ integral _ f h.bochnerIntegralExists :=
  setIntegral_nonneg_ae hs (.of_forall hf) h

theorem setIntegral_nonpos_of_ae_restrict (hf : f ≤ᵐ[μ.restrict s] 0)
    (h : IntegrableOn f s μ) : integral _ f h.bochnerIntegralExists ≤ 0 :=
  integral_nonpos_of_ae hf h.bochnerIntegralExists

theorem setIntegral_nonpos_of_ae (hf : f ≤ᵐ[μ] 0)
    (h : IntegrableOn f s μ) : integral _ f h.bochnerIntegralExists ≤ 0 :=
  setIntegral_nonpos_of_ae_restrict (ae_restrict_of_ae hf) h

theorem setIntegral_nonpos_ae (hs : MeasurableSet s) (hf : ∀ᵐ x ∂μ, x ∈ s → f x ≤ 0)
    (h : IntegrableOn f s μ) : integral _ f h.bochnerIntegralExists ≤ 0 :=
  setIntegral_nonpos_of_ae_restrict ((ae_restrict_iff' hs).mpr hf) h

theorem setIntegral_nonpos (hs : MeasurableSet s) (hf : ∀ x ∈ s, f x ≤ 0)
    (h : IntegrableOn f s μ) : integral _ f h.bochnerIntegralExists ≤ 0 :=
  setIntegral_nonpos_ae hs (.of_forall hf) h

theorem setIntegral_le_nonneg (hs : MeasurableSet s) (hf : StronglyMeasurable f)
    (hfi : Integrable f μ) :
    integral (μ.restrict s) f hfi.restrict.bochnerIntegralExists ≤
      integral (μ.restrict {y | 0 ≤ f y}) f hfi.restrict.bochnerIntegralExists :=
  ((hasBochnerIntegral_integral hfi.restrict.bochnerIntegralExists).indicator hs).mono
    ((hasBochnerIntegral_integral hfi.restrict.bochnerIntegralExists).indicator
      (stronglyMeasurable_const.measurableSet_le hf))
    (Eventually.of_forall (indicator_le_indicator_nonneg s f))

theorem setIntegral_nonpos_le (hs : MeasurableSet s) (hf : StronglyMeasurable f)
    (hfi : Integrable f μ) :
    integral (μ.restrict {y | f y ≤ 0}) f hfi.restrict.bochnerIntegralExists ≤
      integral (μ.restrict s) f hfi.restrict.bochnerIntegralExists :=
  ((hasBochnerIntegral_integral hfi.restrict.bochnerIntegralExists).indicator
    (hf.measurableSet_le stronglyMeasurable_const)).mono
    ((hasBochnerIntegral_integral hfi.restrict.bochnerIntegralExists).indicator hs)
    (Eventually.of_forall (indicator_nonpos_le_indicator s f))

private lemma ofReal_integral_nonneg_eq_lintegral {f : X → ℝ}
    (hi : Integrable f μ) (hf : 0 ≤ᵐ[μ] f) :
    ENNReal.ofReal (integral μ f hi.bochnerIntegralExists) =
      ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae hf hi,
    ENNReal.ofReal_toReal ((hasFiniteIntegral_iff_ofReal hf).mp hi.2).ne]

lemma Integrable.measure_le_integral {f : X → ℝ} (f_int : Integrable f μ) (f_nonneg : 0 ≤ᵐ[μ] f)
    {s : Set X} (hs : ∀ x ∈ s, 1 ≤ f x) :
    μ s ≤ ENNReal.ofReal (∫ x, f x ∂μ) := by
  rw [ofReal_integral_nonneg_eq_lintegral f_int f_nonneg]
  apply meas_le_lintegral₀
  · exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable f_int.1.aemeasurable
  · intro x hx
    simpa using ENNReal.ofReal_le_ofReal (hs x hx)

lemma integral_le_measure {f : X → ℝ} {s : Set X}
    (hs : ∀ x ∈ s, f x ≤ 1) (h's : ∀ x ∈ sᶜ, f x ≤ 0) (H : Integrable f μ) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ μ s := by
  let g x := max (f x) 0
  have g_int : Integrable g μ := H.pos_part
  have : ENNReal.ofReal (∫ x, f x ∂μ) ≤ ENNReal.ofReal (∫ x, g x ∂μ) := by
    apply ENNReal.ofReal_le_ofReal
    exact integral_mono H.bochnerIntegralExists g_int.bochnerIntegralExists
      (fun _ ↦ le_max_left _ _)
  apply this.trans
  rw [ofReal_integral_nonneg_eq_lintegral g_int (Eventually.of_forall (fun x ↦ le_max_right _ _))]
  apply lintegral_le_meas
  · intro x
    apply ENNReal.ofReal_le_of_le_toReal
    by_cases H : x ∈ s
    · simpa [g] using hs x H
    · apply le_trans _ zero_le_one
      simpa [g] using h's x H
  · intro x hx
    simpa [g] using h's x hx

theorem integrableOn_of_nonneg_of_le {g : X → ℝ} (hf : ∀ x ∈ s, 0 ≤ f x)
    (h : ∀ x ∈ s, f x ≤ g x) (hg : IntegrableOn g s μ)
    (hm : AEStronglyMeasurable f (μ.restrict s)) : IntegrableOn f s μ := by
  apply Integrable.mono' hg hm
  have h₁ := (ae_restrict_iff₀ (nullMeasurableSet_le aemeasurable_const hm.aemeasurable)).mpr
    (Eventually.of_forall hf)
  have h₂ := (ae_restrict_iff₀ (nullMeasurableSet_le hm.aemeasurable hg.aemeasurable)).mpr
    (Eventually.of_forall h)
  filter_upwards [h₁, h₂] with x hx hy
  rwa [Real.norm_of_nonneg hx]

lemma setIntegral_mono_of_nonneg {g : X → ℝ} (hf : ∀ x ∈ s, 0 ≤ f x)
    (h : ∀ x ∈ s, f x ≤ g x) (hg : IntegrableOn g s μ)
    (hm : AEStronglyMeasurable f (μ.restrict s) := by fun_prop) :
    integral _ f (integrableOn_of_nonneg_of_le hf h hg hm).bochnerIntegralExists ≤
      integral _ g hg.bochnerIntegralExists :=
  integral_mono_ae (integrableOn_of_nonneg_of_le hf h hg hm).bochnerIntegralExists
    hg.bochnerIntegralExists ((ae_restrict_iff₀ (nullMeasurableSet_le hm.aemeasurable
      hg.aemeasurable)).mpr (Eventually.of_forall h))

end Nonneg
section IntegrableUnion

variable {ι : Type*} [Countable ι] {μ : Measure X} [NormedAddCommGroup E]

theorem integrableOn_iUnion_of_summable_integral_norm {f : X → E} {s : ι → Set X}
    (hi : ∀ i : ι, IntegrableOn f (s i) μ)
    (h : Summable fun i : ι ↦
      integral (μ.restrict (s i)) (fun x ↦ ‖f x‖) (hi i).norm.bochnerIntegralExists) :
    IntegrableOn f (iUnion s) μ :=
  (integrable_sum_measure (μ := fun i ↦ μ.restrict (s i)) hi h).mono_measure
    Measure.restrict_iUnion_le

variable [TopologicalSpace X] [BorelSpace X] [T2Space X] [IsLocallyFiniteMeasure μ]

/-- If `s` is a countable family of compact sets, `f` is a continuous function, and the sequence
`‖f.restrict (s i)‖ * μ (s i)` is summable, then `f` is integrable on the union of the `s i`. -/
theorem integrableOn_iUnion_of_summable_norm_restrict {f : C(X, E)} {s : ι → Compacts X}
    (hf : Summable fun i : ι => ‖f.restrict (s i)‖ * μ.real (s i)) :
    IntegrableOn f (⋃ i : ι, s i) μ := by
  have hi (i : ι) : IntegrableOn f (s i) μ :=
    (map_continuous f).continuousOn.integrableOn_compact (s i).isCompact
  have hn (i : ι) : 0 ≤ integral _ (fun x ↦ ‖f x‖) (hi i).norm.bochnerIntegralExists :=
    integral_nonneg (fun _ ↦ norm_nonneg _) _
  refine integrableOn_iUnion_of_summable_integral_norm hi (.of_nonneg_of_le hn (fun i ↦ ?_) hf)
  rw [← Real.norm_of_nonneg (hn i)]
  refine norm_setIntegral_le_of_norm_le_const (s i).isCompact.measure_lt_top ?_
    (hi i).norm.bochnerIntegralExists
  exact fun x hx ↦ (norm_norm (f x)).symm ▸ (f.restrict (s i : Set X)).norm_coe_le_norm ⟨x, hx⟩

/-- If `s` is a countable family of compact sets covering `X`, `f` is a continuous function, and
the sequence `‖f.restrict (s i)‖ * μ (s i)` is summable, then `f` is integrable. -/
theorem integrable_of_summable_norm_restrict {f : C(X, E)} {s : ι → Compacts X}
    (hf : Summable fun i : ι => ‖f.restrict (s i)‖ * μ.real (s i))
    (hs : ⋃ i : ι, ↑(s i) = (univ : Set X)) : Integrable f μ := by
  simpa only [hs, integrableOn_univ] using integrableOn_iUnion_of_summable_norm_restrict hf

end IntegrableUnion

/-! ### Continuity of the set integral

First restrict the class to the event, then apply the continuous linear map into the
completion. The resulting target value is continuous on every family admitting it.
-/

section ContinuousSetIntegral

variable [NormedAddCommGroup E]
  {𝕜 : Type*} [NormedRing 𝕜] [NormedAddCommGroup F] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]
  {p : ℝ≥0∞} {μ : Measure X}

/-- For `f : Lp E p μ`, we can define an element of `Lp E p (μ.restrict s)` by
`(Lp.memLp f).restrict s).toLp f`. This map is additive. -/
theorem Lp_toLp_restrict_add (f g : Lp E p μ) (s : Set X) :
    ((Lp.memLp (f + g)).restrict s).toLp (⇑(f + g)) =
      ((Lp.memLp f).restrict s).toLp f + ((Lp.memLp g).restrict s).toLp g := by
  ext1
  refine (ae_restrict_of_ae (Lp.coeFn_add f g)).mp ?_
  refine
    (Lp.coeFn_add (MemLp.toLp f ((Lp.memLp f).restrict s))
          (MemLp.toLp g ((Lp.memLp g).restrict s))).mp ?_
  refine (MemLp.coeFn_toLp ((Lp.memLp f).restrict s)).mp ?_
  refine (MemLp.coeFn_toLp ((Lp.memLp g).restrict s)).mp ?_
  refine (MemLp.coeFn_toLp ((Lp.memLp (f + g)).restrict s)).mono fun x hx1 hx2 hx3 hx4 hx5 => ?_
  rw [hx4, hx1, Pi.add_apply, hx2, hx3, hx5, Pi.add_apply]

/-- For `f : Lp E p μ`, we can define an element of `Lp E p (μ.restrict s)` by
`(Lp.memLp f).restrict s).toLp f`. This map commutes with scalar multiplication. -/
theorem Lp_toLp_restrict_smul (c : 𝕜) (f : Lp F p μ) (s : Set X) :
    ((Lp.memLp (c • f)).restrict s).toLp (⇑(c • f)) = c • ((Lp.memLp f).restrict s).toLp f := by
  ext1
  refine (ae_restrict_of_ae (Lp.coeFn_smul c f)).mp ?_
  refine (MemLp.coeFn_toLp ((Lp.memLp f).restrict s)).mp ?_
  refine (MemLp.coeFn_toLp ((Lp.memLp (c • f)).restrict s)).mp ?_
  refine
    (Lp.coeFn_smul c (MemLp.toLp f ((Lp.memLp f).restrict s))).mono fun x hx1 hx2 hx3 hx4 => ?_
  simp only [hx2, hx1, hx3, hx4, Pi.smul_apply]

/-- For `f : Lp E p μ`, we can define an element of `Lp E p (μ.restrict s)` by
`(Lp.memLp f).restrict s).toLp f`. This map is non-expansive. -/
theorem norm_Lp_toLp_restrict_le (s : Set X) (f : Lp E p μ) :
    ‖((Lp.memLp f).restrict s).toLp f‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

variable (X F 𝕜) in
/-- Continuous linear map sending a function of `Lp F p μ` to the same function in
`Lp F p (μ.restrict s)`. -/
noncomputable def LpToLpRestrictCLM (μ : Measure X) (p : ℝ≥0∞) [hp : Fact (1 ≤ p)] (s : Set X) :
    Lp F p μ →L[𝕜] Lp F p (μ.restrict s) :=
  @LinearMap.mkContinuous 𝕜 𝕜 (Lp F p μ) (Lp F p (μ.restrict s)) _ _ _ _ _ _ (RingHom.id 𝕜)
    ⟨⟨fun f => MemLp.toLp f ((Lp.memLp f).restrict s), fun f g => Lp_toLp_restrict_add f g s⟩,
      fun c f => Lp_toLp_restrict_smul c f s⟩
    1 (by intro f; rw [one_mul]; exact norm_Lp_toLp_restrict_le s f)

variable (𝕜) in
theorem LpToLpRestrictCLM_coeFn [Fact (1 ≤ p)] (s : Set X) (f : Lp F p μ) :
    LpToLpRestrictCLM X F 𝕜 μ p s f =ᵐ[μ.restrict s] f :=
  MemLp.coeFn_toLp ((Lp.memLp f).restrict s)

open UniformSpace in
theorem continuous_setIntegral_of_exists [NormedSpace ℝ E] {ι : Type*} [TopologicalSpace ι]
    {u : ι → X →₁[μ] E} (hu : Continuous u) (s : Set X)
    (h : ∀ i, BochnerIntegralExists (u i) (μ.restrict s)) :
    Continuous fun i ↦ integral _ (u i) (h i) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  rw [(Completion.isUniformInducing_coe E).isInducing.continuous_iff]
  have he : (fun i ↦ (↑(integral _ (u i) (h i)) : Completion E)) =
      L1.completedIntegral ∘ (LpToLpRestrictCLM X E ℝ μ 1 s) ∘ u := by
    funext i
    simp only [Function.comp_apply, ← (hasBochnerIntegral_integral (h i)).completedIntegral_eq]
    apply congrArg L1.completedIntegral
    exact Lp.ext ((h i).integrable.coeFn_toL1.trans
      (LpToLpRestrictCLM_coeFn ℝ s (u i)).symm)
  change Continuous (fun i ↦ (↑(integral _ (u i) (h i)) : Completion E))
  rw [he]
  exact L1.completedIntegral.continuous.comp ((LpToLpRestrictCLM X E ℝ μ 1 s).continuous.comp hu)

@[continuity]
theorem continuous_setIntegral [NormedSpace ℝ E] [CompleteSpace E] (s : Set X) :
    Continuous fun f : X →₁[μ] E ↦
      integral (μ.restrict s) f (L1.integrable_coeFn f).restrict.bochnerIntegralExists :=
  continuous_setIntegral_of_exists continuous_id s
    (fun f ↦ (L1.integrable_coeFn f).restrict.bochnerIntegralExists)

end ContinuousSetIntegral

end MeasureTheory

section OpenPos

open Measure

variable [SigmaAlgebra X] [TopologicalSpace X] [OpensSigmaAlgebra X]
  {μ : Measure X} [IsOpenPosMeasure μ]

theorem Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero [IsFiniteMeasureOnCompacts μ]
    {f : X → ℝ} {x : X} (f_cont : Continuous f) (f_comp : HasCompactSupport f) (f_nonneg : 0 ≤ f)
    (f_x : f x ≠ 0) :
    0 < integral μ f (f_cont.integrable_of_hasCompactSupport f_comp).bochnerIntegralExists := by
  have hf := f_cont.integrable_of_hasCompactSupport (μ := μ) f_comp
  have hp := (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ f_nonneg)
    (hf.integrableOn (s := univ))).mpr (by
      rw [inter_univ]
      exact IsOpen.measure_pos μ f_cont.isOpen_support ⟨x, f_x⟩)
  rwa [setIntegral_univ hf.bochnerIntegralExists] at hp

end OpenPos

section Support

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] {mX : SigmaAlgebra X}
  {ν : Measure X} {F : X → M}

theorem MeasureTheory.setIntegral_support
    (h : BochnerIntegralExists F ν := by bochner_integral_exists) :
    integral (ν.restrict (support F)) F
        (h.choose_spec.restrict_of_ae_compl_eq_zero
          (.of_forall fun _ hx ↦ notMem_support.mp hx)).bochnerIntegralExists =
      integral ν F h :=
  setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx ↦ notMem_support.mp hx) h

theorem MeasureTheory.setIntegral_tsupport [TopologicalSpace X]
    (h : BochnerIntegralExists F ν := by bochner_integral_exists) :
    integral (ν.restrict (tsupport F)) F
        (h.choose_spec.restrict_of_ae_compl_eq_zero
          (.of_forall fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx)).bochnerIntegralExists =
      integral ν F h :=
  setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx ↦ image_eq_zero_of_notMem_tsupport hx) h

end Support

section thickenedIndicator

variable [SigmaAlgebra X] [PseudoEMetricSpace X]

theorem measure_le_lintegral_thickenedIndicatorAux (μ : Measure X) {E : Set X}
    (E_mble : MeasurableSet E) (δ : ℝ) : μ E ≤ ∫⁻ x, (thickenedIndicatorAux δ E x : ℝ≥0∞) ∂μ := by
  convert_to lintegral μ (E.indicator fun _ => (1 : ℝ≥0∞)) ≤ lintegral μ (thickenedIndicatorAux δ E)
  · rw [lintegral_indicator E_mble]
    simp only [lintegral_one, Measure.restrict_apply, MeasurableSet.univ, univ_inter]
  · apply lintegral_mono
    apply indicator_le_thickenedIndicatorAux

set_option backward.defeqAttrib.useBackward true in
theorem measure_le_lintegral_thickenedIndicator (μ : Measure X) {E : Set X}
    (E_mble : MeasurableSet E) {δ : ℝ} (δ_pos : 0 < δ) :
    μ E ≤ ∫⁻ x, (thickenedIndicator δ_pos E x : ℝ≥0∞) ∂μ := by
  convert! measure_le_lintegral_thickenedIndicatorAux μ E_mble δ
  dsimp
  simp only [thickenedIndicatorAux_lt_top.ne, ENNReal.coe_toNNReal, Ne, not_false_iff]

end thickenedIndicator

-- We declare a new `{X : Type*}` to discard the instance `[SigmaAlgebra X]`
-- which has been in scope for the entire file up to this point.
variable {X : Type*}

section BilinearMap

namespace MeasureTheory

variable {X : Type*} {f : X → ℝ} {m m0 : SigmaAlgebra X} {μ : Measure X}

theorem Integrable.simpleFunc_mul (g : SimpleFunc X ℝ) (hf : Integrable f μ) :
    Integrable (⇑g * f) μ := by
  refine
    SimpleFunc.induction (fun c s hs => ?_)
      (fun g₁ g₂ _ h_int₁ h_int₂ =>
        (h_int₁.add h_int₂).congr (by rw [SimpleFunc.coe_add, add_mul]))
      g
  simp only [SimpleFunc.const_zero, SimpleFunc.coe_piecewise, SimpleFunc.coe_const,
    SimpleFunc.coe_zero, Set.piecewise_eq_indicator]
  have : Set.indicator s (Function.const X c) * f = s.indicator (c • f) := by
    ext1 x
    by_cases hx : x ∈ s
    · simp only [hx, Pi.mul_apply, Set.indicator_of_mem, Pi.smul_apply, smul_eq_mul,
        ← Function.const_def]
    · simp only [hx, Pi.mul_apply, Set.indicator_of_notMem, not_false_iff, zero_mul]
  rw [this, integrable_indicator_iff hs]
  exact (hf.smul c).integrableOn

theorem Integrable.simpleFunc_mul' (hm : m ≤ m0) (g : @SimpleFunc X m ℝ) (hf : Integrable f μ) :
    Integrable (⇑g * f) μ := by
  rw [← SimpleFunc.coe_toLargerSpace_eq hm g]; exact hf.simpleFunc_mul (g.toLargerSpace hm)

end MeasureTheory

end BilinearMap

section ParametricIntegral

variable {G 𝕜 : Type*} [TopologicalSpace X]
  [TopologicalSpace Y] [SigmaAlgebra Y] {μ : Measure Y}
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

open Metric ContinuousLinearMap

/-- If a continuous family on a compact integration set admits target integrals, then
the resulting values vary continuously. -/
theorem continuous_parametric_integral_of_continuous
    [FirstCountableTopology X] [LocallyCompactSpace X]
    [OpensSigmaAlgebra Y] [IsLocallyFiniteMeasure μ]
    {f : X → Y → E} (hf : Continuous f.uncurry) {s : Set Y} (hs : IsCompact s)
    {I : X → E} (hi : ∀ x, HasBochnerIntegral (f x) (I x) (μ.restrict s)) :
    Continuous I := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rcases exists_compact_mem_nhds x₀ with ⟨U, U_cpct, U_nhds⟩
  rcases (U_cpct.prod hs).bddAbove_image hf.norm.continuousOn with ⟨M, hM⟩
  refine (hi x₀).tendsto_of_dominated_convergence
    (F := f) (.of_forall hi) (integrableOn_const (C := M) (μ := μ) hs.measure_ne_top) ?_ ?_
  · filter_upwards [U_nhds] with x x_in
    rw [ae_restrict_iff]
    · filter_upwards with t t_in using hM (mem_image_of_mem _ <| mk_mem_prod x_in t_in)
    · exact (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  · filter_upwards with a
    exact (show Continuous (fun i ↦ f i a) by fun_prop).continuousAt.tendsto

/-- Consider a parameterized integral `x ↦ ∫ y, L (g y) (f x y)` where `L` is bilinear,
`g` is locally integrable and `f` is continuous and uniformly compactly supported. Then the
integral depends continuously on `x`. -/
lemma continuousOn_integral_bilinear_of_locally_integrable_of_compact_support
    [NormedSpace 𝕜 E] (L : F →L[𝕜] G →L[𝕜] E)
    {f : X → Y → G} {s : Set X} {k : Set Y} {g : Y → F}
    (hk : IsCompact k) (hf : ContinuousOn f.uncurry (s ×ˢ univ))
    (hfs : ∀ p, ∀ x, p ∈ s → x ∉ k → f p x = 0) (hg : IntegrableOn g k μ)
    {I : X → E} (hi : ∀ p ∈ s, HasBochnerIntegral (fun y ↦ L (g y) (f p y)) (I p) μ) :
    ContinuousOn I s := by
  intro q hq
  apply Metric.continuousWithinAt_iff'.2 (fun ε εpos ↦ ?_)
  have hd : Integrable (fun y ↦ ‖L‖ * ‖g y‖) (μ.restrict k) := hg.norm.const_mul _
  obtain ⟨δ, δpos, hδ⟩ := exists_pos_mul_lt εpos
    (integral _ (fun y ↦ ‖L‖ * ‖g y‖) hd.bochnerIntegralExists)
  rw [mul_comm] at hδ
  obtain ⟨v, v_mem, hv⟩ : ∃ v ∈ 𝓝[s] q, ∀ p ∈ v, ∀ x ∈ k, dist (f p x) (f q x) < δ :=
    hk.mem_uniformity_of_prod
      (hf.mono (Set.prod_mono_right (subset_univ k))) hq (dist_mem_uniformity δpos)
  simp_rw [dist_eq_norm] at hv ⊢
  filter_upwards [v_mem, self_mem_nhdsWithin] with p hp h'p
  have hdiff := ((hi p h'p).sub (hi q hq)).restrict_of_ae_compl_eq_zero
    (s := k) (.of_forall fun y hy ↦ by simp [hfs p y h'p hy, hfs q y hq hy])
  have hnorm := hdiff.integrable.norm.hasBochnerIntegral
  refine lt_of_le_of_lt (b := δ * integral _ (fun y ↦ ‖L‖ * ‖g y‖)
    hd.bochnerIntegralExists) ?_ hδ
  refine le_trans ?_ (hnorm.mono ((hasBochnerIntegral_integral hd.bochnerIntegralExists).smul δ)
    (Eventually.of_forall fun y ↦ ?_))
  · rw [← integral_eq _ hdiff.integrable.norm, integral_norm_eq_lintegral_enorm hdiff.integrable]
    simpa only [Integrable.norm_toL1_eq_lintegral_norm, ofReal_norm] using hdiff.norm_le
  · simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    by_cases hy : y ∈ k
    · rw [← map_sub, mul_comm δ]
      exact (le_opNorm₂ L _ _).trans (mul_le_mul_of_nonneg_left (hv p hp y hy).le
        (by positivity))
    · simp only [hfs p y h'p hy, hfs q y hq hy, sub_self, norm_zero]
      positivity

/-- Consider a parameterized integral `x ↦ ∫ y, f x y` where `f` is continuous and uniformly
compactly supported. Then the integral depends continuously on `x`. -/
lemma continuousOn_integral_of_compact_support
    {f : X → Y → E} {s : Set X} {k : Set Y} [IsFiniteMeasureOnCompacts μ]
    (hk : IsCompact k) (hf : ContinuousOn f.uncurry (s ×ˢ univ))
    (hfs : ∀ p, ∀ x, p ∈ s → x ∉ k → f p x = 0)
    {I : X → E} (hi : ∀ p ∈ s, HasBochnerIntegral (f p) (I p) μ) : ContinuousOn I s := by
  apply continuousOn_integral_bilinear_of_locally_integrable_of_compact_support
    (μ := μ) (lsmul ℝ ℝ) hk hf hfs (integrableOn_const (μ := μ) (C := (1 : ℝ)) hk.measure_ne_top)
    (g := fun _ ↦ 1)
  simpa using hi

end ParametricIntegral
