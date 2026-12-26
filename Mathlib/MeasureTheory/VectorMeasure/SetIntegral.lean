/-
Copyright (c) 2026 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.VectorMeasure.Integral

/-!
# Set integral

For an event `s`, integration on `s` uses the restriction of the vector measure. A value
in the original target exists precisely when the integral for this restriction does.
For incomplete targets, an integral over the whole space can exist even if the separate
integrals over an event and its complement do not. The additive formulas below compose
witnesses on the individual events.
-/

public section

assert_not_exists InnerProductSpace

open Filter Function MeasureTheory RCLike Set TopologicalSpace Topology ContinuousLinearMap
open scoped ENNReal NNReal Finset

variable {ι X E F G H : Type*} {mX : SigmaAlgebra X}
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G] [NormedAddCommGroup H]
  {μ : VectorMeasure X F} {f g : X → E} {s t : Set X}

namespace MeasureTheory.VectorMeasure

theorem IntegrableOn.mono (hs : MeasurableSet s) (hts : t ⊆ s) (h : μ.IntegrableOn f s) :
    μ.IntegrableOn f t := by
  by_cases ht : MeasurableSet t; swap
  · simp [VectorMeasure.IntegrableOn, restrict_not_measurable _ ht]
  apply Integrable.mono_measure h
  simp [variation_restrict, hs, ht, Measure.restrict_mono hts le_rfl]

theorem IntegrableOn.union (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hf : μ.IntegrableOn f s) (h'f : μ.IntegrableOn f t) :
    μ.IntegrableOn f (s ∪ t) := by
  apply Integrable.mono_measure (hf.add_measure h'f)
  grw [variation_restrict_le, Measure.restrict_union_le]
  simp [variation_restrict, hs, ht]

/- `simpNF` complains that this lemma can be proved by `simp`, because the `simp`-generated lemma
unfolds the abbrev `VectorMeasure.Integrable`. TODO: fix `simp`. See lean4#13958. -/
@[simp, nolint simpNF] theorem IntegrableOn.empty : μ.IntegrableOn f ∅ := by
  simp [VectorMeasure.IntegrableOn]

theorem IntegrableOn.biUnion_finite
    {s : Set ι} (hs : s.Finite) {t : ι → Set X} (ht : ∀ i ∈ s, MeasurableSet (t i))
    (h't : ∀ i ∈ s, μ.IntegrableOn f (t i)) :
    μ.IntegrableOn f (⋃ i ∈ s, t i) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | insert _ h's hf =>
    simp only [mem_insert_iff, forall_eq_or_imp, iUnion_iUnion_eq_or_left] at ht h't ⊢
    exact IntegrableOn.union ht.1 (h's.measurableSet_biUnion ht.2)  h't.1 (hf ht.2 h't.2)

theorem IntegrableOn.biUnion_finset {s : Finset ι} {t : ι → Set X}
    (ht : ∀ i ∈ s, MeasurableSet (t i)) (h't : ∀ i ∈ s, μ.IntegrableOn f (t i)) :
    μ.IntegrableOn f (⋃ i ∈ s, t i) :=
  IntegrableOn.biUnion_finite s.finite_toSet ht h't

theorem IntegrableOn.iUnion_finite [Finite ι] {t : ι → Set X}
    (ht : ∀ i, MeasurableSet (t i)) (h't : ∀ i, μ.IntegrableOn f (t i)) :
    μ.IntegrableOn f (⋃ i, t i) := by
  cases nonempty_fintype ι
  simpa using IntegrableOn.biUnion_finset (f := f) (μ := μ) (s := Finset.univ) (t := t)
    (fun i hi ↦ ht i) (fun i hi ↦ h't i)

@[simp] theorem integrableOn_univ : μ.IntegrableOn f univ ↔ μ.Integrable f := by
  simp [VectorMeasure.IntegrableOn]

theorem Integrable.integrableOn (h : μ.Integrable f) : μ.IntegrableOn f s := by
  rw [← integrableOn_univ] at h
  exact h.mono MeasurableSet.univ (subset_univ _)

theorem integrable_indicator_iff (hs : MeasurableSet s) :
    μ.Integrable (indicator s f) ↔ μ.IntegrableOn f s := by
  simp [VectorMeasure.Integrable, VectorMeasure.IntegrableOn, MeasureTheory.IntegrableOn,
    MeasureTheory.integrable_indicator_iff hs, variation_restrict hs]

theorem IntegrableOn.integrable_indicator (h : μ.IntegrableOn f s) (hs : MeasurableSet s) :
    μ.Integrable (indicator s f) :=
  (integrable_indicator_iff hs).2 h

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G] [NormedSpace ℝ H]
  {B : E →L[ℝ] F →L[ℝ] G}

variable {v w : G}

theorem integralOn_eq_iff (hs : MeasurableSet s) (hf : (μ.restrict s).IntegralExists f B) :
    μ.integralOn s f B hs hf = v ↔ (μ.restrict s).HasIntegral f B v :=
  integral_eq_iff hf

theorem hasIntegral_integralOn (hs : MeasurableSet s) (hf : (μ.restrict s).IntegralExists f B) :
    (μ.restrict s).HasIntegral f B (μ.integralOn s f B hs hf) :=
  hasIntegral_integral hf

namespace HasIntegral

theorem congrOn_ae (h : (μ.restrict s).HasIntegral f B v) (hs : MeasurableSet s)
    (hfg : ∀ᵐ x ∂μ.variation, x ∈ s → f x = g x) : (μ.restrict s).HasIntegral g B v := by
  apply h.congr
  rw [variation_restrict hs]
  exact (ae_restrict_iff' hs).2 hfg

theorem congrOn (h : (μ.restrict s).HasIntegral f B v) (hs : MeasurableSet s)
    (hfg : EqOn f g s) : (μ.restrict s).HasIntegral g B v :=
  h.congrOn_ae hs (Eventually.of_forall hfg)

theorem union (hfs : (μ.restrict s).HasIntegral f B v) (hft : (μ.restrict t).HasIntegral f B w)
    (hst : Disjoint s t) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (μ.restrict (s ∪ t)).HasIntegral f B (v + w) := by
  rw [μ.restrict_union hst hs ht]
  exact hfs.add_vectorMeasure hft

theorem sdiff (hfs : (μ.restrict s).HasIntegral f B v) (hft : (μ.restrict t).HasIntegral f B w)
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hts : t ⊆ s) :
    (μ.restrict (s \ t)).HasIntegral f B (v - w) := by
  have he : μ.restrict s - μ.restrict t = μ.restrict (s \ t) := by
    have hd : Disjoint (s \ t) t := Set.disjoint_left.mpr fun _ hx hxt ↦ hx.2 hxt
    rw [sub_eq_iff_eq_add, ← μ.restrict_union hd (hs.diff ht) ht,
      sdiff_union_of_subset hts]
  rw [← he]
  exact hfs.sub_vectorMeasure hft

theorem inter_add_sdiff (hs : MeasurableSet s) (ht : MeasurableSet t)
    (h₁ : (μ.restrict (s ∩ t)).HasIntegral f B v)
    (h₂ : (μ.restrict (s \ t)).HasIntegral f B w) : (μ.restrict s).HasIntegral f B (v + w) := by
  rw [← μ.restrict_inter_add_sdiff hs ht]
  exact h₁.add_vectorMeasure h₂

theorem empty : (μ.restrict ∅).HasIntegral f B 0 := by
  rw [restrict_empty]
  exact zero_vectorMeasure

theorem univ_iff : (μ.restrict univ).HasIntegral f B v ↔ μ.HasIntegral f B v := by
  rw [restrict_univ]

theorem add_compl (hs : MeasurableSet s) (hfs : (μ.restrict s).HasIntegral f B v)
    (hfc : (μ.restrict sᶜ).HasIntegral f B w) : μ.HasIntegral f B (v + w) := by
  simpa only [union_compl_self, restrict_univ] using
    hfs.union hfc disjoint_compl_right hs hs.compl

theorem compl (hf : μ.HasIntegral f B v) (hs : MeasurableSet s)
    (hfs : (μ.restrict s).HasIntegral f B w) : (μ.restrict sᶜ).HasIntegral f B (v - w) := by
  simpa only [compl_eq_univ_sdiff] using
    (univ_iff.mpr hf).sdiff hfs .univ hs (subset_univ _)

theorem biUnion_finset {s : ι → Set X} {z : ι → G} (t : Finset ι)
    (hs : ∀ i ∈ t, MeasurableSet (s i)) (hd : Set.Pairwise (↑t) (Disjoint on s))
    (hf : ∀ i ∈ t, (μ.restrict (s i)).HasIntegral f B (z i)) :
    (μ.restrict (⋃ i ∈ t, s i)).HasIntegral f B (∑ i ∈ t, z i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, Finset.sum_empty]
    exact empty
  | @insert i t hi ih =>
    simp only [Finset.coe_insert, Finset.forall_mem_insert, Set.pairwise_insert,
      Finset.set_biUnion_insert, Finset.sum_insert hi] at hs hf hd ⊢
    refine hf.1.union (ih hs.2 hd.1 hf.2) ?_ hs.1 (Finset.measurableSet_biUnion _ hs.2)
    simp only [disjoint_iUnion_right]
    exact fun j hj ↦ (hd.2 j hj (ne_of_mem_of_not_mem hj hi).symm).1

theorem iUnion_fintype [Fintype ι] {s : ι → Set X} {z : ι → G}
    (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Disjoint on s))
    (hf : ∀ i, (μ.restrict (s i)).HasIntegral f B (z i)) :
    (μ.restrict (⋃ i, s i)).HasIntegral f B (∑ i, z i) := by
  simpa using biUnion_finset (z := z) Finset.univ (fun i _ ↦ hs i)
    (fun _ _ _ _ hij ↦ hd hij) (fun i _ ↦ hf i)

end HasIntegral

theorem setIntegral_congr_ae (hs : MeasurableSet s) (hf : (μ.restrict s).IntegralExists f B)
    (h : ∀ᵐ x ∂μ.variation, x ∈ s → f x = g x) :
    μ.integralOn s f B hs hf =
      μ.integralOn s g B hs ((hasIntegral_integral hf).congrOn_ae hs h).integralExists :=
  ((integral_eq_iff _).mpr ((hasIntegral_integral hf).congrOn_ae hs h)).symm

theorem setIntegral_congr_fun (hs : MeasurableSet s) (hf : (μ.restrict s).IntegralExists f B)
    (h : EqOn f g s) :
    μ.integralOn s f B hs hf =
      μ.integralOn s g B hs ((hasIntegral_integral hf).congrOn hs h).integralExists :=
  setIntegral_congr_ae hs hf (Eventually.of_forall h)

theorem setIntegral_union (hst : Disjoint s t) (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hfs : (μ.restrict s).IntegralExists f B) (hft : (μ.restrict t).IntegralExists f B) :
    μ.integralOn (s ∪ t) f B (hs.union ht) ((hasIntegral_integral hfs).union
      (hasIntegral_integral hft) hst hs ht).integralExists =
      μ.integralOn s f B hs hfs + μ.integralOn t f B ht hft :=
  (integral_eq_iff _).mpr ((hasIntegral_integral hfs).union (hasIntegral_integral hft) hst hs ht)

@[simp]
theorem setIntegral_empty : μ.integralOn ∅ f B .empty HasIntegral.empty.integralExists = 0 :=
  (integral_eq_iff _).mpr HasIntegral.empty

@[simp]
theorem setIntegral_univ (hf : μ.IntegralExists f B) :
    μ.integralOn univ f B .univ
      (HasIntegral.univ_iff.mpr (hasIntegral_integral hf)).integralExists = μ.integral f B hf :=
  (integral_eq_iff _).mpr (HasIntegral.univ_iff.mpr (hasIntegral_integral hf))

/-- A measurable indicator and the corresponding restriction have the same domain and value. -/
theorem hasIntegral_indicator_iff (hs : MeasurableSet s) :
    μ.HasIntegral (s.indicator f) B v ↔ (μ.restrict s).HasIntegral f B v := by
  have hz : (μ.restrict sᶜ).HasIntegral (s.indicator f) B 0 := by
    apply HasIntegral.zero.congr
    rw [variation_restrict hs.compl]
    exact (indicator_ae_eq_restrict_compl hs).symm
  have he : s.indicator f =ᵐ[(μ.restrict s).variation] f := by
    rw [variation_restrict hs]
    exact indicator_ae_eq_restrict hs
  constructor
  · intro h
    have hd := h.sub_vectorMeasure hz
    have heq : μ - μ.restrict sᶜ = μ.restrict s :=
      sub_eq_iff_eq_add.mpr (μ.restrict_add_restrict_compl hs).symm
    rw [heq, sub_zero] at hd
    exact hd.congr he
  · intro h
    simpa only [add_zero] using HasIntegral.add_compl hs (h.congr he.symm) hz

theorem integralExists_indicator_iff (hs : MeasurableSet s) :
    μ.IntegralExists (s.indicator f) B ↔ (μ.restrict s).IntegralExists f B :=
  exists_congr fun _ ↦ hasIntegral_indicator_iff hs

theorem integral_indicator (hs : MeasurableSet s) (hf : (μ.restrict s).IntegralExists f B) :
    μ.integral (s.indicator f) B ((integralExists_indicator_iff hs).mpr hf) =
      μ.integralOn s f B hs hf :=
  (integral_eq_iff _).mpr ((hasIntegral_indicator_iff hs).mpr (hasIntegral_integral hf))

theorem hasIntegral_restrict_indicator_iff (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (μ.restrict s).HasIntegral (t.indicator f) B v ↔ (μ.restrict (s ∩ t)).HasIntegral f B v := by
  rw [hasIntegral_indicator_iff ht, μ.restrict_restrict ht hs, Set.inter_comm]

theorem setIntegral_indicator (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hf : (μ.restrict (s ∩ t)).IntegralExists f B) :
    μ.integralOn s (t.indicator f) B hs
      ((hasIntegral_restrict_indicator_iff hs ht).mpr (hasIntegral_integral hf)).integralExists =
      μ.integralOn (s ∩ t) f B (hs.inter ht) hf :=
  (integral_eq_iff _).mpr ((hasIntegral_restrict_indicator_iff hs ht).mpr (hasIntegral_integral hf))

namespace HasIntegral

theorem congr_set (hf : (μ.restrict s).HasIntegral f B v)
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : s =ᵐ[μ.variation] t) :
    (μ.restrict t).HasIntegral f B v := by
  rw [← hasIntegral_indicator_iff hs] at hf
  rw [← hasIntegral_indicator_iff ht]
  apply hf.congr
  filter_upwards [hst] with x hx
  replace hx : x ∈ s ↔ x ∈ t := by simpa using! hx
  simp [indicator]
  grind

theorem piecewise [DecidablePred (· ∈ s)] (hs : MeasurableSet s)
    (hf : (μ.restrict s).HasIntegral f B v) (hg : (μ.restrict sᶜ).HasIntegral g B w) :
    μ.HasIntegral (s.piecewise f g) B (v + w) := by
  rw [← Set.indicator_add_compl_eq_piecewise]
  exact ((hasIntegral_indicator_iff hs).mpr hf).add ((hasIntegral_indicator_iff hs.compl).mpr hg)

theorem zero_of_ae_eq_zero (ht : MeasurableSet t)
    (ht_eq : ∀ᵐ x ∂μ.variation, x ∈ t → f x = 0) :
    (μ.restrict t).HasIntegral f B 0 :=
  zero.congrOn_ae ht (by filter_upwards [ht_eq] with x hx hxt using (hx hxt).symm)

theorem zero_of_forall_eq_zero (ht : MeasurableSet t) (ht_eq : ∀ x ∈ t, f x = 0) :
    (μ.restrict t).HasIntegral f B 0 :=
  zero_of_ae_eq_zero ht (Eventually.of_forall ht_eq)

theorem frequently_ae_ne_zero_on (hf : (μ.restrict t).HasIntegral f B v)
    (ht : MeasurableSet t) (hv : v ≠ 0) :
    ∃ᶠ x in ae (μ.variation.restrict t), f x ≠ 0 := by
  intro h
  exact hv (hf.unique (zero_of_ae_eq_zero ht ((ae_restrict_iff' ht).mp (by simpa using h))))

theorem exists_ne_zero_on (hf : (μ.restrict t).HasIntegral f B v)
    (ht : MeasurableSet t) (hv : v ≠ 0) : ∃ x, x ∈ t ∧ f x ≠ 0 := by
  by_contra! h
  exact hv (hf.unique (zero_of_forall_eq_zero ht h))

theorem zero_of_variation_apply_eq_zero (hs : MeasurableSet s) (h : μ.variation s = 0) :
    (μ.restrict s).HasIntegral f B 0 := by
  have he : (μ.restrict s).variation = 0 := by
    rw [variation_restrict hs]
    exact Measure.restrict_eq_zero.2 h
  rw [variation_eq_zero.1 he]
  exact zero_vectorMeasure

theorem restrict_dirac' {a : X} {u : F} (hf : StronglyMeasurable f)
    (hs : MeasurableSet s) [Decidable (a ∈ s)] :
    ((VectorMeasure.dirac a u).restrict s).HasIntegral f B (if a ∈ s then B (f a) u else 0) := by
  rw [restrict_dirac hs]
  split_ifs
  · exact dirac' hf
  · exact zero_vectorMeasure

theorem restrict_dirac [MeasurableSingletonClass X] {a : X} {u : F}
    (hs : MeasurableSet s) [Decidable (a ∈ s)] :
    ((VectorMeasure.dirac a u).restrict s).HasIntegral f B (if a ∈ s then B (f a) u else 0) := by
  rw [VectorMeasure.restrict_dirac hs]
  split_ifs
  · exact dirac
  · exact zero_vectorMeasure

theorem union_of_ae_eq_zero (hf : (μ.restrict s).HasIntegral f B v)
    (hs : MeasurableSet s) (ht : MeasurableSet t) (ht_eq : ∀ᵐ x ∂μ.variation.restrict t, f x = 0) :
    (μ.restrict (s ∪ t)).HasIntegral f B v := by
  rw [← hasIntegral_indicator_iff hs] at hf
  rw [← hasIntegral_indicator_iff (hs.union ht)]
  apply hf.congr
  rw [ae_restrict_iff' ht] at ht_eq
  filter_upwards [ht_eq] with x hx
  classical
  simp only [indicator_apply, mem_union]
  grind

theorem union_of_forall_eq_zero (hf : (μ.restrict s).HasIntegral f B v)
    (hs : MeasurableSet s) (ht : MeasurableSet t) (ht_eq : ∀ x ∈ t, f x = 0) :
    (μ.restrict (s ∪ t)).HasIntegral f B v :=
  hf.union_of_ae_eq_zero hs ht ((ae_restrict_iff' ht).2 (Eventually.of_forall ht_eq))

theorem of_subset_of_ae_sdiff_eq_zero (hf : (μ.restrict s).HasIntegral f B v)
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hts : s ⊆ t)
    (h't : ∀ᵐ x ∂μ.variation.restrict (t \ s), f x = 0) :
    (μ.restrict t).HasIntegral f B v := by
  simpa only [union_sdiff_cancel hts] using hf.union_of_ae_eq_zero hs (ht.diff hs) h't

theorem of_subset_of_forall_sdiff_eq_zero (hf : (μ.restrict s).HasIntegral f B v)
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hts : s ⊆ t) (h't : ∀ x ∈ t \ s, f x = 0) :
    (μ.restrict t).HasIntegral f B v :=
  hf.of_subset_of_ae_sdiff_eq_zero hs ht hts
    ((ae_restrict_iff' (ht.diff hs)).2 (Eventually.of_forall h't))

theorem of_ae_compl_eq_zero (hf : (μ.restrict s).HasIntegral f B v)
    (hs : MeasurableSet s) (h : ∀ᵐ x ∂μ.variation, x ∉ s → f x = 0) : μ.HasIntegral f B v := by
  rw [← hasIntegral_indicator_iff hs] at hf
  apply hf.congr
  filter_upwards [h] with x hx
  by_cases hx' : x ∈ s <;> simp [hx', hx]

theorem of_forall_compl_eq_zero (hf : (μ.restrict s).HasIntegral f B v)
    (hs : MeasurableSet s) (h : ∀ x, x ∉ s → f x = 0) : μ.HasIntegral f B v :=
  hf.of_ae_compl_eq_zero hs (Eventually.of_forall h)

theorem const_restrict (hs : MeasurableSet s) [IsFiniteMeasure (μ.variation.restrict s)] (c : E) :
    (μ.restrict s).HasIntegral (fun _ ↦ c) B (B c (μ s)) :=
  (hasIntegral_indicator_iff hs).mp (indicator_const s hs
    (by simpa using measure_ne_top (μ.variation.restrict s) univ) c)

theorem singleton {a : X} (ha : MeasurableSet {a} := by measurability) :
    (μ.restrict {a}).HasIntegral f B (B (f a) (μ {a})) := by
  have : IsFiniteMeasure (μ.variation.restrict {a}) := by
    rw [← variation_restrict ha, restrict_singleton, variation_dirac]
    change IsFiniteMeasure (‖μ {a}‖₊ • Measure.dirac a)
    infer_instance
  exact (const_restrict ha (f a)).congrOn ha
    fun x hx ↦ congrArg f (Set.mem_singleton_iff.mp hx).symm

end HasIntegral

@[simp]
theorem setIntegral_const (hs : MeasurableSet s) [IsFiniteMeasure (μ.variation.restrict s)]
    (c : E) :
    μ.integralOn s (fun _ ↦ c) B hs (HasIntegral.const_restrict hs c).integralExists =
      B c (μ s) :=
  (integral_eq_iff _).mpr (HasIntegral.const_restrict hs c)

@[simp]
theorem integral_indicator_const (c : E) (hs : MeasurableSet s) (hμs : μ.variation s ≠ ∞) :
    μ.integral (s.indicator fun _ ↦ c) B (HasIntegral.indicator_const s hs hμs c).integralExists =
      B c (μ s) :=
  (integral_eq_iff _).mpr (HasIntegral.indicator_const s hs hμs c)

theorem HasIntegral.restrict_map {β : Type*} [SigmaAlgebra β] {φ : X → β}
    (hφ : Measurable φ) {f : β → E} {s : Set β} (hs : MeasurableSet s)
    (hfm : AEStronglyMeasurable f ((μ.restrict (φ ⁻¹' s)).variation.map φ hφ.aemeasurable))
    (h : (μ.restrict (φ ⁻¹' s)).HasIntegral (f ∘ φ) B v) :
    ((μ.map φ).restrict s).HasIntegral f B v := by
  rw [VectorMeasure.restrict_map μ hφ hs]
  exact h.map hφ hfm

theorem _root_.MeasurableEmbedding.hasIntegral_restrict_map_vectorMeasure
    {β : Type*} [SigmaAlgebra β] {φ : X → β} {f : β → E} (hφ : MeasurableEmbedding φ)
    {s : Set β} (hs : MeasurableSet s)
    (h : (μ.restrict (φ ⁻¹' s)).HasIntegral (f ∘ φ) B v) :
    ((μ.map φ).restrict s).HasIntegral f B v :=
  h.restrict_map hφ.measurable hs
    (hφ.aestronglyMeasurable_map_iff.mpr h.integrable.aestronglyMeasurable)

theorem _root_.Topology.IsClosedEmbedding.hasIntegral_restrict_map_vectorMeasure
    [TopologicalSpace X] [BorelSpace X] {β : Type*}
    [SigmaAlgebra β] [TopologicalSpace β] [BorelSpace β] {φ : X → β} {f : β → E} {s : Set β}
    (hs : MeasurableSet s) (hφ : IsClosedEmbedding φ)
    (h : (μ.restrict (φ ⁻¹' s)).HasIntegral (f ∘ φ) B v) :
    ((μ.map φ).restrict s).HasIntegral f B v :=
  hφ.measurableEmbedding.hasIntegral_restrict_map_vectorMeasure hs h

theorem HasIntegral.restrict_map_equiv {β : Type*} [SigmaAlgebra β] {e : X ≃ᵐ β}
    {f : β → E} {s : Set β} (hs : MeasurableSet s)
    (h : (μ.restrict (e ⁻¹' s)).HasIntegral (f ∘ e) B v) :
    ((μ.map e).restrict s).HasIntegral f B v :=
  e.measurableEmbedding.hasIntegral_restrict_map_vectorMeasure hs h

open UniformSpace in
/-- A bounded linear map on the output transports a certified value. -/
theorem HasIntegral.continuousLinearMap_apply (hf : μ.HasIntegral f B v) (C : G →L[ℝ] H) :
    μ.HasIntegral f ((compL ℝ F G H C) ∘L B) (C v) := by
  let D := (compL ℝ F G H C) ∘L B
  have he : (μ.dominated D).completedToL1 =
      C.completion.comp (μ.dominated B).completedToL1 := by
    apply (μ.dominated D).completed.toL1_unique
    intro A x
    rw [ContinuousLinearMap.comp_apply, (μ.dominated B).completedToL1_indicatorConstLp,
      C.completion_apply_coe]
    rfl
  refine ⟨hf.integrable, ?_⟩
  rw [he, ContinuousLinearMap.comp_apply, hf.completedToL1_eq, C.completion_apply_coe]

theorem continuousLinearMap_apply_integral (C : G →L[ℝ] H) (hf : μ.IntegralExists f B) :
    C (μ.integral f B hf) = μ.integral f ((compL ℝ F G H C) ∘L B)
      ((hasIntegral_integral hf).continuousLinearMap_apply C).integralExists :=
  ((integral_eq_iff _).mpr ((hasIntegral_integral hf).continuousLinearMap_apply C)).symm

/-- A bounded linear map on the input can be absorbed into the pairing. -/
theorem HasIntegral.comp {f : X → H} (C : H →L[ℝ] E) (hf : μ.HasIntegral f (B ∘L C) v) :
    μ.HasIntegral (C ∘ f) B v := by
  have he : (μ.dominated (B ∘L C)).completedToL1 =
      (μ.dominated B).completedToL1.comp (C.compLpL 1 μ.variation) := by
    apply (μ.dominated (B ∘L C)).completed.toL1_unique
    intro A x
    have hC : C.compLpL 1 μ.variation
        (indicatorConstLp 1 A.measurableSet A.measure_ne_top x) =
        indicatorConstLp 1 A.measurableSet A.measure_ne_top (C x) := by
      apply Lp.ext
      refine (C.coeFn_compLpL _).trans (EventuallyEq.trans ?_ indicatorConstLp_coeFn.symm)
      filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := A.measurableSet)
        (hμs := A.measure_ne_top) (c := x)] with a ha
      rw [ha]
      by_cases h : a ∈ (A : Set X) <;> simp [h]
    rw [ContinuousLinearMap.comp_apply, hC, (μ.dominated B).completedToL1_indicatorConstLp]
    rfl
  refine ⟨C.integrable_comp hf.integrable, ?_⟩
  rw [← hf.completedToL1_eq, he, ContinuousLinearMap.comp_apply]
  rfl

theorem integral_continuousLinearMap_comp {f : X → H} {C : H →L[ℝ] E}
    (hf : μ.IntegralExists f (B ∘L C)) :
    μ.integral (fun x ↦ C (f x)) B ((hasIntegral_integral hf).comp C).integralExists =
      μ.integral f (B ∘L C) hf :=
  (integral_eq_iff _).mpr ((hasIntegral_integral hf).comp C)

theorem HasIntegral.enorm_restrict_le_lintegral_enorm (hf : (μ.restrict s).HasIntegral f B v) :
    ‖v‖ₑ ≤ ‖B‖ₑ * ∫⁻ x in s, ‖f x‖ₑ ∂μ.variation := by
  rw [← (integral_eq_iff hf.integralExists).mpr hf]
  grw [enorm_integral_le_lintegral_enorm, variation_restrict_le]

theorem enorm_setIntegral_le_lintegral_enorm (hs : MeasurableSet s)
    (h : (μ.restrict s).IntegralExists f B) :
    ‖μ.integralOn s f B hs h‖ₑ ≤ ‖B‖ₑ * ∫⁻ x in s, ‖f x‖ₑ ∂μ.variation :=
  (hasIntegral_integral h).enorm_restrict_le_lintegral_enorm

theorem enorm_setIntegral_le_lintegral_enorm_transpose (hs : MeasurableSet s)
    (h : (μ.restrict s).IntegralExists f B) :
    ‖μ.integralOn s f B hs h‖ₑ ≤ ∫⁻ x in s, ‖f x‖ₑ ∂(μ.transpose B).variation := by
  unfold integralOn
  grw [enorm_integral_le_lintegral_enorm_transpose, transpose_restrict, variation_restrict_le]

theorem enorm_setIntegral_le_of_enorm_le_const_ae {C : ℝ≥0∞} (hs : MeasurableSet s)
    (h : (μ.restrict s).IntegralExists f B) (hC : ∀ᵐ x ∂μ.variation.restrict s, ‖f x‖ₑ ≤ C) :
    ‖μ.integralOn s f B hs h‖ₑ ≤ C * ‖B‖ₑ * μ.variation s := by
  apply (enorm_setIntegral_le_lintegral_enorm hs h).trans
  rw [mul_comm C, mul_assoc]
  gcongr
  exact (lintegral_mono_ae hC).trans (by simp)

theorem enorm_setIntegral_le_of_enorm_le_const {C : ℝ≥0∞} (hs : MeasurableSet s)
    (h : (μ.restrict s).IntegralExists f B) (hC : ∀ x ∈ s, ‖f x‖ₑ ≤ C) :
    ‖μ.integralOn s f B hs h‖ₑ ≤ C * ‖B‖ₑ * μ.variation s :=
  enorm_setIntegral_le_of_enorm_le_const_ae hs h ((ae_restrict_iff' hs).2 (Eventually.of_forall hC))

theorem norm_setIntegral_le_of_norm_le_const_ae {C : ℝ}
    [hμ : IsFiniteMeasure (μ.variation.restrict s)] (hs : MeasurableSet s)
    (h : (μ.restrict s).IntegralExists f B) (hC : ∀ᵐ x ∂μ.variation.restrict s, ‖f x‖ ≤ C) :
    ‖μ.integralOn s f B hs h‖ ≤ C * ‖B‖ * μ.variation.real s := by
  rw [← variation_restrict hs] at hC hμ
  apply (norm_integral_le_of_norm_le_const hC h).trans_eq
  simp [variation_restrict hs]

theorem norm_setIntegral_le_of_norm_le_const {C : ℝ}
    [IsFiniteMeasure (μ.variation.restrict s)] (hs : MeasurableSet s)
    (h : (μ.restrict s).IntegralExists f B) (hC : ∀ x ∈ s, ‖f x‖ ≤ C) :
    ‖μ.integralOn s f B hs h‖ ≤ C * ‖B‖ * μ.variation.real s :=
  norm_setIntegral_le_of_norm_le_const_ae hs h ((ae_restrict_iff' hs).2 (Eventually.of_forall hC))

private theorem setIntegral_iUnion_bound {ι : Type*} [Countable ι] {s : ι → Set X}
    (hm : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Disjoint on s))
    (hfi : μ.IntegrableOn f (⋃ i, s i)) :
    ∑' i, ‖B‖ₑ * ∫⁻ x in s i, ‖f x‖ₑ ∂μ.variation < ∞ := by
  rw [ENNReal.tsum_mul_left, ← lintegral_iUnion hm hd]
  simp only [VectorMeasure.IntegrableOn, VectorMeasure.Integrable,
    variation_restrict (MeasurableSet.iUnion hm)] at hfi
  exact ENNReal.mul_lt_top (by simp) hfi.2

/-- Countable additivity holds in the original space as soon as the integral over the
union and all the individual integrals belong to that space. The tails are controlled
by the integral of the norm, without any completeness assumption. -/
theorem hasSum_setIntegral_iUnion [Countable ι] {s : ι → Set X} {z : ι → G}
    (hm : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Disjoint on s))
    (h : (μ.restrict (⋃ i, s i)).HasIntegral f B v)
    (hi : ∀ i, (μ.restrict (s i)).HasIntegral f B (z i)) :
    HasSum z v := by
  classical
  have hbound := setIntegral_iUnion_bound (B := B) hm hd h.integrable
  rw [HasSum, tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_tsum_compl_atTop_zero hbound.ne) (fun _ ↦ zero_le) fun t ↦ ?_
  let r := {i | i ∉ t}
  have he : (⋃ i, s i) \ (⋃ i ∈ t, s i) = ⋃ i ∈ r, s i := by
    ext x
    simp only [Set.mem_sdiff, mem_iUnion, exists_prop, r, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨i, hi⟩, hx⟩
      exact ⟨i, fun hit ↦ hx ⟨i, hit, hi⟩, hi⟩
    · rintro ⟨i, hit, hi⟩
      refine ⟨⟨i, hi⟩, ?_⟩
      rintro ⟨j, hjt, hj⟩
      exact Set.disjoint_left.mp (hd (ne_of_mem_of_not_mem hjt hit).symm) hi hj
  have ht := HasIntegral.biUnion_finset (z := z) t (fun i _ ↦ hm i)
    (fun _ _ _ _ hij ↦ hd hij) (fun i _ ↦ hi i)
  have hr := h.sdiff ht (MeasurableSet.iUnion hm)
    (Finset.measurableSet_biUnion _ (fun i _ ↦ hm i)) (by simp [subset_iUnion s])
  rw [edist_comm, edist_eq_enorm_sub]
  refine hr.enorm_restrict_le_lintegral_enorm.trans_eq ?_
  rw [he, lintegral_biUnion (to_countable r) (fun i _ ↦ hm i)
    (fun _ _ _ _ hij ↦ hd hij), ENNReal.tsum_mul_left]
  rfl

theorem summable_setIntegral_iUnion [Countable ι] {s : ι → Set X} {z : ι → G}
    (hm : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Disjoint on s))
    (h : (μ.restrict (⋃ i, s i)).HasIntegral f B v)
    (hi : ∀ i, (μ.restrict (s i)).HasIntegral f B (z i)) :
    Summable z :=
  (hasSum_setIntegral_iUnion hm hd h hi).summable

theorem integral_iUnion [Countable ι] {s : ι → Set X}
    (hm : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Disjoint on s))
    (h : (μ.restrict (⋃ i, s i)).IntegralExists f B)
    (hi : ∀ i, (μ.restrict (s i)).IntegralExists f B) :
    μ.integralOn (⋃ i, s i) f B (MeasurableSet.iUnion hm) h =
      tsum (fun i ↦ μ.integralOn (s i) f B (hm i) (hi i)) _
        (hasSum_setIntegral_iUnion hm hd (hasIntegral_integral h)
          (fun i ↦ hasIntegral_integral (hi i))).hasUniqueSum :=
  (hasSum_setIntegral_iUnion hm hd (hasIntegral_integral h)
    (fun i ↦ hasIntegral_integral (hi i))).tsum_eq.symm

/-- Restricting a finite measure and integrating against its associated signed measure
has exactly the same domain and value as the Bochner integral on the event. -/
theorem hasIntegral_restrict_toSignedMeasure_iff {ρ : Measure X} [IsFiniteMeasure ρ]
    {f : X → G} (hs : MeasurableSet s) :
    (ρ.toSignedMeasure.restrict s).HasIntegral f (lsmul ℝ ℝ).flip v ↔
      HasBochnerIntegral f v (ρ.restrict s) := by
  rw [restrict_toSignedMeasure hs, hasIntegral_toSignedMeasure_iff]

@[simp]
theorem setIntegral_toSignedMeasure {ρ : Measure X} [IsFiniteMeasure ρ]
    {f : X → G} (hs : MeasurableSet s)
    (h : (ρ.toSignedMeasure.restrict s).IntegralExists f (lsmul ℝ ℝ).flip) :
    ρ.toSignedMeasure.integralOn s f (lsmul ℝ ℝ).flip hs h =
      MeasureTheory.integral (ρ.restrict s) f
        ((hasIntegral_restrict_toSignedMeasure_iff hs).mp h.choose_spec).bochnerIntegralExists :=
  ((hasIntegral_restrict_toSignedMeasure_iff hs).mp (hasIntegral_integral h)).integral_eq.symm

/-- Integrals of an integrable function on events of small variation tend to zero
whenever the specified values belong to the target. -/
theorem Integrable.tendsto_setIntegral_nhds_zero (hf : μ.Integrable f)
    {l : Filter ι} {s : ι → Set X} {z : ι → G}
    (hi : ∀ i, (μ.restrict (s i)).HasIntegral f B (z i))
    (hs : Tendsto (μ.variation ∘ s) l (𝓝 0)) : Tendsto z l (𝓝 0) := by
  rw [tendsto_iff_edist_tendsto_0]
  have h : Tendsto (fun i ↦ ‖B‖ₑ * ∫⁻ (x : X) in s i, ‖f x‖ₑ ∂μ.variation) l (𝓝 (‖B‖ₑ * 0)) :=
    ENNReal.Tendsto.const_mul (tendsto_setLIntegral_zero (ne_of_lt hf.2) hs) (by simp)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ ↦ zero_le) fun i ↦ ?_
  rw [edist_eq_enorm_sub, sub_zero]
  exact (hi i).enorm_restrict_le_lintegral_enorm

/-- Convergence in L¹ implies convergence of the specified set integrals. -/
theorem tendsto_setIntegral_of_L1 {F : ι → X → E} {z : ι → G} {l : Filter ι}
    (hf : (μ.restrict s).HasIntegral f B v) (hi : ∀ i, (μ.restrict s).HasIntegral (F i) B (z i))
    (hF : Tendsto (fun i ↦ ∫⁻ x, ‖F i x - f x‖ₑ ∂μ.variation) l (𝓝 0)) :
    Tendsto z l (𝓝 v) := by
  apply hf.tendsto_of_L1 hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hF
    (fun _ ↦ zero_le) fun i ↦ ?_
  exact lintegral_mono' (variation_restrict_le.trans Measure.restrict_le_self) le_rfl

theorem tendsto_setIntegral_of_L1' {F : ι → X → E} {z : ι → G} {l : Filter ι}
    (hf : (μ.restrict s).HasIntegral f B v) (hi : ∀ i, (μ.restrict s).HasIntegral (F i) B (z i))
    (hF : Tendsto (fun i ↦ eLpNorm (F i - f) 1 μ.variation) l (𝓝 0)) :
    Tendsto z l (𝓝 v) := by
  refine tendsto_setIntegral_of_L1 hf hi ?_
  simp_rw [eLpNorm_one_eq_lintegral_enorm, Pi.sub_apply] at hF
  exact hF

end MeasureTheory.VectorMeasure
