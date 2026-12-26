/-
Copyright (c) 2026 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Yi-Jing Tseng
-/
module

import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

public import Mathlib.MeasureTheory.Integral.Bochner.HasIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Semivariation

/-!
# Product of vector measures

Given two vector measures, we define their product `μ.prod ν B` as the vector measure assigning
to a measurable product `s × t` the mass `B (μ s) (ν t)`, if such a vector measure exists.
It exists when the output is complete and either measure has finite variation.

When both measures have finite variation, we prove stronger results, notably versions
of the Fubini theorem. We give general versions for arbitrary pairing functions, and
specialized versions for scalar multiplication. Their integrability hypotheses use the
unique product of the two finite variation measures. The inner integral is specified almost
everywhere by its defining relation, so exceptional sections need no integral value.

The relation `hasIntegral_prod_iff` is the symmetric existence and value statement.
`Integrable.exists_integral_vectorMeasure_prod_left` gives the unique class of section
integrals when the sections admit target values almost everywhere. This holds in particular
when the intermediate space is complete. The same statements also apply to incomplete
spaces, even if the individual integrals do not exist at every point.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace UniformSpace
open scoped ENNReal NNReal Finset Topology

variable {ι X Y E F G H I J : Type*} {mX : SigmaAlgebra X} {mY : SigmaAlgebra Y}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup I] [NormedSpace ℝ I]
  [NormedAddCommGroup J] [NormedSpace ℝ J]
  {μ : VectorMeasure X E} {ν : VectorMeasure Y F} {B : E →L[ℝ] F →L[ℝ] G}

namespace MeasureTheory.VectorMeasure

/-- Two vector measures `μ` and `ν` have a product with respect to `B` if there exists a
measure giving mass `B (μ s) (ν t)` to any measurable product set `s × t`.
This holds if the target is complete and either `μ` or `ν` has finite variation. -/
class HasProd (μ : VectorMeasure X E) (ν : VectorMeasure Y F) (B : E →L[ℝ] F →L[ℝ] G) : Prop where
  exists_prod : ∃ ρ : VectorMeasure (X × Y) G, ∀ (s : Set X) (t : Set Y),
    MeasurableSet s → MeasurableSet t → ρ (s ×ˢ t) = B (μ s) (ν t)

/-- The product of two vector measures `μ` and `ν` with respect to a continuous bilinear map `B`:
the vector measure giving mass `B (μ s) (ν t)` to any measurable product set `s × t`. It is defined
when such a measure exists, which `HasProd μ ν B` states, and it is then unique
(`prod_eq_of_forall_apply_prod`). -/
noncomputable def prod (μ : VectorMeasure X E) (ν : VectorMeasure Y F) (B : E →L[ℝ] F →L[ℝ] G)
    [h : HasProd μ ν B] : VectorMeasure (X × Y) G :=
  h.exists_prod.choose

@[simp] lemma prod_apply [h : HasProd μ ν B] {s : Set X} {t : Set Y}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    μ.prod ν B (s ×ˢ t) = B (μ s) (ν t) :=
  h.exists_prod.choose_spec s t hs ht

lemma HasProd.flip [HasProd μ ν B] : HasProd ν μ B.flip where
  exists_prod := by
    refine ⟨(μ.prod ν B).map Prod.swap, fun s t hs ht ↦ ?_⟩
    rw [map_apply _ (by fun_prop) (hs.prod ht)]
    simp [hs, ht]

lemma hasProd_flip_iff : HasProd ν μ B.flip ↔ HasProd μ ν B :=
  ⟨fun h ↦ by simpa using HasProd.flip (μ := ν) (ν := μ) (B := B.flip), fun h ↦ HasProd.flip⟩

omit [NormedSpace ℝ F] in
/-- If `ν` is a vector measure, and `s ⊆ X × Y` is measurable, then `x ↦ ν { y | (x, y) ∈ s }` is
a strongly measurable function. -/
theorem stronglyMeasurable_vectorMeasure_prodMk_left {s : Set (X × Y)}
    (hs : MeasurableSet s) : StronglyMeasurable fun x ↦ ν (Prod.mk x ⁻¹' s) := by
  induction s, hs
    using SigmaAlgebra.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => simp [stronglyMeasurable_const]
  | basic s hs =>
    obtain ⟨s, hs, t, -, rfl⟩ := hs
    classical
    simpa [mk_preimage_prod_right_eq_if, of_if] using stronglyMeasurable_const.indicator hs
  | compl s hs ihs =>
    simp_rw [preimage_compl, VectorMeasure.of_compl (measurable_prodMk_left hs)]
    exact stronglyMeasurable_const.sub ihs
  | iUnion f hfd hfm ihf =>
    have (a : X) : HasSum (fun i ↦ ν (Prod.mk a ⁻¹' f i)) (ν (Prod.mk a ⁻¹' ⋃ i, f i)) := by
      rw [preimage_iUnion]
      apply hasSum_of_disjoint_iUnion
      exacts [fun i ↦ measurable_prodMk_left (hfm i), hfd.mono fun _ _ ↦ .preimage _]
    exact StronglyMeasurable.hasSum ihf this

omit [NormedSpace ℝ E] in
theorem integrable_vectorMeasure_prodMk_left [IsFiniteMeasure μ.variation]
    {s : Set (X × Y)} (hs : MeasurableSet s) :
    μ.Integrable fun x ↦ ν (Prod.mk x ⁻¹' s) := by
  refine Integrable.of_bound (μ := μ.variation) ?_ ν.bound ?_
  · exact (stronglyMeasurable_vectorMeasure_prodMk_left hs).aestronglyMeasurable
  · exact Eventually.of_forall (fun x ↦ norm_apply_le_bound)

private theorem hasIntegral_iff_tendsto_of_dominated
    {B : F →L[ℝ] E →L[ℝ] G} {f : X → F} {fs : ℕ → X → F} {v : G} {vs : ℕ → G}
    {bound : X → ℝ} (hs : ∀ n, μ.HasIntegral (fs n) B (vs n))
    (hb : Integrable bound μ.variation)
    (hbound : ∀ n, ∀ᵐ a ∂μ.variation, ‖fs n a‖ ≤ bound a)
    (hlim : ∀ᵐ a ∂μ.variation, Tendsto (fun n ↦ fs n a) atTop (𝓝 (f a))) :
    μ.HasIntegral f B v ↔ Tendsto vs atTop (𝓝 v) := by
  have hf : Integrable f μ.variation :=
    ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n ↦ (hs n).integrable.aestronglyMeasurable) hlim,
      hasFiniteIntegral_of_dominated_convergence hb.hasFiniteIntegral hbound hlim⟩
  have h := tendsto_toL1_of_dominated_convergence (fun n ↦ (hs n).integrable) hf hb hbound hlim
  have ht := (μ.dominated B).completedToL1.continuous.continuousAt.tendsto.comp h
  simp only [Function.comp_def, fun i ↦ (hs i).completedToL1_eq] at ht
  rw [(Completion.isUniformInducing_coe G).isInducing.tendsto_nhds_iff]
  exact ⟨fun H ↦ H.completedToL1_eq ▸ ht, fun H ↦ ⟨hf, tendsto_nhds_unique ht H⟩⟩

private theorem hasIntegral_iUnion_iff_hasSum [IsFiniteMeasure μ.variation]
    {C : J →L[ℝ] E →L[ℝ] I} {L : F →L[ℝ] J} {u : ℕ → I} {v : I}
    {s : ℕ → Set (X × Y)} (hs : ∀ n, MeasurableSet (s n))
    (hd : Pairwise (Disjoint on s))
    (hu : ∀ n, μ.HasIntegral (fun x ↦ L (ν (Prod.mk x ⁻¹' s n))) C (u n)) :
    μ.HasIntegral (fun x ↦ L (ν (Prod.mk x ⁻¹' ⋃ n, s n))) C v ↔ HasSum u v := by
  have aux (a : ℕ → Finset ℕ) (ha : Tendsto a atTop atTop) :
      μ.HasIntegral (fun x ↦ L (ν (Prod.mk x ⁻¹' ⋃ n, s n))) C v ↔
        Tendsto (fun k ↦ ∑ n ∈ a k, u n) atTop (𝓝 v) := by
    refine hasIntegral_iff_tendsto_of_dominated
      (fs := fun k ↦ ∑ n ∈ a k, fun x ↦ L (ν (Prod.mk x ⁻¹' s n)))
      (fun k ↦ HasIntegral.sum fun n _ ↦ hu n) (integrable_const (‖L‖ * ν.bound)) ?_ ?_
    · intro k
      filter_upwards with x
      rw [Finset.sum_apply, ← _root_.map_sum, ← VectorMeasure.of_biUnion_finset]
      · exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left norm_apply_le_bound (norm_nonneg _))
      · exact fun i _ j _ hij ↦ (hd hij).preimage _
      · exact fun i _ ↦ measurable_prodMk_left (hs i)
    · filter_upwards with x
      have h : HasSum (fun n ↦ ν (Prod.mk x ⁻¹' s n)) (ν (Prod.mk x ⁻¹' ⋃ n, s n)) := by
        rw [preimage_iUnion]
        exact hasSum_of_disjoint_iUnion (fun n ↦ measurable_prodMk_left (hs n))
          (fun _ _ hij ↦ (hd hij).preimage _)
      simp only [Finset.sum_apply]
      exact (h.mapL L).comp ha
  constructor
  · intro h
    rw [HasSum, SummationFilter.unconditional_filter, tendsto_iff_seq_tendsto]
    exact fun a ha ↦ (aux a ha).mp h
  · intro h
    exact (aux Finset.range tendsto_finset_range).mpr h.tendsto_sum_nat

/-- Integrating the masses of the sections constructs the product in a complete target. -/
private noncomputable def prodOfIsFiniteMeasureLeft
    (μ : VectorMeasure X E) (ν : VectorMeasure Y F) (B : E →L[ℝ] F →L[ℝ] G)
    [IsFiniteMeasure μ.variation] [CompleteSpace G] :
    VectorMeasure (X × Y) G where
  -- The carrier of a vector measure requires zero off the σ-algebra. The integral
  -- itself is used only on the measurable branch, with variation integrability proved there.
  measureOf' s := open scoped Classical in
    if hs : MeasurableSet s then
      μ.integral (fun x ↦ ν (Prod.mk x ⁻¹' s)) B.flip
        (Integrable.integralExists _ (integrable_vectorMeasure_prodMk_left hs))
    else 0
  empty' := by simp
  not_measurable' := by simp +contextual
  m_iUnion' f f_meas f_disj := by
    simp only [f_meas, MeasurableSet.iUnion f_meas, ↓reduceDIte]
    apply (hasIntegral_iUnion_iff_hasSum (μ := μ) (ν := ν) (L := ContinuousLinearMap.id ℝ F)
      (C := B.flip) f_meas f_disj (fun n ↦ hasIntegral_integral
        (Integrable.integralExists _ (integrable_vectorMeasure_prodMk_left (f_meas n))))).mp
    exact hasIntegral_integral (Integrable.integralExists _
      (integrable_vectorMeasure_prodMk_left (MeasurableSet.iUnion f_meas)))

instance [CompleteSpace G] [IsFiniteMeasure μ.variation] : HasProd μ ν B where
  exists_prod := by
    classical
    refine ⟨prodOfIsFiniteMeasureLeft μ ν B, fun s t hs ht ↦ ?_⟩
    change (if h : MeasurableSet (s ×ˢ t) then
      μ.integral (fun x ↦ ν (Prod.mk x ⁻¹' (s ×ˢ t))) B.flip
        (Integrable.integralExists _ (integrable_vectorMeasure_prodMk_left h)) else 0) = _
    rw [dite_eq_left (hs.prod ht)]
    apply (integral_eq_iff _).mpr
    refine (HasIntegral.indicator_const (μ := μ) (B := B.flip) s hs
      (measure_ne_top _ _) (ν t)).congr (ae_of_all _ fun x ↦ ?_)
    simp [mk_preimage_prod_right_eq_if, of_if, Set.indicator]

instance [CompleteSpace G] [h : IsFiniteMeasure ν.variation] : HasProd μ ν B :=
  hasProd_flip_iff.1 inferInstance

lemma prod_eq_of_forall_apply_prod [HasProd μ ν B] {ρ : VectorMeasure (X × Y) G}
    (hρ : ∀ (s : Set X) (t : Set Y),
      MeasurableSet s → MeasurableSet t → ρ (s ×ˢ t) = B (μ s) (ν t)) :
    μ.prod ν B = ρ := by
  apply ext_of_generateFrom _ _ generateFrom_prod.symm isPiSystem_prod
  · rw [← univ_prod_univ, hρ _ _ MeasurableSet.univ MeasurableSet.univ,
      prod_apply MeasurableSet.univ MeasurableSet.univ]
  · rintro - ⟨s, hs, t, ht, rfl⟩
    rw [prod_apply hs ht, hρ _ _ hs ht]

@[simp] lemma map_prod_swap [HasProd μ ν B] :
    (μ.prod ν B).map Prod.swap =
      haveI := HasProd.flip (μ := μ) (ν := ν) (B := B); ν.prod μ B.flip := by
  have : HasProd ν μ B.flip := HasProd.flip
  apply (prod_eq_of_forall_apply_prod (fun s t hs ht ↦ ?_)).symm
  rw [map_apply _ measurable_swap (hs.prod ht)]
  simp [hs, ht]

/-- Integrating the sections of a product also computes any bounded linear image of its mass. -/
private theorem hasIntegral_prod_sections [HasProd μ ν B] [IsFiniteMeasure μ.variation]
    (L : F →L[ℝ] J) (C : J →L[ℝ] E →L[ℝ] I) (D : G →L[ℝ] I)
    (h : ∀ y z, D (B y z) = C (L z) y)
    {s : Set (X × Y)} (hs : MeasurableSet s) :
    μ.HasIntegral (fun x ↦ L (ν (Prod.mk x ⁻¹' s))) C (D (μ.prod ν B s)) := by
  induction s, hs using SigmaAlgebra.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty =>
    simpa [Pi.zero_def] using (HasIntegral.zero (μ := μ) (E := J) (B := C))
  | basic s hs =>
    obtain ⟨s, hs, t, ht, rfl⟩ := hs
    rw [prod_apply hs ht, h]
    refine (HasIntegral.indicator_const (μ := μ) (B := C) s hs
      (measure_ne_top _ _) (L (ν t))).congr (ae_of_all _ fun x ↦ ?_)
    classical
    by_cases hx : x ∈ s <;> simp [hx]
  | compl s hs ih =>
    rw [VectorMeasure.of_compl hs, _root_.map_sub, ← univ_prod_univ,
      prod_apply MeasurableSet.univ MeasurableSet.univ, h]
    refine ((HasIntegral.const (μ := μ) (B := C) (L (ν univ))).sub ih).congr ?_
    filter_upwards with x
    simp only [preimage_compl, VectorMeasure.of_compl (measurable_prodMk_left hs),
      _root_.map_sub, Pi.sub_apply]
  | iUnion f hd hm ih =>
    apply (hasIntegral_iUnion_iff_hasSum (ν := ν) hm hd ih).mpr
    exact (hasSum_of_disjoint_iUnion hm hd).mapL D

theorem hasIntegral_prod [HasProd μ ν B] [IsFiniteMeasure μ.variation]
    {s : Set (X × Y)} (hs : MeasurableSet s) :
    μ.HasIntegral (fun x ↦ ν (Prod.mk x ⁻¹' s)) B.flip (μ.prod ν B s) :=
  hasIntegral_prod_sections (B := B) (.id ℝ F) B.flip (.id ℝ G) (fun _ _ ↦ rfl) hs

lemma prod_apply_eq_integral [HasProd μ ν B] [IsFiniteMeasure μ.variation]
    {s : Set (X × Y)} (hs : MeasurableSet s) :
    μ.prod ν B s = μ.integral (fun x ↦ ν (Prod.mk x ⁻¹' s)) B.flip
      (hasIntegral_prod (B := B) hs).integralExists :=
  ((integral_eq_iff _).mpr (hasIntegral_prod hs)).symm

lemma prod_flip_apply_eq_integral [IsFiniteMeasure μ.variation] {B : F →L[ℝ] E →L[ℝ] G}
    [HasProd μ ν B.flip] {s : Set (X × Y)} (hs : MeasurableSet s) :
    μ.prod ν B.flip s = μ.integral (fun x ↦ ν (Prod.mk x ⁻¹' s)) B
      (hasIntegral_prod (B := B.flip) hs).integralExists :=
  prod_apply_eq_integral hs

private theorem enorm_le_lintegral {f : X → F} {C : F →L[ℝ] E →L[ℝ] G} {v : G}
    (h : μ.HasIntegral f C v) :
    ‖v‖ₑ ≤ ‖C‖ₑ * ∫⁻ x, ‖f x‖ₑ ∂μ.variation := by
  simpa only [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, Integrable.enorm_toL1] using
    ENNReal.ofReal_le_ofReal (h.norm_le (norm_nonneg _))

lemma variation_prod_le [HasProd μ ν B] [IsFiniteMeasure μ.variation] [SFinite ν.variation] :
    (μ.prod ν B).variation ≤ ‖B‖ₑ • μ.variation.productBySections ν.variation := by
  apply variation_le_of_forall_enorm_le (fun s hs ↦ ?_)
  simp only [Measure.smul_apply, smul_eq_mul,
    Measure.productBySections_apply (μ := μ.variation) (ν := ν.variation) hs]
  refine (enorm_le_lintegral (hasIntegral_prod (μ := μ) (ν := ν) (B := B) hs)).trans ?_
  rw [ContinuousLinearMap.opENorm_flip]
  exact mul_le_mul_of_nonneg_left (lintegral_mono fun _ ↦ enorm_measure_le_variation ν _)
    zero_le

instance [HasProd μ ν B] [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation] :
    IsFiniteMeasure (μ.prod ν B).variation := by
  have : IsFiniteMeasure (‖B‖ₑ • μ.variation.productBySections ν.variation) := by
    simp only [enorm_eq_nnnorm, Measure.coe_nnreal_smul]
    infer_instance
  exact isFiniteMeasure_of_le _ variation_prod_le

omit [NormedSpace ℝ H] in
lemma _root_.MeasureTheory.Integrable.prod_vectorMeasure
    [HasProd μ ν B] [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    {f : X × Y → H} (hf : Integrable f (μ.variation.prod ν.variation)) :
    (μ.prod ν B).Integrable f := by
  rw [Measure.prod_eq_productBySections μ.variation ν.variation] at hf
  exact Integrable.of_measure_le_smul (by simp) variation_prod_le hf

/-- Integrate the simple function on a section by summing its nonzero fibers.
The same finite family works for all sections, including the empty fibers. -/
private noncomputable def sectionSum (ν : VectorMeasure Y F) (B : G →L[ℝ] F →L[ℝ] J)
    (s : SimpleFunc (X × Y) G) (x : X) : J :=
  ∑ c ∈ s.nonzeroRange, B c.val (ν (Prod.mk x ⁻¹' (s ⁻¹' {c.val})))

private theorem stronglyMeasurable_sectionSum (ν : VectorMeasure Y F)
    (B : G →L[ℝ] F →L[ℝ] J) (s : SimpleFunc (X × Y) G) :
    StronglyMeasurable (sectionSum ν B s) := by
  apply Finset.stronglyMeasurable_fun_sum
  intro c _
  exact (B c.val).continuous.comp_stronglyMeasurable
    (stronglyMeasurable_vectorMeasure_prodMk_left (s.measurableSet_fiber c.val))

private theorem hasIntegral_sectionSum {B : G →L[ℝ] F →L[ℝ] J}
    {s : SimpleFunc (X × Y) G} {x : X} (hs : ν.Integrable fun y ↦ s (x, y)) :
    ν.HasIntegral (fun y ↦ s (x, y)) B (sectionSum ν B s x) := by
  classical
  let t := s.comp (Prod.mk x) measurable_prodMk_left
  have hsub : t.nonzeroRange ⊆ s.nonzeroRange := by
    intro c hc
    obtain ⟨y, hy⟩ := SimpleFunc.mem_range.mp (SimpleFunc.mem_nonzeroRange.mp hc)
    exact SimpleFunc.mem_nonzeroRange.mpr (SimpleFunc.mem_range.mpr ⟨(x, y), hy⟩)
  have he : ∑ c ∈ t.nonzeroRange, B c.val (ν (t ⁻¹' {c.val})) = sectionSum ν B s x := by
    unfold sectionSum
    refine Finset.sum_subset hsub ?_
    intro c _ hc
    have hem : t ⁻¹' {c.val} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro y hy
      exact hc (SimpleFunc.mem_nonzeroRange.mpr (SimpleFunc.mem_range.mpr ⟨y, hy⟩))
    rw [hem, VectorMeasure.empty, _root_.map_zero]
  rw [← he]
  exact HasIntegral.simple t hs

private theorem hasIntegral_sectionSum_prod [IsFiniteMeasure μ.variation]
    {A : E →L[ℝ] F →L[ℝ] H} [HasProd μ ν A] {B : G →L[ℝ] F →L[ℝ] J}
    {C : J →L[ℝ] E →L[ℝ] I} {D : G →L[ℝ] H →L[ℝ] I}
    (s : SimpleFunc (X × Y) G) (h : ∀ x y z, D x (A y z) = C (B x z) y) :
    μ.HasIntegral (sectionSum ν B s) C
      (∑ c ∈ s.nonzeroRange, D c.val (μ.prod ν A (s ⁻¹' {c.val}))) := by
  have he : sectionSum ν B s =
      ∑ c ∈ s.nonzeroRange, fun x ↦ B c.val (ν (Prod.mk x ⁻¹' (s ⁻¹' {c.val}))) := by
    ext x
    rw [Finset.sum_apply]
    rfl
  rw [he]
  exact HasIntegral.sum fun c _ ↦ hasIntegral_prod_sections (B := A)
    (B c.val) C (D c.val) (h c.val) (s.measurableSet_fiber _)

omit [NormedSpace ℝ G] in
private theorem exists_approximation {f : X × Y → G} (hf : StronglyMeasurable f) :
    ∃ s : ℕ → SimpleFunc (X × Y) G, (∀ n z, ‖s n z‖ ≤ ‖f z‖ + ‖f z‖) ∧
      ∀ z, Tendsto (fun n ↦ s n z) atTop (𝓝 (f z)) := by
  classical
  borelize G
  have : SeparableSpace (range f ∪ {0} : Set G) := hf.separableSpace_range_union_singleton
  refine ⟨SimpleFunc.approxOn f hf.measurable (range f ∪ {0}) 0 (by simp),
    fun n z ↦ SimpleFunc.norm_approxOn_zero_le _ _ z n, fun z ↦ ?_⟩
  apply SimpleFunc.tendsto_approxOn
  exact subset_closure (Or.inl (mem_range_self _))

private theorem tendsto_sectionSum {f : X × Y → G} {s : ℕ → SimpleFunc (X × Y) G}
    {B : G →L[ℝ] F →L[ℝ] J} {v : J} {x : X}
    (h : ν.HasIntegral (fun y ↦ f (x, y)) B v)
    (hb : ∀ᵐ y ∂ν.variation, ∀ n, ‖s n (x, y)‖ ≤ ‖f (x, y)‖ + ‖f (x, y)‖)
    (ht : ∀ᵐ y ∂ν.variation, Tendsto (fun n ↦ s n (x, y)) atTop (𝓝 (f (x, y)))) :
    Tendsto (fun n ↦ sectionSum ν B (s n) x) atTop (𝓝 v) := by
  have hi := h.integrable.norm.add h.integrable.norm
  have hi' (n : ℕ) : ν.Integrable fun y ↦ s n (x, y) :=
    hi.mono' ((s n).comp (Prod.mk x) measurable_prodMk_left).aestronglyMeasurable
      (hb.mono fun _ hy ↦ hy n)
  exact (hasIntegral_iff_tendsto_of_dominated (fun n ↦ hasIntegral_sectionSum (hi' n))
    hi (fun n ↦ hb.mono fun _ hy ↦ hy n) ht).mp h

/-- Measurability of section integrals when all sections have the specified values. -/
theorem _root_.MeasureTheory.StronglyMeasurable.integral_vectorMeasure_prod_right'
    {B : G →L[ℝ] F →L[ℝ] J} {f : X × Y → G} {g : X → J}
    (hf : StronglyMeasurable f) (hg : ∀ x, ν.HasIntegral (fun y ↦ f (x, y)) B (g x)) :
    StronglyMeasurable g := by
  obtain ⟨s, hb, ht⟩ := exists_approximation hf
  apply stronglyMeasurable_of_tendsto (atTop : Filter ℕ)
    (fun n ↦ stronglyMeasurable_sectionSum ν B (s n))
  refine tendsto_pi_nhds.mpr fun x ↦ tendsto_sectionSum (hg x) ?_ ?_
  · exact ae_of_all _ fun y n ↦ hb n (x, y)
  · exact ae_of_all _ fun y ↦ ht (x, y)

theorem _root_.MeasureTheory.StronglyMeasurable.integral_vectorMeasure_prod_right
    {B : G →L[ℝ] F →L[ℝ] J} {f : X → Y → G} {g : X → J}
    (hf : StronglyMeasurable (uncurry f)) (hg : ∀ x, ν.HasIntegral (f x) B (g x)) :
    StronglyMeasurable g :=
  hf.integral_vectorMeasure_prod_right' hg

theorem _root_.MeasureTheory.StronglyMeasurable.integral_vectorMeasure_prod_left'
    {B : G →L[ℝ] E →L[ℝ] J} {f : X × Y → G} {g : Y → J}
    (hf : StronglyMeasurable f) (hg : ∀ y, μ.HasIntegral (fun x ↦ f (x, y)) B (g y)) :
    StronglyMeasurable g :=
  (hf.comp_measurable measurable_swap).integral_vectorMeasure_prod_right' hg

theorem _root_.MeasureTheory.StronglyMeasurable.integral_vectorMeasure_prod_left
    {B : G →L[ℝ] E →L[ℝ] J} {f : X → Y → G} {g : Y → J}
    (hf : StronglyMeasurable (uncurry f)) (hg : ∀ y, μ.HasIntegral (fun x ↦ f x y) B (g y)) :
    StronglyMeasurable g :=
  hf.integral_vectorMeasure_prod_left' hg

omit [NormedSpace ℝ G] in
private theorem exists_approximation_ae {f : X × Y → G} {ρ : Measure (X × Y)}
    (hf : AEStronglyMeasurable f ρ) :
    ∃ s : ℕ → SimpleFunc (X × Y) G, (∀ᵐ z ∂ρ, ∀ n, ‖s n z‖ ≤ ‖f z‖ + ‖f z‖) ∧
      ∀ᵐ z ∂ρ, Tendsto (fun n ↦ s n z) atTop (𝓝 (f z)) := by
  obtain ⟨s, h, h'⟩ := exists_approximation hf.stronglyMeasurable_mk
  refine ⟨s, ?_, ?_⟩
  · filter_upwards [hf.ae_eq_mk] with z hz
    rw [hz]
    exact fun n ↦ h n z
  · filter_upwards [hf.ae_eq_mk] with z hz
    rw [hz]
    exact h' z

/-- The section relation need only hold almost everywhere. No target value is required
for any exceptional section. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.integral_vectorMeasure_prod_right'
    [SFinite ν.variation] {ρ : Measure X} {B : G →L[ℝ] F →L[ℝ] J} {f : X × Y → G} {g : X → J}
    (hf : AEStronglyMeasurable f (ρ.productBySections ν.variation))
    (hg : ∀ᵐ x ∂ρ, ν.HasIntegral (fun y ↦ f (x, y)) B (g x)) :
    AEStronglyMeasurable g ρ := by
  obtain ⟨s, hb, ht⟩ := exists_approximation_ae hf
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
    (fun n ↦ (stronglyMeasurable_sectionSum ν B (s n)).aestronglyMeasurable) ?_
  filter_upwards [hg, Measure.ae_ae_of_ae_prod hb, Measure.ae_ae_of_ae_prod ht] with x hx hb ht
  exact tendsto_sectionSum hx hb ht

private theorem lintegral_enorm_sections_le [SFinite ν.variation]
    {ρ : Measure X} {B : G →L[ℝ] F →L[ℝ] J} {f : X × Y → G} {g : X → J}
    (hf : AEStronglyMeasurable f (ρ.productBySections ν.variation))
    (hg : ∀ᵐ x ∂ρ, ν.HasIntegral (fun y ↦ f (x, y)) B (g x)) :
    ∫⁻ x, ‖g x‖ₑ ∂ρ ≤ ‖B‖ₑ * ∫⁻ z, ‖f z‖ₑ ∂ρ.productBySections ν.variation := by
  rw [lintegral_productBySections _ hf.enorm, ← lintegral_const_mul' ‖B‖ₑ _ (by simp)]
  exact lintegral_mono_ae (hg.mono fun _ h ↦ enorm_le_lintegral h)

theorem _root_.MeasureTheory.Integrable.integral_vectorMeasure_prod_left
    [SFinite ν.variation] {ρ : Measure X} {B : G →L[ℝ] F →L[ℝ] J} {f : X × Y → G} {g : X → J}
    (hf : Integrable f (ρ.productBySections ν.variation))
    (hg : ∀ᵐ x ∂ρ, ν.HasIntegral (fun y ↦ f (x, y)) B (g x)) :
    Integrable g ρ := by
  refine ⟨hf.aestronglyMeasurable.integral_vectorMeasure_prod_right' hg, ?_⟩
  exact (lintegral_enorm_sections_le hf.aestronglyMeasurable hg).trans_lt
    (ENNReal.mul_lt_top (by simp) hf.hasFiniteIntegral)

/-- A section integral defined almost everywhere gives a unique integrable class. -/
theorem _root_.MeasureTheory.Integrable.exists_integral_vectorMeasure_prod_left
    [SFinite ν.variation] {ρ : Measure X} {B : G →L[ℝ] F →L[ℝ] J} {f : X × Y → G}
    (hf : Integrable f (ρ.productBySections ν.variation))
    (he : ∀ᵐ x ∂ρ, ν.IntegralExists (fun y ↦ f (x, y)) B) :
    ∃! g : X →₁[ρ] J, ∀ᵐ x ∂ρ, ν.HasIntegral (fun y ↦ f (x, y)) B (g x) := by
  classical
  have hp (x : X) : ∃ z, ν.IntegralExists (fun y ↦ f (x, y)) B →
      ν.HasIntegral (fun y ↦ f (x, y)) B z := by
    by_cases hx : ν.IntegralExists (fun y ↦ f (x, y)) B
    · exact ⟨hx.choose, fun _ ↦ hx.choose_spec⟩
    · exact ⟨0, fun h ↦ (hx h).elim⟩
  choose g hg using hp
  have h : ∀ᵐ x ∂ρ, ν.HasIntegral (fun y ↦ f (x, y)) B (g x) := he.mono hg
  have hi := hf.integral_vectorMeasure_prod_left h
  refine ⟨hi.toL1 g, ?_, ?_⟩
  · filter_upwards [hi.coeFn_toL1, h] with x hx hx'
    rwa [hx]
  · intro g' hg'
    apply Lp.ext
    filter_upwards [hi.coeFn_toL1, h, hg'] with x hx hx' hx''
    rw [hx]
    exact hx''.unique hx'

/-- With a complete intermediate space the integrable class of section integrals
exists unconditionally for a product-integrable function. -/
theorem _root_.MeasureTheory.Integrable.exists_integral_vectorMeasure_prod_left_of_completeSpace
    [SFinite ν.variation] [CompleteSpace J] {ρ : Measure X} (B : G →L[ℝ] F →L[ℝ] J)
    {f : X × Y → G} (hf : Integrable f (ρ.productBySections ν.variation)) :
    ∃! g : X →₁[ρ] J, ∀ᵐ x ∂ρ, ν.HasIntegral (fun y ↦ f (x, y)) B (g x) :=
  hf.exists_integral_vectorMeasure_prod_left
    (((integrable_prod_iff hf.aestronglyMeasurable).mp hf).1.mono fun _ hx ↦
      Integrable.integralExists B hx)

/-- Integrating a difference of two sections agrees almost everywhere with the
difference of their integrals, even inside a lower integral. -/
theorem lintegral_fn_integral_sub {f f' : X × Y → G} {ρ : Measure X}
    {B : G →L[ℝ] F →L[ℝ] H} {g g' u : X → H} (φ : H → ℝ≥0∞)
    (hg : ∀ᵐ x ∂ρ, ν.HasIntegral (fun y ↦ f (x, y)) B (g x))
    (hg' : ∀ᵐ x ∂ρ, ν.HasIntegral (fun y ↦ f' (x, y)) B (g' x))
    (hu : ∀ᵐ x ∂ρ, ν.HasIntegral (fun y ↦ f (x, y) - f' (x, y)) B (u x)) :
    (∫⁻ x, φ (u x) ∂ρ) = ∫⁻ x, φ (g x - g' x) ∂ρ := by
  apply lintegral_congr_ae
  filter_upwards [hg, hg', hu] with x hx hx' h
  exact congrArg φ (h.unique (hx.sub hx'))

/-- Iterated integration is continuous on families whose section and outer integrals exist. -/
theorem continuous_integral_integral {B : G →L[ℝ] F →L[ℝ] H} {C : H →L[ℝ] E →L[ℝ] I}
    [SFinite ν.variation] {Z : Type*} [TopologicalSpace Z]
    {f : Z → X × Y →₁[μ.variation.productBySections ν.variation] G}
    {g : Z → X → H} {v : Z → I} (hf : Continuous f)
    (hg : ∀ i, ∀ᵐ x ∂μ.variation, ν.HasIntegral (fun y ↦ f i (x, y)) B (g i x))
    (hv : ∀ i, μ.HasIntegral (g i) C (v i)) : Continuous v := by
  refine continuous_iff_continuousAt.mpr fun i ↦ ?_
  rw [ContinuousAt, tendsto_iff_enorm_sub_tendsto_zero]
  have hlim := tendsto_iff_enorm_sub_tendsto_zero.mp (hf.continuousAt (x := i)).tendsto
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
    (fun _ ↦ zero_le) _ (h := fun j ↦ ‖C‖ₑ * (‖B‖ₑ * ‖f j - f i‖ₑ))
  · suffices Tendsto (fun j ↦ ‖C‖ₑ * (‖B‖ₑ * ‖f j - f i‖ₑ)) (𝓝 i)
        (𝓝 (‖C‖ₑ * (‖B‖ₑ * 0))) by simpa
    exact ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hlim (by simp)) (by simp)
  · intro j
    refine (enorm_le_lintegral ((hv j).sub (hv i))).trans (mul_le_mul_of_nonneg_left ?_ zero_le)
    have hmeas := ((L1.integrable_coeFn (f j)).sub
      (L1.integrable_coeFn (f i))).aestronglyMeasurable
    rw [← ofReal_norm (f j - f i), L1.ofReal_norm_sub_eq_lintegral]
    exact lintegral_enorm_sections_le (B := B) (g := g j - g i) hmeas
      ((hg j).and (hg i) |>.mono fun _ h ↦ h.1.sub h.2)

private theorem sectionSum_bound [IsFiniteMeasure ν.variation]
    {ρ : Measure X} {B : G →L[ℝ] F →L[ℝ] J} {f : X × Y → G}
    {s : ℕ → SimpleFunc (X × Y) G} (hf : Integrable f (ρ.productBySections ν.variation))
    (hb : ∀ᵐ z ∂ρ.productBySections ν.variation, ∀ n, ‖s n z‖ ≤ ‖f z‖ + ‖f z‖) :
    ∃ b : X → ℝ, Integrable b ρ ∧ ∀ n, ∀ᵐ x ∂ρ, ‖sectionSum ν B (s n) x‖ ≤ b x := by
  let u := fun z ↦ ‖f z‖ + ‖f z‖
  have hi : Integrable u (ρ.productBySections ν.variation) := hf.norm.add hf.norm
  let v := fun x ↦ ∫⁻ y, ‖u (x, y)‖ₑ ∂ν.variation
  have hm : AEMeasurable v ρ := hi.aestronglyMeasurable.enorm.lintegral_prod_right'
  have hv : (∫⁻ x, v x ∂ρ) ≠ ∞ := by
    unfold v
    rw [← lintegral_productBySections _ hi.aestronglyMeasurable.enorm]
    exact hi.hasFiniteIntegral.ne
  refine ⟨_, (integrable_toReal_of_lintegral_ne_top hm hv).const_mul ‖B‖, fun n ↦ ?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hb, ae_lt_top' hm hv] with x hx htop
  have hs : ν.Integrable fun y ↦ s n (x, y) :=
    ((s n).comp (Prod.mk x) measurable_prodMk_left).integrable_of_isFiniteMeasure
  refine ((hasIntegral_sectionSum (B := B) hs).norm_le (norm_nonneg _)).trans ?_
  rw [Integrable.norm_toL1_eq_lintegral_enorm]
  refine mul_le_mul_of_nonneg_left (ENNReal.toReal_mono htop.ne (lintegral_mono_ae ?_))
    (norm_nonneg _)
  filter_upwards [hx] with y hy
  rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (show 0 ≤ u (x, y) from
    add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (hy n)

/-- Fubini's theorem for vector measures. Once the sections have values almost everywhere,
the product integral and the iterated integral are defined for exactly the same target values.
No completeness assumption on the intermediate or output space is needed. -/
theorem hasIntegral_prod_iff {B : G →L[ℝ] F →L[ℝ] J} {C : J →L[ℝ] E →L[ℝ] I}
    {A : E →L[ℝ] F →L[ℝ] H} {D : G →L[ℝ] H →L[ℝ] I}
    [IsFiniteMeasure ν.variation] [IsFiniteMeasure μ.variation] [HasProd μ ν A]
    {f : X × Y → G} {g : X → J} {v : I}
    (hf : Integrable f (μ.variation.prod ν.variation))
    (h : ∀ x y z, D x (A y z) = C (B x z) y)
    (hg : ∀ᵐ x ∂μ.variation, ν.HasIntegral (fun y ↦ f (x, y)) B (g x)) :
    (μ.prod ν A).HasIntegral f D v ↔ μ.HasIntegral g C v := by
  rw [Measure.prod_eq_productBySections μ.variation ν.variation] at hf
  obtain ⟨s, hb, ht⟩ := exists_approximation_ae hf.aestronglyMeasurable
  obtain ⟨b, hbi, hbn⟩ := sectionSum_bound (B := B) hf hb
  have ac : (μ.prod ν A).variation ≪ μ.variation.productBySections ν.variation :=
    Measure.absolutelyContinuous_of_le_smul variation_prod_le
  have hi : Integrable f (μ.prod ν A).variation :=
    Integrable.of_measure_le_smul (by simp) variation_prod_le hf
  have H (n : ℕ) := HasIntegral.simple (μ := μ.prod ν A) (B := D) (s n)
    ((s n).integrable_of_isFiniteMeasure)
  refine (hasIntegral_iff_tendsto_of_dominated H (hi.norm.add hi.norm)
    (fun n ↦ ac.ae_le (hb.mono fun _ hx ↦ hx n)) (ac.ae_le ht)).trans ?_
  refine (hasIntegral_iff_tendsto_of_dominated (fun n ↦ hasIntegral_sectionSum_prod
    (μ := μ) (ν := ν) (s n) h) hbi hbn ?_).symm
  filter_upwards [hg, Measure.ae_ae_of_ae_prod hb, Measure.ae_ae_of_ae_prod ht] with x hx hx' hx''
  exact tendsto_sectionSum hx hx' hx''

/-- Fubini's theorem expressed with the checked product and outer integrals. -/
theorem integral_prod {B : G →L[ℝ] F →L[ℝ] J} {C : J →L[ℝ] E →L[ℝ] I}
    {A : E →L[ℝ] F →L[ℝ] H} {D : G →L[ℝ] H →L[ℝ] I}
    [IsFiniteMeasure ν.variation] [IsFiniteMeasure μ.variation] [HasProd μ ν A]
    {f : X × Y → G} {g : X → J} (hf : Integrable f (μ.variation.prod ν.variation))
    (h : ∀ x y z, D x (A y z) = C (B x z) y)
    (hg : ∀ᵐ x ∂μ.variation, ν.HasIntegral (fun y ↦ f (x, y)) B (g x))
    (hp : (μ.prod ν A).IntegralExists f D) (ho : μ.IntegralExists g C) :
    (μ.prod ν A).integral f D hp = μ.integral g C ho :=
  (integral_eq_iff hp).mpr ((hasIntegral_prod_iff hf h hg).mpr (hasIntegral_integral ho))

theorem HasIntegral.prod_swap {A : E →L[ℝ] F →L[ℝ] H} {D : G →L[ℝ] H →L[ℝ] I}
    [HasProd μ ν A] {f : X × Y → G} {v : I} (h : (μ.prod ν A).HasIntegral f D v) :
    letI := HasProd.flip (μ := μ) (ν := ν) (B := A)
    (ν.prod μ A.flip).HasIntegral (f ∘ Prod.swap) D v := by
  have : HasProd ν μ A.flip := HasProd.flip
  change (ν.prod μ A.flip).HasIntegral (f ∘ Prod.swap) D v
  rw [← map_prod_swap]
  exact HasIntegral.map (φ := Prod.swap) (f := f ∘ Prod.swap) h measurable_swap
    (MeasurableEquiv.prodComm.measurableEmbedding.aestronglyMeasurable_map_iff.mpr
      h.integrable.aestronglyMeasurable)

theorem integral_prod_swap {A : E →L[ℝ] F →L[ℝ] H} {D : G →L[ℝ] H →L[ℝ] I}
    [HasProd μ ν A] {f : X × Y → G} (hf : (μ.prod ν A).IntegralExists f D) :
    letI := HasProd.flip (μ := μ) (ν := ν) (B := A)
    (ν.prod μ A.flip).integral (f ∘ Prod.swap) D
      (HasIntegral.prod_swap hf.choose_spec).integralExists = (μ.prod ν A).integral f D hf :=
  (integral_eq_iff _).mpr (HasIntegral.prod_swap (hasIntegral_integral hf))

/-- Fubini's theorem for integration first over the left variable. -/
theorem hasIntegral_prod_symm_iff {B : G →L[ℝ] E →L[ℝ] J} {C : J →L[ℝ] F →L[ℝ] I}
    {A : E →L[ℝ] F →L[ℝ] H} {D : G →L[ℝ] H →L[ℝ] I}
    [IsFiniteMeasure ν.variation] [IsFiniteMeasure μ.variation] [HasProd μ ν A]
    {f : X × Y → G} {g : Y → J} {v : I}
    (hf : Integrable f (μ.variation.prod ν.variation))
    (h : ∀ x y z, D x (A z y) = C (B x z) y)
    (hg : ∀ᵐ y ∂ν.variation, μ.HasIntegral (fun x ↦ f (x, y)) B (g y)) :
    (μ.prod ν A).HasIntegral f D v ↔ ν.HasIntegral g C v := by
  have : HasProd ν μ A.flip := HasProd.flip
  have hf' : Integrable (f ∘ Prod.swap) (ν.variation.prod μ.variation) := by
    rw [Measure.prod_eq_productBySections μ.variation ν.variation] at hf
    rw [Measure.prod_eq_productBySections ν.variation μ.variation]
    exact hf.swap
  rw [← hasIntegral_prod_iff (A := A.flip) (D := D) hf' h hg]
  exact ⟨fun hh ↦ HasIntegral.prod_swap hh, fun hh ↦ HasIntegral.prod_swap hh⟩

theorem integral_prod_symm {B : G →L[ℝ] E →L[ℝ] J} {C : J →L[ℝ] F →L[ℝ] I}
    {A : E →L[ℝ] F →L[ℝ] H} {D : G →L[ℝ] H →L[ℝ] I}
    [IsFiniteMeasure ν.variation] [IsFiniteMeasure μ.variation] [HasProd μ ν A]
    {f : X × Y → G} {g : Y → J} (hf : Integrable f (μ.variation.prod ν.variation))
    (h : ∀ x y z, D x (A z y) = C (B x z) y)
    (hg : ∀ᵐ y ∂ν.variation, μ.HasIntegral (fun x ↦ f (x, y)) B (g y))
    (hp : (μ.prod ν A).IntegralExists f D) (ho : ν.IntegralExists g C) :
    (μ.prod ν A).integral f D hp = ν.integral g C ho :=
  (integral_eq_iff hp).mpr ((hasIntegral_prod_symm_iff hf h hg).mpr (hasIntegral_integral ho))

theorem integral_prod_smul {B : E →L[ℝ] F →L[ℝ] H}
    [IsFiniteMeasure ν.variation] [IsFiniteMeasure μ.variation] [HasProd μ ν B]
    {f : X × Y → ℝ} {g : X → F} (hf : Integrable f (μ.variation.prod ν.variation))
    (hg : ∀ᵐ x ∂μ.variation, ν.HasIntegral (fun y ↦ f (x, y)) (ContinuousLinearMap.lsmul ℝ ℝ) (g x))
    (hp : (μ.prod ν B).IntegralExists f (ContinuousLinearMap.lsmul ℝ ℝ))
    (ho : μ.IntegralExists g B.flip) :
    (μ.prod ν B).integral f (ContinuousLinearMap.lsmul ℝ ℝ) hp = μ.integral g B.flip ho :=
  integral_prod hf (by simp) hg hp ho

theorem integral_integral_smul {B : E →L[ℝ] F →L[ℝ] H}
    [IsFiniteMeasure ν.variation] [IsFiniteMeasure μ.variation] [HasProd μ ν B]
    {f : X → Y → ℝ} {g : X → F} (hf : Integrable (uncurry f) (μ.variation.prod ν.variation))
    (hg : ∀ᵐ x ∂μ.variation, ν.HasIntegral (fun y ↦ f x y) (ContinuousLinearMap.lsmul ℝ ℝ) (g x))
    (hp : (μ.prod ν B).IntegralExists (uncurry f) (ContinuousLinearMap.lsmul ℝ ℝ))
    (ho : μ.IntegralExists g B.flip) :
    μ.integral g B.flip ho = (μ.prod ν B).integral (uncurry f) (ContinuousLinearMap.lsmul ℝ ℝ) hp :=
  (integral_prod_smul hf hg hp ho).symm

theorem integral_integral {B : G →L[ℝ] F →L[ℝ] J} {C : J →L[ℝ] E →L[ℝ] I}
    {A : E →L[ℝ] F →L[ℝ] H} {D : G →L[ℝ] H →L[ℝ] I}
    [IsFiniteMeasure ν.variation] [IsFiniteMeasure μ.variation] [HasProd μ ν A]
    {f : X → Y → G} {g : X → J} (hf : Integrable (uncurry f) (μ.variation.prod ν.variation))
    (h : ∀ x y z, D x (A y z) = C (B x z) y)
    (hg : ∀ᵐ x ∂μ.variation, ν.HasIntegral (fun y ↦ f x y) B (g x))
    (hp : (μ.prod ν A).IntegralExists (uncurry f) D) (ho : μ.IntegralExists g C) :
    μ.integral g C ho = (μ.prod ν A).integral (uncurry f) D hp :=
  (integral_prod hf h hg hp ho).symm

theorem integral_prod_smul_symm {B : E →L[ℝ] F →L[ℝ] H}
    [IsFiniteMeasure ν.variation] [IsFiniteMeasure μ.variation] [HasProd μ ν B]
    {f : X × Y → ℝ} {g : Y → E} (hf : Integrable f (μ.variation.prod ν.variation))
    (hg : ∀ᵐ y ∂ν.variation, μ.HasIntegral (fun x ↦ f (x, y)) (ContinuousLinearMap.lsmul ℝ ℝ) (g y))
    (hp : (μ.prod ν B).IntegralExists f (ContinuousLinearMap.lsmul ℝ ℝ))
    (ho : ν.IntegralExists g B) :
    (μ.prod ν B).integral f (ContinuousLinearMap.lsmul ℝ ℝ) hp = ν.integral g B ho :=
  integral_prod_symm hf (by simp) hg hp ho

theorem integral_integral_smul_symm {B : E →L[ℝ] F →L[ℝ] H}
    [IsFiniteMeasure ν.variation] [IsFiniteMeasure μ.variation] [HasProd μ ν B]
    {f : X → Y → ℝ} {g : Y → E} (hf : Integrable (uncurry f) (μ.variation.prod ν.variation))
    (hg : ∀ᵐ y ∂ν.variation, μ.HasIntegral (fun x ↦ f x y) (ContinuousLinearMap.lsmul ℝ ℝ) (g y))
    (hp : (μ.prod ν B).IntegralExists (uncurry f) (ContinuousLinearMap.lsmul ℝ ℝ))
    (ho : ν.IntegralExists g B) :
    ν.integral g B ho = (μ.prod ν B).integral (uncurry f) (ContinuousLinearMap.lsmul ℝ ℝ) hp :=
  (integral_prod_smul_symm hf hg hp ho).symm

theorem integral_integral_symm {B : G →L[ℝ] E →L[ℝ] J} {C : J →L[ℝ] F →L[ℝ] I}
    {A : E →L[ℝ] F →L[ℝ] H} {D : G →L[ℝ] H →L[ℝ] I}
    [IsFiniteMeasure ν.variation] [IsFiniteMeasure μ.variation] [HasProd μ ν A]
    {f : X → Y → G} {g : Y → J} (hf : Integrable (uncurry f) (μ.variation.prod ν.variation))
    (h : ∀ x y z, D x (A z y) = C (B x z) y)
    (hg : ∀ᵐ y ∂ν.variation, μ.HasIntegral (fun x ↦ f x y) B (g y))
    (hp : (μ.prod ν A).IntegralExists (uncurry f) D) (ho : ν.IntegralExists g C) :
    ν.integral g C ho = (μ.prod ν A).integral (uncurry f) D hp :=
  (integral_prod_symm hf h hg hp ho).symm

private noncomputable def embedPairing (C : H →L[ℝ] E →L[ℝ] I) :
    H →L[ℝ] E →L[ℝ] Completion I :=
  ((ContinuousLinearMap.compL ℝ E I (Completion I)) Completion.toComplL).comp C

private theorem hasIntegral_embedPairing_iff {C : H →L[ℝ] E →L[ℝ] I} {g : X → H} {v : I} :
    μ.HasIntegral g (embedPairing C) (v : Completion I) ↔ μ.HasIntegral g C v := by
  have he : (μ.dominated (embedPairing C)).toL1 = (μ.dominated C).completedToL1 := by
    apply Measure.FiniteEvent.Dominated.toL1_unique
    intro A x
    rw [Measure.FiniteEvent.Dominated.completedToL1_indicatorConstLp]
    rfl
  constructor
  · intro h
    have hv := h.completedToL1_eq
    rw [Measure.FiniteEvent.Dominated.completedToL1_eq, he, Completion.coe_inj] at hv
    exact ⟨h.integrable, hv⟩
  · intro h
    refine ⟨h.integrable, ?_⟩
    rw [Measure.FiniteEvent.Dominated.completedToL1_eq, he, h.completedToL1_eq]

/-- The two iterated integrals have the same target-valued existence condition.
Neither order of integration needs values for exceptional sections. -/
theorem hasIntegral_integral_swap
    [IsFiniteMeasure ν.variation] [IsFiniteMeasure μ.variation]
    {f : X → Y → G} {g : X → H} {k : Y → J} {v : I}
    {B : G →L[ℝ] F →L[ℝ] H} {C : H →L[ℝ] E →L[ℝ] I}
    {A : G →L[ℝ] E →L[ℝ] J} {D : J →L[ℝ] F →L[ℝ] I}
    (hf : Integrable (uncurry f) (μ.variation.prod ν.variation))
    (h : ∀ x y z, C (B x y) z = D (A x z) y)
    (hg : ∀ᵐ x ∂μ.variation, ν.HasIntegral (f x) B (g x))
    (hk : ∀ᵐ y ∂ν.variation, μ.HasIntegral (fun x ↦ f x y) A (k y)) :
    μ.HasIntegral g C v ↔ ν.HasIntegral k D v := by
  let P := ContinuousLinearMap.compL ℝ G H (Completion I)
  let A' := ContinuousLinearMap.bilinearComp P (embedPairing C).flip B.flip
  let D' : G →L[ℝ] (G →L[ℝ] Completion I) →L[ℝ] Completion I :=
    ContinuousLinearMap.apply ℝ (Completion I)
  rw [← hasIntegral_embedPairing_iff, ← hasIntegral_embedPairing_iff (C := D)]
  refine (hasIntegral_prod_iff (A := A') (D := D') hf (fun _ _ _ ↦ rfl) hg).symm.trans ?_
  refine hasIntegral_prod_symm_iff hf ?_ hk
  intro x y z
  exact congrArg ((↑) : I → Completion I) (h x y z)

theorem integral_integral_swap
    [IsFiniteMeasure ν.variation] [IsFiniteMeasure μ.variation]
    {f : X → Y → G} {g : X → H} {k : Y → J}
    {B : G →L[ℝ] F →L[ℝ] H} {C : H →L[ℝ] E →L[ℝ] I}
    {A : G →L[ℝ] E →L[ℝ] J} {D : J →L[ℝ] F →L[ℝ] I}
    (hf : Integrable (uncurry f) (μ.variation.prod ν.variation))
    (h : ∀ x y z, C (B x y) z = D (A x z) y)
    (hg : ∀ᵐ x ∂μ.variation, ν.HasIntegral (f x) B (g x))
    (hk : ∀ᵐ y ∂ν.variation, μ.HasIntegral (fun x ↦ f x y) A (k y))
    (h₁ : μ.IntegralExists g C) (h₂ : ν.IntegralExists k D) :
    μ.integral g C h₁ = ν.integral k D h₂ :=
  (integral_eq_iff h₁).mpr ((hasIntegral_integral_swap hf h hg hk).mpr (hasIntegral_integral h₂))

theorem hasIntegral_integral_smul_swap [IsFiniteMeasure ν.variation] [IsFiniteMeasure μ.variation]
    {f : X → Y → ℝ} {B : E →L[ℝ] F →L[ℝ] G} {g : X → F} {k : Y → E} {v : G}
    (hf : Integrable (uncurry f) (μ.variation.prod ν.variation))
    (hg : ∀ᵐ x ∂μ.variation, ν.HasIntegral (f x) (ContinuousLinearMap.lsmul ℝ ℝ) (g x))
    (hk : ∀ᵐ y ∂ν.variation, μ.HasIntegral (fun x ↦ f x y) (ContinuousLinearMap.lsmul ℝ ℝ) (k y)) :
    μ.HasIntegral g B.flip v ↔ ν.HasIntegral k B v :=
  hasIntegral_integral_swap hf (by simp) hg hk

theorem integral_integral_smul_swap [IsFiniteMeasure ν.variation] [IsFiniteMeasure μ.variation]
    {f : X → Y → ℝ} {B : E →L[ℝ] F →L[ℝ] G} {g : X → F} {k : Y → E}
    (hf : Integrable (uncurry f) (μ.variation.prod ν.variation))
    (hg : ∀ᵐ x ∂μ.variation, ν.HasIntegral (f x) (ContinuousLinearMap.lsmul ℝ ℝ) (g x))
    (hk : ∀ᵐ y ∂ν.variation, μ.HasIntegral (fun x ↦ f x y) (ContinuousLinearMap.lsmul ℝ ℝ) (k y))
    (h₁ : μ.IntegralExists g B.flip) (h₂ : ν.IntegralExists k B) :
    μ.integral g B.flip h₁ = ν.integral k B h₂ :=
  (integral_eq_iff h₁).mpr ((hasIntegral_integral_smul_swap hf hg hk).mpr (hasIntegral_integral h₂))

end MeasureTheory.VectorMeasure
