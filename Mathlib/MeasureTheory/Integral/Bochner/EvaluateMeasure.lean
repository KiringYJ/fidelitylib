/-
Copyright (c) 2019 Zhouhang Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhouhang Zhou, Yury Kudryashov, Sébastien Gouëzel, Rémy Degenne, Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.ChangeMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.CheckedBasic
public import Mathlib.MeasureTheory.Integral.Bochner.Series

/-!
# Evaluating Bochner integrals after a change of measure

The domain is tested for the actual measure of each integral. A finite multiple of a measure
preserves existence. For an infinite multiple evaluation requires an a.e. zero function.
Pushforwards and restrictions can be compared by the relation `HasBochnerIntegral`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology MeasureTheory.Measure
open scoped ENNReal NNReal

namespace MeasureTheory

variable {α β E ι : Type*} {mα : SigmaAlgebra α} {mβ : SigmaAlgebra β}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {μ ν : Measure α} {f : α → E} {v : E}

theorem integral_of_isEmpty [IsEmpty α] :
    integral μ f (by rw [μ.eq_zero_of_isEmpty]; exact bochnerIntegralExists_zero_measure) = 0 := by
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  rw [μ.eq_zero_of_isEmpty]
  exact HasBochnerIntegral.zero_measure

theorem BochnerIntegralExists.finsetSum_measure {ρ : ι → Measure α} {s : Finset ι}
    (h : ∀ i ∈ s, BochnerIntegralExists f (ρ i)) :
    BochnerIntegralExists f (∑ i ∈ s, ρ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact bochnerIntegralExists_zero_measure
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add_measure
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

theorem integral_finsetSum_measure {μ : ι → Measure α} {s : Finset ι}
    (hf : ∀ i ∈ s, BochnerIntegralExists f (μ i)) :
    integral (∑ i ∈ s, μ i) f (BochnerIntegralExists.finsetSum_measure hf) =
      ∑ i ∈ s.attach, integral (μ i.val) f (hf i.val i.property) := by
  have h : HasBochnerIntegral f (∑ i ∈ s.attach, integral (μ i.val) f (hf i.val i.property))
      (∑ i ∈ s.attach, μ i.val) :=
    HasBochnerIntegral.finsetSum_measure (μ := fun i : s ↦ μ i.val)
      (fun i _ ↦ hasBochnerIntegral_integral (hf i.val i.property))
  rw [Finset.sum_attach] at h
  exact h.integral_eq

theorem nndist_integral_add_measure_le_lintegral (h₁ : BochnerIntegralExists f μ)
    (h₂ : BochnerIntegralExists f ν) :
    (nndist (integral μ f h₁) (integral (μ + ν) f (h₁.add_measure h₂)) : ℝ≥0∞) ≤
      ∫⁻ x, ‖f x‖ₑ ∂ν := by
  rw [integral_add_measure h₁ h₂, nndist_comm, nndist_eq_nnnorm, add_sub_cancel_left]
  exact enorm_integral_le_lintegral_enorm f h₂

@[simp]
theorem integral_smul_measure (f : α → E) (c : ℝ≥0∞) (hc : c ≠ ∞ := by finiteness)
    (hf : BochnerIntegralExists f μ := by bochner_integral_exists) :
    integral (c • μ) f (hf.smul_measure hc) = c.toReal • integral μ f hf :=
  ((hasBochnerIntegral_integral hf).smul_measure hc).integral_eq

@[simp]
theorem integral_smul_nnreal_measure (f : α → E) (c : ℝ≥0)
    (hf : BochnerIntegralExists f μ := by bochner_integral_exists) :
    integral (c • μ) f (hf.smul_measure (c := c) ENNReal.coe_ne_top) = c • integral μ f hf :=
  ((hasBochnerIntegral_integral hf).smul_nnreal_measure c).integral_eq

theorem integral_top_smul_measure (f : α → E)
    (hf : BochnerIntegralExists f ((∞ : ℝ≥0∞) • μ)) :
    integral ((∞ : ℝ≥0∞) • μ) f hf = 0 :=
  (hasBochnerIntegral_top_smul_measure_iff.mp (hasBochnerIntegral_integral hf)).2

section Map

variable {φ : α → β} {g : β → E}

theorem integral_map (hφ : AEMeasurable φ μ) (hgm : AEStronglyMeasurable g (μ.map φ hφ))
    (hg : BochnerIntegralExists (g ∘ φ) μ := by bochner_integral_exists) :
    integral (μ.map φ hφ) g ((bochnerIntegralExists_map_iff hφ hgm).mpr hg) =
      integral μ (g ∘ φ) hg :=
  ((hasBochnerIntegral_integral hg).map hφ hgm).integral_eq

theorem integral_map_of_stronglyMeasurable (hφ : Measurable φ) (hgm : StronglyMeasurable g)
    (hg : BochnerIntegralExists (g ∘ φ) μ := by bochner_integral_exists) :
    integral (μ.map φ hφ.aemeasurable) g
        ((bochnerIntegralExists_map_iff hφ.aemeasurable hgm.aestronglyMeasurable).mpr hg) =
      integral μ (g ∘ φ) hg :=
  integral_map hφ.aemeasurable hgm.aestronglyMeasurable hg

theorem _root_.MeasurableEmbedding.integral_map (hφ : MeasurableEmbedding φ) (g : β → E)
    (hg : BochnerIntegralExists (g ∘ φ) μ := by bochner_integral_exists) :
    integral (μ.map φ hφ.measurable.aemeasurable) g (hφ.bochnerIntegralExists_map_iff.mpr hg) =
      integral μ (g ∘ φ) hg :=
  (hφ.hasBochnerIntegral_map_iff.mpr (hasBochnerIntegral_integral hg)).integral_eq

theorem _root_.Topology.IsClosedEmbedding.integral_map [TopologicalSpace α] [BorelSpace α]
    [TopologicalSpace β] [BorelSpace β] (hφ : IsClosedEmbedding φ) (g : β → E)
    (hg : BochnerIntegralExists (g ∘ φ) μ := by bochner_integral_exists) :
    integral (μ.map φ hφ.measurable.aemeasurable) g
        (hφ.measurableEmbedding.bochnerIntegralExists_map_iff.mpr hg) =
      integral μ (g ∘ φ) hg :=
  hφ.measurableEmbedding.integral_map g hg

theorem integral_map_equiv (e : α ≃ᵐ β) (g : β → E)
    (hg : BochnerIntegralExists (g ∘ e) μ := by bochner_integral_exists) :
    integral (μ.map e e.measurable.aemeasurable) g
        (e.measurableEmbedding.bochnerIntegralExists_map_iff.mpr hg) =
      integral μ (g ∘ e) hg :=
  e.measurableEmbedding.integral_map g hg

theorem MeasurePreserving.integral_comp {ρ : Measure β} (h₁ : MeasurePreserving φ μ ρ)
    (g : β → E)
    (hg : BochnerIntegralExists g ρ := by bochner_integral_exists) :
    integral μ (g ∘ φ) (hg.choose_spec.comp_measurePreserving h₁).bochnerIntegralExists =
      integral ρ g hg :=
  ((hasBochnerIntegral_integral hg).comp_measurePreserving h₁).integral_eq

theorem MeasurePreserving.integral_comp' {ρ : Measure β} {e : α ≃ᵐ β} (h : MeasurePreserving e μ ρ)
    (g : β → E) (hg : BochnerIntegralExists (g ∘ e) μ := by bochner_integral_exists) :
    integral μ (g ∘ e) hg = integral ρ g
        (by rw [← h.map_eq]; exact e.measurableEmbedding.bochnerIntegralExists_map_iff.mpr hg) := by
  symm
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  rw [← h.map_eq]
  exact e.measurableEmbedding.hasBochnerIntegral_map_iff.mpr (hasBochnerIntegral_integral hg)

end Map

theorem integral_domSMul {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
    [SigmaAlgebra A] [MeasurableConstSMul G A] {μ : Measure A} (g : Gᵈᵐᵃ) (f : A → E)
    (hf : BochnerIntegralExists (fun x ↦ f ((DomMulAct.mk.symm g)⁻¹ • x)) μ := by
      bochner_integral_exists) :
    integral (g • μ) f
        ((MeasurableEquiv.smul (DomMulAct.mk.symm g)⁻¹).measurableEmbedding
          |>.bochnerIntegralExists_map_iff.mpr hf) =
      integral μ (fun x ↦ f ((DomMulAct.mk.symm g)⁻¹ • x)) hf :=
  integral_map_equiv (MeasurableEquiv.smul (DomMulAct.mk.symm g)⁻¹) f hf

theorem hasBochnerIntegral_subtype_comap_iff {s : Set α} (hs : MeasurableSet s) :
    HasBochnerIntegral (fun x : s ↦ f x) v (Measure.comap Subtype.val μ) ↔
      HasBochnerIntegral f v (μ.restrict s) := by
  rw [← map_comap_subtype_coe hs]
  exact (MeasurableEmbedding.subtype_coe hs).hasBochnerIntegral_map_iff.symm

/-- On a null-measurable subset, every measurable subset of the subtype has
null-measurable image. The pullback therefore transports to the restriction of `μ`. -/
theorem measurePreserving_subtype_coe₀ {s : Set α} (hs : NullMeasurableSet s μ) :
    MeasurePreserving (Subtype.val : s → α) (μ.comap Subtype.val) (μ.restrict s) := by
  refine ⟨measurable_subtype_coe, ?_⟩
  ext t ht
  rw [Measure.map_apply ht measurable_subtype_coe.aemeasurable,
    Measure.comap_preimage _ _ Subtype.val_injective measurable_subtype_coe
      (fun _ ↦ Measure.MeasurableSet.nullMeasurableSet_subtype_coe hs) ht,
    Subtype.range_val, Measure.restrict_apply ht]

private theorem measurePreserving_inclusion_comap {s t : Set α} (hts : t ⊆ s)
    (ht : MeasurableSet t) (hs : NullMeasurableSet s μ) (he : t =ᵐ[μ] s) :
    MeasurePreserving (Set.inclusion hts) (μ.comap Subtype.val) (μ.comap Subtype.val) := by
  refine ⟨measurable_inclusion _, ?_⟩
  ext u hu
  obtain ⟨a, ha, rfl⟩ := hu
  rw [Measure.map_apply (measurable_subtype_coe ha) (measurable_inclusion _).aemeasurable]
  change (μ.comap (Subtype.val : t → α)) (Subtype.val ⁻¹' a) =
    (μ.comap (Subtype.val : s → α)) (Subtype.val ⁻¹' a)
  rw [← Measure.map_apply ha measurable_subtype_coe.aemeasurable,
    (measurePreserving_subtype_coe₀ ht.nullMeasurableSet).map_eq,
    ← Measure.map_apply ha measurable_subtype_coe.aemeasurable,
    (measurePreserving_subtype_coe₀ hs).map_eq, Measure.restrict_congr_set he]

omit [NormedSpace ℝ E] in
theorem integrableOn_iff_comap_subtypeVal₀ {s : Set α} (hs : NullMeasurableSet s μ) :
    IntegrableOn f s μ ↔ Integrable (fun x : s ↦ f x) (μ.comap Subtype.val) := by
  refine ⟨fun h ↦ (measurePreserving_subtype_coe₀ hs).integrable_comp_of_integrable h, fun h ↦ ?_⟩
  obtain ⟨t, hts, ht, he⟩ := hs.exists_measurable_subset_ae_eq
  rw [IntegrableOn, ← Measure.restrict_congr_set he]
  exact (integrableOn_iff_comap_subtypeVal ht).mpr
    ((measurePreserving_inclusion_comap hts ht hs he).integrable_comp_of_integrable h)

theorem hasBochnerIntegral_subtype_comap_iff₀ {s : Set α} (hs : NullMeasurableSet s μ) :
    HasBochnerIntegral (fun x : s ↦ f x) v (μ.comap Subtype.val) ↔
      HasBochnerIntegral f v (μ.restrict s) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_measurePreserving (measurePreserving_subtype_coe₀ hs)⟩
  obtain ⟨t, hts, ht, he⟩ := hs.exists_measurable_subset_ae_eq
  rw [← Measure.restrict_congr_set he]
  exact (hasBochnerIntegral_subtype_comap_iff ht).mp
    (h.comp_measurePreserving (measurePreserving_inclusion_comap hts ht hs he))

theorem integral_subtype_comap {s : Set α} (hs : MeasurableSet s) (f : α → E)
    (hf : BochnerIntegralExists f (μ.restrict s) := by bochner_integral_exists) :
    integral (Measure.comap Subtype.val μ) (fun x : s ↦ f x)
      ((hasBochnerIntegral_subtype_comap_iff hs).mpr hf.choose_spec).bochnerIntegralExists =
        integral (μ.restrict s) f hf :=
  ((hasBochnerIntegral_subtype_comap_iff hs).mpr (hasBochnerIntegral_integral hf)).integral_eq

attribute [local instance] Measure.Subtype.measureSpace in
theorem integral_subtype {X : Type*} [MeasureSpace X] {s : Set X} (hs : MeasurableSet s) (f : X → E)
    (hf : BochnerIntegralExists f (volume.restrict s) := by bochner_integral_exists) :
    integral volume (fun x : s ↦ f x)
      ((hasBochnerIntegral_subtype_comap_iff hs).mpr hf.choose_spec).bochnerIntegralExists =
        integral (volume.restrict s) f hf :=
  integral_subtype_comap hs f hf

section Atomic

theorem HasBochnerIntegral.dirac' (a : α) (hf : StronglyMeasurable f) :
    HasBochnerIntegral f (f a) (Measure.dirac a) := by
  borelize E
  simpa using ((hasBochnerIntegral_const (μ := Measure.dirac a) (f a)).congr
    (ae_eq_dirac' hf.measurable).symm)

theorem HasBochnerIntegral.dirac [MeasurableSingletonClass α] (f : α → E) (a : α) :
    HasBochnerIntegral f (f a) (Measure.dirac a) := by
  simpa using ((hasBochnerIntegral_const (μ := Measure.dirac a) (f a)).congr
    (ae_eq_dirac f).symm)

@[simp]
theorem integral_dirac' (f : α → E) (a : α) (hf : StronglyMeasurable f) :
    integral (Measure.dirac a) f (HasBochnerIntegral.dirac' a hf).bochnerIntegralExists = f a :=
  (HasBochnerIntegral.dirac' a hf).integral_eq

theorem hasBochnerIntegral_restrict_dirac' (hf : StronglyMeasurable f) (a : α)
    {s : Set α} (hs : MeasurableSet s) [Decidable (a ∈ s)] :
    HasBochnerIntegral f (if a ∈ s then f a else 0) ((Measure.dirac a).restrict s) := by
  rw [restrict_dirac' hs]
  split_ifs
  · exact .dirac' a hf
  · exact .zero_measure

theorem hasBochnerIntegral_restrict_dirac [MeasurableSingletonClass α] (f : α → E)
    (a : α) (s : Set α) [Decidable (a ∈ s)] :
    HasBochnerIntegral f (if a ∈ s then f a else 0) ((Measure.dirac a).restrict s) := by
  rw [restrict_dirac]
  split_ifs
  · exact .dirac f a
  · exact .zero_measure

theorem setIntegral_dirac' (hf : StronglyMeasurable f) (a : α)
    {s : Set α} (hs : MeasurableSet s) [Decidable (a ∈ s)] :
    integral ((Measure.dirac a).restrict s) f
      (hasBochnerIntegral_restrict_dirac' hf a hs).bochnerIntegralExists =
        if a ∈ s then f a else 0 :=
  (hasBochnerIntegral_restrict_dirac' hf a hs).integral_eq

theorem setIntegral_dirac [MeasurableSingletonClass α] (f : α → E) (a : α)
    (s : Set α) [Decidable (a ∈ s)] :
    integral ((Measure.dirac a).restrict s) f
      (hasBochnerIntegral_restrict_dirac f a s).bochnerIntegralExists =
        if a ∈ s then f a else 0 :=
  (hasBochnerIntegral_restrict_dirac f a s).integral_eq

theorem HasBochnerIntegral.singleton' (hf : StronglyMeasurable f) (a : α) (ha : μ {a} ≠ ∞) :
    HasBochnerIntegral f (μ.real {a} • f a) (μ.restrict {a}) := by
  rw [Measure.restrict_singleton]
  exact (HasBochnerIntegral.dirac' a hf).smul_measure ha

theorem HasBochnerIntegral.singleton [MeasurableSingletonClass α] (f : α → E) (a : α)
    (ha : μ {a} ≠ ∞) : HasBochnerIntegral f (μ.real {a} • f a) (μ.restrict {a}) := by
  rw [Measure.restrict_singleton]
  exact (HasBochnerIntegral.dirac f a).smul_measure ha

/-- A singleton of infinite mass can only contribute when its integrand vanishes there. -/
theorem hasBochnerIntegral_singleton_of_measure_eq_top {a : α} (ha : μ {a} = ∞)
    (hf : f =ᵐ[Measure.dirac a] fun _ ↦ f a) :
    HasBochnerIntegral f v (μ.restrict {a}) ↔ f a = 0 ∧ v = 0 := by
  rw [Measure.restrict_singleton, ha, hasBochnerIntegral_top_smul_measure_iff]
  refine and_congr_left' ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨x, hx⟩ := (hf.symm.trans h).exists
    exact hx
  · rw [h] at hf
    exact hf

theorem bochnerIntegralExists_singleton_iff [MeasurableSingletonClass α] (a : α) :
    BochnerIntegralExists f (μ.restrict {a}) ↔ μ {a} ≠ ∞ ∨ f a = 0 := by
  by_cases ha : μ {a} = ∞
  · simp only [BochnerIntegralExists, hasBochnerIntegral_singleton_of_measure_eq_top ha
      (ae_eq_dirac f), ha, ne_eq, not_true_eq_false, false_or]
    exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨0, h, rfl⟩⟩
  · exact iff_of_true (HasBochnerIntegral.singleton f a ha).bochnerIntegralExists (.inl ha)

theorem integral_singleton' (hf : StronglyMeasurable f) (a : α) (ha : μ {a} ≠ ∞ := by finiteness) :
    integral (μ.restrict {a}) f (HasBochnerIntegral.singleton' hf a ha).bochnerIntegralExists =
      μ.real {a} • f a :=
  (HasBochnerIntegral.singleton' hf a ha).integral_eq

theorem integral_singleton [MeasurableSingletonClass α] (f : α → E) (a : α)
    (ha : μ {a} ≠ ∞ := by finiteness) :
    integral (μ.restrict {a}) f (HasBochnerIntegral.singleton f a ha).bochnerIntegralExists =
      μ.real {a} • f a :=
  (HasBochnerIntegral.singleton f a ha).integral_eq

theorem bochnerIntegralExists_unique_iff [Unique α] :
    BochnerIntegralExists f μ ↔ f default = 0 ∨ IsFiniteMeasure μ := by
  have h : f =ᵐ[μ] fun _ ↦ f default :=
    Eventually.of_forall fun x ↦ congrArg f (Subsingleton.elim x default)
  rw [← bochnerIntegralExists_const_iff (μ := μ)]
  exact ⟨fun hf ↦ hf.congr h, fun hf ↦ hf.congr h.symm⟩

theorem integral_unique [Unique α] [IsFiniteMeasure μ] (f : α → E) :
    integral μ f
        ((hasBochnerIntegral_const (f default)).congr (Eventually.of_forall fun x ↦
          congrArg f (Subsingleton.elim default x))).bochnerIntegralExists =
        μ.real univ • f default :=
  ((hasBochnerIntegral_const (f default)).congr
    (Eventually.of_forall fun x ↦ congrArg f (Subsingleton.elim default x))).integral_eq

end Atomic

section Trim

variable {m m₀ : SigmaAlgebra α} {ρ : Measure[m₀] α}

theorem hasBochnerIntegral_trim_iff_of_aestronglyMeasurable (hm : m ≤ m₀)
    (hf : AEStronglyMeasurable[m] f (ρ.trim hm)) :
    HasBochnerIntegral f v (ρ.trim hm) ↔ HasBochnerIntegral f v ρ := by
  rw [trim_eq_map hm] at hf ⊢
  exact hasBochnerIntegral_map_iff_of_measurable (@measurable_id'' α m m₀ hm) hf

theorem hasBochnerIntegral_trim_iff (hm : m ≤ m₀) (hf : StronglyMeasurable[m] f) :
    HasBochnerIntegral f v (ρ.trim hm) ↔ HasBochnerIntegral f v ρ :=
  hasBochnerIntegral_trim_iff_of_aestronglyMeasurable hm hf.aestronglyMeasurable

theorem HasBochnerIntegral.trim (hm : m ≤ m₀) (hf : StronglyMeasurable[m] f)
    (h : HasBochnerIntegral f v ρ) : HasBochnerIntegral f v (ρ.trim hm) :=
  (hasBochnerIntegral_trim_iff hm hf).mpr h

theorem integral_trim_ae (hm : m ≤ m₀) (hf : AEStronglyMeasurable[m] f (ρ.trim hm))
    (hi : BochnerIntegralExists f ρ := by bochner_integral_exists) :
    integral ρ f hi = integral (ρ.trim hm) f
      ((hasBochnerIntegral_trim_iff_of_aestronglyMeasurable hm hf).mpr
        hi.choose_spec).bochnerIntegralExists :=
  ((hasBochnerIntegral_trim_iff_of_aestronglyMeasurable hm hf).mpr
    (hasBochnerIntegral_integral hi)).integral_eq.symm

theorem integral_trim (hm : m ≤ m₀) (hf : StronglyMeasurable[m] f)
    (hi : BochnerIntegralExists f ρ := by bochner_integral_exists) :
    integral ρ f hi = integral (ρ.trim hm) f (hi.choose_spec.trim hm hf).bochnerIntegralExists :=
  integral_trim_ae hm hf.aestronglyMeasurable hi

end Trim

section Simple

variable {m m₀ : SigmaAlgebra α} {ρ : Measure[m₀] α}

/-- A simple function is also simple with respect to a larger σ-algebra. -/
def SimpleFunc.toLargerSpace {γ : Type*} (hm : m ≤ m₀) (s : @SimpleFunc α m γ) :
    @SimpleFunc α m₀ γ :=
  ⟨@SimpleFunc.toFun α m γ s, fun x ↦ hm (@SimpleFunc.measurableSet_fiber α γ m s x),
    @SimpleFunc.finite_range α γ m s⟩

theorem SimpleFunc.coe_toLargerSpace_eq {γ : Type*} (hm : m ≤ m₀) (s : @SimpleFunc α m γ) :
    ⇑(s.toLargerSpace hm) = s := rfl

theorem integral_simpleFunc_larger_space (hm : m ≤ m₀) (s : @SimpleFunc α m E)
    (hs : Integrable s ρ) :
    integral ρ s ((s.toLargerSpace hm).hasBochnerIntegral hs).bochnerIntegralExists =
      ∑ x ∈ (s.toLargerSpace hm).nonzeroRange,
        ρ.real ((s.toLargerSpace hm).finiteFiber hs x.val x.property) • x.val :=
  ((s.toLargerSpace hm).hasBochnerIntegral hs).integral_eq.trans
    (SimpleFunc.integral_eq ρ _ _)

theorem integral_trim_simpleFunc (hm : m ≤ m₀) (s : @SimpleFunc α m E)
    (hs : Integrable s ρ) :
    integral ρ s ((s.toLargerSpace hm).hasBochnerIntegral hs).bochnerIntegralExists =
      integral (ρ.trim hm) s
        (s.hasBochnerIntegral (hs.trim hm s.stronglyMeasurable)).bochnerIntegralExists :=
  integral_trim hm s.stronglyMeasurable
    ((s.toLargerSpace hm).hasBochnerIntegral hs).bochnerIntegralExists

end Simple

end MeasureTheory
