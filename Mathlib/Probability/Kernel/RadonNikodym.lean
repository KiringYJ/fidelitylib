/-
Copyright (c) 2024 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.Probability.Kernel.Disintegration.Density
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Order.Filter.Germ.Representative

/-!
# Radon–Nikodym derivatives and Lebesgue decomposition of kernels

A version `IsRNDeriv κ η f` is jointly measurable on the parameter and target spaces, and
`f a` is a measure derivative in each row. A version may be used in pointwise expressions.
The canonical `rnDeriv κ η` is the family of row germs when the versions exist and agree
almost everywhere in each row. This is a separate question from whether the rowwise
singular measures form a kernel (`HasSingularPart κ η`).

For finite kernels, a countable parameter space or a countably generated target suffices
for both constructions. We first obtain bounded joint densities of each kernel with respect
to their sum. For a countable parameter space we choose by pairs of measures to respect
indistinguishability classes. For a countably generated target we use
`Mathlib.Probability.Kernel.Disintegration.Density`. The zero locus of the second density
is a measurable singular support and the ratio off it is a version of the derivative.

See `Mathlib.Probability.Kernel.Composition.RadonNikodym` for composition-products and
Theorem 1.28 in O. Kallenberg, *Random Measures, Theory and Applications*.
-/

public section

open MeasureTheory Set Filter ENNReal
open scoped NNReal MeasureTheory Topology ProbabilityTheory

namespace ProbabilityTheory.Kernel

variable {α γ : Type*} [SigmaAlgebra α] [SigmaAlgebra γ] {κ η : Kernel α γ}

/-- A dominated finite measure has a measurable version of its density bounded everywhere by
one. The truncation changes only a null set. -/
private theorem exists_bounded_row (μ ν : Measure γ) (_ : IsFiniteMeasure ν) (hle : μ ≤ ν) :
    ∃ f : γ → ℝ≥0∞, Measurable f ∧ (∀ x, f x ≤ 1) ∧ ν.withDensity f = μ := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_le ν hle
  obtain ⟨f, hf⟩ := Measure.exists_isRNDeriv μ ν
  refine ⟨fun x ↦ min (f x) 1, hf.measurable.min measurable_const, fun _ ↦ min_le_right _ _,
    (MeasureTheory.withDensity_congr_ae ?_).trans
      (hf.withDensity_eq_of_ac (Measure.absolutelyContinuous_of_le hle))⟩
  filter_upwards [hf.le_one_of_le hle] with x hx using min_eq_left hx

/-- Joint measurable bounded densities of dominated finite kernels. Choosing by the pair
of measures rather than the parameter keeps the choice constant on indistinguishability
classes, even when singletons in the countable parameter space are not measurable. -/
theorem exists_bounded_density [h : SigmaAlgebra.CountableOrCountablyGenerated α γ]
    [IsFiniteKernel η] (hle : κ ≤ η) :
    ∃ f : α → γ → ℝ≥0∞, Measurable (Function.uncurry f) ∧
      (∀ a x, f a x ≤ 1) ∧ ∀ a, (η a).withDensity (f a) = κ a := by
  rcases h.countableOrCountablyGenerated with hc | hg
  · choose f hf hb he using (exists_bounded_row (γ := γ))
    refine ⟨fun a ↦ f (κ a) (η a) inferInstance (hle a), ?_,
      fun a ↦ hb (κ a) (η a) inferInstance (hle a),
      fun a ↦ he (κ a) (η a) inferInstance (hle a)⟩
    refine measurable_from_prod_countable_right' (fun a ↦ hf (κ a) (η a) inferInstance (hle a)) ?_
    intro a a' x ha
    simp only [Function.uncurry, κ.apply_congr_of_indistinguishable ha,
      η.apply_congr_of_indistinguishable ha]
  · let ξ := map κ (fun a ↦ (a, ()))
    have hξη : fst ξ ≤ η := (fst_map_id_prod _ measurable_const).trans_le hle
    refine ⟨fun a x ↦ ENNReal.ofReal (density ξ η a x univ),
      (measurable_density ξ η MeasurableSet.univ).ennreal_ofReal,
      fun a x ↦ ENNReal.ofReal_le_one.2 (density_le_one hξη a x univ), ?_⟩
    intro a
    ext t ht
    rw [MeasureTheory.withDensity_apply _ ht, setLIntegral_density hξη _ MeasurableSet.univ ht]
    unfold ξ
    rw [map_apply' _ _ (ht.prod MeasurableSet.univ) (by fun_prop)]
    congr 1 with x
    simp

/-- A jointly measurable density version of the absolutely continuous part, row by row.
The singular measure is quantified separately to allow infinite and nonunique densities. -/
structure IsRNDeriv (κ η : Kernel α γ) (f : α → γ → ℝ≥0∞) : Prop where
  /-- The version is measurable on the product space. -/
  measurable : Measurable (Function.uncurry f)
  /-- Each row is a measurable version of the corresponding measure derivative. -/
  row (a : α) : (κ a).IsRNDeriv (η a) (f a)

/-- A joint density and a measurable singular support, constructed without any
pointwise operation on a class of measure derivatives. -/
theorem exists_isRNDeriv_support [SigmaAlgebra.CountableOrCountablyGenerated α γ]
    (κ η : Kernel α γ) [IsFiniteKernel κ] [IsFiniteKernel η] :
    ∃ f, IsRNDeriv κ η f ∧ ∃ S : Set (α × γ), MeasurableSet S ∧
      ∀ a, η a (Prod.mk a ⁻¹' S) = 0 ∧
        (η a).withDensity (f a) = (κ a).restrict (Prod.mk a ⁻¹' S)ᶜ := by
  obtain ⟨f, hf, _, ef⟩ := exists_bounded_density (show κ ≤ κ + η from
    le_add_of_nonneg_right bot_le)
  obtain ⟨g, hg, gb, eg⟩ := exists_bounded_density (show η ≤ κ + η from
    le_add_of_nonneg_left bot_le)
  -- The value of this witness on the zero set of g is immaterial in each reference row.
  let d := fun a x ↦ f a x * (g a x)⁻¹
  have hd : Measurable (Function.uncurry d) := hf.mul hg.inv
  let S := {p : α × γ | g p.1 p.2 = 0}
  have hS : MeasurableSet S := hg (measurableSet_singleton _)
  have hz (a : α) : η a (Prod.mk a ⁻¹' S) = 0 := by
    have hm : Measurable (g a) := hg.comp measurable_prodMk_left
    rw [← eg a, withDensity_apply_eq_zero hm]
    simp [S, Set.inter_def]
  have he (a : α) : (η a).withDensity (d a) = (κ a).restrict (Prod.mk a ⁻¹' S)ᶜ := by
    have hs : MeasurableSet (Prod.mk a ⁻¹' S) := measurable_prodMk_left hS
    have hm : Measurable (g a) := hg.comp measurable_prodMk_left
    have hn : Measurable (d a) := hd.comp measurable_prodMk_left
    conv_lhs => rw [← eg a]
    conv_rhs => rw [← ef a]
    rw [← MeasureTheory.withDensity_mul _ hm hn, restrict_withDensity hs.compl,
      ← withDensity_indicator hs.compl]
    congr 1
    funext x
    by_cases hx : g a x = 0
    · simp [S, hx]
    · have ne : g a x ≠ ∞ := ((gb a x).trans_lt ENNReal.one_lt_top).ne
      simp [S, hx, d, mul_left_comm (g a x), ENNReal.mul_inv_cancel hx ne]
  refine ⟨d, ⟨hd, fun a ↦ ?_⟩, S, hS, fun a ↦ ⟨hz a, he a⟩⟩
  have hs : MeasurableSet (Prod.mk a ⁻¹' S) := measurable_prodMk_left hS
  refine ⟨hd.comp measurable_prodMk_left, (κ a).restrict (Prod.mk a ⁻¹' S), ?_, ?_⟩
  · exact (show η a ⟂ₘ (κ a).restrict (Prod.mk a ⁻¹' S) from
      ⟨_, hs, hz a, by simp [Measure.restrict_apply hs.compl]⟩).symm
  · rw [he a, Measure.restrict_add_restrict_compl hs]

variable {f g : α → γ → ℝ≥0∞}

/-- Every row of a joint version is measurable. -/
theorem IsRNDeriv.measurable_row (hf : IsRNDeriv κ η f) (a : α) : Measurable (f a) :=
  hf.measurable.comp measurable_prodMk_left

theorem IsRNDeriv.withDensity_eq_of_isRNDeriv (hf : IsRNDeriv κ η f)
    (hg : IsRNDeriv κ η g) (a : α) :
    (η a).withDensity (f a) = (η a).withDensity (g a) :=
  (hf.row a).withDensity_eq_of_isRNDeriv (hg.row a)

/-- The density is finite almost everywhere under the reference in any σ-finite row. -/
theorem IsRNDeriv.ae_ne_top (hf : IsRNDeriv κ η f) (a : α) [SigmaFinite (κ a)] :
    ∀ᵐ x ∂η a, f a x ≠ ∞ :=
  (hf.row a).ae_ne_top

/-- The exact domain of the rowwise class of jointly measurable derivatives. -/
class HasUniqueRNDeriv (κ η : Kernel α γ) : Prop where
  /-- A single jointly measurable function works in all rows. -/
  exists_isRNDeriv : ∃ f, IsRNDeriv κ η f
  /-- The exceptional set in the target may depend on the parameter. -/
  ae_eq_of_isRNDeriv ⦃f g : α → γ → ℝ≥0∞⦄ : IsRNDeriv κ η f → IsRNDeriv κ η g →
    ∀ a, f a =ᵐ[η a] g a

-- See note [lower instance priority].
instance (priority := 100) hasUniqueRNDeriv_of_isFiniteKernel
    [SigmaAlgebra.CountableOrCountablyGenerated α γ] [IsFiniteKernel κ] [IsFiniteKernel η] :
    HasUniqueRNDeriv κ η where
  exists_isRNDeriv := by
    obtain ⟨f, hf, _⟩ := exists_isRNDeriv_support κ η
    exact ⟨f, hf⟩
  ae_eq_of_isRNDeriv _ _ hf hg a := (hf.row a).ae_eq (hg.row a)

theorem exists_isRNDeriv (κ η : Kernel α γ) [h : HasUniqueRNDeriv κ η] :
    ∃ f, IsRNDeriv κ η f := h.exists_isRNDeriv

theorem IsRNDeriv.ae_eq [h : HasUniqueRNDeriv κ η] (hf : IsRNDeriv κ η f)
    (hg : IsRNDeriv κ η g) (a : α) : f a =ᵐ[η a] g a :=
  h.ae_eq_of_isRNDeriv hf hg a

/-- A jointly measurable version determines a unique family of germs precisely when any
two such versions agree almost everywhere in each row. -/
theorem existsUnique_germ_isRNDeriv (κ η : Kernel α γ) [HasUniqueRNDeriv κ η] :
    ∃! φ : ∀ a, Germ (ae (η a)) ℝ≥0∞, ∃ f, IsRNDeriv κ η f ∧ ∀ a, f a ∈ φ a := by
  obtain ⟨f, hf⟩ := exists_isRNDeriv κ η
  refine ⟨fun a ↦ ↑(f a), ⟨f, hf, fun a ↦ Germ.coe_mem (f a)⟩, ?_⟩
  rintro φ ⟨g, hg, hmem⟩
  funext a
  exact Germ.eq_of_mem (Germ.mem_of_eventuallyEq (hmem a) (hg.ae_eq hf a)) (Germ.coe_mem _)

/-- The derivative is a family of row germs. Its jointly measurable representatives
are exactly the density versions. -/
noncomputable def rnDeriv (κ η : Kernel α γ) [HasUniqueRNDeriv κ η] :
    ∀ a, Germ (ae (η a)) ℝ≥0∞ :=
  (existsUnique_germ_isRNDeriv κ η).exists.choose

theorem exists_isRNDeriv_mem (κ η : Kernel α γ) [HasUniqueRNDeriv κ η] :
    ∃ f, IsRNDeriv κ η f ∧ ∀ a, f a ∈ κ.rnDeriv η a :=
  (existsUnique_germ_isRNDeriv κ η).exists.choose_spec

theorem IsRNDeriv.mem_rnDeriv [HasUniqueRNDeriv κ η] (hf : IsRNDeriv κ η f) (a : α) :
    f a ∈ κ.rnDeriv η a := by
  obtain ⟨g, hg, hmem⟩ := exists_isRNDeriv_mem κ η
  exact Germ.mem_of_eventuallyEq (hmem a) (hg.ae_eq hf a)

theorem isRNDeriv_iff [h : HasUniqueRNDeriv κ η] :
    IsRNDeriv κ η f ↔ Measurable (Function.uncurry f) ∧ ∀ a, f a ∈ κ.rnDeriv η a := by
  refine ⟨fun hf ↦ ⟨hf.measurable, hf.mem_rnDeriv⟩, fun ⟨hm, he⟩ ↦ ⟨hm, fun a ↦ ?_⟩⟩
  obtain ⟨g, hg⟩ := h.exists_isRNDeriv
  exact (hg.row a).congr (hm.comp measurable_prodMk_left)
    (Germ.eventuallyEq_of_mem (hg.mem_rnDeriv a) (he a))

/-- A jointly measurable finite real representative can be used for finite numerator rows.
Converting back recovers the original density at every point where it was finite. -/
theorem IsRNDeriv.exists_real_version (hf : IsRNDeriv κ η f) [∀ a, IsFiniteMeasure (κ a)] :
    ∃ d : α → γ → ℝ, Measurable (Function.uncurry d) ∧ (∀ a x, 0 ≤ d a x) ∧
      IsRNDeriv κ η (fun a x ↦ ENNReal.ofReal (d a x)) ∧
      ∀ a x, f a x ≠ ∞ → ENNReal.ofReal (d a x) = f a x := by
  refine ⟨fun a x ↦ (f a x).toReal, hf.measurable.ennreal_toReal,
    fun _ _ ↦ ENNReal.toReal_nonneg, ⟨hf.measurable.ennreal_toReal.ennreal_ofReal, ?_⟩,
    fun _ _ hx ↦ ENNReal.ofReal_toReal hx⟩
  intro a
  apply (hf.row a).congr (hf.measurable_row a).ennreal_toReal.ennreal_ofReal
  filter_upwards [hf.ae_ne_top a] with x hx using (ENNReal.ofReal_toReal hx).symm

/-- The domain of the singular kernel only requires decomposition in each row and
measurable dependence of the singular measures. It does not require a joint density. -/
class HasSingularPart (κ η : Kernel α γ) : Prop where
  /-- Decompositions exist in all rows. -/
  decomposition (a : α) : (κ a).HaveLebesgueDecomposition (η a)
  /-- The unique singular measures vary measurably. -/
  measurable_rows : Measurable fun a ↦
    have := decomposition a
    (κ a).singularPart (η a)

/-- The singular kernel with the canonical singular measures as its rows. -/
noncomputable def singularPart (κ η : Kernel α γ) [h : HasSingularPart κ η] : Kernel α γ :=
  ⟨fun a ↦ have := h.decomposition a; (κ a).singularPart (η a), h.measurable_rows⟩

/-- A measurable singular support permits the construction of the singular kernel. -/
theorem IsRNDeriv.hasSingularPart_of_support [IsSFiniteKernel κ]
    (hf : IsRNDeriv κ η f) {S : Set (α × γ)} (hS : MeasurableSet S)
    (h : ∀ a, η a (Prod.mk a ⁻¹' S) = 0 ∧
      (η a).withDensity (f a) = (κ a).restrict (Prod.mk a ⁻¹' S)ᶜ) :
    HasSingularPart κ η := by
  have hd (a : α) := (hf.row a).haveLebesgueDecomposition
  refine ⟨hd, ?_⟩
  have he (a : α) : (κ a).singularPart (η a) = (κ a).restrict (Prod.mk a ⁻¹' S) := by
    have hs : MeasurableSet (Prod.mk a ⁻¹' S) := measurable_prodMk_left hS
    have hsing : η a ⟂ₘ (κ a).restrict (Prod.mk a ⁻¹' S) :=
      ⟨_, hs, (h a).1, by simp [Measure.restrict_apply hs.compl]⟩
    refine (Measure.eq_singularPart (hf.measurable_row a) hsing.symm ?_).symm
    rw [(h a).2, Measure.restrict_add_restrict_compl hs]
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp only [he, Measure.restrict_apply hs]
  have hst : MeasurableSet (Prod.snd ⁻¹' s : Set (α × γ)) := measurable_snd hs
  exact Kernel.measurable_kernel_prodMk_left (κ := κ) (hst.inter hS)

-- See note [lower instance priority].
instance (priority := 100) hasSingularPart_of_isFiniteKernel
    [SigmaAlgebra.CountableOrCountablyGenerated α γ] [IsFiniteKernel κ] [IsFiniteKernel η] :
    HasSingularPart κ η := by
  obtain ⟨_, hf, _, hS, hs⟩ := exists_isRNDeriv_support κ η
  exact hf.hasSingularPart_of_support hS hs

section Singular

variable [h : HasSingularPart κ η]

theorem mutuallySingular_singularPart (κ η : Kernel α γ) [h : HasSingularPart κ η] (a : α) :
    κ.singularPart η a ⟂ₘ η a := by
  have := h.decomposition a
  exact Measure.mutuallySingular_singularPart (κ a) (η a)

theorem singularPart_eq_zero_iff_absolutelyContinuous {a : α} :
    κ.singularPart η a = 0 ↔ κ a ≪ η a := by
  have := h.decomposition a
  exact Measure.singularPart_eq_zero _ _

theorem IsRNDeriv.decompose (hf : IsRNDeriv κ η f) (a : α) :
    κ a = κ.singularPart η a + (η a).withDensity (f a) := by
  have := h.decomposition a
  exact (hf.row a).decomposition

theorem IsRNDeriv.add_singularPart [IsSFiniteKernel η] (hf : IsRNDeriv κ η f) :
    η.withDensity f (measurable_withDensity hf.measurable) + κ.singularPart η = κ := by
  ext1 a
  rw [add_apply, Kernel.withDensity_apply, add_comm]
  exact (hf.decompose a).symm

instance [IsFiniteKernel κ] : IsFiniteKernel (κ.singularPart η) := by
  refine isFiniteKernel_of_le (κ := κ.singularPart η) (ν := κ) fun a ↦ ?_
  have := h.decomposition a
  exact Measure.singularPart_le _ _

end Singular

theorem IsRNDeriv.withDensity_le (hf : IsRNDeriv κ η f) (a : α) :
    (η a).withDensity (f a) ≤ κ a := by
  have := (hf.row a).haveLebesgueDecomposition
  rw [(hf.row a).withDensity_eq]
  exact Measure.acPart_le _ _

theorem IsRNDeriv.withDensity_eq_of_ac (hf : IsRNDeriv κ η f) {a : α} (h : κ a ≪ η a) :
    (η a).withDensity (f a) = κ a :=
  (hf.row a).withDensity_eq_of_ac h

theorem IsRNDeriv.withDensity_eq_zero_of_mutuallySingular (hf : IsRNDeriv κ η f)
    {a : α} (h : κ a ⟂ₘ η a) : (η a).withDensity (f a) = 0 :=
  Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular
    (MeasureTheory.withDensity_absolutelyContinuous _ _)
    (h.mono_ac (Measure.absolutelyContinuous_of_le (hf.withDensity_le a)) .rfl)

theorem IsRNDeriv.setLIntegral (hf : IsRNDeriv κ η f) {a : α} (h : κ a ≪ η a)
    {s : Set γ} (hs : MeasurableSet s) : ∫⁻ x in s, f a x ∂η a = κ a s := by
  rw [← MeasureTheory.withDensity_apply _ hs, hf.withDensity_eq_of_ac h]

theorem IsRNDeriv.withDensity_eq_zero_iff_mutuallySingular (hf : IsRNDeriv κ η f) (a : α) :
    (η a).withDensity (f a) = 0 ↔ κ a ⟂ₘ η a := by
  refine ⟨fun h ↦ ?_, hf.withDensity_eq_zero_of_mutuallySingular⟩
  obtain ⟨s, hs, he⟩ := (hf.row a).exists_singular
  rw [he, h, add_zero]
  exact hs

@[measurability]
lemma measurableSet_absolutelyContinuous (κ η : Kernel α γ) [HasSingularPart κ η] :
    MeasurableSet {a | κ a ≪ η a} := by
  simp_rw [← singularPart_eq_zero_iff_absolutelyContinuous, ← Measure.measure_univ_eq_zero]
  exact (κ.singularPart η).measurable_coe .univ (measurableSet_singleton 0)

@[measurability]
lemma measurableSet_mutuallySingular (κ η : Kernel α γ) [HasUniqueRNDeriv κ η]
    [IsSFiniteKernel η] : MeasurableSet {a | κ a ⟂ₘ η a} := by
  obtain ⟨_, hf⟩ := HasUniqueRNDeriv.exists_isRNDeriv (κ := κ) (η := η)
  simp_rw [← hf.withDensity_eq_zero_iff_mutuallySingular, ← Measure.measure_univ_eq_zero]
  exact (η.withDensity _ (measurable_withDensity hf.measurable)).measurable_coe .univ
    (measurableSet_singleton 0)

/-- The germ in a row agrees with the ordinary derivative whenever the latter is unique. -/
lemma rnDeriv_eq_rnDeriv_measure [HasUniqueRNDeriv κ η] (a : α)
    [(κ a).HasUniqueRNDeriv (η a)] : κ.rnDeriv η a = (κ a).rnDeriv (η a) := by
  obtain ⟨f, hf⟩ := exists_isRNDeriv κ η
  exact Germ.eq_of_mem (hf.mem_rnDeriv a) (hf.row a).mem_rnDeriv

lemma singularPart_eq_singularPart_measure [HasSingularPart κ η] (a : α)
    [(κ a).HaveLebesgueDecomposition (η a)] :
    κ.singularPart η a = (κ a).singularPart (η a) := by
  rw [singularPart]
  rfl

@[simp]
lemma singularPart_self (κ : Kernel α γ) [HasSingularPart κ κ] : κ.singularPart κ = 0 := by
  ext1 a
  rw [zero_apply, singularPart_eq_zero_iff_absolutelyContinuous]

lemma IsRNDeriv.of_withDensity [IsSFiniteKernel η] (hf : Measurable (Function.uncurry f)) :
    (η.withDensity f (measurable_withDensity hf)).IsRNDeriv η f :=
  ⟨hf, fun _ ↦ Measure.IsRNDeriv.of_withDensity _ (hf.comp measurable_prodMk_left)⟩

lemma IsRNDeriv.self (κ : Kernel α γ) : κ.IsRNDeriv κ 1 :=
  ⟨measurable_const, fun a ↦ Measure.IsRNDeriv.self (κ a)⟩

lemma IsRNDeriv.singularPart (κ η : Kernel α γ) [HasSingularPart κ η] :
    (κ.singularPart η).IsRNDeriv η 0 :=
  ⟨measurable_const, fun a ↦
    Measure.IsRNDeriv.of_mutuallySingular (mutuallySingular_singularPart κ η a)⟩

lemma IsRNDeriv.of_eq_add {ξ : Kernel α γ} (hf : Measurable (Function.uncurry f))
    {hm : Measurable fun a ↦ (η a).withDensity (f a)}
    (he : κ = η.withDensity f hm + ξ) (hs : ∀ a, ξ a ⟂ₘ η a) : IsRNDeriv κ η f := by
  refine ⟨hf, fun a ↦ ⟨hf.comp measurable_prodMk_left, ξ a, hs a, ?_⟩⟩
  rw [he, add_apply, Kernel.withDensity_apply, add_comm]

lemma eq_singularPart [HasSingularPart κ η] {ξ : Kernel α γ}
    (hf : Measurable (Function.uncurry f)) {hm : Measurable fun a ↦ (η a).withDensity (f a)}
    (he : κ = η.withDensity f hm + ξ) (a : α) (hs : ξ a ⟂ₘ η a) :
    ξ a = κ.singularPart η a := by
  have := HasSingularPart.decomposition (κ := κ) (η := η) a
  rw [singularPart_eq_singularPart_measure]
  refine Measure.eq_singularPart (show Measurable (f a) from hf.comp measurable_prodMk_left) hs ?_
  rw [he, add_apply, Kernel.withDensity_apply, add_comm]

lemma IsRNDeriv.isFiniteKernel_withDensity [IsFiniteKernel κ] (hf : IsRNDeriv κ η f)
    {hm : Measurable fun a ↦ (η a).withDensity (f a)} :
    IsFiniteKernel (η.withDensity f hm) :=
  isFiniteKernel_of_le (ν := κ) (fun a ↦ hf.withDensity_le a)

/-- Absolute continuity makes the density positive almost everywhere under the numerator. -/
lemma IsRNDeriv.pos (hf : IsRNDeriv κ η f) {a : α} (ha : κ a ≪ η a) :
    ∀ᵐ x ∂κ a, 0 < f a x := (hf.row a).pos ha

lemma IsRNDeriv.setLIntegral_le (hf : IsRNDeriv κ η f) (a : α) (s : Set γ) :
    ∫⁻ x in s, f a x ∂η a ≤ κ a s := (hf.row a).setLIntegral_le s

lemma IsRNDeriv.lintegral (hf : IsRNDeriv κ η f) {a : α} (ha : κ a ≪ η a) :
    ∫⁻ x, f a x ∂η a = κ a univ := (hf.row a).lintegral_eq ha

lemma IsRNDeriv.eq_one_iff_eq (hf : IsRNDeriv κ η f) {a : α} [(κ a).HasUniqueRNDeriv (η a)]
    (ha : κ a ≪ η a) : f a =ᵐ[η a] 1 ↔ κ a = η a := (hf.row a).eq_one_iff_eq ha

/-- Measurability of the family of singular measures follows from the kernel domain. -/
lemma measurable_singularPart (κ η : Kernel α γ) [h : HasSingularPart κ η] :
    Measurable fun a ↦
      have := h.decomposition a
      (κ a).singularPart (η a) :=
  h.measurable_rows

lemma IsRNDeriv.ae_lt_top (hf : IsRNDeriv κ η f) (a : α) [SigmaFinite (κ a)] :
    ∀ᵐ x ∂η a, f a x < ∞ := (hf.row a).ae_lt_top

lemma IsRNDeriv.toReal_pos (hf : IsRNDeriv κ η f) {a : α} [SigmaFinite (κ a)]
    (h : κ a ≪ η a) : ∀ᵐ x ∂κ a, 0 < (f a x).toReal := by
  filter_upwards [hf.pos h, h.ae_le (hf.ae_ne_top a)] with x h0 htop
  simp_all only [pos_iff_ne_zero, ne_eq, ENNReal.toReal_pos, not_false_eq_true]

lemma IsRNDeriv.add {ξ : Kernel α γ} (hf : IsRNDeriv κ η f) (hg : IsRNDeriv ξ η g) :
    (κ + ξ).IsRNDeriv η (f + g) :=
  ⟨hf.measurable.add hg.measurable, fun a ↦ (hf.row a).add (hg.row a)⟩

lemma rnDeriv_add (κ ξ η : Kernel α γ) [κ.HasUniqueRNDeriv η] [ξ.HasUniqueRNDeriv η]
    [(κ + ξ).HasUniqueRNDeriv η] (a : α) :
    (κ + ξ).rnDeriv η a = κ.rnDeriv η a + ξ.rnDeriv η a := by
  obtain ⟨f, hf, hm⟩ := exists_isRNDeriv_mem κ η
  obtain ⟨g, hg, hn⟩ := exists_isRNDeriv_mem ξ η
  rw [← Germ.mem_def.1 (hm a), ← Germ.mem_def.1 (hn a), ← Germ.coe_add]
  exact (Germ.mem_def.1 ((hf.add hg).mem_rnDeriv a)).symm

lemma rnDeriv_self (κ : Kernel α γ) [κ.HasUniqueRNDeriv κ] (a : α) :
    κ.rnDeriv κ a = 1 :=
  (Germ.mem_def.1 ((IsRNDeriv.self κ).mem_rnDeriv a)).symm

lemma rnDeriv_singularPart (κ η : Kernel α γ) [κ.HasSingularPart η]
    [(κ.singularPart η).HasUniqueRNDeriv η] (a : α) :
    (κ.singularPart η).rnDeriv η a = 0 :=
  (Germ.mem_def.1 ((IsRNDeriv.singularPart κ η).mem_rnDeriv a)).symm

lemma rnDeriv_withDensity [IsSFiniteKernel κ] (hf : Measurable (Function.uncurry f))
    [(κ.withDensity f (measurable_withDensity hf)).HasUniqueRNDeriv κ] (a : α) :
    (κ.withDensity f (measurable_withDensity hf)).rnDeriv κ a = (f a : Germ (ae (κ a)) ℝ≥0∞) :=
  (Germ.mem_def.1 ((IsRNDeriv.of_withDensity hf).mem_rnDeriv a)).symm

end ProbabilityTheory.Kernel
