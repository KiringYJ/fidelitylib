/-
Copyright (c) 2027 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.Probability.Kernel.Disintegration.FiniteReference
public import Mathlib.Probability.Kernel.Disintegration.InfiniteStrip

/-!
# Existence of densities for s-finite kernels

A density preserves absolute continuity and the zero-infinity sets of the reference.
For s-finite measures these two tests suffice. A countable parameter space or a countably
generated output space allows one to realize all the densities jointly measurably.
For a decomposition the tests apply to the absolutely continuous component alone.

See Vákár and Ong, *On S-Finite Measures and Kernels*, Theorem 10.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace MeasureTheory.Measure

variable {β : Type*} [SigmaAlgebra β] {μ ν L : Measure β}

/-- Every measurable subset of a zero-infinity set for the reference still has zero
or infinite mass for the first measure. Absolute continuity is a separate requirement. -/
def PreservesZeroInfinitySets (μ ν : Measure β) : Prop :=
  ∀ s : Set β, MeasurableSet s →
    (∀ t : Set β, MeasurableSet t → t ⊆ s → ν t = 0 ∨ ν t = ∞) → μ s = 0 ∨ μ s = ∞

lemma preservesZeroInfinitySets_withDensity (ν : Measure β) {f : β → ℝ≥0∞}
    (hf : Measurable f) : PreservesZeroInfinitySets (ν.withDensity f) ν := by
  intro s hs h
  have hz (t : Set β) (ht : MeasurableSet t) :
      ν.restrict s t = 0 ∨ ν.restrict s t = ∞ := by
    rw [restrict_apply ht]
    exact h _ (ht.inter hs) inter_subset_right
  rw [withDensity_apply _ hs, lintegral_eq_measure_support_of_zero_or_top hf.aemeasurable hz]
  exact hz _ (MeasurableSet.compl (hf (measurableSet_singleton 0)))

/-- A σ-finite reference has no non-null zero-infinity set. -/
lemma AbsolutelyContinuous.preservesZeroInfinitySets [SigmaFinite ν] (h : μ ≪ ν) :
    μ.PreservesZeroInfinitySets ν := by
  intro s hs hp
  have hz := inter_null_of_zero_or_top (μ := ν) (s := univ) MeasurableSet.univ hs hp
  rw [inter_univ] at hz
  exact Or.inl (h hz)

private lemma density_ratio [SigmaFinite L] {f g : β → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (ef : L.withDensity f = μ) (eg : L.withDensity g = ν)
    (hac : μ ≪ ν) (hp : PreservesZeroInfinitySets μ ν) :
    ν.withDensity (fun x ↦ if g x = ∞ then f x else f x * (g x)⁻¹) = μ := by
  let T := {x | g x = ∞}
  let F := {x | f x = ∞}
  have hT : MeasurableSet T := hg (measurableSet_singleton _)
  have hF : MeasurableSet F := hf (measurableSet_singleton _)
  have hz : ∀ᵐ x ∂L, f x ≠ 0 → g x ≠ 0 := by
    rw [← ae_withDensity_iff hf, ef]
    refine hac.ae_le (show ∀ᵐ x ∂ν, g x ≠ 0 from ?_)
    rw [← eg, ae_withDensity_iff hg]
    exact ae_of_all _ fun _ ↦ id
  have : SigmaFinite (μ.restrict Fᶜ) := by
    rw [← ef, restrict_withDensity hF.compl]
    exact SigmaFinite.withDensity_of_ne_top (ae_restrict_mem hF.compl)
  have hnull : μ (T ∩ Fᶜ) = 0 := by
    refine inter_null_of_zero_or_top hF.compl hT fun s hs hsT ↦ hp s hs fun t ht hts ↦ ?_
    rw [← eg, withDensity_apply _ ht,
      setLIntegral_congr_fun (f := g) (g := fun _ ↦ ∞) ht fun _ hx ↦ hsT (hts hx),
      setLIntegral_const]
    by_cases h : L t = 0
    · exact .inl (by rw [h, mul_zero])
    · exact .inr (ENNReal.top_mul h)
  have ht := measure_eq_zero_iff_ae_notMem.1 hnull
  rw [← ef, ae_withDensity_iff hf] at ht
  have hd : Measurable (fun x ↦ if g x = ∞ then f x else f x * (g x)⁻¹) :=
    hf.ite hT (hf.mul hg.inv)
  rw [← eg, ← withDensity_mul L hg hd, ← ef]
  apply withDensity_congr_ae
  filter_upwards [hz, ht] with x hx hxt
  by_cases h : f x = 0
  · simp [h]
  by_cases h' : g x = ∞
  · have he : f x = ∞ := by
      by_contra hn
      exact hxt h ⟨h', hn⟩
    simp [he, h']
  · simp [h', mul_left_comm (g x), ENNReal.mul_inv_cancel (hx h) h']

end MeasureTheory.Measure

namespace ProbabilityTheory.Kernel

variable {α β : Type*} [SigmaAlgebra α] [SigmaAlgebra β]
  {κ η : Kernel α β} [IsSFiniteKernel κ] [IsSFiniteKernel η]

section Joint

variable [SigmaAlgebra.CountableOrCountablyGenerated α β]

/-- A row decomposition into singular and dominated terms gives a jointly measurable
derivative if the dominated terms preserve zero-infinity sets. No measurability of the
supplied terms in the parameter is needed. -/
theorem exists_isRNDeriv_support_of_isSFiniteKernel
    (h : ∀ a, ∃ ξ ρ : Measure β, ξ ⟂ₘ η a ∧ ρ ≪ η a ∧
      ρ.PreservesZeroInfinitySets (η a) ∧ κ a = ξ + ρ) :
    ∃ f, IsRNDeriv κ η f ∧ ∃ S : Set (α × β), MeasurableSet S ∧
      ∀ a, η a (Prod.mk a ⁻¹' S) = 0 ∧
        (η a).withDensity (f a) = (κ a).restrict (Prod.mk a ⁻¹' S)ᶜ := by
  obtain ⟨L, _, hL⟩ := exists_finite_reference (κ + η)
  have hκ (a : α) : κ a ≪ L a :=
    (Measure.absolutelyContinuous_of_le (show κ a ≤ κ a + η a from
      le_add_of_nonneg_right bot_le)).trans (hL a).1
  have hη (a : α) : η a ≪ L a :=
    (Measure.absolutelyContinuous_of_le (show η a ≤ κ a + η a from
      le_add_of_nonneg_left bot_le)).trans (hL a).1
  obtain ⟨f, hf, ef⟩ := exists_density_of_isSFiniteKernel κ L hκ
  obtain ⟨g, hg, eg⟩ := exists_density_of_isSFiniteKernel η L hη
  let S := {p : α × β | g p.1 p.2 = 0}
  have hS : MeasurableSet S := hg (measurableSet_singleton _)
  let F := fun a ↦ (Prod.mk a ⁻¹' S)ᶜ.indicator (f a)
  have hF : Measurable (Function.uncurry F) := hf.indicator hS.compl
  let d := fun a x ↦ if g a x = ∞ then F a x else F a x * (g a x)⁻¹
  have hd : Measurable (Function.uncurry d) :=
    hF.ite (hg (measurableSet_singleton ∞)) (hF.mul hg.inv)
  have hz (a : α) : η a (Prod.mk a ⁻¹' S) = 0 := by
    have hm : Measurable (g a) := hg.comp measurable_prodMk_left
    rw [← eg a, withDensity_apply_eq_zero hm]
    simp [S, Set.inter_def]
  have he (a : α) : (η a).withDensity (d a) = (κ a).restrict (Prod.mk a ⁻¹' S)ᶜ := by
    have hs : MeasurableSet (Prod.mk a ⁻¹' S) := measurable_prodMk_left hS
    have ha : (κ a).restrict (Prod.mk a ⁻¹' S)ᶜ ≪ η a := by
      refine Measure.AbsolutelyContinuous.mk fun t ht h0 ↦ ?_
      rw [Measure.restrict_apply ht, inter_comm]
      apply hκ a
      rw [← eg a, withDensity_apply_eq_zero (show Measurable (g a) from
        hg.comp measurable_prodMk_left)] at h0
      exact h0
    have hsing : (κ a).restrict (Prod.mk a ⁻¹' S) ⟂ₘ η a :=
      (show η a ⟂ₘ (κ a).restrict (Prod.mk a ⁻¹' S) from
        ⟨_, hs, hz a, by simp [Measure.restrict_apply hs.compl]⟩).symm
    obtain ⟨ξ, ρ, hx, hr, hp, hsum⟩ := h a
    have e := (Measure.eq_of_singular_add_absolutelyContinuous hsing hx ha hr
      ((Measure.restrict_add_restrict_compl hs).trans hsum)).2
    refine Measure.density_ratio (f := F a) (g := g a)
      (hF.comp measurable_prodMk_left) (hg.comp measurable_prodMk_left) ?_ (eg a) ha
      (e.symm ▸ hp)
    rw [show F a = (Prod.mk a ⁻¹' S)ᶜ.indicator (f a) from rfl,
      MeasureTheory.withDensity_indicator hs.compl, ← restrict_withDensity hs.compl, ef a]
  refine ⟨d, ⟨hd, fun a ↦ ?_⟩, S, hS, fun a ↦ ⟨hz a, he a⟩⟩
  have hs : MeasurableSet (Prod.mk a ⁻¹' S) := measurable_prodMk_left hS
  refine ⟨hd.comp measurable_prodMk_left, (κ a).restrict (Prod.mk a ⁻¹' S), ?_, ?_⟩
  · exact (show η a ⟂ₘ (κ a).restrict (Prod.mk a ⁻¹' S) from
      ⟨_, hs, hz a, by simp [Measure.restrict_apply hs.compl]⟩).symm
  · rw [he a, Measure.restrict_add_restrict_compl hs]

/-- Under the countability hypothesis, sectionwise existence of decompositions already
gives a jointly measurable derivative and a measurable singular kernel. -/
theorem exists_isRNDeriv_and_hasSingularPart_iff :
    ((∃ f, IsRNDeriv κ η f) ∧ HasSingularPart κ η) ↔
      ∀ a, (κ a).HaveLebesgueDecomposition (η a) := by
  refine ⟨fun h ↦ h.2.decomposition, fun h ↦ ?_⟩
  have ha (a : α) : ∃ ξ ρ : Measure β, ξ ⟂ₘ η a ∧ ρ ≪ η a ∧
      ρ.PreservesZeroInfinitySets (η a) ∧ κ a = ξ + ρ := by
    obtain ⟨f, hf⟩ := Measure.exists_isRNDeriv (κ a) (η a)
    obtain ⟨ξ, hx, he⟩ := hf.exists_singular
    exact ⟨ξ, _, hx, MeasureTheory.withDensity_absolutelyContinuous _ _,
      Measure.preservesZeroInfinitySets_withDensity _ hf.measurable, he⟩
  obtain ⟨f, hf, S, hS, he⟩ := exists_isRNDeriv_support_of_isSFiniteKernel ha
  exact ⟨⟨f, hf⟩, hf.hasSingularPart_of_support hS he⟩

/-- Exact existence criterion for a jointly measurable full density when the input is
countable or the target σ-algebra is countably generated. -/
theorem exists_isDensity_iff :
    (∃ f, IsDensity κ η f) ↔
      ∀ a, κ a ≪ η a ∧ (κ a).PreservesZeroInfinitySets (η a) := by
  constructor
  · rintro ⟨f, hf⟩ a
    refine ⟨hf.absolutelyContinuous a, ?_⟩
    rw [← hf.row a]
    exact Measure.preservesZeroInfinitySets_withDensity _
      (hf.measurable.comp measurable_prodMk_left)
  intro h
  obtain ⟨f, hf, _⟩ := exists_isRNDeriv_support_of_isSFiniteKernel (κ := κ) (η := η)
    (fun a ↦ ⟨0, κ a, Measure.MutuallySingular.zero_left, (h a).1, (h a).2, (zero_add _).symm⟩)
  exact ⟨f, isDensity_iff_isRNDeriv_and_ac.mpr ⟨hf, fun a ↦ (h a).1⟩⟩

/-- With σ-finite reference rows, ordinary absolute continuity suffices. No common
exhaustion of the reference rows is required. -/
theorem exists_isDensity_iff_of_sigmaFinite [∀ a, SigmaFinite (η a)] :
    (∃ f, IsDensity κ η f) ↔ ∀ a, κ a ≪ η a :=
  exists_isDensity_iff.trans <| forall_congr' fun _ ↦
    ⟨And.left, fun h ↦ ⟨h, h.preservesZeroInfinitySets⟩⟩

/-- For σ-finite reference rows both canonical constructions are available, even if
the numerator rows have infinite atoms. -/
theorem hasUniqueRNDeriv_and_hasSingularPart_of_sigmaFinite
    [∀ a, SigmaFinite (η a)] : HasUniqueRNDeriv κ η ∧ HasSingularPart κ η := by
  obtain ⟨he, hs⟩ := (exists_isRNDeriv_and_hasSingularPart_iff (κ := κ) (η := η)).2
    fun _ ↦ inferInstance
  exact ⟨⟨he, fun _ _ hf hg a ↦ (hf.row a).ae_eq (hg.row a)⟩, hs⟩

end Joint

end ProbabilityTheory.Kernel

namespace MeasureTheory.Measure

open ProbabilityTheory

variable {β : Type*} [SigmaAlgebra β] {μ ν : Measure β} [SFinite μ] [SFinite ν]

/-- The Radon–Nikodym existence criterion for a full density between s-finite measures.
There is no countability condition on the measurable space. -/
theorem exists_withDensity_iff :
    (∃ f : β → ℝ≥0∞, Measurable f ∧ ν.withDensity f = μ) ↔
      μ ≪ ν ∧ μ.PreservesZeroInfinitySets ν := by
  constructor
  · rintro ⟨f, hf, he⟩
    rw [← he]
    exact ⟨withDensity_absolutelyContinuous _ _, preservesZeroInfinitySets_withDensity _ hf⟩
  intro h
  obtain ⟨f, hf⟩ := (Kernel.exists_isDensity_iff (κ := Kernel.const Unit μ)
    (η := Kernel.const Unit ν)).2 fun _ ↦ h
  exact ⟨f (), hf.measurable.comp measurable_prodMk_left, hf.row ()⟩

end MeasureTheory.Measure

namespace ProbabilityTheory.Kernel

variable {α β : Type*} [SigmaAlgebra α] [SigmaAlgebra β] {κ η : Kernel α β}

/-- Sectionwise existence requires neither countability nor a measurable decomposition
into finite kernels. The witnesses are only measurable in the second argument. -/
theorem exists_row_density_iff [∀ a, SFinite (κ a)] [∀ a, SFinite (η a)] :
    (∀ a, ∃ f : β → ℝ≥0∞, Measurable f ∧ (η a).withDensity f = κ a) ↔
      ∀ a, κ a ≪ η a ∧ (κ a).PreservesZeroInfinitySets (η a) :=
  forall_congr' fun _ ↦ Measure.exists_withDensity_iff

end ProbabilityTheory.Kernel
