/-
Copyright (c) 2027 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Localizable measures

A localizable measure is semifinite and admits essential unions of arbitrary families of
measurable sets. Essential unions of rational superlevel sets glue compatible measurable
functions on any family of measurable pieces, with a separate null exception on each piece.

For a dominated measure, finite Radon–Nikodym derivatives therefore give one measurable
density valid on all finite cuts. Agreement on sets of infinite measure is a separate
condition on the dominated measure.

## References

* D. H. Fremlin, *Measure Theory*, vol. 2, §211G.
-/

public section

open Filter Set
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [SigmaAlgebra α] {μ ν : Measure α}

/-- A semifinite measure whose measurable sets modulo null sets admit arbitrary suprema. -/
structure Localizable (μ : Measure α) : Prop extends Semifinite μ where
  /-- A least measurable upper bound modulo null sets. The exceptional set can depend
  on the member of the family. -/
  exists_essentialUnion (S : Set (Set α)) (hS : ∀ s ∈ S, MeasurableSet s) :
    ∃ u : Set α, MeasurableSet u ∧ (∀ s ∈ S, s ≤ᵐ[μ] u) ∧
      ∀ v : Set α, MeasurableSet v → (∀ s ∈ S, s ≤ᵐ[μ] v) → u ≤ᵐ[μ] v

namespace Localizable

/-- Compatible measurable functions on measurable pieces can be glued up to almost-everywhere
equality on each piece. The family need not be countable or cover the space. -/
theorem exists_measurable_of_ae_eq_on_inter (h : Localizable μ) {ι : Type*}
    (s : ι → Set α) (hs : ∀ i, MeasurableSet (s i))
    (f : ι → α → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    (he : ∀ i j, f i =ᵐ[μ.restrict (s i ∩ s j)] f j) :
    ∃ g : α → ℝ≥0∞, Measurable g ∧ ∀ i, g =ᵐ[μ.restrict (s i)] f i := by
  let r : ℚ → ℝ≥0∞ := fun q ↦ Real.toNNReal q
  let A (q : ℚ) (i : ι) := s i ∩ {x | r q < f i x}
  have hA (q : ℚ) : ∀ t ∈ range (A q), MeasurableSet t := by
    rintro _ ⟨i, rfl⟩
    exact (hs i).inter (measurableSet_lt measurable_const (hf i))
  choose u hu hupper hleast using fun q ↦ h.exists_essentialUnion _ (hA q)
  have hlevel (i : ι) (q : ℚ) :
      ∀ᵐ x ∂μ.restrict (s i), x ∈ u q ↔ r q < f i x := by
    have hl : u q ≤ᵐ[μ] (s i)ᶜ ∪ {x | r q < f i x} := by
      refine hleast q _ ((hs i).compl.union (measurableSet_lt measurable_const (hf i))) ?_
      rintro _ ⟨j, rfl⟩
      filter_upwards [(ae_restrict_iff' ((hs i).inter (hs j))).mp (he i j)] with x hx hxj
      by_cases hxi : x ∈ s i
      · right
        change r q < f i x
        rw [hx ⟨hxi, hxj.1⟩]
        exact hxj.2
      · exact Or.inl hxi
    apply (ae_restrict_iff' (hs i)).mpr
    filter_upwards [hl, hupper q _ (mem_range_self i)] with x hx hx' hxi
    exact ⟨fun hxu ↦ (hx hxu).resolve_left (not_not.mpr hxi), fun hlt ↦ hx' ⟨hxi, hlt⟩⟩
  let g := fun x ↦ ⨆ q : ℚ, (u q).indicator (fun _ ↦ r q) x
  refine ⟨g, Measurable.iSup fun q ↦ measurable_const.indicator (hu q), fun i ↦ ?_⟩
  filter_upwards [ae_all_iff.mpr (hlevel i)] with x hx
  apply le_antisymm
  · refine iSup_le fun q ↦ ?_
    by_cases hq : x ∈ u q
    · rw [indicator_of_mem hq]
      exact ((hx q).mp hq).le
    · rw [indicator_of_notMem hq]
      exact zero_le
  · by_contra! hlt
    obtain ⟨q, _, hq, hq'⟩ := ENNReal.lt_iff_exists_rat_btwn.mp hlt
    apply hq.not_ge
    exact le_iSup_of_le q (by rw [indicator_of_mem ((hx q).mpr hq')])

/-- A dominated measure has one measurable density in the unit interval on all finite
cuts. This conclusion alone does not assert reconstruction on sets of infinite mass. -/
theorem exists_density_of_finiteCuts (h : Localizable μ) (hle : ν ≤ μ) :
    ∃ f : α → ℝ≥0∞, Measurable f ∧ (∀ x, f x ≤ 1) ∧
      ∀ s, MeasurableSet s → μ s < ∞ → ∫⁻ x in s, f x ∂μ = ν s := by
  let I := {s : Set α // MeasurableSet s ∧ μ s < ∞}
  have hfin (i : I) : IsFiniteMeasure (μ.restrict i.val) :=
    isFiniteMeasure_restrict.mpr i.property.2.ne
  have hdom (i : I) : ν.restrict i.val ≤ μ.restrict i.val :=
    Measure.restrict_mono_measure hle _
  have hν (i : I) : IsFiniteMeasure (ν.restrict i.val) := isFiniteMeasure_of_le _ (hdom i)
  choose f hf using fun i : I ↦ Measure.exists_isRNDeriv (ν.restrict i.val) (μ.restrict i.val)
  have hd (i : I) : (μ.restrict i.val).withDensity (f i) = ν.restrict i.val :=
    (hf i).withDensity_eq_of_ac (Measure.absolutelyContinuous_of_le (hdom i))
  have he (i j : I) : f i =ᵐ[μ.restrict (i.val ∩ j.val)] f j := by
    have : IsFiniteMeasure (μ.restrict (i.val ∩ j.val)) :=
      isFiniteMeasure_of_le _ (Measure.restrict_mono_set μ inter_subset_left)
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (hf i).measurable
      (hf j).measurable fun t ht _ ↦ ?_
    rw [← withDensity_apply _ ht, ← withDensity_apply _ ht]
    have hcut (k : I) (s : Set α) (hs : MeasurableSet s) (hsk : s ⊆ k.val) :
        (μ.restrict s).withDensity (f k) = ν.restrict s := by
      rw [← Measure.restrict_restrict_of_subset (μ := μ) hsk, ← restrict_withDensity hs,
        hd, Measure.restrict_restrict_of_subset hsk]
    rw [hcut i _ (i.property.1.inter j.property.1) inter_subset_left,
      hcut j _ (i.property.1.inter j.property.1) inter_subset_right]
  obtain ⟨g, hg, hgf⟩ := h.exists_measurable_of_ae_eq_on_inter (fun i : I ↦ i.val)
    (fun i ↦ i.property.1) f (fun i ↦ (hf i).measurable) he
  refine ⟨fun x ↦ min (g x) 1, hg.min measurable_const, fun _ ↦ min_le_right _ _,
    fun s hs hfin' ↦ ?_⟩
  let i : I := ⟨s, hs, hfin'⟩
  have heq : (fun x ↦ min (g x) 1) =ᵐ[μ.restrict s] f i := by
    filter_upwards [hgf i, (hf i).le_one_of_le (hdom i)] with x hx hx'
    exact (congrArg (fun y ↦ min y 1) hx).trans (min_eq_left hx')
  rw [lintegral_congr_ae heq]
  have hi := congrArg (fun ρ : Measure α ↦ ρ univ) (hd i)
  simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    Measure.restrict_apply_univ] using hi

end Localizable

end MeasureTheory
