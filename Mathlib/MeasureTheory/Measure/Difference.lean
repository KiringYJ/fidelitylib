/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Mario Carneiro
-/
module

public import Mathlib.MeasureTheory.Measure.Union

/-!
# Measure of a set difference

This file relates the measure of a difference to extended nonnegative subtraction. It also
gives criteria for almost everywhere equality and bounds using symmetric differences.
-/

public section

open Set Function Filter ENNReal
open scoped symmDiff

namespace MeasureTheory

variable {α β ι : Type*} {m : SigmaAlgebra α} {μ : Measure α} {s s₁ s₂ s₃ t u : Set α}

/-- Removing a set whose intersection with the original set is null preserves measure. -/
theorem measure_sdiff_null' (h : μ (s₁ ∩ s₂) = 0) : μ (s₁ \ s₂) = μ s₁ :=
  measure_congr <| sdiff_ae_eq_self.2 h

@[deprecated (since := "2026-06-03")] alias measure_diff_null' := measure_sdiff_null'

/-- A null-measurable set and the part of another set outside it have
measures summing to the measure of their union. -/
theorem measure_add_sdiff (hs : NullMeasurableSet s μ) (t : Set α) :
    μ s + μ (t \ s) = μ (s ∪ t) := by
  rw [← measure_union₀' hs disjoint_sdiff_right.aedisjoint, union_sdiff_self]

@[deprecated (since := "2026-06-03")] alias measure_add_diff := measure_add_sdiff

/-- Removing a finite null-measurable set leaves the monus of its measure
from the measure of the union. -/
theorem measure_sdiff' (s : Set α) (hm : NullMeasurableSet t μ) (h_fin : μ t ≠ ∞) :
    μ (s \ t) = ENNReal.monus (μ (s ∪ t)) (μ t) :=
  ENNReal.eq_monus_of_add_eq h_fin <| by rw [add_comm, measure_add_sdiff hm, union_comm]

@[deprecated (since := "2026-06-03")] alias measure_diff' := measure_sdiff'

/-- For nested sets, the measure of the difference is the extended-real monus
when the smaller set is null-measurable and has finite measure. -/
theorem measure_sdiff (h : s₂ ⊆ s₁) (h₂ : NullMeasurableSet s₂ μ) (h_fin : μ s₂ ≠ ∞) :
    μ (s₁ \ s₂) = ENNReal.monus (μ s₁) (μ s₂) := by
  rw [measure_sdiff' _ h₂ h_fin, union_eq_self_of_subset_right h]

@[deprecated (since := "2026-06-03")] alias measure_diff := measure_sdiff

/-- The extended-real monus of two measures is bounded by the measure of the
first set minus the second. -/
theorem le_measure_sdiff : ENNReal.monus (μ s₁) (μ s₂) ≤ μ (s₁ \ s₂) :=
  ENNReal.monus_le_iff_left.2 <| (measure_le_inter_add_sdiff μ s₁ s₂).trans <| by
    gcongr; apply inter_subset_right

@[deprecated (since := "2026-06-03")] alias le_measure_diff := le_measure_sdiff

/-- The measure of the symmetric difference bounds the extended-real monus
of the two measures. -/
theorem le_measure_symmDiff : ENNReal.monus (μ s₁) (μ s₂) ≤ μ (s₁ ∆ s₂) :=
  le_trans le_measure_sdiff (measure_mono <| by simp [symmDiff_def])

/-- If the measure of the symmetric difference of two sets is finite,
then one has infinite measure if and only if the other one does. -/
theorem measure_eq_top_iff_of_symmDiff (hμst : μ (s ∆ t) ≠ ∞) : μ s = ∞ ↔ μ t = ∞ := by
  suffices h : ∀ u v, μ (u ∆ v) ≠ ∞ → μ u = ∞ → μ v = ∞
    from ⟨h s t hμst, h t s (symmDiff_comm s t ▸ hμst)⟩
  intro u v hμuv hμu
  by_contra! hμv
  apply hμuv
  rw [Set.symmDiff_def, eq_top_iff]
  calc
    ∞ = ENNReal.monus (μ u) (μ v) := (ENNReal.monus_eq_top_iff.2 ⟨hμu, hμv⟩).symm
    _ ≤ μ (u \ v) := le_measure_sdiff
    _ ≤ μ (u \ v ∪ v \ u) := measure_mono subset_union_left

/-- If the measure of the symmetric difference of two sets is finite,
then one has finite measure if and only if the other one does. -/
theorem measure_ne_top_iff_of_symmDiff (hμst : μ (s ∆ t) ≠ ∞) : μ s ≠ ∞ ↔ μ t ≠ ∞ :=
    (measure_eq_top_iff_of_symmDiff hμst).ne

/-- A strict bound on the larger set's measure gives the corresponding
strict bound on the measure of the set difference. -/
theorem measure_sdiff_lt_of_lt_add (hs : NullMeasurableSet s μ) (hst : s ⊆ t) (hs' : μ s ≠ ∞)
    {ε : ℝ≥0∞} (h : μ t < μ s + ε) : μ (t \ s) < ε := by
  rw [measure_sdiff hst hs hs']; rw [add_comm] at h
  exact ENNReal.monus_lt_of_lt_add (measure_mono hst) h

@[deprecated (since := "2026-06-03")] alias measure_diff_lt_of_lt_add := measure_sdiff_lt_of_lt_add

/-- For nested sets, the measure of the difference is bounded exactly
when the corresponding additive bound holds for the larger set. -/
theorem measure_sdiff_le_iff_le_add (hs : NullMeasurableSet s μ) (hst : s ⊆ t) (hs' : μ s ≠ ∞)
    {ε : ℝ≥0∞} : μ (t \ s) ≤ ε ↔ μ t ≤ μ s + ε := by
  rw [measure_sdiff hst hs hs', ENNReal.monus_le_iff_left]

@[deprecated (since := "2026-06-03")]
alias measure_diff_le_iff_le_add := measure_sdiff_le_iff_le_add

/-- Nested sets have equal measure when their set difference is null. -/
theorem measure_eq_measure_of_null_sdiff (hst : s ⊆ t) (h_nullsdiff : μ (t \ s) = 0) :
    μ s = μ t := measure_congr <| hst.eventuallySubset.antisymm (ae_le_set.mpr h_nullsdiff)

@[deprecated (since := "2026-06-03")]
alias measure_eq_measure_of_null_diff := measure_eq_measure_of_null_sdiff

/-- All three nested sets have equal measure if the
difference of the outer sets is null. -/
theorem measure_eq_measure_of_between_null_sdiff (h12 : s₁ ⊆ s₂) (h23 : s₂ ⊆ s₃)
    (h_nullsdiff : μ (s₃ \ s₁) = 0) : μ s₁ = μ s₂ ∧ μ s₂ = μ s₃ := by
  have le12 : μ s₁ ≤ μ s₂ := measure_mono h12
  have le23 : μ s₂ ≤ μ s₃ := measure_mono h23
  have key : μ s₃ ≤ μ s₁ :=
    calc
      μ s₃ = μ (s₃ \ s₁ ∪ s₁) := by rw [sdiff_union_of_subset (h12.trans h23)]
      _ ≤ μ (s₃ \ s₁) + μ s₁ := measure_union_le _ _
      _ = μ s₁ := by simp only [h_nullsdiff, zero_add]
  exact ⟨le12.antisymm (le23.trans key), le23.antisymm (key.trans le12)⟩

@[deprecated (since := "2026-06-03")]
alias measure_eq_measure_of_between_null_diff := measure_eq_measure_of_between_null_sdiff

/-- If the difference of the outer sets in a nested triple is null,
the two smaller sets have equal measure. -/
theorem measure_eq_measure_smaller_of_between_null_sdiff (h12 : s₁ ⊆ s₂)
    (h23 : s₂ ⊆ s₃) (h_nullsdiff : μ (s₃ \ s₁) = 0) : μ s₁ = μ s₂ :=
  (measure_eq_measure_of_between_null_sdiff h12 h23 h_nullsdiff).1

@[deprecated (since := "2026-06-03")]
alias measure_eq_measure_smaller_of_between_null_diff :=
  measure_eq_measure_smaller_of_between_null_sdiff

/-- If the difference of the outer sets in a nested triple is null,
the two larger sets have equal measure. -/
theorem measure_eq_measure_larger_of_between_null_sdiff (h12 : s₁ ⊆ s₂)
    (h23 : s₂ ⊆ s₃) (h_nullsdiff : μ (s₃ \ s₁) = 0) : μ s₂ = μ s₃ :=
  (measure_eq_measure_of_between_null_sdiff h12 h23 h_nullsdiff).2

@[deprecated (since := "2026-06-03")]
alias measure_eq_measure_larger_of_between_null_diff :=
  measure_eq_measure_larger_of_between_null_sdiff

/-- The measure of the complement of a finite null-measurable set is the
monus of its measure from the total mass. -/
lemma measure_compl₀ (h : NullMeasurableSet s μ) (hs : μ s ≠ ∞) :
    μ sᶜ = ENNReal.monus (μ Set.univ) (μ s) := by
  rw [← measure_add_measure_compl₀ h, ENNReal.add_monus_cancel_left hs]

/-- The measure of the complement of a measurable set of finite measure is the
extended-real monus of the total mass and the measure of the set. -/
theorem measure_compl (h₁ : MeasurableSet s) (h_fin : μ s ≠ ∞) :
    μ sᶜ = ENNReal.monus (μ univ) (μ s) :=
  measure_compl₀ h₁.nullMeasurableSet h_fin

/-- Intersecting a set with another preserves measure if the part removed is null. -/
lemma measure_inter_conull' (ht : μ (s \ t) = 0) : μ (s ∩ t) = μ s := by
  rw [← sdiff_compl, measure_sdiff_null']; rwa [← sdiff_eq]

/-- Intersecting with a conull set preserves measure. -/
lemma measure_inter_conull (ht : μ tᶜ = 0) : μ (s ∩ t) = μ s := by
  rw [← sdiff_compl, measure_sdiff_null ht]

/-- A union agrees almost everywhere with its left set exactly
when the right set is almost everywhere included in the left set. -/
@[simp]
theorem union_ae_eq_left_iff_ae_subset : s ∪ t =ᵐ[μ] s ↔ t ≤ᵐ[μ] s := by
  rw [ae_le_set]
  refine
    ⟨fun h => by simpa only [union_sdiff_left] using (ae_eq_set.mp h).1, fun h =>
      eventuallySubset_antisymm_iff.mpr
        ⟨by rwa [ae_le_set, union_sdiff_left],
          .of_subset subset_union_left⟩⟩

/-- A union agrees almost everywhere with its right set exactly
when the left set is almost everywhere included in the right set. -/
@[simp]
theorem union_ae_eq_right_iff_ae_subset : s ∪ t =ᵐ[μ] t ↔ s ≤ᵐ[μ] t := by
  rw [union_comm, union_ae_eq_left_iff_ae_subset]

theorem ae_eq_of_ae_subset_of_measure_ge (h₁ : s ≤ᵐ[μ] t) (h₂ : μ t ≤ μ s)
    (hsm : NullMeasurableSet s μ) (ht : μ t ≠ ∞) : s =ᵐ[μ] t := by
  refine eventuallySubset_antisymm_iff.mpr ⟨h₁, ae_le_set.mpr ?_⟩
  replace h₂ : μ t = μ s := h₂.antisymm (measure_mono_ae h₁)
  replace ht : μ s ≠ ∞ := h₂ ▸ ht
  rw [measure_sdiff' t hsm ht, measure_congr (union_ae_eq_left_iff_ae_subset.mpr h₁),
    h₂, ENNReal.monus_self]

/-- If `s ⊆ t`, `μ t ≤ μ s`, `μ t ≠ ∞`, and `s` is measurable, then `s =ᵐ[μ] t`. -/
theorem ae_eq_of_subset_of_measure_ge (h₁ : s ⊆ t) (h₂ : μ t ≤ μ s) (hsm : NullMeasurableSet s μ)
    (ht : μ t ≠ ∞) : s =ᵐ[μ] t :=
  ae_eq_of_ae_subset_of_measure_ge h₁.eventuallySubset h₂ hsm ht

end MeasureTheory
