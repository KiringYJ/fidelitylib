/-
Copyright (c) 2024 Mitchell Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mitchell Lee
-/
module

public import Mathlib.Topology.Algebra.GroupCompletion
public import Mathlib.Topology.Algebra.InfiniteSum.Group

/-!
# Infinite sums in the completion of a topological group
-/

public section

open UniformSpace.Completion

variable {α β : Type*} [AddCommGroup α] [UniformSpace α] [IsUniformAddGroup α]
  {L : SummationFilter β}

/-- A function `f` has a sum in a uniform additive group `α` if and only if it has that sum in the
completion of `α`. -/
theorem hasSum_iff_hasSum_compl (f : β → α) (a : α) :
    HasSum (toCompl ∘ f) a L ↔ HasSum f a L := (isDenseInducing_toCompl α).hasSum_iff f a

/-- A function `f` is summable in a uniform additive group `α` if and only if it is summable in
`Completion α` and its sum in `Completion α` lies in the range of `toCompl : α →+ Completion α`. -/
theorem summable_iff_summable_compl_and_tsum_mem [L.NeBot] (f : β → α) :
    Summable f L ↔ ∃ h : Summable (toCompl ∘ f) L,
      tsum _ L h.hasUniqueSum ∈ Set.range toCompl := by
  constructor
  · rintro ⟨a, ha⟩
    have hb := (hasSum_iff_hasSum_compl f a).mpr ha
    exact ⟨hb.summable, a, hb.tsum_eq.symm⟩
  · rintro ⟨h, a, ha⟩
    exact ⟨a, (hasSum_iff_hasSum_compl f a).mp (h.hasSum_iff.mpr ha.symm)⟩

theorem summable_toCompl_of_cauchySeq_finset {f : β → α}
    (h : CauchySeq fun s : Finset β ↦ ∑ b ∈ s, f b) : Summable (toCompl ∘ f) := by
  apply summable_iff_cauchySeq_finset.mpr
  simp_rw [Function.comp_apply, ← map_sum]
  exact h.map (uniformContinuous_coe α)

/-- A function `f` is summable in a uniform additive group `α` if and only if the net of its partial
sums is Cauchy and its sum in `Completion α` lies in the range of `toCompl : α →+ Completion α`.
(The condition that the net of partial sums is Cauchy can be checked using
`cauchySeq_finset_iff_sum_vanishing` or `cauchySeq_finset_iff_hasSum_vanishing`.) -/
theorem summable_iff_cauchySeq_finset_and_tsum_mem (f : β → α) :
    Summable f ↔ ∃ h : CauchySeq (fun s : Finset β ↦ ∑ b ∈ s, f b),
      tsum (toCompl ∘ f) _ (summable_toCompl_of_cauchySeq_finset (f := f) h).hasUniqueSum ∈
        Set.range toCompl := by
  classical
  constructor
  · intro hf
    have hc : CauchySeq (fun s : Finset β ↦ ∑ b ∈ s, f b) := by
      obtain ⟨a, ha⟩ := hf
      exact (show Filter.Tendsto (fun s : Finset β ↦ ∑ b ∈ s, f b)
        Filter.atTop (nhds a) from ha).cauchySeq
    refine ⟨hc, ?_⟩
    exact ((summable_iff_summable_compl_and_tsum_mem f).mp hf).choose_spec
  · rintro ⟨h, hmem⟩
    exact (summable_iff_summable_compl_and_tsum_mem f).mpr
      ⟨summable_toCompl_of_cauchySeq_finset (f := f) h, hmem⟩

/-- If a function `f` is summable in a uniform additive group `α`, then its sum in `α` is the same
as its sum in `Completion α`. -/
theorem Summable.toCompl_tsum [T0Space α] [L.NeBot] {f : β → α} (hf : Summable f L) :
    tsum _ L (hf.map toCompl (continuous_coe α)).hasUniqueSum =
      toCompl (tsum f L hf.hasUniqueSum) :=
  (hf.map_tsum toCompl (continuous_coe α)).symm
