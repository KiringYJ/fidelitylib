/-
Copyright (c) 2027 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Measure.Semifinite
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Recovering a measure from finite cuts

Recovery of a measure `ν` from restrictions to sets of finite `μ`-measure holds when every
positive measurable set contains a positive measurable part of finite `μ`-measure.
In particular, every measurable density against a semifinite measure satisfies recovery,
even if the weighted measure takes infinite values on finite cuts.
-/

public section

open Set Filter
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [SigmaAlgebra α] {μ ν : Measure α}

/-- Every measurable set has `ν`-mass equal to the supremum of the masses seen on
measurable cuts of finite `μ`-measure. -/
def Measure.RecoveredByFiniteCuts (ν μ : Measure α) : Prop :=
  ∀ s, MeasurableSet s → ν s = ⨆ (t : Set α) (_ : MeasurableSet t) (_ : μ t < ∞), ν (s ∩ t)

/-- Two measures recovered from the same finite cuts agree if they agree on those cuts. -/
theorem Measure.RecoveredByFiniteCuts.eq_of_forall (h : ν.RecoveredByFiniteCuts μ)
    {ρ : Measure α} (h' : ρ.RecoveredByFiniteCuts μ)
    (he : ∀ t, MeasurableSet t → μ t < ∞ → ν t = ρ t) : ν = ρ := by
  ext s hs
  rw [h s hs, h' s hs]
  exact iSup_congr fun t ↦ iSup_congr fun ht ↦ iSup_congr fun hf ↦
    he _ (hs.inter ht) ((measure_mono inter_subset_right).trans_lt hf)

/-- Finite cuts recover the measure if they detect every positive measurable set.
When the supremum is finite, a sequence approaching it covers the set up to a null set:
any positive remainder would increase the supremum by a fixed positive amount. -/
theorem Measure.recoveredByFiniteCuts_of_exists_subset (ν μ : Measure α)
    (h : ∀ s, MeasurableSet s → 0 < ν s → ∃ t ⊆ s, MeasurableSet t ∧ 0 < ν t ∧ μ t < ∞) :
    ν.RecoveredByFiniteCuts μ := by
  intro s hs
  refine le_antisymm ?_ (iSup_le fun t ↦ iSup_le fun _ ↦ iSup_le fun _ ↦
    measure_mono inter_subset_left)
  let C := {r | ∃ t : Set α, MeasurableSet t ∧ μ t < ∞ ∧ ν (s ∩ t) = r}
  have hC : C.Nonempty := ⟨_, ∅, .empty, by simp, rfl⟩
  suffices ν s ≤ sSup C by
    refine this.trans (sSup_le ?_)
    rintro _ ⟨t, ht, hf, rfl⟩
    exact le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le hf le_rfl))
  by_cases htop : sSup C = ∞
  · rw [htop]; exact le_top
  obtain ⟨u, _, hu, huC⟩ := exists_seq_tendsto_sSup hC (OrderTop.bddAbove _)
  choose t ht hf he using huC
  have hnull : ν (s \ ⋃ n, t n) = 0 := by
    by_contra hn
    obtain ⟨v, hv, hvm, hvp, hvf⟩ :=
      h _ (hs.diff (MeasurableSet.iUnion ht)) (pos_of_ne_zero hn)
    apply (ENNReal.lt_add_right htop hvp.ne').not_ge
    refine le_of_tendsto (hu.add_const (ν v)) (Eventually.of_forall fun n ↦ ?_)
    have hd : Disjoint (s ∩ t n) v :=
      disjoint_left.mpr fun _ hx hy ↦ (hv hy).2 (mem_iUnion.mpr ⟨n, hx.2⟩)
    rw [← he n, ← measure_union hd hvm]
    refine le_sSup ⟨t n ∪ v, (ht n).union hvm, measure_union_lt_top (hf n) hvf, ?_⟩
    rw [inter_union_distrib_left, inter_eq_self_of_subset_right (show v ⊆ s from
      fun _ hx ↦ (hv hx).1)]
  rw [← measure_inter_add_sdiff (μ := ν) s (MeasurableSet.iUnion ht), hnull, add_zero,
    inter_iUnion, measure_iUnion_eq_iSup_accumulate]
  refine iSup_le fun n ↦ ?_
  have hm : MeasurableSet (accumulate t n) := MeasurableSet.biUnion
    (finite_le_nat n).countable fun i _ ↦ ht i
  have hfin : μ (accumulate t n) < ∞ := measure_biUnion_lt_top (finite_le_nat n) fun i _ ↦ hf i
  refine le_sSup ⟨accumulate t n, hm, hfin, ?_⟩
  simp only [accumulate, inter_iUnion]

/-- A measurable density over a semifinite measure is recovered from finite cuts. -/
theorem recoveredByFiniteCuts_withDensity (μ : Measure α) [Semifinite μ] {f : α → ℝ≥0∞}
    (hf : Measurable f) : (μ.withDensity f).RecoveredByFiniteCuts μ := by
  apply Measure.recoveredByFiniteCuts_of_exists_subset
  intro s hs hp
  have hm : MeasurableSet {x | f x ≠ 0} := (measurableSet_eq_fun hf measurable_const).compl
  obtain ⟨t, ht, htm, htp, htf⟩ := Semifinite.exists_subset_measure_lt_top _
    (hm.inter hs) (pos_of_ne_zero (mt (withDensity_apply_eq_zero hf).mpr hp.ne'))
  refine ⟨t, ht.trans inter_subset_right, htm, pos_of_ne_zero ?_, htf⟩
  rw [ne_eq, withDensity_apply_eq_zero hf,
    inter_eq_self_of_subset_right (ht.trans inter_subset_left)]
  exact htp.ne'

end MeasureTheory
