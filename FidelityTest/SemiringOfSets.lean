/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.MeasureTheory.Measure.AddContent
import Mathlib.Order.Interval.Set.Disjoint

/-! Semiring differences may require several pieces. Rings need not contain the whole space. -/

open MeasureTheory Set

-- On the integers, shifting both endpoints by one exchanges the two half-open conventions.
private def intervals : Set (Set ℤ) := {s | ∃ u v, u ≤ v ∧ s = Ioc u v}

private lemma interval_mem {a b : ℤ} (h : a ≤ b) : Ico a b ∈ intervals := by
  refine ⟨a - 1, b - 1, by omega, ?_⟩
  ext x
  simp only [mem_Ico, mem_Ioc]
  omega

private lemma gap : Ico (0 : ℤ) 4 \ Ico 1 2 = Ico 0 1 ∪ Ico 2 4 := by
  ext x
  simp only [mem_Ico, mem_sdiff, mem_union]
  omega

example : Ico (0 : ℤ) 4 \ Ico 1 2 ∉ intervals := by
  rintro ⟨a, b, _, heq⟩
  have h0 : (0 : ℤ) ∈ Ioc a b := by rw [← heq]; simp
  have h2 : (2 : ℤ) ∈ Ioc a b := by rw [← heq]; simp
  have h1 : (1 : ℤ) ∉ Ioc a b := by rw [← heq]; simp
  simp only [mem_Ioc] at *
  omega

example {G : Type*} [AddCommMonoid G] (m : AddContent G intervals) :
    m (Ico 0 1) + m (Ico 2 4) = m (Ico 0 1) + (m (Ico 2 3) + m (Ico 3 4)) := by
  have hu : Ico (2 : ℤ) 3 ∪ Ico 3 4 = Ico 2 4 := Ico_union_Ico_eq_Ico (by decide) (by decide)
  have hm : Ico (2 : ℤ) 3 ∪ Ico 3 4 ∈ intervals := by rw [hu]; exact interval_mem (by decide)
  rw [← addContent_union' (m := m) (interval_mem (by decide)) (interval_mem (by decide))
    hm Ico_disjoint_Ico_same, hu]

private def finiteRing : GeneralizedBooleanSubalgebra (Set ℕ) :=
  IsSetRing.toGeneralizedBooleanSubalgebra (C := {s | s.Finite})
    ⟨finite_empty, fun _ _ hs ht ↦ Set.Finite.union hs ht, fun _ _ hs _ ↦ Set.Finite.sdiff hs⟩

example : (⋂ i ∈ (∅ : Finset ℕ), ({i} : Set ℕ)) ∉ finiteRing := by
  simp only [Finset.notMem_empty, iInter_of_empty, iInter_const]
  exact Set.infinite_univ

example {G : Type*} [AddCommMonoid G] (m : AddContent G intervals)
    (P : Finpartition (Ico (0 : ℤ) 4 \ Ico 1 2)) (hP : ↑P.parts ⊆ intervals) :
    ∑ s ∈ P.parts, m s = m (Ico 0 1) + m (Ico 2 4) := by
  classical
  have hne : Ico (0 : ℤ) 1 ≠ Ico 2 4 := by
    intro he
    have : (0 : ℤ) ∈ Ico 2 4 := by rw [← he]; simp
    simp at this
  let J : Finset (Set ℤ) := {Ico 0 1, Ico 2 4}
  have hJ : ↑J ⊆ intervals := by
    simp only [J, Finset.coe_insert, Finset.coe_singleton, insert_subset_iff, singleton_subset_iff]
    exact ⟨interval_mem (by decide), interval_mem (by decide)⟩
  have hd : (J : Set (Set ℤ)).PairwiseDisjoint id := by
    simp only [J, Finset.coe_insert, Finset.coe_singleton, Set.PairwiseDisjoint, pairwise_pair]
    have h : Disjoint (Ico (0 : ℤ) 1) (Ico 2 4) := Ico_disjoint_Ico.mpr (by decide)
    exact fun _ ↦ ⟨h, h.symm⟩
  have he : ⋃₀ (P.parts : Set (Set ℤ)) = ⋃₀ J := by
    rw [← Finset.sup_id_set_eq_sUnion, P.sup_parts, gap]
    simp [J]
  have hC : IsSetSemiring intervals := IsSetSemiring.Ioc
  rw [sum_addContent_eq_of_sUnion_eq (m := m) hC _ J hP P.disjoint hJ hd he]
  simp [J, hne]

private def intervalSystem : SemiringOfSets ℤ := ⟨intervals, IsSetSemiring.Ioc⟩

private def outerInterval : intervalSystem := ⟨Ico 0 4, interval_mem (by decide)⟩
private def removedInterval : intervalSystem := ⟨Ico 1 2, interval_mem (by decide)⟩

example : ∃ P : Finpartition (Ico (0 : ℤ) 4 \ Ico 1 2), ↑P.parts ⊆ intervals :=
  intervalSystem.exists_finpartition_sdiff outerInterval removedInterval

example : ∃ P : Finpartition (outerInterval.val \ outerInterval.val), P.parts = ∅ := by
  obtain ⟨P, _⟩ := intervalSystem.exists_finpartition_sdiff outerInterval outerInterval
  exact ⟨P, P.parts_eq_empty_iff.mpr (by simp)⟩

example : ∃ P : Finpartition outerInterval.val, ↑P.parts ⊆ intervals := by
  have h : (⋃ B ∈ (∅ : Finset intervalSystem), B.val) = ∅ := by ext; simp
  have hp := intervalSystem.exists_finpartition_sdiff_sUnion outerInterval ∅
  rw [h, sdiff_empty] at hp
  exact hp

example : (intervalSystem.inclusion outerInterval \ intervalSystem.inclusion removedInterval).val =
    Ico 0 1 ∪ Ico 2 4 := gap

example : intervalSystem.inter outerInterval removedInterval = removedInterval := by
  apply Subtype.ext
  change Ico (0 : ℤ) 4 ∩ Ico 1 2 = Ico 1 2
  exact inter_eq_right.mpr (Ico_subset_Ico (by decide) (by decide))

example : ((∅ : Finset ℕ).sup (fun _ ↦ (⊥ : finiteRing))).val = ∅ := by
  rw [finiteRing.val_finsetSup]
  simp

example (A : ℕ → finiteRing) (I : Finset ℕ) (h : I.Nonempty) :
    (I.inf' h A).val = ⋂ i ∈ I, (A i).val :=
  finiteRing.val_finsetInf' I h A

example (A B : finiteRing) : finiteRing.toSemiringOfSets.inter A B = A ⊓ B := rfl

/--
error: failed to synthesize instance of type class
  SDiff ↥intervalSystem

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : intervalSystem := outerInterval \ removedInterval

/--
error: failed to synthesize instance of type class
  Top ↥finiteRing

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : finiteRing := ⊤

-- A repeated interval still has two indices. Both blocks cannot claim the same piece.
example : ∃ K : Bool → Finset (Set ℤ), Disjoint (K true) (K false) ∧
    (∀ i, ↑(K i) ⊆ intervals) ∧ (∀ i, ∅ ∉ K i) ∧
    Ico 0 4 = ⋃₀ (⋃ i, (K i : Set (Set ℤ))) := by
  obtain ⟨K, hd, hK, -, -, he, hu⟩ := intervalSystem.isSetSemiring.exists_disjoint_refinement
    (f := fun _ : Bool ↦ outerInterval.val) (fun _ ↦ outerInterval.property)
  exact ⟨K, hd (by decide), hK, he, (iUnion_const (ι := Bool) outerInterval.val).symm.trans hu⟩
