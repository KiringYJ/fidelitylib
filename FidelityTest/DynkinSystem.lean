/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.PiSystem

/-! Domain checks for Dynkin systems that are not σ-algebras. -/

open Set SigmaAlgebra

private def evenSets (n : ℕ) (h : Even n) : DynkinSystem (Fin n) where
  carrier := {s | Even s.ncard}
  empty_mem := by simp
  compl_mem := fun {s} hs ↦ (even_ncard_compl_iff (by simpa using h) s).mpr hs
  iUnion_mem_nat := by
    intro f hd hf
    change Even (⋃ i, f i).ncard
    rw [← sUnion_range]
    have hp : (range f).PairwiseDisjoint id :=
      pairwiseDisjoint_range_iff.mpr fun i j hij ↦ hd (ne_of_apply_ne f hij)
    refine Set.Finite.induction_on_subset (motive := fun s _ ↦ Even (⋃₀ s).ncard)
      (range f) (Set.toFinite _) (by simp) ?_
    intro a t ha ht hat ih
    have had : Disjoint a (⋃₀ t) :=
      disjoint_sUnion_right.mpr fun b hb ↦ hp ha (ht hb) (by rintro rfl; contradiction)
    rw [sUnion_insert, ncard_union_eq had]
    obtain ⟨i, rfl⟩ := ha
    exact Even.add (hf i) ih

private def four := evenSets 4 ⟨2, rfl⟩

private def leftPair : four := ⟨{0, 1}, by
  change Even ({0, 1} : Set (Fin 4)).ncard
  simp +decide⟩

private def rightPair : four := ⟨{1, 2}, by
  change Even ({1, 2} : Set (Fin 4)).ncard
  simp +decide⟩

example : leftPair.val ∩ rightPair.val ∉ four := by
  change ¬Even (({0, 1} : Set (Fin 4)) ∩ {1, 2}).ncard
  simp +decide [insert_inter_of_notMem]

example : leftPair.val ∪ rightPair.val ∉ four := by
  change ¬Even (({0, 1} : Set (Fin 4)) ∪ {1, 2}).ncard
  simp +decide

example : leftPair.val \ rightPair.val ∉ four := by
  change ¬Even (({0, 1} : Set (Fin 4)) \ {1, 2}).ncard
  simp +decide [sdiff_eq, insert_inter_of_mem]

example : four.union leftPair (four.compl leftPair) disjoint_compl_right = four.whole := by
  apply Subtype.ext
  exact union_compl_self _

example : four.sdiff four.whole leftPair (subset_univ _) = four.compl leftPair := by
  apply Subtype.ext
  change univ \ leftPair.val = leftPair.valᶜ
  ext x
  simp

example : four.iUnion (fun _ : Empty ↦ leftPair) (by intro i; cases i) = four.empty := by
  apply Subtype.ext
  change (⋃ _ : Empty, leftPair.val) = ∅
  simp

private def padded (n : ℕ) : four := if n = 0 then leftPair else four.empty

private theorem padded_disjoint : Pairwise fun i j ↦ Disjoint (padded i).val (padded j).val := by
  intro i j hij
  by_cases hi : i = 0
  · simp [padded, show j ≠ 0 from hi ▸ Ne.symm hij]
  · simp [padded, hi]

example : four.iUnion padded padded_disjoint = leftPair := by
  apply Subtype.ext
  rw [DynkinSystem.val_iUnion]
  exact subset_antisymm (iUnion_subset fun i ↦ by
    by_cases hi : i = 0 <;> simp [padded, hi])
    (subset_iUnion (fun i ↦ (padded i).val) 0)

example : {0, 1, 2} ∈ four.restrictOn leftPair ∧ ({0, 1, 2} : Set (Fin 4)) ∉ four := by
  change Even (({0, 1, 2} : Set (Fin 4)) ∩ {0, 1}).ncard ∧ ¬Even ({0, 1, 2} : Set (Fin 4)).ncard
  simp +decide [insert_inter_of_mem]

example : {0, 2} ∉ four.restrictOn leftPair ∧ ({0, 2} : Set (Fin 4)) ∈ four := by
  change ¬Even (({0, 2} : Set (Fin 4)) ∩ {0, 1}).ncard ∧ Even ({0, 2} : Set (Fin 4)).ncard
  simp +decide [insert_inter_of_mem]

private def six := evenSets 6 ⟨3, rfl⟩

private def cut : six := ⟨{0, 1, 2, 3}, by
  change Even ({0, 1, 2, 3} : Set (Fin 6)).ncard
  simp +decide⟩

private def secondCut : six.restrictOn cut := ⟨{0, 1, 4}, by
  change Even (({0, 1, 4} : Set (Fin 6)) ∩ {0, 1, 2, 3}).ncard
  simp +decide [insert_inter_of_mem]⟩

example : secondCut.val ∉ six := by
  change ¬Even ({0, 1, 4} : Set (Fin 6)).ncard
  simp +decide

example : {2} ∈ (six.restrictOn cut).restrictOn secondCut ∧
    ({2} : Set (Fin 6)) ∉ six.restrictOn cut := by
  rw [six.restrictOn_restrictOn]
  change Even (({2} : Set (Fin 6)) ∩ ({0, 1, 4} ∩ {0, 1, 2, 3})).ncard ∧
    ¬Even (({2} : Set (Fin 6)) ∩ {0, 1, 2, 3}).ncard
  simp +decide

private def outsideCut : six := ⟨{0, 4}, by
  change Even ({0, 4} : Set (Fin 6)).ncard
  simp +decide⟩

example : outsideCut.val ∉ six.restrictOn cut := by
  change ¬Even (({0, 4} : Set (Fin 6)) ∩ {0, 1, 2, 3}).ncard
  simp +decide [insert_inter_of_mem]

/--
error: Application type mismatch: The argument
  outsideCut
has type
  ↥six
but is expected to have type
  ↥(six.restrictOn cut)
in the application
  (six.restrictOn cut).restrictOn outsideCut
-/
#guard_msgs in
example : DynkinSystem (Fin 6) := (six.restrictOn cut).restrictOn outsideCut

/--
error: unsolved goals
⊢ Disjoint ↑leftPair ↑rightPair
-/
#guard_msgs in
example : four := by refine four.union leftPair rightPair ?_

/--
error: unsolved goals
⊢ ↑rightPair ⊆ ↑leftPair
-/
#guard_msgs in
example : four := by refine four.sdiff leftPair rightPair ?_

-- Empty intersections need not be among the generators.
example (P : Set (Set ℕ)) (hP : IsPiSystem P) (h₀ : {0} ∈ P) (h₁ : {1} ∈ P) (_h : ∅ ∉ P) :
    DynkinSystem.generateInter hP ⟨{0}, DynkinSystem.GenerateHas.basic _ h₀⟩
      ⟨{1}, DynkinSystem.GenerateHas.basic _ h₁⟩ =
      (DynkinSystem.generate P).empty := by
  apply Subtype.ext
  rw [DynkinSystem.val_generateInter, DynkinSystem.val_empty]
  exact disjoint_iff_inter_eq_empty.mp (by simp)

example (T : Set ℕ) : T ∈ DynkinSystem.generate ∅ ↔ T = ∅ ∨ T = univ :=
  DynkinSystem.mem_generate_empty_iff
