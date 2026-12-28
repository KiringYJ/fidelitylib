/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Combinatorics.Matroid.Minor.Order
import Mathlib.Combinatorics.Matroid.Rank.Cardinal

/-! # Grounded restrictions, loop extension and rank in a proper minor -/

open Matroid Set

namespace MatroidRestriction

section

variable {α : Type*} (M : Matroid α) (R S : Iic M.E)

example : ClosureOperator (Iic M.E) := M.closure

example : M.closure (M.closure R) = M.closure R := M.closure.idempotent R

example : M.IsFlat R.val ↔ M.closure R = R := isFlat_iff_closure_eq

example : (M.closure ⊤).val = M.E := M.closure_ground

example : ((emptyOn α).closure ⊥).val = ∅ := emptyOn_closure_eq _

example (X : Set α) (hX : X ⊆ M.E) : Iic M.E := M.closure ⟨X, hX⟩

/--
error: Application type mismatch: The argument
  X
has type
  Set α
but is expected to have type
  ↑(Iic M.E)
in the application
  M.closure X
-/
#guard_msgs in
example (X : Set α) (_hX : X ⊆ M.E) : Iic M.E := M.closure X

/--
error: Application type mismatch: The argument
  {e}
has type
  Set α
but is expected to have type
  ↑(Iic M.E)
in the application
  M.closure {e}
-/
#guard_msgs in
example (e : α) (_he : e ∉ M.E) : Iic M.E := M.closure ({e} : Set α)

/--
error: Application type mismatch: The argument
  X
has type
  ↑(Iic M.E)
but is expected to have type
  ↑(Iic (↑(M ↾ R)).E)
in the application
  (↑(M ↾ R)).closure X
-/
#guard_msgs in
example (X : Iic M.E) (_h : ¬ X.val ⊆ R.val) : Iic (M ↾ R).val.E := (M ↾ R).val.closure X

example : Iic M.E → {N : Matroid α // N ≤r M} := M.restrict

example (N : Matroid α) :
    N ≤r M ↔ N.E ⊆ M.E ∧ ∀ I, N.Indep I ↔ M.Indep I ∧ I ⊆ N.E := Iff.rfl

example (N : Matroid α) : N ≤r M ↔ ∃ X : Iic M.E, N = (M ↾ X).val :=
  isRestriction_iff_exists

example : (M ↾ R).val ≤r M := (M ↾ R).property

example : (M ↾ R : Matroid α).E = R.val := rfl

example (N : Matroid α) (hNM : N ≤r M) (hE : N.E = R.val) : N = (M ↾ R).val :=
  (M.existsUnique_restrict R).unique ⟨hNM, hE⟩ ⟨(M ↾ R).property, rfl⟩

example (I : Set α) : (M ↾ R).val.Indep I ↔ M.Indep I ∧ I ⊆ R.val := Iff.rfl

example (I : Set α) : (M ↾ R).val.IsBase I ↔ M.IsBasis I R.val := isBase_restrict_iff

example : (M ↾ ⟨∅, empty_subset _⟩).val = emptyOn α := M.restrict_empty

example : (M ↾ ⟨M.E, Subset.rfl⟩).val = M := M.restrict_ground_eq_self

example (T : Iic R.val) :
    ((M ↾ R).val ↾ T).val = (M ↾ ⟨T.val, fun _ hx ↦ R.property (T.property hx)⟩).val :=
  M.restrict_restrict_eq R T

example : (M.restrictOrderIso R).val.toMatroid = (M ↾ R).val := rfl

example (N : Iic (Matroidᵣ.ofMatroid M)) :
    (M.restrictOrderIso.symm N).val = N.val.toMatroid.E := rfl

example : (M ↾ R).val ≤r (M ↾ S).val ↔ R ≤ S :=
  M.restrictOrderIso.le_iff_le (x := R) (y := S)

example : (M.restrictSubtype R).E = univ := by simp

example : (M.restrictSubtype R).map (↑) Subtype.val_injective.injOn = (M ↾ R).val :=
  M.map_val_restrictSubtype_eq R

example : (M.restrictSubtype ⟨M.E, Subset.rfl⟩).map (↑) Subtype.val_injective.injOn = M := by
  simp

example (D : Set α) : M ＼ D = (M ↾ ⟨M.E \ D, sdiff_subset⟩).val := rfl

example (X : Set α) : M.comapOn X id =
    (M ↾ ⟨X ∩ M.E, inter_subset_right⟩).val.extendByLoops ⟨X, inter_subset_left⟩ := by
  rw [eq_restrict_extendByLoops_iff]
  exact ⟨rfl, fun I ↦ by simp⟩

example : M.removeLoops.extendByLoops ⟨M.E, M.removeLoops_isRestriction.subset⟩ = M :=
  M.removeLoops_extendByLoops

-- Merely having a containment proof does not make an ambient set the typed operand.
/--
error: Application type mismatch: The argument
  X
has type
  Set α
but is expected to have type
  ↑(Iic M.E)
in the application
  M ↾ X
-/
#guard_msgs in
example (X : Set α) (_hX : X ⊆ M.E) := M ↾ X

/--
error: Application type mismatch: The argument
  X
has type
  Set α
but is expected to have type
  ↑(Iic M.E)
in the application
  M.restrictIndepMatroid X
-/
#guard_msgs in
example (X : Set α) := M.restrictIndepMatroid X

/--
error: Application type mismatch: The argument
  X
has type
  Set α
but is expected to have type
  ↑(Iic M.E)
in the application
  M.restrictSubtype X
-/
#guard_msgs in
example (X : Set α) := M.restrictSubtype X

end

/--
error: unsolved goals
⊢ False
-/
#guard_msgs in
example := emptyOn ℕ ↾ ⟨{0}, by simp⟩

/--
error: unsolved goals
⊢ False
-/
#guard_msgs in
example := (freeOn ({0} : Set ℕ)).extendByLoops ⟨∅, by simp⟩

-- The same singleton is a valid extension by a loop.
private def added := (emptyOn ℕ).extendByLoops ⟨{0}, empty_subset _⟩

example : added.E = {0} := rfl

example : added.IsLoop 0 ∧ ¬ added ≤r emptyOn ℕ := by
  constructor
  · exact extendByLoops_isLoop_iff.mpr (.inr ⟨rfl, notMem_empty _⟩)
  · intro h
    exact notMem_empty 0 (h.subset (show 0 ∈ added.E from rfl))

example : added = loopyOn {0} := rfl

example : added.removeLoops = emptyOn ℕ := by
  rw [added, extendByLoops_removeLoops, ← ground_eq_empty_iff]
  exact subset_empty_iff.mp (emptyOn ℕ).removeLoops_isRestriction.subset

-- A pullback on an explicit ambient ground also keeps the extra element as a loop.
example : ((freeOn ({0} : Set ℕ)).comapOn {0, 1} id).IsLoop 1 := by
  rw [← singleton_dep, dep_iff, comapOn_indep_iff, comapOn_ground_eq]
  simp

-- The labels 0 and 1 are parallel nonloops. The label 2 is a loop, and 3 is outside.
private def collapse (i : ℕ) : ℕ := if i = 1 then 0 else i

private def sample := (uniqueBaseOn ({0} : Set ℕ) {0, 2}).comap collapse

private lemma ground : sample.E = {0, 1, 2} := by
  ext i
  by_cases hi : i = 1 <;> simp [sample, collapse, hi]

private lemma grounded : ({0} : Set ℕ) ⊆ sample.E := by rw [ground]; simp

private lemma span : (sample.closure ⟨{0}, grounded⟩).val = sample.E := by
  unfold sample
  rw [comap_closure_eq, uniqueBaseOn_closure_eq]
  ext i
  by_cases hi : i = 1 <;> simp [collapse, hi, or_comm]

private lemma loops : (sample.closure ⊥).val = {2} := by
  change (sample.closure ⟨∅, empty_subset _⟩).val = {2}
  unfold sample
  rw [comap_closure_eq, uniqueBaseOn_closure_eq]
  ext i
  by_cases hi : i = 1 <;> simp [collapse, hi]

private def kept : Iic sample.E := ⟨{0, 2}, by
  change ({0, 2} : Set ℕ) ⊆ sample.E
  rw [ground]
  simp⟩

private def minor := (sample ↾ kept).val

example : sample.IsNonloop 0 ∧ sample.IsNonloop 1 ∧ ¬ sample.Indep {0, 1} := by
  refine ⟨by simp [sample, collapse], by simp [sample, collapse], fun h ↦ ?_⟩
  have hinj := (comap_indep_iff.mp h).2
  have h01 : (0 : ℕ) = 1 := hinj (by simp) (by simp) rfl
  exact zero_ne_one h01

example : minor.E = {0, 2} := rfl

example : minor <m sample := by
  obtain ⟨D, _, hd⟩ := (sample ↾ kept).property.exists_eq_delete
  refine isStrictMinor_iff_isMinor_ne.mpr ⟨⟨∅, D, by rw [contract_empty]; exact hd⟩, ?_⟩
  intro heq
  have : 1 ∈ minor.E := heq.symm ▸ (show 1 ∈ sample.E by rw [ground]; simp)
  exact (by simp : (1 : ℕ) ∉ ({0, 2} : Set ℕ)) this

example : sample ＼ {3} = sample := deleteElem_eq_self (by rw [ground]; simp)

example : minor.IsLoop 2 ∧ minor.IsCircuit {2} ∧ ¬ minor.IsLoop 1 := by
  have h : sample.IsLoop 2 := by change 2 ∈ (sample.closure ⊥).val; rw [loops]; simp
  have h' : minor.IsLoop 2 := restrict_isLoop_iff.mpr ⟨by simp [kept], h⟩
  exact ⟨h', h'.isCircuit, fun h₁ ↦ (by simp : (1 : ℕ) ∉ ({0, 2} : Set ℕ)) h₁.mem_ground⟩

private lemma outside : ({1} : Set ℕ) ∩ kept.val = ∅ := by
  exact disjoint_iff_inter_eq_empty.mp (by simp [kept])

example : sample.eRk {1} = 1 := IsNonloop.eRk_eq (by simp [sample, collapse])

example : minor.eRk {0, 1} = 1 := by
  have he : ({0, 1} : Set ℕ) ∩ kept.val = {0} := by
    ext i
    simp only [kept, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    grind
  rw [minor, restrict_eRk_eq', he, eRk_singleton_eq_one_iff]
  simp [sample, collapse]

example : minor.eRk {1} = 0 := by rw [minor, restrict_eRk_eq', outside, eRk_empty]

example : minor.cRk {1} = 0 := by
  rw [minor, cRk_restrict, outside, ← sample.empty_indep.cRk_eq_cardinalMk]
  simp

example : minor.IsRkFinite univ := by
  rw [minor, isRkFinite_restrict_iff, univ_inter]
  exact sample.isRkFinite_of_finite (by simp [kept])

example : (minor.closure ⟨{0}, by change ({0} : Set ℕ) ⊆ {0, 2}; simp⟩).val = {0, 2} := by
  unfold minor
  rw [restrict_closure_eq, span, inter_eq_self_of_subset_right kept.property]
  rfl

example : ¬ sample.IsFlat {0} := by
  intro h
  have hEq := h.closure
  rw [span, ground] at hEq
  exact (by simp : (1 : ℕ) ∉ ({0} : Set ℕ)) (hEq ▸ (by simp : (1 : ℕ) ∈ ({0, 1, 2} : Set ℕ)))

example : sample.IsFlat {2} := loops ▸ isFlat_closure (M := sample) ⊥

example : (minor.closure ⟨{1} ∩ minor.E, inter_subset_right⟩).val = {2} := by
  have h : (⟨{1} ∩ minor.E, inter_subset_right⟩ : Iic minor.E) = ⊥ := Subtype.ext outside
  rw [h]
  unfold minor
  rw [restrict_closure_eq]
  change (sample.closure ⊥).val ∩ kept.val = _
  rw [loops]
  exact inter_eq_self_of_subset_left (by simp [kept])

-- Contracting 0 turns its parallel partner into a loop. The ambient label 3 is irrelevant.
example : (sample ／ {0, 3}) ≤m sample ∧ ¬ (sample ／ {0, 3}) ≤r sample := by
  refine ⟨⟨{0, 3}, ∅, by rw [delete_empty]⟩, fun hr ↦ ?_⟩
  have h : (sample ／ {0, 3}).IsLoop 1 := by
    rw [isLoop_iff, contract_loops_eq]
    exact ⟨sample.closure_subset_closure (X := ⟨{0}, grounded⟩)
      (Y := ⟨{0, 3} ∩ sample.E, inter_subset_right⟩) (subset_inter (by simp) grounded)
      (by rw [span, ground]; simp), by simp⟩
  exact (show sample.IsNonloop 1 by simp [sample, collapse]).not_isLoop (hr.isLoop_iff.mp h).2

private def survivor : Iic (sample ／ {0, 3}).E := ⟨{1}, by
  change ({1} : Set ℕ) ⊆ (sample ／ {0, 3}).E
  rw [contract_ground, ground]
  simp⟩

private def parallelPair : Iic sample.E := ⟨{0, 1}, by
  change ({0, 1} : Set ℕ) ⊆ sample.E
  rw [ground]
  simp⟩

example : ((sample ／ {0, 3}) ↾ survivor).val =
    (sample ↾ parallelPair).val ／ {0, 3} := by
  refine (sample.contract_restrict_eq_restrict_contract (C := {0, 3}) survivor).trans ?_
  apply congrArg (fun T : Iic sample.E ↦ (sample ↾ T).val ／ {0, 3})
  apply Subtype.ext
  change ({1} : Set ℕ) ∪ ({0, 3} ∩ sample.E) = {0, 1}
  rw [ground]
  ext i
  simp only [mem_union, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
  grind

-- In the reverse direction only the contracted elements of the parent must be retained.
example : ¬ ({0, 3} : Set ℕ) ⊆ parallelPair.val ∧
    (sample ↾ parallelPair).val ／ {0, 3} = ((sample ／ {0, 3}) ↾ survivor).val := by
  refine ⟨fun h ↦ (show 3 ∉ parallelPair.val by simp [parallelPair]) (h (by simp)), ?_⟩
  have hCR : ({0, 3} : Set ℕ) ∩ sample.E ⊆ parallelPair.val := by
    change ({0, 3} : Set ℕ) ∩ sample.E ⊆ {0, 1}
    rw [ground]
    intro i
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    grind
  refine (sample.restrict_contract_eq_contract_restrict parallelPair hCR).trans ?_
  apply congrArg (fun T : Iic (sample ／ {0, 3}).E ↦ ((sample ／ {0, 3}) ↾ T).val)
  apply Subtype.ext
  change ({0, 1} : Set ℕ) \ {0, 3} = {1}
  ext i
  simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
  grind

-- Equality of infinite extended ranks cannot detect closure.
example (X : Set ℕ) (hX : X.Infinite) (e : ℕ) (he : e ∉ X) :
    let N := (freeOn (univ : Set ℕ) ↾ ⟨insert e X, subset_univ _⟩).val
    N.eRk X = N.eRk (insert e X) ∧ e ∉ (N.closure ⟨X, subset_insert e X⟩).val := by
  dsimp only
  constructor
  · rw [freeOn_restrict, eRk_freeOn (subset_insert e X), eRk_freeOn Subset.rfl, hX.encard_eq,
      (hX.mono (subset_insert e X)).encard_eq]
  · rw [restrict_closure_eq, freeOn_closure_eq]
    exact fun h ↦ he h.1

end MatroidRestriction
