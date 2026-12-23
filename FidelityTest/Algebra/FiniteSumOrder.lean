/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Algebra.BigOperators.Finprod.Defs
import Mathlib.Algebra.Group.Int.Defs

/-!
# Order of iterated finite sums

The diagonal of this matrix is 1 and its superdiagonal is −1. Every row cancels, but
the first column has no negative entry. Both iterations exist and give different sums.
-/

open Function

private def entry (i j : ℕ) : ℤ := if j = i then 1 else if j = i + 1 then -1 else 0

example : (∀ i, HasFinSum (entry i) 0) ∧ HasFinSum (fun _ : ℕ ↦ (0 : ℤ)) 0 := by
  refine ⟨fun i ↦ ⟨{i, i + 1}, ?_, ?_⟩, ∅, by simp, by simp⟩
  · intro j hj
    by_contra h
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact hj (by simp [entry, h.1, h.2])
  · simp [entry]

private def columnSum (j : ℕ) : ℤ := if j = 0 then 1 else 0

example : (∀ j, HasFinSum (fun i ↦ entry i j) (columnSum j)) ∧ HasFinSum columnSum 1 := by
  refine ⟨?_, {0}, by simp [Set.subset_def, columnSum], by simp [columnSum]⟩
  rintro (_ | j)
  · exact ⟨{0}, by simp [Set.subset_def, entry], by simp [entry, columnSum]⟩
  · refine ⟨{j + 1, j}, ?_, ?_⟩
    · intro i hi
      by_contra h
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at h
      exact hi (by simp [entry, Ne.symm h.1, Ne.symm h.2])
    · simp [entry, columnSum]

example : ¬HasFiniteSupport (uncurry entry) := by
  exact Set.infinite_of_injective_forall_mem (f := fun i : ℕ ↦ (i, i))
    (fun _ _ h ↦ congrArg Prod.fst h) (fun i ↦ by simp [uncurry, entry])
