/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Algebra.BigOperators.Finprod.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Nat.Defs

/-!
# Domain tests for finite sums and products

A family of functions can be pointwise finitely supported even when infinitely many
members of the family are nonzero functions.
-/

open Function

example : HasFinSum (fun _ : ℕ ↦ (0 : ℕ)) 0 :=
  ⟨∅, by simp, by simp⟩

example : HasFinProd (fun _ : ℕ ↦ (1 : ℕ)) 1 :=
  ⟨∅, by simp, by simp⟩

example (a : ℕ) : ¬HasFinSum (fun _ : ℕ ↦ (1 : ℕ)) a := by
  intro ha
  exact Set.infinite_univ (α := ℕ)
    (ha.hasFiniteSupport.subset fun _ _ ↦ one_ne_zero)

example (a : ℕ) : ¬HasFinProd (fun _ : ℕ ↦ (0 : ℕ)) a := by
  intro ha
  exact Set.infinite_univ (α := ℕ)
    (ha.hasFiniteMulSupport.subset fun _ _ ↦ zero_ne_one)

private def delta (i x : ℕ) : ℕ := if i = x then 1 else 0

example (x : ℕ) : HasFinSum (fun i ↦ delta i x) 1 :=
  ⟨{x}, by simp [Set.subset_def, delta], by simp [delta]⟩

example (g : ℕ → ℕ) : ¬HasFinSum delta g := by
  intro h
  apply Set.infinite_univ (α := ℕ)
  refine h.hasFiniteSupport.subset fun i _ hi ↦ ?_
  simpa [delta] using congrFun hi i

example {ι : Type*} {f : ι → ℕ} {a : ℕ} (h : HasFinSum f a) :
    HasFinSum (fun i ↦ (0 : ℕ →+ ℕ) (f i)) 0 :=
  h.map (0 : ℕ →+ ℕ)
