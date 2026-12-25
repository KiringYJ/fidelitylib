/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.FiniteEvent
import Mathlib.MeasureTheory.SigmaAlgebra.Instances

/-! Tests for the finite-event domain of set functions on an infinite space. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

private def point (n : ℕ) : (Measure.count : Measure ℕ).FiniteEvent :=
  .ofSet {n} (.singleton n) (by simp)

example : (Measure.count : Measure ℕ) (point 0 ∪ point 1) = 1 + 1 := by
  have hd : Disjoint (point 0 : Set ℕ) (point 1 : Set ℕ) := by simp [point]
  refine (Measure.FiniteEvent.measure_union hd).trans ?_
  simp [point]

example (A : (Measure.count : Measure ℕ).FiniteEvent) : (A : Set ℕ) ≠ Set.univ := by
  intro h
  apply A.measure_ne_top
  rw [h]
  exact Measure.count_apply_infinite Set.infinite_univ

/--
error: unsolved goals
⊢ Measure.count Set.univ ≠ ∞
-/
#guard_msgs in
example : (Measure.count : Measure ℕ).FiniteEvent := by
  refine .ofSet Set.univ .univ ?_

-- Zero mass alone does not supply measurability in the trivial σ-algebra.
example (A : (0 : Measure[⊥] Bool).FiniteEvent) : (A : Set Bool) ≠ {true} := by
  intro h
  have hm := A.measurableSet
  rw [h] at hm
  rcases SigmaAlgebra.mem_bot_iff.mp hm with h₀ | h₁
  · exact Set.singleton_ne_empty _ h₀
  · exact Bool.false_ne_true (show false ∈ ({true} : Set Bool) by rw [h₁]; trivial)

/--
error: unsolved goals
⊢ MeasurableSet {true}
-/
#guard_msgs in
example : (0 : Measure[⊥] Bool).FiniteEvent := by
  refine .ofSet {true} ?_ (by simp)

example {α : Type*} [SigmaAlgebra α] {μ ν : Measure α}
    (h : ∀ s : Set α, MeasurableSet s → μ s ≠ ∞ → ν s ≠ ∞) (A B : μ.FiniteEvent) :
    ((A ∪ B).transport h : Set α) = (A : Set α) ∪ (B : Set α) :=
  rfl

example {α : Type*} [SigmaAlgebra α] {μ ν : Measure α} (h : μ ≤ ν) (A : ν.FiniteEvent) :
    (A.ofLE h : Set α) = (A : Set α) :=
  rfl
