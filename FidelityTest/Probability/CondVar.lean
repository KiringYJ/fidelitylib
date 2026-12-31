/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.CondVar

/-! # Conditional variance under scaling -/

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} {m₀ m : SigmaAlgebra Ω} {μ : Measure[m₀] Ω} {X : Ω → ℝ}

example (h : HasCondVar m μ X) : condVar m μ (-X) h.neg = condVar m μ X h :=
  condVar_neg h

example (h : HasCondVar m μ X) :
    condVar m μ ((-2 : ℝ) • X) (h.smul (-2)) = (4 : ℝ) • condVar m μ X h := by
  rw [condVar_smul (-2) h]
  norm_num

example (h : HasCondVar m μ X) :
    condVar m μ ((0 : ℝ) • X) (h.smul 0) = 0 := by
  rw [condVar_smul 0 h, zero_pow (by decide : 2 ≠ 0), zero_smul]

-- Counting measure on ℕ has a non-σ-finite trim to the trivial σ-algebra.
example : ¬ SigmaFinite ((Measure.count : Measure ℕ).trim bot_le) := by
  rw [sigmaFinite_trim_bot_iff]
  intro h
  exact h.measure_univ_lt_top.ne (Measure.count_apply_infinite Set.infinite_univ)

example (c : ℝ) : HasCondVar ⊥ Measure.count (c • (0 : ℕ → ℝ)) := by
  have h : HasCondVar ⊥ Measure.count (0 : ℕ → ℝ) :=
    .of_isCondVar bot_le (integrable_zero _ _ _) MemLp.zero
      (isCondVar_zero_of_aestronglyMeasurable aestronglyMeasurable_zero)
  exact h.smul c
