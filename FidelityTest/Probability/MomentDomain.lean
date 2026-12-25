/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Probability.Moments.Basic

/-! The zeroth central moment needs no center, even for a nonintegrable random variable. -/

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [SigmaAlgebra Ω] {μ : Measure Ω} {X : Ω → ℝ}

example [IsProbabilityMeasure μ] (h : ¬Integrable X μ) :
    centralMoment X 0 μ (show IsFiniteMeasure μ from inferInstance) = 1 ∧
      ∀ n : ℕ, ¬CentralMomentExists X (n + 1) μ := by
  refine ⟨by simp, fun n hn ↦ ?_⟩
  exact h hn.choose

example [IsProbabilityMeasure μ] (h : Integrable X μ) :
    centralMoment X 1 μ (.one h) = 0 := centralMoment_one h

example (h : ¬IsFiniteMeasure μ) : ¬CentralMomentExists X 0 μ := h

/-- error: unsolved goals
Ω : Type u_1
inst✝ : SigmaAlgebra Ω
μ : Measure Ω
X : Ω → ℝ
⊢ Integrable (X ^ 2) μ
-/
#guard_msgs in
noncomputable example : ℝ := by
  refine moment X 2 μ ?_

/-- error: unsolved goals
Ω : Type u_1
inst✝ : SigmaAlgebra Ω
μ : Measure Ω
X : Ω → ℝ
⊢ CentralMomentExists X 2 μ
-/
#guard_msgs in
noncomputable example : ℝ := by
  refine centralMoment X 2 μ ?_
