/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Probability.Moments.ComplexMGF

/-! Exact parameter domains for moments and their generating functions. -/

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

example (t : ℝ) : mgf X (0 : Measure Ω) t integrable_zero_measure = 0 :=
  mgf_zero_measure

example (t : ℝ) : ¬0 < mgf X (0 : Measure Ω) t integrable_zero_measure := by
  simp

example [IsProbabilityMeasure μ] : cgf X μ 0 (integrable_exp_mul_zero X)
    (mgf_pos (integrable_exp_mul_zero X)) = 0 := cgf_zero

example (h : ¬IsFiniteMeasure μ) :
    ¬Integrable (fun ω ↦ Real.exp (0 * X ω)) μ := by
  simpa [integrable_const_iff] using h

/-- error: unsolved goals
Ω : Type u_1
inst✝ : SigmaAlgebra Ω
μ : Measure Ω
X : Ω → ℝ
⊢ Integrable (fun ω => Real.exp (1 * X ω)) μ
-/
#guard_msgs in
noncomputable example : ℝ := by
  refine mgf X μ 1 ?_

/-- error: unsolved goals
Ω : Type u_1
inst✝ : SigmaAlgebra Ω
μ : Measure Ω
X : Ω → ℝ
⊢ 0 < mgf X 0 0 ⋯
-/
#guard_msgs in
noncomputable example : ℝ := by
  refine cgf X (0 : Measure Ω) 0 integrable_zero_measure ?_

example (z : ℂ) : complexMGF X (0 : Measure Ω) z integrable_zero_measure = 0 := by
  rw [complexMGF_eq_integral, integral_zero_measure]

example (h : ¬IsFiniteMeasure μ) :
    ¬Integrable (fun ω ↦ Complex.exp (0 * (X ω : ℂ))) μ := by
  simpa [integrable_const_iff] using h

/-- error: unsolved goals
Ω : Type u_1
inst✝ : SigmaAlgebra Ω
μ : Measure Ω
X : Ω → ℝ
z : ℂ
⊢ Integrable (fun ω => Complex.exp (z * ↑(X ω))) μ
-/
#guard_msgs in
noncomputable example (z : ℂ) : ℂ := by
  refine complexMGF X μ z ?_
