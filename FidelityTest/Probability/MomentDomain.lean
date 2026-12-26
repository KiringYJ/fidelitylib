/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Probability.Moments.Tilted

/-! Exact parameter domains for moments and their generating functions. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section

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

-- Infinite second moment permits the extended variance but rules out the real one.
example [IsFiniteMeasure μ] (hX : Integrable X μ) (h₂ : ¬MemLp X 2 μ) :
    evariance X μ hX = ∞ ∧ ¬VarianceExists X μ :=
  ⟨evariance_eq_top hX h₂, fun h ↦ h₂ h.memLp⟩

-- A vanishing factor requires no second moment on the other side.
example (hX : Integrable X μ) :
    covariance 0 X μ (.zero_left hX) = 0 :=
  covariance_zero_left hX

example (hX : Integrable X μ) (hY : ¬Integrable (fun ω ↦ X ω ^ 2) μ)
    [IsProbabilityMeasure μ] :
    ¬VarianceExists X μ ∧ CovarianceExists 0 X μ :=
  ⟨fun h ↦ hY h.memLp.integrable_sq, .zero_left hX⟩

example (t : ℝ) (h : Integrable (fun ω ↦ Real.exp (t * X ω)) μ) :
    mgf X μ t h = ∫ ω, Real.exp (t * X ω) ∂μ :=
  rfl

/-- error: unsolved goals
Ω : Type u_1
inst✝ : SigmaAlgebra Ω
μ : Measure Ω
X : Ω → ℝ
⊢ VarianceExists X μ
-/
#guard_msgs in
noncomputable example : ℝ := by
  refine variance X μ ?_

/-- error: unsolved goals
Ω : Type u_1
inst✝ : SigmaAlgebra Ω
μ : Measure Ω
X : Ω → ℝ
⊢ CovarianceExists X X μ
-/
#guard_msgs in
noncomputable example : ℝ := by
  refine covariance X X μ ?_

-- The zero measure has an integrable exponential but cannot be normalized.
example : ¬ExponentialTiltExists X (0 : Measure Ω) :=
  fun h ↦ h.ne_zero rfl

example [IsProbabilityMeasure μ] : μ.tilted 0 (.const μ 0) = μ := tilted_zero μ

example (h : ¬IsFiniteMeasure μ) : ¬ExponentialTiltExists (fun _ ↦ 0) μ := by
  intro ht
  exact h ((integrable_const_iff_isFiniteMeasure (Real.exp_pos 0).ne').mp ht.integrable)

/-- error: unsolved goals
Ω : Type u_1
inst✝ : SigmaAlgebra Ω
μ : Measure Ω
X : Ω → ℝ
⊢ ExponentialTiltExists X μ
-/
#guard_msgs in
noncomputable example : Measure Ω := by
  refine μ.tilted X ?_

end

open scoped RealInnerProductSpace

-- The norm of a character is one, so evaluation requires a finite measure.
example (ν : Measure ℝ) (h : ¬IsFiniteMeasure ν) (t : ℝ) :
    ¬Integrable (fun x ↦ Complex.exp (⟪x, t⟫ * Complex.I)) ν := by
  intro ht
  apply h
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero (α := ℝ))).mp
  simpa [Complex.norm_exp] using ht.norm

example (ν : Measure ℝ) [IsFiniteMeasure ν] (t : ℝ) :
    charFun ν t = integral ν (fun x ↦ Complex.exp (⟪x, t⟫ * Complex.I))
      (integrable_innerProbChar t).bochnerIntegralExists :=
  rfl

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: expected an integrable character
ν : Measure ℝ
t : ℝ
⊢ Integrable (fun x => Complex.exp (↑⟪x, t⟫ * Complex.I)) ν
-/
#guard_msgs in
noncomputable example (ν : Measure ℝ) (t : ℝ) : ℂ := charFun ν t
