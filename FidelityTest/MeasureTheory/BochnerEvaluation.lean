/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.MeasureTheory.Integral.Bochner.Evaluation

/-! Tests for the target-valued Bochner integral. -/

open MeasureTheory

variable {α E : Type*} [SigmaAlgebra α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure α} {f : α → E}

example (h : BochnerIntegralExists f μ) : (∫ x, f x ∂μ) = integral μ f h := rfl

example (v : E) (h : HasBochnerIntegral f v μ) : (∫ x, f x ∂μ) = v := h.integral_eq

example [CompleteSpace E] (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = L1.integral (hf.toL1 f) := integral_eq f hf

example {s : Set α} (h : BochnerIntegralExists f (μ.restrict s)) :
    (∫ x in s, f x ∂μ) = integral (μ.restrict s) f h := rfl

example [IsProbabilityMeasure μ] (x : E) : (∫ _ : α, x ∂μ) = x := by
  simp

example (s : SimpleFunc α E) (hs : Integrable s μ) :
    (∫ x, s x ∂μ) = s.integral μ hs := (s.hasBochnerIntegral hs).integral_eq

/-- error: expected a proof of BochnerIntegralExists for this function and measure -/
#guard_msgs (substring := true) in
noncomputable example (hf : Integrable f μ) : E := ∫ x, f x ∂μ

/-- error: expected a proof of BochnerIntegralExists for this function and measure -/
#guard_msgs (substring := true) in
noncomputable example (s : Set α) (h : BochnerIntegralExists f μ) : E := ∫ x in s, f x ∂μ

/-- error: expected a proof of BochnerIntegralExists for this function and measure -/
#guard_msgs (substring := true) in
noncomputable example [CompleteSpace E] : E := integral μ f

section MeasureOverride

variable {β : Type*} [MeasureSpace β] (g : β → E)

example (hg : BochnerIntegralExists g volume) :
    (∫ x, g x) = integral volume g hg := rfl

example : (∫ x, g x ∂(0 : Measure β)) = 0 :=
  (hasBochnerIntegral_zero_measure g).integral_eq

/-- error: expected a proof of BochnerIntegralExists for this function and measure -/
#guard_msgs (substring := true) in
noncomputable example (ν : Measure β) (hg : BochnerIntegralExists g volume) : E := ∫ x, g x ∂ν

/-- error: expected a proof of BochnerIntegralExists for this function and measure -/
#guard_msgs (substring := true) in
noncomputable example (ν : Measure β) (hg : BochnerIntegralExists g ν) : E := ∫ x, g x

end MeasureOverride
