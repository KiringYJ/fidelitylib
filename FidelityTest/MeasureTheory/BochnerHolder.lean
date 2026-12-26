/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.MeasureTheory.Integral.Bochner.Holder

/-! The positivity extension respects the proof already carried by the integral. -/

open MeasureTheory Filter
open scoped ENNReal

variable {α : Type*} {m : SigmaAlgebra α} {μ : Measure α}

example (f : α → ℝ) (h : BochnerIntegralExists (fun x ↦ f x ^ 2) μ) :
    0 ≤ integral μ (fun x ↦ f x ^ 2) h := by
  positivity

/--
error: expected a proof of BochnerIntegralExists for this function and measure
-/
#guard_msgs (substring := true) in
example (f : α → ℝ) : 0 ≤ ∫ x, f x ^ 2 ∂μ := by positivity

example {f : α → ℝ} (hf : Integrable f μ) (hf₀ : 0 ≤ᵐ[μ] f) {ε : ℝ} (hε : 0 < ε) :
    ε * μ.real {x | ε ≤ f x} ≤ ∫ x, f x ∂μ :=
  mul_meas_ge_le_integral_of_nonneg hf₀ hf ε (hf.measure_ge_lt_top hε).ne

example {p q : ℝ} (hpq : p.HolderConjugate q) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    BochnerIntegralExists (fun x ↦ f x * g x) μ :=
  (hf.integrable_mul_of_holderConjugate hg hpq).bochnerIntegralExists
