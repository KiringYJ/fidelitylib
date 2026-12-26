/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.MeasureTheory.Integral.IntervalAverage

/-!
# Domain checks for Bochner averages
-/

open MeasureTheory Set
open scoped ENNReal Interval

noncomputable section

section

variable {α E : Type*} {m : SigmaAlgebra α} {μ : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {f : α → E}

example (hf : AverageExists f μ) : (⨍ x, f x ∂μ) = average μ f hf := rfl

example [IsProbabilityMeasure μ] (x : E) : ⨍ _, x ∂μ = x := average_const _ _

example [IsProbabilityMeasure μ] (hf : BochnerIntegralExists f μ) :
    (⨍ x, f x ∂μ) = ∫ x, f x ∂μ := average_eq_integral μ f

example [IsFiniteMeasure μ] [NeZero μ] (hf : BochnerIntegralExists f μ) :
    μ.real univ • (⨍ x, f x ∂μ) = ∫ x, f x ∂μ :=
  measure_smul_average (.of_finite (NeZero.ne _) hf)

example (s : Set α) (hs : μ s ≠ 0) (ht : μ s ≠ ∞)
    (hf : BochnerIntegralExists f (μ.restrict s)) :
    (⨍ x in s, f x ∂μ) = average (μ.restrict s) f (.restrict hs ht hf) := rfl

example : ¬AverageExists f (0 : Measure α) := fun h ↦ h.mass_ne_zero (by simp)

example (hμ : μ univ = ∞) : ¬AverageExists f μ := fun h ↦ h.mass_ne_top hμ

example (s : Set α) (hs : μ s = 0) : ¬AverageExists f (μ.restrict s) :=
  fun h ↦ h.mass_ne_zero (by rwa [Measure.restrict_apply_univ])

example (hf : ¬BochnerIntegralExists f μ) : ¬AverageExists f μ := fun h ↦ hf h.integralExists

example (g : ℝ → E) (a : ℝ) : ¬AverageExists g (volume.restrict (Ι a a)) :=
  fun h ↦ (averageExists_interval_iff.mp h).1 rfl

example (a b : ℝ) (hab : a ≠ b) (g : ℝ → E) (hg : IntervalIntegralExists g volume a b) :
    (⨍ x in a..b, g x) = (b - a)⁻¹ • ∫ x in a..b, g x :=
  interval_average_eq g a b hab hg

end

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: expected positive finite mass and a target-valued Bochner integral
⊢ AverageExists (fun x => x) 0
-/
#guard_msgs in
example : ℝ := ⨍ x, x ∂(0 : Measure ℝ)

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: expected positive finite mass and a target-valued Bochner integral
a : ℝ
⊢ AverageExists (fun x => x) (volume.restrict (Ι a a))
-/
#guard_msgs in
example (a : ℝ) : ℝ := ⨍ x in a..a, x
