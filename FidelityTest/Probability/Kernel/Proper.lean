/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.Probability.Kernel.Proper

open MeasureTheory ProbabilityTheory Set

example {X Y : Type*} {𝓑 𝓧 : SigmaAlgebra X} [SigmaAlgebra Y] [MeasurableSingletonClass Y]
    {π : Kernel[𝓑, 𝓧] X X} (hπ : π.IsProper) (hle : 𝓑 ≤ 𝓧)
    {g : X → Y} (hg : Measurable[𝓑] g) (x₀ : X) :
    ∀ᵐ x ∂π x₀, g x = g x₀ :=
  hπ.ae_eq_const hle hg x₀

-- Each row has mass two.
example (x₀ : Bool) : ∀ᵐ x ∂((2 : ℕ) • Kernel.id : Kernel Bool Bool) x₀, x = x₀ := by
  have hp : Kernel.IsProper ((2 : ℕ) • Kernel.id : Kernel Bool Bool) := by
    apply Kernel.IsProper.of_inter_eq_indicator_mul le_rfl
    intro A _ B _ x
    by_cases h : x ∈ B
    · simp [two_smul, Kernel.id_apply, Measure.dirac_apply, indicator, h]
      split_ifs <;> grind
    · simp [two_smul, Kernel.id_apply, Measure.dirac_apply, indicator, h]
  exact hp.ae_eq_const le_rfl measurable_id x₀

-- A constant row concentrated on the opposite fiber violates properness.
example : ¬ (Kernel.const Bool (Measure.dirac true)).IsProper := by
  intro hp
  have h : ∀ᵐ x ∂Measure.dirac true, x = false := hp.ae_eq_const le_rfl measurable_id false
  simp at h
