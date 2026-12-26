/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Bochner.CheckedBasic
import Mathlib.MeasureTheory.Integral.IntervalAverage
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! # Normalization and the domains of integral averages -/

open MeasureTheory Set
open scoped ENNReal Interval

noncomputable section

section
variable {α : Type*} {m : SigmaAlgebra α} {μ : Measure α} (f : α → ℝ≥0∞)

example (h : LAverageExists μ) : (⨍⁻ x, f x ∂μ) = laverage μ f h := rfl

example (s : Set α) (hs : μ s ≠ 0) (ht : μ s ≠ ∞) :
    (⨍⁻ x in s, f x ∂μ) = laverage (μ.restrict s) f (.restrict hs ht) := rfl

example [IsProbabilityMeasure μ] : (⨍⁻ x, f x ∂μ) = ∫⁻ x, f x ∂μ :=
  laverage_eq_lintegral μ f

example [IsProbabilityMeasure μ] : (⨍⁻ _, (∞ : ℝ≥0∞) ∂μ) = ∞ := by
  rw [laverage_eq_lintegral, lintegral_const, measure_univ, mul_one]

example (h : LAverageExists μ) (hf : ∫⁻ x, f x ∂μ = ∞) : (⨍⁻ x, f x ∂μ) = ∞ := by
  rw [laverage_eq_iff μ f h, hf, ENNReal.mul_top h.mass_ne_zero]

example [MeasurableSingletonClass α] (a : α) : (⨍⁻ x, f x ∂Measure.dirac a) = f a := by
  rw [laverage_eq_lintegral, lintegral_dirac]

example [MeasurableSingletonClass α] (a : α) (g : α → ℝ) :
    ∃ h : AverageExists g (Measure.dirac a), average (Measure.dirac a) g h = g a := by
  have h : AverageExists g (Measure.dirac a) := .of_finite (NeZero.ne _)
    ((hasBochnerIntegral_const (μ := Measure.dirac a) (g a)).congr
      (ae_eq_dirac g).symm).bochnerIntegralExists
  exact ⟨h, (average_eq_integral _ _ h).trans (integral_dirac g a)⟩

example : ¬LAverageExists (0 : Measure α) := fun h ↦ h.mass_ne_zero (by simp)

example (hμ : μ univ = ∞) : ¬LAverageExists μ := fun h ↦ h.mass_ne_top hμ

example (s : Set α) (hs : μ s = 0) : ¬LAverageExists (μ.restrict s) :=
  fun h ↦ h.mass_ne_zero (by rwa [Measure.restrict_apply_univ])

example (s : Set α) (hs : μ s = ∞) : ¬LAverageExists (μ.restrict s) :=
  fun h ↦ h.mass_ne_top (by rwa [Measure.restrict_apply_univ])

end

/--
error: could not synthesize default value for parameter '_h' using tactics
---
error: expected positive finite mass
⊢ LAverageExists 0
-/
#guard_msgs in
example : ℝ≥0∞ := ⨍⁻ _, (0 : ℝ≥0∞) ∂(0 : Measure ℝ)

/--
error: could not synthesize default value for parameter '_h' using tactics
---
error: expected positive finite mass
⊢ LAverageExists volume
-/
#guard_msgs in
example : ℝ≥0∞ := laverage (volume : Measure ℝ) (fun _ ↦ 1)

-- Distinct endpoints give no mass guarantee for a measure concentrated outside the interval.
example : ¬LAverageExists ((Measure.dirac (0 : ℝ)).restrict (Ι 0 1)) := by
  intro h
  apply h.mass_ne_zero
  simp

example (g : ℝ → ℝ) (h : AverageExists g (volume.restrict (Ι 1 0))) :
    average (volume.restrict (Ι 1 0)) g h =
      average (volume.restrict (Ι 0 1)) g (by rwa [uIoc_comm]) :=
  interval_average_symm g 1 0 h

-- The mass of (0, 1) is one, yet the integral of the reciprocal diverges.
example : ¬AverageExists (fun x : ℝ ↦ x ^ (-1 : ℝ)) (volume.restrict (Ioo 0 1)) := by
  intro h
  exact (lt_irrefl (-1 : ℝ))
    ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp h.integralExists.integrable)

section FixedLebesgue

local instance zeroAverageVolume : MeasureSpace ℝ := { volume := 0 }

example (g : ℝ → ℝ) (a b : ℝ)
    (h : AverageExists g ((@MeasureTheory.volume ℝ Real.measureSpace).restrict (Ι a b))) :
    (⨍ x in a..b, g x) =
      average ((@MeasureTheory.volume ℝ Real.measureSpace).restrict (Ι a b)) g h := rfl

example : ¬LAverageExists (volume : Measure ℝ) := fun h ↦ h.mass_ne_zero (by
  change (0 : Measure ℝ) univ = 0
  simp)

end FixedLebesgue
