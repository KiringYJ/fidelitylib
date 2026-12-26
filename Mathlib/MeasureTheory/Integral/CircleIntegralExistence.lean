/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Integral.CircleAverage

/-!
# Criteria for evaluating circle integrals and averages in complete targets

For arbitrary normed spaces use the specifying relations in `CircleIntegral` and
`CircleAverage`. In a complete space the weighted and unweighted integrability criteria
recover the usual formulas. An integrand on a subset still uses only its actual angles.
-/

@[expose] public section

open Metric Set
open scoped Real

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {c : ℂ} {R : ℝ}

section Integral

variable [NormedSpace ℂ E] {f : ℂ → E} {s : Set ℂ} {g : s → E}

theorem _root_.CircleIntegrable.hasCircleIntegral (hf : CircleIntegrable f c R) :
    HasCircleIntegral f (circleIntegral f c R) c R :=
  hf.circleIntegralExists.hasCircleIntegral

theorem circleIntegralExists_iff_circleIntegrable :
    CircleIntegralExists f c R ↔ CircleIntegrable f c R :=
  ⟨fun h ↦ h.choose_spec.circleIntegrable, CircleIntegrable.circleIntegralExists⟩

theorem circleIntegralOnExists_iff_integrable :
    CircleIntegralOnExists g c R ↔ NullMeasurableSet (circleAngles s c R) volume ∧
      Integrable (fun θ : circleAngles s c R ↦
        deriv (circleMap c R) θ.val • g ⟨circleMap c R θ.val, θ.2.2⟩)
          (volume.comap Subtype.val) := by
  rw [circleIntegralOnExists_iff]
  exact and_congr_right fun _ ↦ ⟨BochnerIntegralExists.integrable, Integrable.bochnerIntegralExists⟩

theorem _root_.CircleIntegrableOn.hasCircleIntegralOn (hg : CircleIntegrableOn g c R) :
    HasCircleIntegralOn g (circleIntegralOn g c R) c R :=
  hg.circleIntegralOnExists.hasCircleIntegralOn

end Integral

section Average

variable [NormedSpace ℝ E] {f : ℂ → E} {g : sphere c |R| → E}

theorem _root_.CircleIntegrable.hasCircleAverage (hf : CircleIntegrable f c R) :
    HasCircleAverage f (Real.circleAverage f c R) c R :=
  hf.circleAverageExists.hasCircleAverage

theorem circleAverageExists_iff_circleIntegrable :
    CircleAverageExists f c R ↔ CircleIntegrable f c R :=
  ⟨fun h ↦ h.choose_spec.circleIntegrable, CircleIntegrable.circleAverageExists⟩

theorem circleAverageOnExists_iff_intervalIntegrable :
    CircleAverageOnExists g ↔ IntervalIntegrable
      (fun θ ↦ g ⟨circleMap c |R| θ, circleMap_mem_sphere c (abs_nonneg R) θ⟩)
      volume 0 (2 * π) := by
  rw [circleAverageOnExists_iff]
  exact ⟨IntervalIntegralExists.intervalIntegrable, IntervalIntegrable.intervalIntegralExists⟩

end Average

end MeasureTheory
