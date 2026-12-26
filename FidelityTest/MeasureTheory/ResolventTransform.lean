/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.MeasureTheory.Measure.ResolventTransform

/-! The target-valued domain of the resolvent transform checks the integral as well as the pole. -/

open MeasureTheory Filter spectrum
open scoped ENNReal

variable {𝕜 A : Type*} [NormedField 𝕜] [SigmaAlgebra 𝕜] [NormedRing A]
  [NormedAlgebra 𝕜 A] [NormedAlgebra ℝ A]

example (a : A) : HasResolventTransform (0 : Measure 𝕜) a 0 :=
  hasResolventTransform_zero_measure a

example [MeasurableSingletonClass 𝕜] (x : 𝕜) (a : A) (hx : x ∈ resolventSet 𝕜 a) :
    resolventTransform (.dirac x) ⟨a, (hasResolventTransform_dirac x a hx).mem_domain⟩ =
      resolvent a ⟨x, hx⟩ :=
  resolventTransform_dirac x a hx

example :
    resolventSet ℝ (0 : ℝ) ∈ ae (∞ • Measure.dirac (1 : ℝ)) ∧
      (0 : ℝ) ∉ resolventTransformDomain (∞ • Measure.dirac (1 : ℝ)) := by
  have hx : (1 : ℝ) ∈ resolventSet ℝ (0 : ℝ) := by
    change IsUnit ((1 : ℝ) - 0)
    simp
  constructor
  · simpa [ae_dirac_eq] using hx
  · rintro ⟨v, hv⟩
    have hi := hv.2.integrable
    rw [Measure.comap_smul] at hi
    have hz := integrable_top_smul_measure_iff.mp hi
    have he := (hasResolventTransform_dirac _ _ hx).2.unique
      (HasBochnerIntegral.zero.congr hz.symm)
    change IsUnit ((1 : ℝ) - 0) at hx
    change Checked.inv ((1 : ℝ) - 0) hx = 0 at he
    simp at he
