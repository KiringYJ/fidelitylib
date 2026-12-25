/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The weighted vectors must have a sum in the original space, and the norm must be integrable. -/

open MeasureTheory
open scoped ENNReal

private theorem unitWeights : ∀ _ : ℕ, (1 : ℝ≥0∞) ≠ ∞ := fun _ ↦ ENNReal.one_ne_top

-- Finite support suffices in any real normed target.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℕ → E) (s : Finset ℕ) (hf : ∀ n ∉ s, f n = 0) :
    HasBochnerIntegral f (∑ n ∈ s, f n)
      (Measure.sum (fun n : ℕ ↦ (1 : ℝ≥0∞) • Measure.dirac n)) := by
  rw [hasBochnerIntegral_sum_dirac_iff unitWeights, integrable_sum_dirac_iff unitWeights]
  simp only [ENNReal.toReal_one, one_mul, one_smul]
  refine ⟨?_, hasSum_sum_of_ne_finset_zero hf⟩
  exact (hasSum_sum_of_ne_finset_zero (s := s) (f := fun n ↦ ‖f n‖)
    (fun n hn ↦ by rw [hf n hn, norm_zero])).summable

-- Neither condition holds for the constant one function on infinitely many unit masses.
example : ¬BochnerIntegralExists (fun _ : ℕ ↦ (1 : ℝ))
    (Measure.sum (fun n : ℕ ↦ (1 : ℝ≥0∞) • Measure.dirac n)) := by
  rw [bochnerIntegralExists_sum_dirac_iff unitWeights, integrable_sum_dirac_iff unitWeights]
  simp [summable_const_iff]
