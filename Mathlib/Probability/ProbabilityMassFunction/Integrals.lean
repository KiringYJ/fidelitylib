/-
Copyright (c) 2023 Joachim Breitner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joachim Breitner
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Integrals with a measure derived from probability mass functions.

This file connects `PMF` with `integral`. The main result is that the integral (i.e. the expected
value) with regard to a measure derived from a `PMF` is a sum weighted by the `PMF`.

It also provides the expected value for specific probability mass functions.
-/

public section

namespace PMF

open MeasureTheory NNReal ENNReal TopologicalSpace

section General

variable {α : Type*} [SigmaAlgebra α] [MeasurableSingletonClass α]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasSum_integral (p : PMF α) (f : α → E) (hf : BochnerIntegralExists f p.toMeasure) :
    HasSum (fun a ↦ (p a).toReal • f a) (∫ a, f a ∂(p.toMeasure)) := by
  have hs : (fun a ↦ (p a).toReal • f a).support ⊆ support p :=
    (Function.support_smul_subset_left _ _).trans fun x h₁ h₂ ↦ h₁ (by simp [h₂])
  apply (hasSum_subtype_iff_of_support_subset hs).mp
  have hi : HasBochnerIntegral f (integral p.toMeasure f hf) (p.toMeasure.restrict p.support) := by
    rw [restrict_toMeasure_support]
    exact hasBochnerIntegral_integral hf
  have h := (hasBochnerIntegral_countable_iff p.support_countable hi.integrable).mp hi
  refine h.congr_fun fun x ↦ ?_
  rw [measureReal_def, PMF.toMeasure_apply_singleton p x (MeasurableSet.singleton _)]
  rfl

theorem integral_eq_tsum (p : PMF α) (f : α → E) (hf : BochnerIntegralExists f p.toMeasure) :
    ∫ a, f a ∂(p.toMeasure) = tsum _ _ (p.hasSum_integral f hf).hasUniqueSum :=
  (p.hasSum_integral f hf).tsum_eq.symm

theorem integral_eq_sum [Fintype α] (p : PMF α) (f : α → E) :
    integral p.toMeasure f
      (HasBochnerIntegral.fintype (Integrable.of_finite ..)).bochnerIntegralExists =
      ∑ a, (p a).toReal • f a := by
  rw [integral_fintype (Integrable.of_finite ..)]
  congr with x
  rw [measureReal_def]
  congr 2
  exact PMF.toMeasure_apply_singleton p x (MeasurableSet.singleton _)

end General

@[deprecated ProbabilityTheory.integral_bernoulliMeasure (since := "2026-04-07")]
theorem bernoulli_expectation {p : ℝ≥0} (h : p ≤ 1) :
    integral (bernoulli p h).toMeasure (fun b ↦ cond b (1 : ℝ) 0)
      (Integrable.of_finite ..).bochnerIntegralExists = p.toReal := by
  simp [integral_eq_sum, bernoulli_apply]

end PMF
