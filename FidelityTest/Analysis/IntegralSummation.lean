/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.AbelSummation

/-! Target-valued remainders and exact domains in summation formulas. -/

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- The first-order remainder lives in the original target.
example (f : E → E) (x y : E) (hf : ∀ t : ℝ, t ∈ Icc 0 1 → ContDiffAt ℝ 1 f (x + t • y)) :
    HasIntervalIntegral (fun t ↦ fderiv ℝ f (x + t • y) id y)
      (f (x + y) - f x) volume 0 1 := by
  simpa only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
    Nat.cast_one, inv_one₀, iteratedFDeriv_zero_apply, one_smul, pow_zero, Nat.reduceAdd,
    iteratedFDeriv_one_apply] using! hasIntervalIntegral_unscaled_iteratedFDeriv
      (f := f) (n := 0) (x := x) (y := y) hf

-- Cancellation recovers the value of either summand from the other one.
example (p q : ℕ → E) (μ : Measure ℕ) (v : E)
    (h : HasBochnerIntegral (fun n ↦ p n + q n) 0 μ) (hq : HasBochnerIntegral q v μ) :
    integral μ p (h.of_sum_right hq).bochnerIntegralExists = -v := by
  simpa only [zero_sub] using (h.of_sum_right hq).integral_eq

-- For an empty interval the step function still has integral zero.
example (a : ℝ) (ha : 0 ≤ a) (f : ℝ → ℝ) (c : ℕ → ℝ)
    (hf : ∀ t ∈ Icc a a, DifferentiableAt ℝ f t)
    (hi : IntegrableOn (deriv f) (Icc a a)) :
    HasIntervalIntegral (fun t ↦ deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) 0 volume a a := by
  simpa only [Finset.Ioc_eq_empty_of_le le_rfl, Finset.sum_empty, sub_self, sub_zero] using
    hasIntervalIntegral_mul_sum_Icc c ha le_rfl hf hi

example (f : ℝ → ℝ) (n : ℕ) (hf : AntitoneOn f (Icc 0 (n : ℝ)))
    (hi : IntegrableOn f (Ioi 0)) (hn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t) :
    ∑ k ∈ Finset.range n, f ↑(k + 1) ≤ integral _ f hi.bochnerIntegralExists :=
  hf.sum_range_le_integral hi hn

/-- error: expected a proof of BochnerIntegralExists for this function and measure -/
#guard_msgs (substring := true) in
noncomputable example (f : Ioi (1 : ℝ) → ℝ) (x : ℝ) : ℝ :=
  intervalIntegral.integralSubtypeOn f 2 x
