/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule

/-! Regression tests for the domains of primitives and the trapezoidal error. -/

open MeasureTheory Set Filter
open scoped Topology Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
  {v : E} {a b T : ℝ}

-- A local primitive does not need witnesses for remote endpoints.
example {P : ℝ → E} (hP : ∀ᶠ y in 𝓝 b, HasIntervalIntegral f (P y) volume a y)
    (hf : ContinuousAt f b) : HasDerivAt P (f b) b :=
  intervalIntegral.integral_hasDerivAt_right hP hf

-- An antiderivative proves existence in the original space even without completeness.
example {F : ℝ → E} (hF : ∀ x ∈ uIcc a b, HasDerivAt F (f x) x)
    (hi : IntervalIntegrable f volume a b) :
    HasIntervalIntegral f (F b - F a) volume a b :=
  intervalIntegral.hasIntervalIntegral_of_hasDerivAt hF hi

-- A whole-period witness suffices for a translated period or an integer number of turns.
example (hf : Function.Periodic f T) (h : HasIntervalIntegral f v volume a (a + T)) (n : ℤ) :
    HasIntervalIntegral f (n • v) volume b (b + n • T) :=
  hf.hasIntervalIntegral_add_zsmul (hf.hasIntervalIntegral_add h b) n

-- The product derivative rule supplies the missing summand once one term has a value.
example {u u' : ℝ → ℝ} {g : ℝ → E} (hu : ∀ x ∈ [[a, b]], HasDerivAt u (u' x) x)
    (hg : ∀ x ∈ [[a, b]], HasDerivAt g (f x) x)
    (hi : IntervalIntegrable u' volume a b) (hj : IntervalIntegrable f volume a b)
    (h : HasIntervalIntegral (fun x ↦ u' x • g x) v volume a b) :
    HasIntervalIntegral (fun x ↦ u x • f x) (u b • g b - u a • g a - v) volume a b :=
  intervalIntegral.hasIntervalIntegral_smul_deriv_eq_deriv_smul hu hg hi hj h

-- The trapezoidal approximation only needs sampled values. An error requires an actual integral.
noncomputable example (u : ℝ → ℝ) : ℝ := trapezoidal_integral u 1 a b

noncomputable example (u : ℝ → ℝ) (h : IntervalIntegrable u volume a b) : ℝ :=
  trapezoidal_error u 1 a b

/-- error: expected a proof of IntervalIntegralExists for this function, measure and interval -/
#guard_msgs (substring := true) in
noncomputable example (u : ℝ → ℝ) : ℝ := trapezoidal_error u 1 a b
