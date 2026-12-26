/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ChebyshevGauss

/-! The angular substitution transports exactly the Chebyshev integrals. -/

open MeasureTheory Polynomial.Chebyshev Real

example (f : ℝ → ℝ) (u : ℝ) :
    HasBochnerIntegral f u measureT ↔ HasIntervalIntegral (fun θ ↦ f (cos θ)) u volume 0 π :=
  hasBochnerIntegral_measureT_iff_intervalIntegral_cos

/--
error: expected a proof of BochnerIntegralExists for this function and measure
-/
#guard_msgs (substring := true) in
noncomputable example (f : ℝ → ℝ) : ℝ := ∫ x, f x ∂measureT
