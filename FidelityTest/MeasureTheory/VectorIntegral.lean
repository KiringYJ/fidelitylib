/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.MeasureTheory.VectorMeasure.Integral

/-!
# Domains of pairing integrals
-/

open MeasureTheory MeasureTheory.VectorMeasure Set

variable {X E F G : Type*} {m : SigmaAlgebra X}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {μ : VectorMeasure X F} {B : E →L[ℝ] F →L[ℝ] G} {f : X → E}

example (h : μ.IntegralExists f B) : (∫ᵛ x, f x ∂[B; μ]) = μ.integral f B h := rfl

example [CompleteSpace G] (h : μ.Integrable f) :
    (∫ᵛ x, f x ∂[B; μ]) = μ.integral f B (VectorMeasure.Integrable.integralExists B h) := rfl

example [IsFiniteMeasure μ.variation] (x : E) : (∫ᵛ _, x ∂[B; μ]) = B x (μ univ) :=
  VectorMeasure.integral_const _

example : (∫ᵛ _, 0 ∂[B; μ]) = 0 := VectorMeasure.integral_zero

example (s : Set X) (hs : MeasurableSet s) (h : (μ.restrict s).IntegralExists f B) :
    (∫ᵛ x in s, f x ∂[B; μ]) = (μ.restrict s).integral f B h := rfl

example (h : ¬ μ.Integrable f) : ¬ μ.IntegralExists f (0 : E →L[ℝ] F →L[ℝ] G) :=
  fun he ↦ h he.integrable

example (h : μ.Integrable f) :
    μ.integral f (0 : E →L[ℝ] F →L[ℝ] G) (HasIntegral.zero_cbm h).integralExists = 0 :=
  integral_zero_cbm h

example (s : SimpleFunc X E) (hs : μ.Integrable s) :
    μ.integral s B (HasIntegral.simple s hs).integralExists =
      ∑ x ∈ s.nonzeroRange, B x.val (μ (s ⁻¹' {x.val})) :=
  (integral_eq_iff _).mpr (HasIntegral.simple s hs)

example [MeasurableSingletonClass X] (a : X) (u : F) :
    (∫ᵛ x, f x ∂[B; VectorMeasure.dirac a u]) = B (f a) u :=
  integral_dirac

/-- error: supply a proof of VectorMeasure.IntegralExists for this pairing and vector measure -/
#guard_msgs (substring := true) in
example (hf : μ.Integrable f) : G := μ.integral f B

/-- error: supply a proof of VectorMeasure.IntegralExists for this pairing and vector measure -/
#guard_msgs (substring := true) in
example (hf : μ.Integrable f) : G := ∫ᵛ x, f x ∂[B; μ]

/-- error: supply a proof of VectorMeasure.IntegralExists for this pairing and vector measure -/
#guard_msgs (substring := true) in
example : G := ∫ᵛ x, f x ∂[(0 : E →L[ℝ] F →L[ℝ] G); μ]

/-- error: restrict a vector measure to a measurable event -/
#guard_msgs (substring := true) in
example (s : Set X) (h : (μ.restrict s).IntegralExists f B) : G := ∫ᵛ x in s, f x ∂[B; μ]
