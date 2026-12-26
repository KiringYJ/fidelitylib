/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-!
# Normalized bump functions and checked integration
-/

open MeasureTheory

noncomputable section

section

variable {G E : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [HasContDiffBump G]
  [SigmaAlgebra G] {μ : Measure G} (φ : ContDiffBump (0 : G))

example : ¬ φ.HasNormalization (0 : Measure G) := by
  intro h
  have hu := h.unit
  rw [integral_zero_measure] at hu
  exact hu.ne_zero rfl

example (h : φ.HasNormalization μ) : Integrable (fun x ↦ φ.normed μ x) μ :=
  φ.integrable_normed

example [NormedAddCommGroup E] [NormedSpace ℝ E] (h : φ.HasNormalization μ) (z : E) :
    HasBochnerIntegral (fun x ↦ φ.normed μ x h • z) z μ := by
  exact (integral_eq_iff_hasBochnerIntegral _).mp (φ.integral_normed_smul μ (hμ := h) z)

end

example (φ : ContDiffBump (0 : ℝ)) : φ.normed volume 0 = φ.normed volume 0 φ.hasNormalization :=
  rfl

/--
error: could not synthesize default value for parameter 'hμ' using tactics
---
error: expected an integrable bump with nonzero integral
φ : ContDiffBump 0
⊢ φ.HasNormalization 0
-/
#guard_msgs in
example (φ : ContDiffBump (0 : ℝ)) : ℝ := φ.normed (0 : Measure ℝ) 0
