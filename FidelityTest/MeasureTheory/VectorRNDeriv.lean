/-
Copyright (c) 2027 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Notation

/-! # Radon–Nikodym germs of signed and complex measures -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {α : Type*} {m : SigmaAlgebra α} (μ : Measure α)
  (s t : SignedMeasure α) (c : ComplexMeasure α)

-- A signed or complex decomposition suffices, even without semifiniteness of the base.
example [s.HaveLebesgueDecomposition μ] : (∂s/∂μ : Filter.Germ (ae μ) ℝ) = s.rnDeriv μ := rfl

example [c.HaveLebesgueDecomposition μ] : (∂c/∂μ : Filter.Germ (ae μ) ℂ) = c.rnDeriv μ := rfl

example (ν : Measure α) [ν.HasUniqueRNDeriv μ] :
    (∂ν/∂μ : Filter.Germ (ae μ) ℝ≥0∞) = ν.rnDeriv μ := rfl

example [s.HaveLebesgueDecomposition μ] [t.HaveLebesgueDecomposition μ] :
    ∂(s + t)/∂μ = ∂s/∂μ + ∂t/∂μ := SignedMeasure.rnDeriv_add s t μ

example [s.HaveLebesgueDecomposition μ] [t.HaveLebesgueDecomposition μ] :
    ∂(s - t)/∂μ = ∂s/∂μ - ∂t/∂μ := SignedMeasure.rnDeriv_sub s t μ

example [SigmaFinite μ] : ∃ f : α → ℂ, Measurable f ∧ f ∈ ∂c/∂μ := by
  obtain ⟨f, hf, hd⟩ := c.exists_measurable_isRNDeriv μ
  exact ⟨f, hf, hd.mem_rnDeriv⟩

-- Changing a density on an exceptional set requires no extra measurability of the new function.
example [s.HaveLebesgueDecomposition μ] {f g : α → ℝ} (hf : f ∈ ∂s/∂μ) (h : f =ᵐ[μ] g) :
    s.IsRNDeriv μ g :=
  (SignedMeasure.mem_rnDeriv_iff.1 hf).congr h

example [c.HaveLebesgueDecomposition μ] {f g : α → ℂ} (hf : f ∈ ∂c/∂μ) (h : f =ᵐ[μ] g) :
    c.IsRNDeriv μ g :=
  (ComplexMeasure.mem_rnDeriv_iff.1 hf).congr h

example {f : α → ℝ} (hf : s.IsRNDeriv μ f) (h : s ≪ᵥ μ.toENNRealVectorMeasure) :
    μ.withDensityᵥ f hf.integrable.hasBochnerDensity = s :=
  hf.withDensityᵥ_eq h

example {f : α → ℂ} (hf : c.IsRNDeriv μ f) (h : c ≪ᵥ μ.toENNRealVectorMeasure) :
    μ.withDensityᵥ f hf.integrable.hasBochnerDensity = c :=
  hf.withDensityᵥ_eq h

example {m' : SigmaAlgebra α} (hm : m' ≤ m) {f g : α → ℝ} (hf : Integrable f μ)
    (hg : SignedMeasure.IsRNDeriv ((μ.withDensityᵥ f hf.hasBochnerDensity).trim hm) (μ.trim hm) g) :
    IsCondExp m' μ f g :=
  isCondExp_rnDeriv_withDensityᵥ hm hf hg

-- Under the zero reference measure even an arbitrary function represents the zero density.
example (f : α → ℝ) : f ∈ ∂(0 : SignedMeasure α)/∂(0 : Measure α) := by
  obtain ⟨g, _, hg⟩ :=
    SignedMeasure.exists_measurable_isRNDeriv (0 : SignedMeasure α) (0 : Measure α)
  exact Filter.Germ.mem_of_eventuallyEq hg.mem_rnDeriv (by simp [Filter.EventuallyEq])

/--
error: failed to synthesize instance of type class
  s.HaveLebesgueDecomposition μ

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : Filter.Germ (ae μ) ℝ := ∂s/∂μ

/--
error: failed to synthesize instance of type class
  c.HaveLebesgueDecomposition μ

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : Filter.Germ (ae μ) ℂ := ∂c/∂μ

/--
error: failed to synthesize instance of type class
  s.HaveLebesgueDecomposition μ

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : SignedMeasure α := s.singularPart μ

/--
error: failed to synthesize instance of type class
  c.HaveLebesgueDecomposition μ

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : ComplexMeasure α := c.singularPart μ
