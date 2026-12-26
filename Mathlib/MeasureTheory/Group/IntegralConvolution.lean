/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ChangeMeasure

/-!
# Bochner integrals of convolutions

This file contains results about the Bochner integrals of convolutions of measures.

These results are not placed in the main convolution file because we don't want to import Bochner
integrals over there.

## Main statements

* `integrable_conv_iff`: A function is integrable with respect to the convolution `μ ∗ ν` iff
  the function `y ↦ f (x + y)` is integrable with respect to `ν` for `μ`-almost every `x` and
  the section integrals of the norm have an integrable representative.
* `integral_conv`: if `f` is integrable with respect to the convolution `μ ∗ ν`, then
  `∫ x, f x ∂(μ ∗ₘ ν) = ∫ x, ∫ y, f (x + y) ∂ν ∂μ`.
-/

public section

namespace MeasureTheory

variable {M F : Type*} [Monoid M] {mM : SigmaAlgebra M} [MeasurableMul₂ M]
  [NormedAddCommGroup F] {μ ν : Measure M} {f : M → F}

@[to_additive]
lemma integrable_mconv_iff [SFinite ν] (hf : AEStronglyMeasurable f (μ ∗ₘ ν)) :
    Integrable f (μ ∗ₘ ν)
      ↔ (∀ᵐ x ∂μ, Integrable (fun y ↦ f (x * y)) ν)
        ∧ ∃ b : M → ℝ, HasBochnerSectionIntegrals (fun z ↦ ‖f (z.1 * z.2)‖) b μ ν ∧
          Integrable b μ := by
  simp [Measure.mconv, integrable_map_measure (by fun_prop) hf,
    integrable_prod_iff (hf.comp_measurable (by fun_prop))]

@[to_additive]
lemma hasBochnerIntegral_mconv_iff [NormedSpace ℝ F] [SFinite ν] (hf : Integrable f (μ ∗ₘ ν))
    {g : M → F} (h : HasBochnerSectionIntegrals (fun z ↦ f (z.1 * z.2)) g μ ν) {v : F} :
    HasBochnerIntegral f v (μ ∗ₘ ν) ↔ HasBochnerIntegral g v μ :=
  (hasBochnerIntegral_map_iff measurable_mul.aemeasurable hf.1).trans
    (h.hasBochnerIntegral_iff ((integrable_map_measure measurable_mul.aemeasurable hf.1).mp hf))

@[to_additive]
lemma integral_mconv [NormedSpace ℝ F] [SFinite ν] (hf : BochnerIntegralExists f (μ ∗ₘ ν))
    {g : M → F} (h : HasBochnerSectionIntegrals (fun z ↦ f (z.1 * z.2)) g μ ν) :
    integral (μ ∗ₘ ν) f hf = integral μ g
      ((hasBochnerIntegral_mconv_iff hf.integrable h).mp hf.choose_spec).bochnerIntegralExists :=
  ((hasBochnerIntegral_mconv_iff hf.integrable h).mp
    (hasBochnerIntegral_integral hf)).integral_eq.symm

end MeasureTheory
