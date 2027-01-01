/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.RadonNikodym

import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous

/-!
# Radon–Nikodym derivatives of composition-products

The formulas in this file construct measurable versions from versions of their factors.
The equalities define the corresponding germs whenever they are unique.

* `rnDeriv_measure_compProd_left` lifts a derivative of measures through a common kernel.
* `rnDeriv_compProd` uses a derivative of composition-products with a common base measure.
* `rnDeriv_measure_compProd` and `rnDeriv_measure_compProd_right` use a jointly measurable
  version of a kernel derivative. In this case finite kernels and the countability condition
  provide a simultaneous singular support, even without absolute continuity.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory

variable {α β : Type*} {mα : SigmaAlgebra α} {mβ : SigmaAlgebra β}
  {μ ν : Measure α} {κ η : Kernel α β} {f : α → ℝ≥0∞}

/-- Replacing the base measure by its absolutely continuous part leaves every derivative
version valid for the original composition-product. -/
lemma rnDeriv_compProd_acPart [μ.HaveLebesgueDecomposition ν] [IsSFiniteKernel κ]
    [ν.HasCompProd η] {g : α × β → ℝ≥0∞}
    (hg : (μ.acPart ν ⊗ₘ κ).IsRNDeriv (ν ⊗ₘ η) g) :
    (μ ⊗ₘ κ).IsRNDeriv (ν ⊗ₘ η) g := by
  have h := (Measure.IsRNDeriv.of_mutuallySingular
    ((μ.mutuallySingular_singularPart ν).compProd_of_left κ η)).add hg
  rwa [zero_add, ← Measure.compProd_add_left,
    Measure.compProd_congr_measure (Measure.singularPart_add_acPart μ ν)] at h

/-- With the same kernel, the derivative is the derivative of the base measures
evaluated on the first coordinate. -/
lemma rnDeriv_measure_compProd_left (hf : μ.IsRNDeriv ν f) (κ : Kernel α β)
    [IsSFiniteKernel κ] :
    (μ ⊗ₘ κ).IsRNDeriv (ν ⊗ₘ κ) (fun p ↦ f p.1) := by
  obtain ⟨s, hs, he⟩ := hf.exists_singular
  refine ⟨hf.measurable.comp measurable_fst, s ⊗ₘ κ, hs.compProd_of_left κ κ, ?_⟩
  rw [he, Measure.compProd_add_left, Measure.withDensity_compProd hf.measurable]

/-- The chain rule through the intermediate law `μ ⊗ₘ η`. No countability hypothesis is
needed when the second factor is given as a version on the product space. -/
lemma rnDeriv_compProd [μ.HasCompProd κ] [IsSFiniteKernel η]
    (h_ac : μ ⊗ₘ κ ≪ μ ⊗ₘ η) (hf : μ.IsRNDeriv ν f) {g : α × β → ℝ≥0∞}
    (hg : (μ ⊗ₘ κ).IsRNDeriv (μ ⊗ₘ η) g) :
    (μ ⊗ₘ κ).IsRNDeriv (ν ⊗ₘ η) (fun p ↦ f p.1 * g p) := by
  have h := hg.mul_of_ac (rnDeriv_measure_compProd_left hf η) h_ac
  rw [mul_comm] at h
  exact h

section CountableOrCountablyGenerated

variable [SigmaAlgebra.CountableOrCountablyGenerated α β]
  [IsFiniteKernel κ] [IsFiniteKernel η] {g : α → β → ℝ≥0∞}

/-- Multiply a base derivative and a jointly measurable kernel derivative to obtain a
derivative of the composition-products. Neither pair needs to be absolutely continuous. -/
lemma rnDeriv_measure_compProd (hf : μ.IsRNDeriv ν f) (hg : κ.IsRNDeriv η g) :
    (μ ⊗ₘ κ).IsRNDeriv (ν ⊗ₘ η) (fun p ↦ f p.1 * g p.1 p.2) := by
  have hw := (rnDeriv_measure_compProd_left hf η).withDensity_left hg.measurable
  change (Measure.withDensity (μ ⊗ₘ η) (fun p ↦ g p.1 p.2)).IsRNDeriv _ _ at hw
  rw [← Measure.compProd_withDensity hg.measurable] at hw
  have hs := Measure.IsRNDeriv.of_mutuallySingular
    (Measure.MutuallySingular.compProd_of_right μ ν
      (.of_forall <| Kernel.mutuallySingular_singularPart κ η))
  have h := hw.add hs
  have : IsFiniteKernel (η.withDensity g (Kernel.measurable_withDensity hg.measurable)) :=
    hg.isFiniteKernel_withDensity
  have he : μ ⊗ₘ (η.withDensity g (Kernel.measurable_withDensity hg.measurable)
      + κ.singularPart η) = μ ⊗ₘ κ := by
    apply Measure.compProd_congr
    rw [hg.add_singularPart]
  rw [add_zero, ← Measure.compProd_add_right, he, mul_comm] at h
  exact h

/-- With a common base, any joint version of the kernel derivative gives a derivative of
the composition-products. -/
lemma rnDeriv_measure_compProd_right (μ : Measure α) (hg : κ.IsRNDeriv η g) :
    (μ ⊗ₘ κ).IsRNDeriv (μ ⊗ₘ η) (fun p ↦ g p.1 p.2) := by
  simpa only [Pi.one_apply, one_mul] using rnDeriv_measure_compProd (Measure.IsRNDeriv.self μ) hg

end CountableOrCountablyGenerated

end ProbabilityTheory
