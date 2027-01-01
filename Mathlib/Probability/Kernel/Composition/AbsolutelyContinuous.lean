/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Lorenzo Luccioli
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.RadonNikodym

import Mathlib.Probability.Kernel.Disintegration.FiniteReference

/-!
# Absolute continuity of the composition of measures and kernels

This file contains some results about the absolute continuity of the composition of measures and
kernels which use an assumption `CountableOrCountablyGenerated α β` on the measurable spaces.

Results that hold without that assumption are in files about the definitions of compositions and
products, like `Mathlib/Probability/Kernel/Composition/MeasureCompProd.lean` and
`Mathlib/Probability/Kernel/Composition/MeasureComp.lean`.

For s-finite kernels this assumption gives a jointly measurable support for the singular
part of each row. Finite references preserve the null sets used here, even when absolute
continuity does not give a density against the original kernel.

## Main statements

* `absolutelyContinuous_compProd_iff'`: `μ ⊗ₘ κ ≪ ν ⊗ₘ η ↔ μ ≪ ν ∧ ∀ᵐ a ∂μ, κ a ≪ η a`.

-/

public section

open ProbabilityTheory Filter

open scoped ENNReal

open MeasureTheory

variable {α β : Type*} {mα : SigmaAlgebra α} {mβ : SigmaAlgebra β}
  {μ ν : Measure α} {κ η : Kernel α β} [IsSFiniteKernel κ] [IsSFiniteKernel η]
  [SigmaAlgebra.CountableOrCountablyGenerated α β]

/-- A single measurable set supports all the rowwise singular parts. Off this set each
row is absolutely continuous with respect to the reference row. -/
lemma ProbabilityTheory.Kernel.exists_measurable_singular_support (κ η : Kernel α β)
    [IsSFiniteKernel κ] [IsSFiniteKernel η] :
    ∃ S : Set (α × β), MeasurableSet S ∧ ∀ a, η a (Prod.mk a ⁻¹' S) = 0 ∧
      (κ a).restrict (Prod.mk a ⁻¹' S)ᶜ ≪ η a := by
  obtain ⟨K, _, hK⟩ := Kernel.exists_finite_reference κ
  obtain ⟨L, _, hL⟩ := Kernel.exists_finite_reference η
  obtain ⟨f, _, S, hS, hs⟩ := Kernel.exists_isRNDeriv_support K L
  refine ⟨S, hS, fun a ↦ ⟨(hL a).1 (hs a).1, ?_⟩⟩
  refine ((hK a).1.restrict _).trans ?_
  rw [← (hs a).2]
  exact (MeasureTheory.withDensity_absolutelyContinuous _ _).trans (hL a).2

namespace MeasureTheory.Measure

lemma MutuallySingular.compProd_of_right (μ ν : Measure α) (hκη : ∀ᵐ a ∂μ, κ a ⟂ₘ η a) :
    μ ⊗ₘ κ ⟂ₘ ν ⊗ₘ η := by
  obtain ⟨S, hS, h⟩ := Kernel.exists_measurable_singular_support κ η
  symm
  refine ⟨S, hS, ?_⟩
  rw [compProd_apply hS, compProd_apply hS.compl]
  have h1 a : η a (Prod.mk a ⁻¹' S) = 0 := (h a).1
  have h2 : ∀ᵐ a ∂μ, κ a (Prod.mk a ⁻¹' S)ᶜ = 0 := by
    filter_upwards [hκη] with a ha
    rw [← Measure.restrict_eq_zero]
    exact eq_zero_of_absolutelyContinuous_of_mutuallySingular (h a).2 (ha.restrict _)
  simp [h1, lintegral_congr_ae h2]

lemma MutuallySingular.compProd_of_right' (μ ν : Measure α) (hκη : ∀ᵐ a ∂ν, κ a ⟂ₘ η a) :
    μ ⊗ₘ κ ⟂ₘ ν ⊗ₘ η := by
  refine (MutuallySingular.compProd_of_right _ _ ?_).symm
  simp_rw [MutuallySingular.comm, hκη]

lemma mutuallySingular_compProd_right_iff :
    μ ⊗ₘ κ ⟂ₘ μ ⊗ₘ η ↔ ∀ᵐ a ∂μ, κ a ⟂ₘ η a :=
  ⟨fun h ↦ mutuallySingular_of_mutuallySingular_compProd h AbsolutelyContinuous.rfl
    AbsolutelyContinuous.rfl, MutuallySingular.compProd_of_right _ _⟩

lemma AbsolutelyContinuous.kernel_of_compProd (h : μ ⊗ₘ κ ≪ ν ⊗ₘ η) :
    ∀ᵐ a ∂μ, κ a ≪ η a := by
  obtain ⟨S, hS, hs⟩ := Kernel.exists_measurable_singular_support κ η
  have hzero : (ν ⊗ₘ η) S = 0 := by
    rw [compProd_apply hS]
    exact lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun a ↦ (hs a).1)
  have hκ := h hzero
  rw [compProd_apply hS, HasCompProd.lintegral_eq_zero_iff hS] at hκ
  filter_upwards [hκ] with a ha
  have he := (hs a).2
  rw [Measure.restrict_eq_self_of_ae_mem (s := (Prod.mk a ⁻¹' S)ᶜ)
    (measure_eq_zero_iff_ae_notMem.1 ha)] at he
  exact he

lemma absolutelyContinuous_compProd_iff' [∀ a, NeZero (κ a)] :
    μ ⊗ₘ κ ≪ ν ⊗ₘ η ↔ μ ≪ ν ∧ ∀ᵐ a ∂μ, κ a ≪ η a :=
  ⟨fun h ↦ ⟨absolutelyContinuous_of_compProd h, h.kernel_of_compProd⟩, fun h ↦ h.1.compProd h.2⟩

lemma absolutelyContinuous_compProd_right_iff :
    μ ⊗ₘ κ ≪ μ ⊗ₘ η ↔ ∀ᵐ a ∂μ, κ a ≪ η a :=
  ⟨AbsolutelyContinuous.kernel_of_compProd, AbsolutelyContinuous.compProd_right⟩

end MeasureTheory.Measure
