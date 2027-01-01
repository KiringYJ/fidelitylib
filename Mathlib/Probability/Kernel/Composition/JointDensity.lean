/-
Copyright (c) 2027 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.Probability.Kernel.Composition.WithDensity
public import Mathlib.MeasureTheory.Measure.Semifinite
public import Mathlib.MeasureTheory.SigmaAlgebra.CountablyGenerated

import Mathlib.MeasureTheory.SetAlgebra

/-!
# Joint densities and simultaneous identification of kernel rows

A measurable density against a product gives a new kernel reconstructing the weighted
product. A comparison with an existing kernel on each fixed measurable event follows from
semifiniteness of the base measure. To identify whole rows on a single conull set, we use
countability of the parameter space or countable generation of the target and finiteness
of the original rows almost everywhere.
-/

public section

open MeasureTheory ProbabilityTheory Set SigmaAlgebra
open scoped ENNReal

variable {α β : Type*} [SigmaAlgebra α] [SigmaAlgebra β]
  {μ : Measure α} {ν : Measure β} {κ η : Kernel α β} {f : α × β → ℝ≥0∞}

namespace MeasureTheory.Measure

/-- Domination of almost all rows suffices for domination of the joint law. -/
lemma absolutelyContinuous_productBySections_of_ae [μ.HasCompProd κ] [SFinite ν]
    (h : ∀ᵐ a ∂μ, κ a ≪ ν) : μ ⊗ₘ κ ≪ μ.productBySections ν := by
  rw [← compProd_const]
  exact AbsolutelyContinuous.compProd_right h

/-- Weighting a product by a measurable function is equivalent to weighting its constant
kernel by the sections of that function. No determining class of target sets is needed. -/
lemma compProd_const_withDensity (μ : Measure α) (ν : Measure β) [SFinite ν]
    (hf : Measurable f) :
    let g := Function.curry f
    let hg : Measurable (Function.uncurry g) := hf
    let η := (Kernel.const α ν).withDensity g (Kernel.measurable_withDensity hg)
    letI : IsSFiniteKernel η := Kernel.IsSFiniteKernel.withDensity _ hg
    μ ⊗ₘ η = (μ.productBySections ν).withDensity f := by
  rw [← compProd_const]
  exact compProd_withDensity (κ := Kernel.const α ν) (g := Function.curry f) hf

end MeasureTheory.Measure

namespace ProbabilityTheory.Kernel

/-- Equality of joints determines each event evaluation, possibly with different null sets. -/
lemma ae_eq_apply_of_compProd_eq [Semifinite μ] [μ.HasCompProd κ] [μ.HasCompProd η]
    (h : μ ⊗ₘ κ = μ ⊗ₘ η) {s : Set β} (hs : MeasurableSet s) :
    ∀ᵐ a ∂μ, κ a s = η a s := by
  refine ae_eq_of_forall_setLIntegral_eq_of_semifinite (κ.measurable_coe hs)
    (η.measurable_coe hs) fun t ht _ ↦ ?_
  rw [← Measure.compProd_apply_prod ht hs, ← Measure.compProd_apply_prod ht hs, h]

/-- Countable determination turns eventwise equality into simultaneous equality.
Only the first kernel needs almost everywhere finite rows. -/
lemma ae_eq_of_compProd_eq_of_ae_finite [Semifinite μ] [μ.HasCompProd κ] [μ.HasCompProd η]
    [hc : CountableOrCountablyGenerated α β] (h : μ ⊗ₘ κ = μ ⊗ₘ η)
    (hfin : ∀ᵐ a ∂μ, IsFiniteMeasure (κ a)) : κ =ᵐ[μ] η := by
  rcases hc.countableOrCountablyGenerated with hcount | hgen
  · refine ae_iff_of_countable.mpr fun a ha ↦ Measure.ext fun s hs ↦ ?_
    exact ae_iff_of_countable.mp (ae_eq_apply_of_compProd_eq h hs) a ha
  let C := generateSetAlgebra (countableGeneratingSet β)
  have hC : C.Countable := countable_generateSetAlgebra countable_countableGeneratingSet
  have hβ : ‹SigmaAlgebra β› = generateFrom C :=
    (generateFrom_generateSetAlgebra_eq.trans generateFrom_countableGeneratingSet).symm
  have he : ∀ᵐ a ∂μ, ∀ s ∈ C, κ a s = η a s := by
    refine (ae_ball_iff hC).mpr fun s hs ↦ ae_eq_apply_of_compProd_eq h ?_
    rw [hβ]
    exact mem_generateFrom hs
  filter_upwards [he, ae_eq_apply_of_compProd_eq h .univ, hfin] with a ha hu hfa
  exact ext_of_generate_finite C hβ isSetAlgebra_generateSetAlgebra.isPiSystem ha hu

/-- Under countable determination a joint density recovers the original finite kernel
as measures on a single conull set, even if some density sections have infinite mass. -/
lemma ae_eq_withDensity_of_compProd_eq [Semifinite μ] [IsFiniteKernel κ] [SFinite ν]
    [CountableOrCountablyGenerated α β] (hf : Measurable f)
    (h : μ ⊗ₘ κ = (μ.productBySections ν).withDensity f) :
    ∀ᵐ a ∂μ, κ a = ν.withDensity (fun b ↦ f (a, b)) := by
  have hg : Measurable (Function.uncurry (Function.curry f)) := hf
  let η := (Kernel.const α ν).withDensity (Function.curry f) (measurable_withDensity hg)
  have : IsSFiniteKernel η := IsSFiniteKernel.withDensity (Kernel.const α ν) hg
  exact ae_eq_of_compProd_eq_of_ae_finite (η := η)
    (h.trans (Measure.compProd_const_withDensity μ ν hf).symm) (ae_of_all _ fun _ ↦ inferInstance)

end ProbabilityTheory.Kernel
