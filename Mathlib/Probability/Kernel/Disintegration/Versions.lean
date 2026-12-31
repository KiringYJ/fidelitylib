/-
Copyright (c) 2027 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.Exhaustion
public import Mathlib.Probability.Kernel.CompProdEqIff

import Mathlib.Probability.Kernel.Composition.WithDensity

/-!
# Versions of disintegrations over an s-finite measure

The full joint measure determines the conditional probabilities almost everywhere on the
σ-finite part of the base. On its complement, it determines exactly their null sets.
The argument applies to finite kernels, including Markov kernels.
-/

public section

open ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {β Ω : Type*} [SigmaAlgebra β] [SigmaAlgebra Ω]

/-- Every measurable event over the zero-infinity part of an s-finite base has mass zero
or infinity under the joint law. This applies to arbitrary events in the strip. -/
lemma compProd_apply_eq_zero_or_top_of_subset (μ : Measure β) [SFinite μ] (P : Kernel β Ω)
    [IsSFiniteKernel P] {s : Set (β × Ω)} (hs : MeasurableSet s)
    (hsub : s ⊆ Prod.fst ⁻¹' μ.sigmaFiniteSetᶜ) :
    (μ ⊗ₘ P) s = 0 ∨ (μ ⊗ₘ P) s = ∞ := by
  let f := fun b ↦ P b (Prod.mk b ⁻¹' s)
  have hf : Measurable f := Kernel.measurable_kernel_prodMk_left hs
  have hcut : μ.sigmaFiniteSetᶜ.indicator f = f := by
    funext b
    by_cases hb : b ∈ μ.sigmaFiniteSetᶜ
    · exact Set.indicator_of_mem hb _
    · have hempty : Prod.mk b ⁻¹' s = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ hu ↦ hb (hsub hu)
      simp [Set.indicator_of_notMem hb, f, hempty]
  have h : (μ ⊗ₘ P) s = μ.restrict μ.sigmaFiniteSetᶜ (Function.support f) := by
    rw [← lintegral_eq_measure_support_of_zero_or_top hf.aemeasurable
      (fun t _ ↦ restrict_compl_sigmaFiniteSet_eq_zero_or_top μ t),
      ← lintegral_indicator measurableSet_sigmaFiniteSet.compl, hcut, compProd_apply hs]
  rw [h]
  exact restrict_compl_sigmaFiniteSet_eq_zero_or_top μ _

/-- Over a measure taking only the values zero and infinity, the measure of each joint event
is the measure of the set of base points where its section has positive measure. -/
private lemma compProd_eq_of_ae_mutuallyAbsolutelyContinuous {μ : Measure β}
    (hμ : ∀ s, MeasurableSet s → μ s = 0 ∨ μ s = ∞)
    {P Q : Kernel β Ω} [IsSFiniteKernel P] [IsSFiniteKernel Q]
    (h : ∀ᵐ b ∂μ, P b ≪ Q b ∧ Q b ≪ P b) : μ ⊗ₘ P = μ ⊗ₘ Q := by
  ext s hs
  rw [compProd_apply hs, compProd_apply hs,
    lintegral_eq_measure_support_of_zero_or_top
      (Kernel.measurable_kernel_prodMk_left (κ := P) hs).aemeasurable hμ,
    lintegral_eq_measure_support_of_zero_or_top
      (Kernel.measurable_kernel_prodMk_left (κ := Q) hs).aemeasurable hμ]
  apply measure_congr
  filter_upwards [h] with b hb
  exact propext (not_congr ⟨fun hp ↦ hb.2 hp, fun hq ↦ hb.1 hq⟩)

/-- Two finite kernels give the same joint measure over an s-finite base precisely when
their rows agree almost everywhere on its σ-finite part and are mutually absolutely continuous
almost everywhere on the complementary zero-infinity part.

Both absolute continuity implications use the full joint law through
`MeasureTheory.Measure.AbsolutelyContinuous.kernel_of_compProd`. Agreement on rectangles
alone does not suffice. -/
theorem compProd_eq_iff_ae_eq_and_mutuallyAbsolutelyContinuous (μ : Measure β) [SFinite μ]
    (P Q : Kernel β Ω) [IsFiniteKernel P] [IsFiniteKernel Q]
    [SigmaAlgebra.CountableOrCountablyGenerated β Ω] :
    μ ⊗ₘ P = μ ⊗ₘ Q ↔ (P =ᵐ[μ.restrict μ.sigmaFiniteSet] Q) ∧
      ∀ᵐ b ∂μ.restrict μ.sigmaFiniteSetᶜ, P b ≪ Q b ∧ Q b ≪ P b := by
  have hs : MeasurableSet μ.sigmaFiniteSet := measurableSet_sigmaFiniteSet
  constructor
  · intro h
    refine ⟨Kernel.ae_eq_of_compProd_eq ?_, ae_restrict_of_ae ?_⟩
    · have hi : Measurable (μ.sigmaFiniteSet.indicator (1 : β → ℝ≥0∞)) :=
        measurable_one.indicator hs
      rw [← withDensity_indicator_one hs, withDensity_compProd hi, withDensity_compProd hi, h]
    · exact (absolutelyContinuous_of_eq h).kernel_of_compProd.and
        (absolutelyContinuous_of_eq h.symm).kernel_of_compProd
  · rintro ⟨h, h'⟩
    have hi := compProd_eq_of_ae_mutuallyAbsolutelyContinuous
      (fun s _ ↦ restrict_compl_sigmaFiniteSet_eq_zero_or_top μ s) h'
    rw [← restrict_add_restrict_compl (μ := μ) hs, compProd_add_left, compProd_add_left,
      compProd_congr h, hi]

end MeasureTheory.Measure
