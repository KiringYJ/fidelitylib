/-
Copyright (c) 2022 Kexing Ying. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kexing Ying
-/
module

public import Mathlib.Probability.Notation
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!

# Probabilistic properties of the conditional expectation

This file contains some properties about the conditional expectation which does not belong in
the main conditional expectation file.

## Main result

* `MeasureTheory.isCondExp_integral_of_indep`: if `m₁, m₂` are independent σ-algebras and `f` is an
  integrable `m₁`-measurable function, then the constant `𝔼[f]` is a conditional expectation of `f`
  given `m₂`, so that `𝔼[f | m₂] = 𝔼[f]` (`MeasureTheory.condExp_indep_eq`).

-/

public section


open TopologicalSpace Filter

open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace MeasureTheory

open ProbabilityTheory

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {m₁ m₂ m : SigmaAlgebra Ω} {μ : Measure Ω} {f : Ω → E}

/-- Independence makes every target-valued integral a constant conditional expectation.
For an infinite ambient measure the independence equation forces an integrable
`m₁`-measurable function to vanish almost everywhere. -/
theorem isCondExp_const_of_indep (hle₁ : m₁ ≤ m) (hle₂ : m₂ ≤ m)
    (hf : AEStronglyMeasurable[m₁] f μ) {v : E} (hi : HasBochnerIntegral f v μ)
    (hindp : Indep m₁ m₂ μ) : IsCondExp m₂ μ f (fun _ ↦ v) := by
  have hμ (s : Set Ω) (hs : s ∈ m₂) : (μ.restrict s).trim hle₁ = μ s • μ.trim hle₁ := by
    refine @Measure.ext Ω m₁ _ _ fun t ht ↦ ?_
    rw [trim_measurableSet_eq hle₁ ht, Measure.restrict_apply' (hle₂ hs),
      (Indep_iff _ _ _).mp hindp _ _ ht hs, Measure.smul_apply,
      trim_measurableSet_eq hle₁ ht, smul_eq_mul, mul_comm]
  obtain ⟨g, hgm, hfg⟩ := hf
  have hg := (hi.congr hfg).trim hle₁ hgm
  by_cases hfin : μ Set.univ = ∞
  · have h := hμ Set.univ m₂.univ_mem
    rw [Measure.restrict_univ, hfin] at h
    rw [h, hasBochnerIntegral_top_smul_measure_iff] at hg
    rw [hg.2]
    exact IsCondExp.zero.congr_left (hfg.trans (ae_eq_of_ae_eq_trim hg.1)).symm
  have hfinite : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hfin⟩
  refine ⟨aestronglyMeasurable_const, fun _ _ _ ↦ integrableOn_const, fun s hs _ ↦ ?_⟩
  have hs' : HasBochnerIntegral g ((μ s).toReal • v) (μ.restrict s) := by
    rw [← hasBochnerIntegral_trim_iff hle₁ hgm, hμ s hs]
    exact hg.smul_measure (measure_ne_top _ _)
  exact (hasBochnerIntegral_const_restrict v (measure_ne_top μ s)).completedIntegral_eq.trans
    (hs'.congr (ae_restrict_of_ae hfg.symm)).completedIntegral_eq.symm

/-- An independent variable with an integral has the constant version given by its integral. -/
theorem isCondExp_integral_of_indep (hle₁ : m₁ ≤ m) (hle₂ : m₂ ≤ m)
    (hf : AEStronglyMeasurable[m₁] f μ) (hi : BochnerIntegralExists f μ)
    (hindp : Indep m₁ m₂ μ) :
    IsCondExp m₂ μ f (fun _ ↦ integral μ f hi) :=
  isCondExp_const_of_indep hle₁ hle₂ hf (hasBochnerIntegral_integral hi) hindp

/-- The conditional expectation class for independent σ-algebras is constant. -/
theorem condExp_indep_eq (hle₁ : m₁ ≤ m) (hle₂ : m₂ ≤ m) (hf : AEStronglyMeasurable[m₁] f μ)
    (hi : BochnerIntegralExists f μ) (hindp : Indep m₁ m₂ μ) (h : HasUniqueCondExp m₂ μ f) :
    condExp m₂ μ f h = ((fun _ ↦ integral μ f hi : Ω → E) : (ae μ).Germ E) :=
  (isCondExp_integral_of_indep hle₁ hle₂ hf hi hindp).condExp_eq h

end MeasureTheory
