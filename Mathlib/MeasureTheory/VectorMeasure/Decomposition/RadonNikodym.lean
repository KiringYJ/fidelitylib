/-
Copyright (c) 2021 Kexing Ying. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kexing Ying, Thomas Zhu
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Lebesgue

/-!
# Radon-Nikodym derivatives of vector measures

This file contains results about Radon-Nikodym derivatives of signed measures
that depend both on the Lebesgue decomposition of signed measures
and the theory of Radon-Nikodym derivatives of usual measures.
-/

public section

namespace MeasureTheory

variable {α : Type*} {m : SigmaAlgebra α}

open Measure VectorMeasure

namespace SignedMeasure

theorem withDensityᵥ_rnDeriv_eq (s : SignedMeasure α) (μ : Measure α) [SigmaFinite μ]
    (h : s ≪ᵥ μ.toENNRealVectorMeasure) :
    μ.withDensityᵥ (s.rnDeriv μ) (s.integrable_rnDeriv μ).hasBochnerDensity = s := by
  rw [absolutelyContinuous_ennreal_iff, (_ : μ.toENNRealVectorMeasure.ennrealToMeasure = μ),
    totalVariation_absolutelyContinuous_iff] at h
  · ext1 i hi
    have hp := Measure.integrableOn_toReal_rnDeriv (ν := μ)
      (measure_ne_top s.toJordanDecomposition.posPart i)
    have hn := Measure.integrableOn_toReal_rnDeriv (ν := μ)
      (measure_ne_top s.toJordanDecomposition.negPart i)
    rw [withDensityᵥ_apply (integrable_rnDeriv _ _).hasBochnerDensity hi]
    change integral _ (_ - _) (hp.sub hn).bochnerIntegralExists = _
    rw [integral_sub hp.bochnerIntegralExists hn.bochnerIntegralExists,
      setIntegral_toReal_rnDeriv h.1 i, setIntegral_toReal_rnDeriv h.2 i]
    conv_rhs => rw [← s.toSignedMeasure_toJordanDecomposition]
    rw [JordanDecomposition.toSignedMeasure, _root_.sub_apply,
      toSignedMeasure_apply_measurable hi, toSignedMeasure_apply_measurable hi, measureReal_def,
      measureReal_def]
  · exact equivMeasure.right_inv μ

/-- The Radon-Nikodym theorem for signed measures. -/
theorem absolutelyContinuous_iff_withDensityᵥ_rnDeriv_eq (s : SignedMeasure α) (μ : Measure α)
    [SigmaFinite μ] :
    s ≪ᵥ μ.toENNRealVectorMeasure ↔
      μ.withDensityᵥ (s.rnDeriv μ) (s.integrable_rnDeriv μ).hasBochnerDensity = s :=
  ⟨withDensityᵥ_rnDeriv_eq s μ, fun h => h ▸ withDensityᵥ_absolutelyContinuous μ _⟩

end SignedMeasure

theorem HasBochnerDensity.rnDeriv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ ν : Measure α} [μ.HaveLebesgueDecomposition ν] [SigmaFinite μ] {f : α → E}
    (hf : HasBochnerDensity f μ) (hμν : μ ≪ ν) :
    HasBochnerDensity (fun x ↦ (μ.rnDeriv ν x).toReal • f x) ν :=
  fun s hs ↦ ((hasBochnerIntegral_restrict_rnDeriv_smul_iff hμν hs).mpr
    (hf s hs).choose_spec).bochnerIntegralExists

theorem withDensityᵥ_rnDeriv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ ν : Measure α} [μ.HaveLebesgueDecomposition ν] [SigmaFinite μ] {f : α → E}
    (hμν : μ ≪ ν) (hf : HasBochnerDensity f μ) :
    ν.withDensityᵥ (fun x ↦ (μ.rnDeriv ν x).toReal • f x) (hf.rnDeriv_smul hμν) =
      μ.withDensityᵥ f hf := by
  ext s hs
  rw [withDensityᵥ_apply _ hs, withDensityᵥ_apply hf hs]
  exact setIntegral_rnDeriv_smul hμν hs (hf s hs)

end MeasureTheory
