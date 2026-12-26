/-
Copyright (c) 2023 Kalle Kytölä. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kalle Kytölä
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Integration of bounded continuous functions

In this file, some results are collected about integrals of bounded continuous functions. They are
mostly specializations of results in general integration theory, but they are used directly in this
specialized form in some other files, in particular in those related to the topology of weak
convergence of probability measures and finite measures.
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal BoundedContinuousFunction Topology

namespace BoundedContinuousFunction

section NNRealValued

variable {X : Type*} [TopologicalSpace X]

lemma apply_le_nndist_zero (f : X →ᵇ ℝ≥0) (x : X) :
    f x ≤ nndist 0 f := by
  convert! nndist_coe_le_nndist x
  simp only [coe_zero, Pi.zero_apply, NNReal.nndist_zero_eq_val]

lemma apply_le_edist_zero (f : X →ᵇ ℝ≥0) (x : X) :
    f x ≤ edist 0 f := by
  simpa [← ENNReal.coe_le_coe] using f.apply_le_nndist_zero x

variable [SigmaAlgebra X]

lemma lintegral_le_edist_mul (f : X →ᵇ ℝ≥0) (μ : Measure X) :
    (∫⁻ x, f x ∂μ) ≤ edist 0 f * (μ Set.univ) :=
  le_trans (lintegral_mono (fun x ↦ ENNReal.coe_le_coe.mpr (f.apply_le_nndist_zero x))) (by simp)

theorem measurable_coe_ennreal_comp [OpensSigmaAlgebra X] (f : X →ᵇ ℝ≥0) :
    Measurable fun x ↦ (f x : ℝ≥0∞) :=
  measurable_coe_nnreal_ennreal.comp f.continuous.measurable

variable (μ : Measure X) [IsFiniteMeasure μ]

theorem lintegral_lt_top_of_nnreal (f : X →ᵇ ℝ≥0) : ∫⁻ x, f x ∂μ < ∞ := by
  apply IsFiniteMeasure.lintegral_lt_top_of_bounded_to_ennreal
  refine ⟨nndist f 0, fun x ↦ ?_⟩
  have key := BoundedContinuousFunction.NNReal.upper_bound f x
  rwa [ENNReal.coe_le_coe]

theorem integrable_of_nnreal [OpensSigmaAlgebra X] (f : X →ᵇ ℝ≥0) :
    Integrable (((↑) : ℝ≥0 → ℝ) ∘ ⇑f) μ := by
  refine ⟨(NNReal.continuous_coe.comp f.continuous).measurable.aestronglyMeasurable, ?_⟩
  simp only [hasFiniteIntegral_iff_enorm, Function.comp_apply, NNReal.enorm_eq]
  exact lintegral_lt_top_of_nnreal _ f

theorem lintegral_of_real_lt_top (f : X →ᵇ ℝ) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ < ∞ := lintegral_lt_top_of_nnreal _ f.nnrealPart

theorem toReal_lintegral_coe_eq_integral_of_integrable (f : X →ᵇ ℝ≥0) (μ : Measure X)
    (hf : Integrable (fun x ↦ (f x : ℝ)) μ) :
    (∫⁻ x, (f x : ℝ≥0∞) ∂μ).toReal =
      integral μ (fun x ↦ (f x : ℝ)) hf.bochnerIntegralExists := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _) hf]
  simp only [ENNReal.ofReal_coe_nnreal]

theorem toReal_lintegral_coe_eq_integral [OpensSigmaAlgebra X] (f : X →ᵇ ℝ≥0) (μ : Measure X)
    [IsFiniteMeasure μ] :
    (∫⁻ x, (f x : ℝ≥0∞) ∂μ).toReal =
      integral μ (fun x ↦ (f x : ℝ)) (integrable_of_nnreal μ f).bochnerIntegralExists :=
  toReal_lintegral_coe_eq_integral_of_integrable f μ (integrable_of_nnreal μ f)

end NNRealValued

section BochnerIntegral

variable {X : Type*} [SigmaAlgebra X] [TopologicalSpace X]
variable (μ : Measure X)
variable {E : Type*} [NormedAddCommGroup E]

set_option linter.style.whitespace false in -- manual alignment is not recognised
lemma lintegral_nnnorm_le (f : X →ᵇ E) :
    ∫⁻ x, ‖f x‖₊ ∂μ ≤ ‖f‖₊ * (μ Set.univ) := by
  calc  ∫⁻ x, ‖f x‖₊ ∂μ
    _ ≤ ∫⁻ _, ‖f‖₊ ∂μ       := by gcongr; apply nnnorm_coe_le_nnnorm
    _ = ‖f‖₊ * (μ Set.univ) := by rw [lintegral_const]

@[fun_prop]
lemma integrable [OpensSigmaAlgebra X] [SecondCountableTopologyEither X E]
    [IsFiniteMeasure μ] (f : X →ᵇ E) : Integrable f μ := by
  refine ⟨f.continuous.aestronglyMeasurable, (hasFiniteIntegral_def _ _).mp ?_⟩
  exact (f.lintegral_nnnorm_le μ).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top μ Set.univ))

variable [NormedSpace ℝ E]

lemma bochnerIntegralExists [OpensSigmaAlgebra X] [SecondCountableTopologyEither X E]
    [IsFiniteMeasure μ] [CompleteSpace E] (f : X →ᵇ E) : BochnerIntegralExists f μ :=
  (f.integrable μ).bochnerIntegralExists

lemma norm_integral_le_mul_norm [IsFiniteMeasure μ] (f : X →ᵇ E)
    (hf : BochnerIntegralExists f μ := by bochner_integral_exists) :
    ‖integral μ f hf‖ ≤ μ.real Set.univ * ‖f‖ := by
  rw [mul_comm]
  exact norm_integral_le_of_norm_le_const (ae_of_all μ f.norm_coe_le_norm) hf

lemma norm_integral_le_norm [IsProbabilityMeasure μ] (f : X →ᵇ E)
    (hf : BochnerIntegralExists f μ := by bochner_integral_exists) :
    ‖integral μ f hf‖ ≤ ‖f‖ := by
  simpa using f.norm_integral_le_mul_norm μ hf

lemma isBounded_range_integral
    {ι : Type*} (μs : ι → Measure X) [∀ i, IsProbabilityMeasure (μs i)] (f : X →ᵇ E)
    (h : ∀ i, BochnerIntegralExists f (μs i)) :
    Bornology.IsBounded (Set.range (fun i ↦ integral (μs i) f (h i))) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨‖f‖, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact f.norm_integral_le_norm _ (h i)

end BochnerIntegral

section RealValued

variable {X : Type*} [TopologicalSpace X]
variable [SigmaAlgebra X] [OpensSigmaAlgebra X] {μ : Measure X} [IsFiniteMeasure μ]

theorem integral_eq_integral_nnrealPart_sub (μ : Measure X) [IsFiniteMeasure μ] (f : X →ᵇ ℝ) :
    integral μ f (f.bochnerIntegralExists μ) =
      integral μ (fun x ↦ (f.nnrealPart x : ℝ))
        (integrable_of_nnreal μ f.nnrealPart).bochnerIntegralExists -
      integral μ (fun x ↦ ((-f).nnrealPart x : ℝ))
        (integrable_of_nnreal μ (-f).nnrealPart).bochnerIntegralExists := by
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  rw [f.self_eq_nnrealPart_sub_nnrealPart_neg]
  exact (hasBochnerIntegral_integral
    (integrable_of_nnreal μ f.nnrealPart).bochnerIntegralExists).sub
    (hasBochnerIntegral_integral (integrable_of_nnreal μ (-f).nnrealPart).bochnerIntegralExists)

lemma integral_add_const (f : X →ᵇ ℝ) (c : ℝ) :
    integral μ (f + const X c) ((f + const X c).bochnerIntegralExists μ) =
      integral μ f (f.bochnerIntegralExists μ) + μ.real Set.univ • c :=
  ((hasBochnerIntegral_integral (f.bochnerIntegralExists μ)).add
    (hasBochnerIntegral_const c)).integral_eq

lemma integral_const_sub (f : X →ᵇ ℝ) (c : ℝ) :
    integral μ (const X c - f) ((const X c - f).bochnerIntegralExists μ) =
      μ.real Set.univ • c - integral μ f (f.bochnerIntegralExists μ) :=
  ((hasBochnerIntegral_const (μ := μ) c).sub
    (hasBochnerIntegral_integral (f.bochnerIntegralExists μ))).integral_eq

end RealValued

section tendsto_integral

variable {X : Type*} [TopologicalSpace X] [SigmaAlgebra X] [OpensSigmaAlgebra X]

lemma tendsto_integral_of_forall_limsup_integral_le_integral {ι : Type*} {L : Filter ι}
    {μ : Measure X} [IsProbabilityMeasure μ] {μs : ι → Measure X} [∀ i, IsProbabilityMeasure (μs i)]
    (h : ∀ f : X →ᵇ ℝ, 0 ≤ f →
      L.limsup (fun i ↦ integral (μs i) f (f.bochnerIntegralExists (μs i))) ≤
        integral μ f (f.bochnerIntegralExists μ))
    (f : X →ᵇ ℝ) :
    Tendsto (fun i ↦ integral (μs i) f (f.bochnerIntegralExists (μs i))) L
      (𝓝 (integral μ f (f.bochnerIntegralExists μ))) := by
  rcases eq_or_neBot L with rfl | hL
  · simp only [tendsto_bot]
  have obs := f.isBounded_range_integral μs (fun i ↦ f.bochnerIntegralExists (μs i))
  have bdd_above := BddAbove.isBoundedUnder L.univ_mem (by simpa using obs.bddAbove)
  have bdd_below := BddBelow.isBoundedUnder L.univ_mem (by simpa using obs.bddBelow)
  apply tendsto_of_le_liminf_of_limsup_le _ _ bdd_above bdd_below
  · have key := h _ (f.norm_sub_nonneg)
    simp_rw [f.integral_const_sub ‖f‖] at key
    simp only [probReal_univ, smul_eq_mul, one_mul] at key
    have := limsup_const_sub L (fun i ↦ integral (μs i) f (f.bochnerIntegralExists (μs i))) ‖f‖
      bdd_above.isCobounded_ge bdd_below
    rwa [this, _root_.sub_le_sub_iff_left ‖f‖] at key
  · have key := h _ (f.add_norm_nonneg)
    simp_rw [f.integral_add_const ‖f‖] at key
    simp only [probReal_univ, smul_eq_mul, one_mul] at key
    have := limsup_add_const L (fun i ↦ integral (μs i) f (f.bochnerIntegralExists (μs i))) ‖f‖
      bdd_above bdd_below.isCobounded_le
    rwa [this, add_le_add_iff_right] at key

lemma tendsto_integral_of_forall_integral_le_liminf_integral {ι : Type*} {L : Filter ι}
    {μ : Measure X} [IsProbabilityMeasure μ] {μs : ι → Measure X} [∀ i, IsProbabilityMeasure (μs i)]
    (h : ∀ f : X →ᵇ ℝ, 0 ≤ f → integral μ f (f.bochnerIntegralExists μ) ≤
      L.liminf (fun i ↦ integral (μs i) f (f.bochnerIntegralExists (μs i))))
    (f : X →ᵇ ℝ) :
    Tendsto (fun i ↦ integral (μs i) f (f.bochnerIntegralExists (μs i))) L
      (𝓝 (integral μ f (f.bochnerIntegralExists μ))) := by
  rcases eq_or_neBot L with rfl | hL
  · simp only [tendsto_bot]
  have obs := f.isBounded_range_integral μs (fun i ↦ f.bochnerIntegralExists (μs i))
  have bdd_above := BddAbove.isBoundedUnder L.univ_mem (by simpa using obs.bddAbove)
  have bdd_below := BddBelow.isBoundedUnder L.univ_mem (by simpa using obs.bddBelow)
  apply @tendsto_of_le_liminf_of_limsup_le ℝ ι _ _ _ L
    (fun i ↦ integral (μs i) f (f.bochnerIntegralExists (μs i)))
    (integral μ f (f.bochnerIntegralExists μ))
  · have key := h _ (f.add_norm_nonneg)
    simp_rw [f.integral_add_const ‖f‖] at key
    simp only [probReal_univ, smul_eq_mul, one_mul] at key
    have := liminf_add_const L (fun i ↦ integral (μs i) f (f.bochnerIntegralExists (μs i))) ‖f‖
      bdd_above.isCobounded_ge bdd_below
    rwa [this, add_le_add_iff_right] at key
  · have key := h _ (f.norm_sub_nonneg)
    simp_rw [f.integral_const_sub ‖f‖] at key
    simp only [probReal_univ, smul_eq_mul, one_mul] at key
    have := liminf_const_sub L (fun i ↦ integral (μs i) f (f.bochnerIntegralExists (μs i))) ‖f‖
      bdd_above bdd_below.isCobounded_le
    rwa [this, sub_le_sub_iff_left] at key
  · exact bdd_above
  · exact bdd_below

end tendsto_integral

end BoundedContinuousFunction
