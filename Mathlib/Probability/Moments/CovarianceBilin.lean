/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Etienne Marion
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Normed.Lp.SigmaAlgebra
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.CovarianceBilinDual

/-!
# Covariance in Hilbert spaces

Given a measure `μ` defined over a Banach space `E`, one can consider the associated covariance
bilinear form which maps `L₁ L₂ : StrongDual ℝ E` to `cov[L₁, L₂; μ]`. This is called
`covarianceBilinDual μ` and is defined in the `CovarianceBilinDual` file.

In the special case where `E` is a Hilbert space, each `L : StrongDual ℝ E` can be represented
as the scalar product against some element of `E`. This motivates the definition of
`covarianceBilin`, which is a continuous bilinear form mapping `x y : E` to
`cov[⟪x, ·⟫, ⟪y, ·⟫; μ]`.

## Main definitions

* `covarianceBilin μ`: the continuous bilinear form over `E` representing the covariance of a
  measure over `E`.
* `covarianceOperator μ`: the bounded operator over `E` such that
  `⟪covarianceOperator μ x, y⟫ = ∫ z, ⟪x, z⟫ * ⟪y, z⟫ ∂μ`.

## Tags

covariance, Hilbert space, bilinear form
-/

@[expose] public section

open MeasureTheory InnerProductSpace NormedSpace WithLp EuclideanSpace
open scoped RealInnerProductSpace

namespace ProbabilityTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SigmaAlgebra E] {μ : Measure E}

/-- The restriction of the dual covariance form to the image of the inner product map. -/
noncomputable def covarianceBilin (μ : Measure E)
    (h : ∀ L : StrongDual ℝ E, VarianceExists L μ) : E →L[ℝ] E →L[ℝ] ℝ :=
  ContinuousLinearMap.bilinearComp (covarianceBilinDual μ h)
    (toDualMap ℝ E).toContinuousLinearMap (toDualMap ℝ E).toContinuousLinearMap

@[simp]
lemma covarianceBilin_zero :
    covarianceBilin (0 : Measure E) (fun _ ↦ .zero_measure) = 0 := by
  ext x y
  simp [covarianceBilin]

section
variable (h : ∀ L : StrongDual ℝ E, VarianceExists L μ)

lemma covarianceBilin_eq_covarianceBilinDual (x y : E) :
    covarianceBilin μ h x y =
      covarianceBilinDual μ h (toDualMap ℝ E x) (toDualMap ℝ E y) := rfl

lemma covarianceBilin_apply (hi : BochnerIntegralExists id μ) (x y : E) :
    covarianceBilin μ h x y = integral μ
      (fun z ↦ ⟪x, z - integral μ id hi⟫ * ⟪y, z - integral μ id hi⟫)
      (by
        have hc := (h (toDualMap ℝ E x)).covariance (h (toDualMap ℝ E y))
        have he := hc.integrable_mul.bochnerIntegralExists
        simp only [centered_dual hi, Pi.mul_def] at he
        exact he) :=
  covarianceBilinDual_apply' h hi (toDualMap ℝ E x) (toDualMap ℝ E y)

lemma covarianceBilin_comm (x y : E) :
    covarianceBilin μ h x y = covarianceBilin μ h y x :=
  covarianceBilinDual_comm h _ _

lemma covarianceBilin_self (x : E) :
    covarianceBilin μ h x x = variance (fun u ↦ ⟪x, u⟫) μ (h (toDualMap ℝ E x)) :=
  covarianceBilinDual_self_eq_variance h (toDualMap ℝ E x)

lemma covarianceBilin_apply_eq_cov (x y : E) :
    covarianceBilin μ h x y = covariance (fun u ↦ ⟪x, u⟫) (fun u ↦ ⟪y, u⟫) μ
      ((h (toDualMap ℝ E x)).covariance (h (toDualMap ℝ E y))) :=
  covarianceBilinDual_eq_covariance h (toDualMap ℝ E x) (toDualMap ℝ E y)

@[simp]
lemma covarianceBilin_self_nonneg (x : E) : 0 ≤ covarianceBilin μ h x x :=
  covarianceBilinDual_self_nonneg h _

lemma isPosSemidef_covarianceBilin : (covarianceBilin μ h).toBilinForm.IsPosSemidef where
  eq := covarianceBilin_comm h
  nonneg := covarianceBilin_self_nonneg h

end

lemma covarianceBilin_real {μ : Measure ℝ} (h : ∀ L : StrongDual ℝ ℝ, VarianceExists L μ)
    (x y : ℝ) :
    covarianceBilin μ h x y = x * y * variance id μ (h (.id ℝ ℝ)) := by
  have hone : covarianceBilin μ h 1 1 = variance id μ (h (.id ℝ ℝ)) := by
    simpa [RCLike.inner_apply, Function.id_def] using covarianceBilin_self h 1
  calc
    _ = covarianceBilin μ h (x • 1) (y • 1) := by simp
    _ = _ := by
      rw [map_smul, map_smul, smul_apply, hone]
      simp only [smul_eq_mul]
      ring

lemma covarianceBilin_real_self {μ : Measure ℝ} (h : ∀ L : StrongDual ℝ ℝ, VarianceExists L μ)
    (x : ℝ) : covarianceBilin μ h x x = x ^ 2 * variance id μ (h (.id ℝ ℝ)) := by
  rw [covarianceBilin_real, pow_two]

lemma covarianceBilin_map_apply_eq_cov {Ω : Type*} [SigmaAlgebra Ω] {ν : Measure Ω}
    {X : Ω → E} (hX : AEMeasurable X ν)
    (h : ∀ L : StrongDual ℝ E, VarianceExists L (ν.map X hX)) (x y : E) :
    covarianceBilin (ν.map X hX) h x y = covariance (fun ω ↦ ⟪x, X ω⟫) (fun ω ↦ ⟪y, X ω⟫)
      ν (((h (toDualMap ℝ E x)).covariance (h (toDualMap ℝ E y))).comp hX) :=
  (covarianceBilin_apply_eq_cov h x y).trans
    (covariance_map_fun hX ((h (toDualMap ℝ E x)).covariance (h (toDualMap ℝ E y))))

section Map

variable [BorelSpace E]

lemma covarianceBilin_map {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [SigmaAlgebra F] [BorelSpace F] [SecondCountableTopology F] [CompleteSpace F]
    [CompleteSpace E] [IsFiniteMeasure μ] (h : MemLp id 2 μ) (L : E →L[ℝ] F) (u v : F) :
    covarianceBilin (μ.map L)
      ((memLp_map_measure_iff L.continuous.aemeasurable aestronglyMeasurable_id).mpr
        (L.comp_memLp' h)).varianceExists_dual u v =
      covarianceBilin μ h.varianceExists_dual (L.adjoint u) (L.adjoint v) := by
  rw [covarianceBilin_map_apply_eq_cov, covarianceBilin_apply_eq_cov]
  simp only [ContinuousLinearMap.adjoint_inner_left]

omit [InnerProductSpace ℝ E] in
theorem memLp_id_map_const_add [IsProbabilityMeasure μ] (c : E) (h : MemLp id 2 μ) :
    MemLp id 2 (μ.map (fun x ↦ c + x)) :=
  (measurableEmbedding_addLeft c).memLp_map_measure_iff.mpr <| (memLp_const c).add h

lemma covarianceBilin_map_const_add [IsProbabilityMeasure μ] (c : E) (h : MemLp id 2 μ) :
    covarianceBilin (μ.map (fun x ↦ c + x))
      (memLp_id_map_const_add c h).varianceExists_dual =
        covarianceBilin μ h.varianceExists_dual := by
  ext x y
  rw [covarianceBilin_map_apply_eq_cov, covarianceBilin_apply_eq_cov]
  have hc := (h.varianceExists_dual (toDualMap ℝ E x)).covariance
    (h.varianceExists_dual (toDualMap ℝ E y))
  change CovarianceExists (fun u ↦ ⟪x, u⟫) (fun u ↦ ⟪y, u⟫) μ at hc
  simp only [inner_add_right, add_comm ⟪x, c⟫, add_comm ⟪y, c⟫]
  rw [covariance_add_const_left (hc.symm.add_const_left ⟪y, c⟫).symm, covariance_add_const_right hc]

end Map

private lemma aemeasurable_toLp_pi {ι Ω : Type*} [Countable ι] {mΩ : SigmaAlgebra Ω}
    {μ : Measure Ω} {X : ι → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) μ) :
    AEMeasurable (fun ω ↦ toLp 2 (X · ω)) μ :=
  (AEMeasurable.of_eval hX).comp_aemeasurable
    (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.aemeasurable

theorem memLp_id_map_toLp_pi {ι Ω : Type*} [Fintype ι] {mΩ : SigmaAlgebra Ω}
    {μ : Measure Ω} {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 μ)
    (hmap : AEMeasurable (fun ω ↦ toLp 2 (X · ω)) μ) :
    MemLp id 2 (μ.map (fun ω ↦ toLp 2 (X · ω)) hmap) :=
  (memLp_map_measure_iff hmap aestronglyMeasurable_id).2 (MemLp.of_eval_piLp hX)

lemma covarianceBilin_apply_basisFun {ι Ω : Type*} [Fintype ι] {mΩ : SigmaAlgebra Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 μ) (i j : ι)
    (hmap : AEMeasurable (fun ω ↦ toLp 2 (X · ω)) μ := by
      exact aemeasurable_toLp_pi fun i ↦ (hX i).aemeasurable) :
    covarianceBilin (μ.map (fun ω ↦ toLp 2 (X · ω)) hmap)
      (memLp_id_map_toLp_pi hX hmap).varianceExists_dual (basisFun ι ℝ i) (basisFun ι ℝ j) =
      covariance (X i) (X j) μ (.of_memLp (hX i) (hX j)) := by
  rw [covarianceBilin_map_apply_eq_cov]
  simp only [basisFun_inner]

lemma covarianceBilin_apply_basisFun_self {ι Ω : Type*} [Fintype ι] {mΩ : SigmaAlgebra Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ι → Ω → ℝ} (hX : ∀ i, MemLp (X i) 2 μ) (i : ι)
    (hmap : AEMeasurable (fun ω ↦ toLp 2 (X · ω)) μ := by
      exact aemeasurable_toLp_pi fun i ↦ (hX i).aemeasurable) :
    covarianceBilin (μ.map (fun ω ↦ toLp 2 (X · ω)) hmap)
      (memLp_id_map_toLp_pi hX hmap).varianceExists_dual (basisFun ι ℝ i) (basisFun ι ℝ i) =
      variance (X i) μ (.of_memLp (hX i)) := by
  rw [covarianceBilin_apply_basisFun hX i i hmap, covariance_self (.of_memLp (hX i))]

lemma covarianceBilin_apply_pi {ι Ω : Type*} [Fintype ι] {mΩ : SigmaAlgebra Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : ι → Ω → ℝ}
    (hX : ∀ i, MemLp (X i) 2 μ) (x y : EuclideanSpace ℝ ι)
    (hmap : AEMeasurable (fun ω ↦ toLp 2 (X · ω)) μ := by
      exact aemeasurable_toLp_pi fun i ↦ (hX i).aemeasurable) :
    covarianceBilin (μ.map (fun ω ↦ toLp 2 (X · ω)) hmap)
      (memLp_id_map_toLp_pi hX hmap).varianceExists_dual x y =
      ∑ i, ∑ j, x i * y j * covariance (X i) (X j) μ (.of_memLp (hX i) (hX j)) := by
  nth_rw 1 [← (basisFun ι ℝ).sum_repr' x, ← (basisFun ι ℝ).sum_repr' y]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum,
    covarianceBilin_apply_basisFun hX _ _ hmap, basisFun_inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

section covarianceOperator

variable [CompleteSpace E]

/-- The covariance operator of the measure `μ`. This is the bounded operator `F : E →L[ℝ] E`
associated to the continuous bilinear form `B : E →L[ℝ] E →L[ℝ] ℝ` such that
`B x y = ∫ z, ⟪x, z⟫ * ⟪y, z⟫ ∂μ` (see `covarianceOperator_inner`). Namely we have
`B x y = ⟪F x, y⟫`.

Note that the bilinear form `B` is the _uncentered_ covariance bilinear form associated to the
measure `µ`, which is not to be confused with the covariance bilinear form defined earlier in this
file as `covarianceBilin μ`. -/
noncomputable def covarianceOperator (μ : Measure E)
    (h : ∀ L : StrongDual ℝ E, MemLp L 2 μ) : E →L[ℝ] E :=
  continuousLinearMapOfBilin <| ContinuousLinearMap.bilinearComp (uncenteredCovarianceBilinDual μ h)
    (toDualMap ℝ E).toContinuousLinearMap (toDualMap ℝ E).toContinuousLinearMap

@[simp]
lemma covarianceOperator_zero :
    covarianceOperator (0 : Measure E) (fun _ ↦ by simp) = 0 := by
  simp [covarianceOperator]

lemma covarianceOperator_inner (h : ∀ L : StrongDual ℝ E, MemLp L 2 μ) (x y : E) :
    ⟪covarianceOperator μ h x, y⟫ = integral μ (fun z ↦ ⟪x, z⟫ * ⟪y, z⟫)
      ((h (toDualMap ℝ E x)).integrable_mul (h (toDualMap ℝ E y))).bochnerIntegralExists := by
  rw [covarianceOperator, continuousLinearMapOfBilin_apply]
  exact uncenteredCovarianceBilinDual_apply h _ _

lemma covarianceOperator_apply (hμ : MemLp id 2 μ) (x : E) :
    covarianceOperator μ (fun L ↦ hμ.continuousLinearMap_comp L) x =
      integral μ (fun y ↦ ⟪x, y⟫ • y)
        (memLp_one_iff_integrable.mp (hμ.smul (hμ.const_inner x))).bochnerIntegralExists := by
  have hi : Integrable (fun y ↦ ⟪x, y⟫ • y) μ :=
    memLp_one_iff_integrable.mp (hμ.smul (hμ.const_inner x))
  apply ext_inner_right ℝ
  intro y
  rw [covarianceOperator_inner, real_inner_comm y _]
  have he := (toDualMap ℝ E y).integral_comp_comm hi.bochnerIntegralExists
  refine Eq.trans ?_ he
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
    ((hμ.const_inner x).integrable_mul (hμ.const_inner y)).bochnerIntegralExists
  simp

lemma isPositive_covarianceOperator (h : ∀ L : StrongDual ℝ E, MemLp L 2 μ) :
    (covarianceOperator μ h).toLinearMap.IsPositive := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · rw [ContinuousLinearMap.coe_coe, real_inner_comm _ x, covarianceOperator_inner,
      covarianceOperator_inner]
    exact integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
      ((h (toDualMap ℝ E x)).integrable_mul (h (toDualMap ℝ E y))).bochnerIntegralExists
  · simp only [ContinuousLinearMap.coe_coe, covarianceOperator_inner, RCLike.re_to_real]
    exact integral_nonneg (fun _ ↦ mul_self_nonneg _)
      ((h (toDualMap ℝ E x)).integrable_mul (h (toDualMap ℝ E x))).bochnerIntegralExists

end covarianceOperator

end ProbabilityTheory
