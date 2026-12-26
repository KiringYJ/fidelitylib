/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Etienne Marion
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.SigmaAlgebra
public import Mathlib.Probability.Distributions.Gaussian.CharFun

public import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Measurable

/-!
# Multivariate Gaussian distributions

In this file we define the standard Gaussian distribution over a Euclidean space and multivariate
Gaussian distributions over `EuclideanSpace ℝ ι`.

## Main definitions

* `stdGaussian E`: Standard Gaussian distribution on a finite-dimensional real inner product space
  `E`. This is the random vector whose coordinates in an orthonormal basis are independent standard
  Gaussian.
* `multivariateGaussian μ S hS`: The multivariate Gaussian distribution on `EuclideanSpace ℝ ι`
  with mean `μ` and covariance matrix `S`, for a proof `hS` that `S` is positive semidefinite.

## Parameter domain

`multivariateGaussian μ S hS` takes a proof `hS : S.PosSemidef`, which includes the symmetry of
`S`. This is the exact domain of the Gaussian distribution with mean `μ` and covariance matrix
`S`: every covariance matrix is symmetric and positive semidefinite
(`isPosSemidef_covarianceBilin`), each such `S` is the covariance matrix of
`multivariateGaussian μ S hS` (`covarianceBilin_multivariateGaussian`), and a Gaussian measure is
determined by its mean and covariance (`IsGaussian.ext`). The formula
`x ↦ exp (⟪x, μ⟫ * I - x ⬝ᵥ S *ᵥ x / 2)` for the characteristic function only depends on the
symmetric part of `S`, so for a matrix `S` that is not symmetric it describes at most the
distribution whose covariance matrix is that symmetric part, not `S`.

A singular `S` is included. The distribution is then degenerate: it is supported by a proper
affine subspace and has no density with respect to the Lebesgue measure. [siegrist_random], §5.7,
includes these distributions by calling a random vector normal when each of its linear functionals
is normal, constants included, which is the definition of `IsGaussian`. For instance, the zero
matrix gives `Measure.dirac μ` (`multivariateGaussian_zero_cov`).

The proof is an explicit argument without a default value: a default would take the set in
`multivariateGaussian μ S s` as a proof.

## TODO

- Generalize `multivariateGaussian μ S hS` when `S` is a positive trace-class operator over a
  Hilbert space.

## References

* [K. Siegrist, *Probability, Mathematical Statistics, and Stochastic Processes*][siegrist_random]

## Tags

multivariate Gaussian distribution

-/

@[expose] public section

open MeasureTheory Matrix WithLp Module Complex
open scoped RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι]

section stdGaussian

/-! ### Standard Gaussian measure over a Euclidean space -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SigmaAlgebra E]

variable (E) in
/-- Standard Gaussian distribution on a finite-dimensional real inner product space `E`.
This is the random vector whose coordinates in an orthonormal basis are independent standard
Gaussian.

The definition uses `stdOrthonormalBasis ℝ E` but does not actually depend on the
basis, see `stdGaussian_eq_map_pi_orthonormalBasis`. -/
noncomputable
def stdGaussian [BorelSpace E] : Measure E :=
  (Measure.pi (fun _ : Fin (Module.finrank ℝ E) ↦ gaussianReal 0 1)).map
    (fun x ↦ ∑ i, x i • stdOrthonormalBasis ℝ E i)
    (Finset.measurable_sum _ (by fun_prop)).aemeasurable

variable [BorelSpace E]

instance isProbabilityMeasure_stdGaussian : IsProbabilityMeasure (stdGaussian E) := by
  rw [stdGaussian]
  infer_instance

lemma charFun_stdGaussian (t : E) :
    charFun (stdGaussian E) t = exp (- ‖t‖ ^ 2 / 2) := by
  let b := stdOrthonormalBasis ℝ E
  let F (x : Fin (Module.finrank ℝ E) → ℝ) := ∑ i, x i • b i
  have hm : Measurable F := Finset.measurable_sum _ (by fun_prop)
  have hf := HasBochnerIntegral.fintype_prod
    (μ := fun _ : Fin (Module.finrank ℝ E) ↦ gaussianReal 0 1)
    (f := fun i x ↦ cexp (⟪x, ⟪b i, t⟫⟫ * I))
    (v := fun i ↦ charFun (gaussianReal 0 1) ⟪b i, t⟫)
    (fun i ↦ hasBochnerIntegral_charFun _)
  have he : (∏ i, charFun (gaussianReal 0 1) ⟪b i, t⟫) = exp (- ‖t‖ ^ 2 / 2) := by
    simp only [charFun_gaussianReal, ofReal_zero, mul_zero, zero_mul, NNReal.coe_one,
      one_mul, zero_sub]
    rw [← exp_sum, Finset.sum_neg_distrib, ← ofReal_sum, ← Finset.sum_div,
      b.sum_sq_inner_right, neg_div₀, ofReal_neg]
  rw [← he]
  apply (hasBochnerIntegral_charFun t).unique
  refine HasBochnerIntegral.map (φ := F) ?_ hm.aemeasurable (by fun_prop)
  refine hf.congr (.of_forall fun x ↦ ?_)
  simp [F, sum_inner, real_inner_smul_left, ofReal_sum, Finset.mul_sum, exp_sum, mul_comm]

instance isGaussian_stdGaussian : IsGaussian (stdGaussian E) := by
  refine isGaussian_iff_gaussian_charFun.2 ⟨0, innerSL ℝ,
    LinearMap.BilinForm.isPosSemidef_iff.2 isPosSemidef_inner, ?_⟩
  simp [charFun_stdGaussian, neg_div₀, innerSL_apply_apply ℝ]

private lemma stdGaussian_parameters :
    (0 : E) = integral (stdGaussian E) id IsGaussian.integrable_id.bochnerIntegralExists ∧
      innerSL ℝ = covarianceBilin (stdGaussian E) (IsGaussian.varianceExists_dual _) := by
  refine gaussian_charFun_congr 0 _ ?_ ?_
  · exact LinearMap.BilinForm.isPosSemidef_iff.2 isPosSemidef_inner
  · simp [charFun_stdGaussian, neg_div₀, innerSL_apply_apply ℝ]

@[simp]
lemma integral_id_stdGaussian :
    integral (stdGaussian E) id IsGaussian.integrable_id.bochnerIntegralExists = 0 :=
  stdGaussian_parameters.1.symm

lemma covarianceBilin_stdGaussian :
    covarianceBilin (stdGaussian E) (IsGaussian.varianceExists_dual _) = innerSL ℝ :=
  stdGaussian_parameters.2.symm

lemma variance_dual_stdGaussian (L : StrongDual ℝ E) :
    variance L (stdGaussian E) (IsGaussian.varianceExists_dual _ L) = ‖L‖ ^ 2 := by
  obtain ⟨x, rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective L
  have h := covarianceBilin_self (IsGaussian.varianceExists_dual (stdGaussian E)) x
  rw [covarianceBilin_stdGaussian] at h
  rw [LinearIsometryEquiv.norm_map]
  exact h.symm.trans (real_inner_self_eq_norm_sq x)

@[simp]
lemma integral_strongDual_stdGaussian (L : StrongDual ℝ E) :
    integral (stdGaussian E) L (IsGaussian.integrable_dual _ L).bochnerIntegralExists = 0 := by
  rw [IsGaussian.integral_dual, integral_id_stdGaussian, map_zero]

lemma charFunDual_stdGaussian (L : StrongDual ℝ E) :
    charFunDual (stdGaussian E) L = exp (- ‖L‖ ^ 2 / 2) := by
  simp [IsGaussian.charFunDual_eq, variance_dual_stdGaussian, neg_div₀]

lemma stdGaussian_map {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [SigmaAlgebra F]
    [BorelSpace F] (f : E ≃ₗᵢ[ℝ] F) :
    haveI := f.finiteDimensional; (stdGaussian E).map f = stdGaussian F := by
  have := f.finiteDimensional
  apply Measure.ext_of_charFunDual
  ext L
  simp_rw [show ⇑f = f.toContinuousLinearEquiv.toContinuousLinearMap from rfl, charFunDual_map,
    charFunDual_stdGaussian, L.opNorm_comp_linearIsometryEquiv]

lemma map_pi_eq_stdGaussian :
    (Measure.pi (fun _ ↦ gaussianReal 0 1)).map (toLp 2) = stdGaussian (EuclideanSpace ℝ ι) := by
  apply Measure.ext_of_charFun (E := EuclideanSpace ℝ ι)
  ext t
  refine (charFun_pi (μ := fun _ : ι ↦ gaussianReal 0 1) t
    (fun i ↦ integrable_innerProbChar (t i))).trans ?_
  simp_rw [charFun_stdGaussian, charFun_gaussianReal, ← exp_sum,
    EuclideanSpace.real_norm_sq_eq]
  simp [div_eq_mul_inv₀, Finset.sum_mul]

/-- The definition of `stdGaussian` does not depend on the basis. -/
lemma stdGaussian_eq_map_pi_orthonormalBasis (b : OrthonormalBasis ι ℝ E) :
    stdGaussian E = (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map
      (fun x ↦ ∑ i, x i • b i) (Finset.measurable_sum _ (by fun_prop)).aemeasurable := by
  have : (fun (x : ι → ℝ) ↦ ∑ i, x i • b i) =
      ⇑((EuclideanSpace.basisFun ι ℝ).equiv b (Equiv.refl ι)) ∘ (toLp 2) := by
    simp_rw [← b.equiv_apply_euclideanSpace]
    rfl
  calc
    stdGaussian E = (stdGaussian (EuclideanSpace ℝ ι)).map
        ((EuclideanSpace.basisFun ι ℝ).equiv b (Equiv.refl ι)) :=
      (stdGaussian_map _).symm
    _ = ((Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (toLp 2)).map
        ((EuclideanSpace.basisFun ι ℝ).equiv b (Equiv.refl ι)) := by
      rw [map_pi_eq_stdGaussian]
    _ = (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map
        (⇑((EuclideanSpace.basisFun ι ℝ).equiv b (Equiv.refl ι)) ∘ toLp 2)
        (by fun_prop) :=
      Measure.map_map (by fun_prop) (by fun_prop)
    _ = (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (fun x ↦ ∑ i, x i • b i)
        (Finset.measurable_sum _ (by fun_prop)).aemeasurable :=
      Measure.map_congr (ae_of_all _ fun x ↦ congrFun this.symm x) (by fun_prop)

end stdGaussian

section multivariateGaussian

/-! ### Multivariate Gaussian measures over `ℝⁿ` -/

variable [DecidableEq ι]

/-- The multivariate Gaussian distribution on `EuclideanSpace ℝ ι` with mean `μ` and covariance
matrix `S`, for a positive semidefinite `S`. It is the image of the standard Gaussian distribution
under `x ↦ μ + A x` for the positive semidefinite square root `A = CFC.sqrt S`, which satisfies
`A * A = S`. -/
@[nolint unusedArguments]
noncomputable
def multivariateGaussian (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (_hS : S.PosSemidef) :
    Measure (EuclideanSpace ℝ ι) :=
  (stdGaussian (EuclideanSpace ℝ ι)).map (fun x ↦ μ + toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x)

@[simp]
lemma multivariateGaussian_zero_one :
    multivariateGaussian 0 (1 : Matrix ι ι ℝ) PosSemidef.one =
      stdGaussian (EuclideanSpace ℝ ι) := by
  simp [multivariateGaussian]

/-- The multivariate Gaussian distribution with zero covariance matrix is the Dirac measure at its
mean. -/
@[simp]
lemma multivariateGaussian_zero_cov (μ : EuclideanSpace ℝ ι) :
    multivariateGaussian μ 0 PosSemidef.zero = Measure.dirac μ := by
  simp [multivariateGaussian]

variable {μ : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}

instance isGaussian_multivariateGaussian (hS : S.PosSemidef) :
    IsGaussian (multivariateGaussian μ S hS) := by
  have h : (fun x ↦ μ + (toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) x) =
    (fun x ↦ μ + x) ∘ ((toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S))) := rfl
  simp only [multivariateGaussian]
  rw [Measure.map_congr (ae_of_all _ fun x ↦ congrFun h x) (by fun_prop),
    ← Measure.map_map (by fun_prop) (measurable_const_add μ).aemeasurable]
  infer_instance

@[simp]
lemma integral_id_multivariateGaussian (hS : S.PosSemidef) :
    integral (multivariateGaussian μ S hS) id IsGaussian.integrable_id.bochnerIntegralExists =
      μ := by
  let L := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hl : HasLaw (fun x ↦ μ + L x) (multivariateGaussian μ S hS)
      (stdGaussian (EuclideanSpace ℝ ι)) := ⟨by fun_prop, rfl⟩
  have hi := (integral_eq_iff_hasBochnerIntegral _).mp
    (integral_id_stdGaussian (E := EuclideanSpace ℝ ι))
  have he := (hasBochnerIntegral_const (μ := stdGaussian (EuclideanSpace ℝ ι)) μ).add
    (hi.continuousLinearMap L)
  rw [probReal_univ, one_smul, map_zero, add_zero] at he
  exact (hl.integral_eq IsGaussian.integrable_id.bochnerIntegralExists).symm.trans he.integral_eq

lemma covarianceBilin_multivariateGaussian (hS : S.PosSemidef) (x y : EuclideanSpace ℝ ι) :
    covarianceBilin (multivariateGaussian μ S hS) (IsGaussian.varianceExists_dual _) x y =
      x ⬝ᵥ S *ᵥ y := by
  let L := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have he : multivariateGaussian μ S hS =
      ((stdGaussian (EuclideanSpace ℝ ι)).map L).map (fun x ↦ μ + x) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  simp only [he]
  rw [covarianceBilin_map_const_add _ IsGaussian.memLp_two_id,
    covarianceBilin_map IsGaussian.memLp_two_id, covarianceBilin_stdGaussian]
  unfold L
  rw [innerSL_apply_apply,
    ContinuousLinearMap.adjoint_inner_left, IsSelfAdjoint.adjoint_eq,
    ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
      CFC.sqrt_mul_sqrt_self _ hS.nonneg, inner_toEuclideanCLM]
  · exact (CFC.sqrt_nonneg S).isSelfAdjoint.map _

lemma varianceExists_eval_multivariateGaussian (hS : S.PosSemidef) (i : ι) :
    VarianceExists (fun x ↦ x i) (multivariateGaussian μ S hS) :=
  IsGaussian.varianceExists_dual _ (EuclideanSpace.proj i)

lemma covariance_eval_multivariateGaussian (hS : S.PosSemidef) (i j : ι) :
    covariance (fun x ↦ x i) (fun x ↦ x j) (multivariateGaussian μ S hS)
      ((varianceExists_eval_multivariateGaussian hS i).covariance
        (varianceExists_eval_multivariateGaussian hS j)) = S i j := by
  have h := covarianceBilin_apply_eq_cov (IsGaussian.varianceExists_dual
    (multivariateGaussian μ S hS)) (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ j)
  rw [covarianceBilin_multivariateGaussian] at h
  simp only [EuclideanSpace.basisFun_inner] at h
  simpa using h.symm

lemma variance_eval_multivariateGaussian (hS : S.PosSemidef) (i : ι) :
    variance (fun x ↦ x i) (multivariateGaussian μ S hS)
      (varianceExists_eval_multivariateGaussian hS i) = S i i := by
  rw [← covariance_self (varianceExists_eval_multivariateGaussian hS i),
    covariance_eval_multivariateGaussian hS]

lemma measurePreserving_eval_multivariateGaussian (hS : S.PosSemidef) {i : ι} :
    MeasurePreserving (fun x ↦ x i) (multivariateGaussian μ S hS)
      (gaussianReal (μ i) (S i i).toNNReal) where
  measurable := by fun_prop
  map_eq := by
    have heval : (fun x : EuclideanSpace ℝ ι ↦ x i) =
        EuclideanSpace.proj i := (EuclideanSpace.coe_proj ℝ).symm
    rw [Measure.map_congr (ae_of_all _ fun x ↦ congrFun heval x) (by fun_prop),
      IsGaussian.map_eq_gaussianReal,
      IsGaussian.integral_dual]
    simp [variance_eval_multivariateGaussian hS]

lemma charFun_multivariateGaussian (hS : S.PosSemidef) (x : EuclideanSpace ℝ ι) :
    charFun (multivariateGaussian μ S hS) x =
      exp (⟪x, μ⟫ * I - x ⬝ᵥ S *ᵥ x / 2) := by
  simp [IsGaussian.charFun_eq', covarianceBilin_multivariateGaussian hS]

/-- If one restricts a multivariate Gaussian measure indexed by a finite set `I` to
coordinates indexed by `J ⊆ I`, one obtains the multivariate Gaussian measure whose
covariance matrix is given by the corresponding submatrix. -/
lemma measurePreserving_restrict₂_multivariateGaussian {ι : Type*} [DecidableEq ι] {I J : Finset ι}
    {μ : EuclideanSpace ℝ I} {S : Matrix I I ℝ} (hS : S.PosSemidef) (hJI : J ⊆ I) :
    MeasurePreserving (EuclideanSpace.restrict₂ hJI) (multivariateGaussian μ S hS)
      (multivariateGaussian (μ.restrict₂ hJI)
        (S.submatrix (fun i : J ↦ ⟨i.1, hJI i.2⟩) (fun i : J ↦ ⟨i.1, hJI i.2⟩))
        (hS.submatrix _)) where
  measurable := by fun_prop
  map_eq := by
    apply IsGaussian.ext
    · simp only [integral_id_multivariateGaussian]
      rw [ContinuousLinearMap.integral_id_map IsGaussian.integrable_id.bochnerIntegralExists]
      exact congrArg (EuclideanSpace.restrict₂ hJI) (integral_id_multivariateGaussian hS)
    rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun J ℝ).toBasis fun i j ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_map_apply_eq_cov, covarianceBilin_multivariateGaussian]
    have he (k : J) : (fun ω ↦ ⟪(EuclideanSpace.basisFun J ℝ).toBasis k,
        (EuclideanSpace.restrict₂ hJI) ω⟫) = (fun ω ↦ ω ⟨k, hJI k.2⟩) := by
      ext
      simp [PiLp.inner_apply]
    simp only [he]
    simpa using covariance_eval_multivariateGaussian (μ := μ) hS
      ⟨i, hJI i.2⟩ ⟨j, hJI j.2⟩

/-- The multivariate Gaussian distribution depends measurably on its mean and covariance
matrix. -/
@[fun_prop]
lemma _root_.Measurable.multivariateGaussian {α : Type*} {mα : SigmaAlgebra α}
    {μ : α → EuclideanSpace ℝ ι} {S : α → Matrix ι ι ℝ} (hμ : Measurable μ) (hS : Measurable S)
    (hS₀ : ∀ a, (S a).PosSemidef) :
    Measurable fun a ↦ multivariateGaussian (μ a) (S a) (hS₀ a) := by
  rw [Measure.measurable_measure]
  intro s hs
  simp only [ProbabilityTheory.multivariateGaussian]
  conv =>
    rhs
    intro a
    rw [Measure.map_apply hs (by fun_prop)]
  let A := {p : α × EuclideanSpace ℝ ι |
    μ p.1 + toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (S p.1)) p.2 ∈ s}
  exact measurable_measure_prodMk_left (s := A) <| hs.preimage (by fun_prop)

end multivariateGaussian

end ProbabilityTheory
