/-
Copyright (c) 2025 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.HasLaw
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Independence of Gaussian random variables

In this file we prove some results linking Gaussian random variables and independence. It is
a well known fact that if `(X, Y)` is Gaussian, then `X` and `Y` are independent if their covariance
is zero. We prove many versions of this theorem in different settings: in Banach spaces,
Hilbert spaces, and for families of real random variables.

We also prove that independent Gaussian random variables are jointly Gaussian.

## Main statements

* `iIndepFun.hasGaussianLaw`: Independent Gaussian random variables are jointly Gaussian,
  indexed version.
* `IndepFun.hasGaussianLaw`: Independent Gaussian random variables are jointly Gaussian,
  product version.
* `HasGaussianLaw.iIndepFun_of_covariance_eq_zero`: If $(X_i)_{i \in \iota}$ are jointly Gaussian,
  then they are independent if for all $i \ne j$, $\mathrm{Cov}(X_i, X_j) = 0$.
* `HasGaussianLaw.indepFun_of_covariance_eq_zero`: If $(X, Y)$ is Gaussian,
  then $X$ and $Y$ are independent if $\mathrm{Cov}(X, Y) = 0$.

## Tags

Gaussian random variable
-/

open MeasureTheory WithLp Complex Finset ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} {mΩ : SigmaAlgebra Ω} {P : Measure Ω}

section Diagonal

namespace ContinuousLinearMap

section Pi

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  {L : (i : ι) → StrongDual ℝ (E i) →L[ℝ] StrongDual ℝ (E i) →L[ℝ] ℝ}

/-- Given `L i : (E i)' × (E i)' → ℝ` a family of continuous bilinear forms,
`diagonalStrongDualPi L` is the continuous bilinear form over `(Π i, E i)'`
which maps `(x, y) : (Π i, E i)' × (Π i, E i)'` to
`∑ i, L i (fun a ↦ x aᵢ) (fun a ↦ y aᵢ)`.

This is an implementation detail used in `iIndepFun.hasGaussianLaw`. -/
noncomputable
def diagonalStrongDualPi (L : (i : ι) → StrongDual ℝ (E i) →L[ℝ] StrongDual ℝ (E i) →L[ℝ] ℝ) :
    StrongDual ℝ (Π i, E i) →L[ℝ] StrongDual ℝ (Π i, E i) →L[ℝ] ℝ :=
  letI g : LinearMap.BilinForm ℝ (StrongDual ℝ (Π i, E i)) := LinearMap.mk₂ ℝ
    (fun x y ↦ ∑ i, L i (x ∘L (single ℝ E i)) (y ∘L (single ℝ E i)))
    (fun x y z ↦ by simp [sum_add_distrib])
    (fun c m n ↦ by simp [mul_sum])
    (fun x y z ↦ by simp [sum_add_distrib])
    (fun c m n ↦ by simp [mul_sum])
  LinearMap.mkContinuous₂ g (∑ i, ‖L i‖) <| by
    intro x y
    simp only [LinearMap.mk₂_apply, g]
    grw [norm_sum_le, sum_mul, sum_mul]
    gcongr with i _
    grw [le_opNorm₂]
    gcongr <;> grw [opNorm_comp_le, norm_single_le_one, mul_one]

lemma diagonalStrongDualPi_apply (x y : StrongDual ℝ (Π i, E i)) :
    diagonalStrongDualPi L x y = ∑ i, L i (x ∘L (.single ℝ E i)) (y ∘L (.single ℝ E i)) := rfl

lemma toBilinForm_diagonalStrongDualPi_apply (x y : StrongDual ℝ (Π i, E i)) :
    (diagonalStrongDualPi L).toBilinForm x y =
    ∑ i, (L i).toBilinForm (x ∘L (.single ℝ E i)) (y ∘L (.single ℝ E i)) := rfl

lemma isPosSemidef_diagonalStrongDualPi (hL : ∀ i, (L i).toBilinForm.IsPosSemidef) :
    (diagonalStrongDualPi L).toBilinForm.IsPosSemidef where
  eq x y := by
    simp_rw [toBilinForm_diagonalStrongDualPi_apply, fun i ↦ (hL i).eq]
  nonneg x := by
    rw [toBilinForm_diagonalStrongDualPi_apply]
    exact sum_nonneg fun i _ ↦ (hL i).nonneg _

end Pi

section Prod

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {L₁ : StrongDual ℝ E →L[ℝ] StrongDual ℝ E →L[ℝ] ℝ}
  {L₂ : StrongDual ℝ F →L[ℝ] StrongDual ℝ F →L[ℝ] ℝ}

/-- Given `L₁ : E' × E' → ℝ` and `L₂ : F' × F' → ℝ` two continuous bilinear forms,
`diagonalStrongDualProd L₁ L₂` is the continuous bilinear form over `(E × F)'`
which maps `(x, y) : (E × F)' × (E × F)'` to
`L₁ (fun (a, b) ↦ x a) (fun (a, b) ↦ y a) + L₂ (fun (a, b) ↦ x b) (fun (a, b) ↦ y b)`.

This is an implementation detail used in `IndepFun.hasGaussianLaw`. -/
noncomputable
def diagonalStrongDualProd
    (L₁ : StrongDual ℝ E →L[ℝ] StrongDual ℝ E →L[ℝ] ℝ)
    (L₂ : StrongDual ℝ F →L[ℝ] StrongDual ℝ F →L[ℝ] ℝ) :
    StrongDual ℝ (E × F) →L[ℝ] StrongDual ℝ (E × F) →L[ℝ] ℝ :=
  letI g : LinearMap.BilinForm ℝ (StrongDual ℝ (E × F)) := LinearMap.mk₂ ℝ
    (fun x y ↦ L₁ (x ∘L (inl ℝ E F)) (y ∘L (inl ℝ E F)) + L₂ (x ∘L (inr ℝ E F)) (y ∘L (inr ℝ E F)))
    (fun x y z ↦ by simp [add_add_add_comm])
    (fun c m n ↦ by simp [mul_add])
    (fun x y z ↦ by simp [add_add_add_comm])
    (fun c m n ↦ by simp [mul_add])
  LinearMap.mkContinuous₂ g (‖L₁‖ + ‖L₂‖) <| by
    intro x y
    simp only [LinearMap.mk₂_apply, g]
    grw [norm_add_le, add_mul, add_mul]
    gcongr
    · grw [le_opNorm₂]
      gcongr <;> grw [opNorm_comp_le, norm_inl_le_one, mul_one]
    · grw [le_opNorm₂]
      gcongr <;> grw [opNorm_comp_le, norm_inr_le_one, mul_one]

lemma diagonalStrongDualProd_apply (x y : StrongDual ℝ (E × F)) :
    diagonalStrongDualProd L₁ L₂ x y =
    L₁ (x ∘L (inl ℝ E F)) (y ∘L (inl ℝ E F)) + L₂ (x ∘L (inr ℝ E F)) (y ∘L (inr ℝ E F)) := rfl

lemma toBilinForm_diagonalStrongDualProd_apply (x y : StrongDual ℝ (E × F)) :
    (diagonalStrongDualProd L₁ L₂).toBilinForm x y =
    L₁.toBilinForm (x ∘L (inl ℝ E F)) (y ∘L (inl ℝ E F)) +
    L₂.toBilinForm (x ∘L (inr ℝ E F)) (y ∘L (inr ℝ E F)) := rfl

lemma isPosSemidef_diagonalStrongDualProd
    (h₁ : L₁.toBilinForm.IsPosSemidef) (h₂ : L₂.toBilinForm.IsPosSemidef) :
    (diagonalStrongDualProd L₁ L₂).toBilinForm.IsPosSemidef where
  eq x y := by
    simp_rw [toBilinForm_diagonalStrongDualProd_apply, h₁.eq, h₂.eq]
  nonneg x := by
    rw [toBilinForm_diagonalStrongDualProd_apply]
    exact add_nonneg (h₁.nonneg _) (h₂.nonneg _)

end Prod

end ContinuousLinearMap

end Diagonal

public section

namespace ProbabilityTheory

lemma covariance_mul_const_mul_const_eq_zero {X Y : Ω → ℝ} {hc : CovarianceExists X Y P}
    (h : covariance X Y P hc = 0) (c d : ℝ) :
    covariance (fun ω ↦ X ω * c) (fun ω ↦ Y ω * d) P (by
      simpa only [mul_comm c, mul_comm d] using (hc.symm.const_mul_left d).symm.const_mul_left c) =
        0 := by
  have hd : CovarianceExists X (fun ω ↦ Y ω * d) P := by
    simpa only [mul_comm d] using (hc.symm.const_mul_left d).symm
  rw [covariance_mul_const_left c hd, covariance_mul_const_right d hc, h, zero_mul, zero_mul]

private lemma covariance_inner_eval_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {Y : κ → Ω → ℝ}
    (hx : ∀ i, VarianceExists (X i) P) (hy : ∀ j, VarianceExists (Y j) P)
    (h : ∀ i j, covariance (X i) (Y j) P ((hx i).covariance (hy j)) = 0)
    (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ)
    (hc : CovarianceExists (fun ω ↦ ⟪x, toLp 2 (X · ω)⟫) (fun ω ↦ ⟪y, toLp 2 (Y · ω)⟫) P) :
    covariance (fun ω ↦ ⟪x, toLp 2 (X · ω)⟫) (fun ω ↦ ⟪y, toLp 2 (Y · ω)⟫) P hc = 0 := by
  let U := fun i ω ↦ x i * X i ω
  let V := fun j ω ↦ y j * Y j ω
  have hu : (fun ω ↦ ⟪x, toLp 2 (X · ω)⟫) =ᵐ[P] (fun ω ↦ ∑ i, U i ω) :=
    ae_of_all _ fun ω ↦ by simp [U, PiLp.inner_apply, mul_comm]
  have hv : (fun ω ↦ ⟪y, toLp 2 (Y · ω)⟫) =ᵐ[P] (fun ω ↦ ∑ j, V j ω) :=
    ae_of_all _ fun ω ↦ by simp [V, PiLp.inner_apply, mul_comm]
  have hU (i : ι) : MemLp (U i) 2 P := (hx i).memLp.const_mul _
  have hV (j : κ) : MemLp (V j) 2 P := (hy j).memLp.const_mul _
  refine (covariance_congr hu hv hc).trans ?_
  rw [covariance_fun_sum_fun_sum hU hV]
  refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ?_
  have hc' := (hx i).covariance (hy j)
  exact (covariance_const_mul_left (x i) (hc'.symm.const_mul_left (y j)).symm).trans (by
    rw [covariance_const_mul_right (y j) hc', h i j, mul_zero, mul_zero])

section iIndepFun

variable {ι : Type*} [Finite ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, SigmaAlgebra (E i)]
  [∀ i, CompleteSpace (E i)] [∀ i, BorelSpace (E i)] [∀ i, SecondCountableTopology (E i)]

section NormedSpace

variable [∀ i, NormedSpace ℝ (E i)] {X : Π i, Ω → (E i)}

/-- Independent Gaussian random variables are jointly Gaussian. -/
lemma iIndepFun.hasGaussianLaw (hX1 : ∀ i, HasGaussianLaw (X i) P) (hX2 : iIndepFun X P) :
    HasGaussianLaw (fun ω ↦ (X · ω)) P where
  isGaussian_map := by
    have := hX2.isProbabilityMeasure
    let := Fintype.ofFinite ι
    have hi (i : ι) : IsGaussian (P.map (X i) (hX1 i).aemeasurable) := (hX1 i).isGaussian_map
    rw [isGaussian_iff_gaussian_charFunDual]
    classical
    let m (i : ι) := integral (P.map (X i) (hX1 i).aemeasurable) id
      (IsGaussian.integrable_id (μ := P.map (X i) (hX1 i).aemeasurable)).bochnerIntegralExists
    refine ⟨m, .diagonalStrongDualPi (fun i ↦ covarianceBilinDual
        (P.map (X i) (hX1 i).aemeasurable) (IsGaussian.varianceExists_dual _)),
      isPosSemidef_diagonalStrongDualPi (fun _ ↦ isPosSemidef_covarianceBilinDual _), fun L ↦ ?_⟩
    rw [(iIndepFun_iff_charFunDual_pi (fun i ↦ (hX1 i).aemeasurable)).1 hX2]
    rw [← LinearMap.sum_single_apply E m, map_sum]
    simp only [ofReal_sum,
      sum_mul, diagonalStrongDualPi_apply, sum_div, ← sum_sub_distrib, exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ IsGaussian.charFunDual_eq' _

/-- If $(X_i)_{i \in \iota}$ are jointly Gaussian and uncorrelated, then they are independent. -/
lemma HasGaussianLaw.iIndepFun_of_covariance_strongDual (hX : HasGaussianLaw (fun ω i ↦ X i ω) P)
    (h : ∀ i j, i ≠ j → ∀ (L₁ : StrongDual ℝ (E i)) (L₂ : StrongDual ℝ (E j)),
      covariance (L₁ ∘ (X i)) (L₂ ∘ (X j)) P
        (((hX.eval i).varianceExists_dual L₁).covariance
          ((hX.eval j).varianceExists_dual L₂)) = 0) :
    iIndepFun X P := by
  have := hX.isProbabilityMeasure
  classical
  let := Fintype.ofFinite ι
  rw [iIndepFun_iff_charFunDual_pi fun i ↦ hX.aemeasurable.eval i]
  intro L
  let A (i : ι) := L ∘L single ℝ E i
  let Y (i : ι) := A i ∘ X i
  have he : L ∘ (fun ω ↦ (X · ω)) = ∑ i, Y i := by
    ext ω
    simp [Y, A, ← map_sum, LinearMap.sum_single_apply]
  have hy (i : ι) : VarianceExists (Y i) P := (hX.eval i).varianceExists_dual _
  have hs := HasBochnerIntegral.sum (s := Finset.univ)
    (u := Y) (z := fun i ↦ integral P (Y i) (hy i).integrable.bochnerIntegralExists)
    (fun i _ ↦ hasBochnerIntegral_integral (hy i).integrable.bochnerIntegralExists)
  have hm := (hasBochnerIntegral_integral
    (hX.varianceExists_dual L).integrable.bochnerIntegralExists).unique
      (hs.congr (ae_of_all _ fun ω ↦ congrFun he.symm ω))
  have hv : variance (L ∘ (fun ω ↦ (X · ω))) P (hX.varianceExists_dual L) =
      ∑ i, variance (Y i) P (hy i) := by
    refine (variance_congr (.of_forall fun ω ↦ congrFun he ω) (hX.varianceExists_dual L)).trans ?_
    rw [variance_sum fun i ↦ (hy i).memLp]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [sum_eq_single_of_mem i hi (fun j _ hij ↦ h i j hij.symm (A i) (A j))]
    exact covariance_self (hy i)
  rw [hX.charFunDual_map_eq, hm, hv]
  simp only [fun i ↦ (hX.eval i).charFunDual_map_eq, ← Complex.exp_sum, sum_sub_distrib,
    ← sum_mul, ← ofReal_sum, ← sum_div, Y, A]

end NormedSpace

section InnerProductSpace

variable [∀ i, InnerProductSpace ℝ (E i)]

/-- If $(X_i)_{i \in \iota}$ are jointly Gaussian and uncorrelated, then they are independent. -/
lemma HasGaussianLaw.iIndepFun_of_covariance_inner
    {X : Π i, Ω → (E i)} (hX : HasGaussianLaw (fun ω i ↦ X i ω) P)
    (h : ∀ i j, i ≠ j → ∀ (x : E i) (y : E j),
      covariance (fun ω ↦ ⟪x, X i ω⟫) (fun ω ↦ ⟪y, X j ω⟫) P
        (((hX.eval i).varianceExists_inner x).covariance ((hX.eval j).varianceExists_inner y)) =
          0) :
    iIndepFun X P :=
  hX.iIndepFun_of_covariance_strongDual fun i j hij L₁ L₂ ↦ by
    simpa using! h i j hij ((toDual ℝ (E i)).symm L₁) ((toDual ℝ (E j)).symm L₂)

end InnerProductSpace

section Real

/-- If $((X_{i,j})_{j \in \kappa_i})_{i \in \iota}$ are jointly Gaussian, then they are independent
if for all $i_1 \ne i_2 \in \iota$ and for all $j_1 \in \kappa_{i_1}, j_2 \in \kappa_{i_2}$,
$\mathrm{Cov}(X_{i_1, j_1}, X_{i_2, j_2}) = 0$. -/
lemma HasGaussianLaw.iIndepFun_of_covariance_eval {κ : ι → Type*} [∀ i, Finite (κ i)]
    {X : (i : ι) → κ i → Ω → ℝ} (hX : HasGaussianLaw (fun ω i j ↦ X i j ω) P)
    (h : ∀ i j, i ≠ j → ∀ k l, covariance (X i k) (X j l) P
      (by
        let (i : ι) := Fintype.ofFinite (κ i)
        exact ((hX.eval i).eval k).varianceExists.covariance ((hX.eval j).eval l).varianceExists) =
        0) :
    iIndepFun (fun i ω j ↦ X i j ω) P := by
  have := hX.isProbabilityMeasure
  have : (fun i ω j ↦ X i j ω) = fun i ↦ (ofLp ∘ (toLp 2 ∘ fun ω j ↦ X i j ω)) := by ext; simp
  rw [this]
  let (i : ι) := Fintype.ofFinite (κ i)
  let := Fintype.ofFinite ι
  refine (HasGaussianLaw.iIndepFun_of_covariance_inner ?_ fun i j hij x y ↦ ?_).comp _ (by fun_prop)
  · exact hX.map_equiv (.piCongrRight (fun _ ↦ (PiLp.continuousLinearEquiv 2 ℝ (fun _ ↦ ℝ)).symm))
  exact covariance_inner_eval_eq_zero
    (fun k ↦ ((hX.eval i).eval k).varianceExists)
    (fun l ↦ ((hX.eval j).eval l).varianceExists) (h i j hij) x y _

/-- If $(X_i)_{i \in \iota}$ are jointly Gaussian, then they are independent if for all $i \ne j$,
$\mathrm{Cov}(X_i, X_j) = 0$. -/
lemma HasGaussianLaw.iIndepFun_of_covariance_eq_zero {X : ι → Ω → ℝ}
    (hX : HasGaussianLaw (fun ω ↦ (X · ω)) P)
    (h : ∀ i j : ι, i ≠ j → covariance (X i) (X j) P
      ((hX.eval i).varianceExists.covariance (hX.eval j).varianceExists) = 0) :
    iIndepFun X P :=
  hX.iIndepFun_of_covariance_strongDual fun i j hij L₁ L₂ ↦ by
    simpa [Function.comp_def, ← toDual_symm_apply] using
      covariance_mul_const_mul_const_eq_zero (h i j hij)
        ((toDual ℝ ℝ).symm L₁) ((toDual ℝ ℝ).symm L₂)

end Real

end iIndepFun

section IndepFun

variable {E F : Type*}
    [NormedAddCommGroup E] [SigmaAlgebra E]
    [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [SigmaAlgebra F]
    [CompleteSpace F] [BorelSpace F] [SecondCountableTopology F]

omit [CompleteSpace E] [CompleteSpace F] [SecondCountableTopology E] in
/-- Independent Gaussian random variables are jointly Gaussian. -/
lemma IndepFun.hasGaussianLaw [NormedSpace ℝ E] [NormedSpace ℝ F] {X : Ω → E} {Y : Ω → F}
    (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P) (hXY : X ⟂ᵢ[P] Y) :
    HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P where
  isGaussian_map := by
    have := hX.isProbabilityMeasure
    have := hX.isGaussian_map
    have := hY.isGaussian_map
    rw [hXY.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable]
    infer_instance

/-- If $(X, Y)$ is Gaussian, then $X$ and $Y$ are independent if they are uncorrelated. -/
lemma HasGaussianLaw.indepFun_of_covariance_strongDual [NormedSpace ℝ E] [NormedSpace ℝ F]
    {X : Ω → E} {Y : Ω → F} (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (h : ∀ (L₁ : StrongDual ℝ E) (L₂ : StrongDual ℝ F), covariance (L₁ ∘ X) (L₂ ∘ Y) P
      ((hXY.fst.varianceExists_dual L₁).covariance (hXY.snd.varianceExists_dual L₂)) = 0) :
    IndepFun X Y P := by
  have := hXY.isProbabilityMeasure
  rw [indepFun_iff_charFunDual_prod hXY.fst.aemeasurable hXY.snd.aemeasurable]
  intro L
  let L₁ := L ∘L (.inl ℝ E F)
  let L₂ := L ∘L (.inr ℝ E F)
  have he : L ∘ (fun ω ↦ (X ω, Y ω)) = (L₁ ∘ X) + (L₂ ∘ Y) := by
    ext; simp [L₁, L₂, -comp_apply, ← comp_inl_add_comp_inr]
  have hx := hXY.fst.varianceExists_dual L₁
  have hy := hXY.snd.varianceExists_dual L₂
  have hm := (hasBochnerIntegral_integral
    (hXY.varianceExists_dual L).integrable.bochnerIntegralExists).unique
      (((hasBochnerIntegral_integral hx.integrable.bochnerIntegralExists).add
        (hasBochnerIntegral_integral hy.integrable.bochnerIntegralExists)).congr
          (ae_of_all _ fun ω ↦ congrFun he.symm ω))
  have hv := (variance_congr (ae_of_all _ fun ω ↦ congrFun he ω)
    (hXY.varianceExists_dual L)).trans (variance_add_of_exists hx hy)
  rw [h L₁ L₂, mul_zero, add_zero] at hv
  rw [hXY.charFunDual_map_eq, hXY.fst.charFunDual_map_eq, hXY.snd.charFunDual_map_eq,
    hm, hv, ← exp_add, sub_add_sub_comm, ← add_mul, ← ofReal_add, ← ofReal_add, ← add_div]

/-- If $(X, Y)$ is Gaussian, then $X$ and $Y$ are independent if they are uncorrelated. -/
lemma HasGaussianLaw.indepFun_of_covariance_inner [InnerProductSpace ℝ E] [InnerProductSpace ℝ F]
    {X : Ω → E} {Y : Ω → F} (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (h : ∀ x y, covariance (fun ω ↦ ⟪x, X ω⟫) (fun ω ↦ ⟪y, Y ω⟫) P
      ((hXY.fst.varianceExists_inner x).covariance (hXY.snd.varianceExists_inner y)) = 0) :
    IndepFun X Y P :=
  hXY.indepFun_of_covariance_strongDual fun L₁ L₂ ↦ by
    simpa using! h ((toDual ℝ E).symm L₁) ((toDual ℝ F).symm L₂)

/-- If $((X_i)_{i \in \iota}, (Y_j)_{j \in \kappa})$ is Gaussian, then $(X_i)_{i \in \iota}$ and
$(Y_j)_{j \in \kappa}$ are independent if for all $i \in \iota, j \in \kappa$,
$\mathrm{Cov}(X_i, Y_j) = 0$. -/
lemma HasGaussianLaw.indepFun_of_covariance_eval {ι κ : Type*} [Finite ι] [Finite κ]
    {X : ι → Ω → ℝ} {Y : κ → Ω → ℝ}
    (hXY : HasGaussianLaw (fun ω ↦ (fun i ↦ X i ω, fun j ↦ Y j ω)) P)
    (h : ∀ i j, covariance (X i) (Y j) P
      (by
        let := Fintype.ofFinite ι
        let := Fintype.ofFinite κ
        exact (hXY.fst.eval i).varianceExists.covariance (hXY.snd.eval j).varianceExists) = 0) :
    IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P := by
  have := hXY.isProbabilityMeasure
  have hX : (fun ω i ↦ X i ω) = (ofLp ∘ (toLp 2 ∘ fun ω i ↦ X i ω)) := by ext; simp
  have hY : (fun ω j ↦ Y j ω) = (ofLp ∘ (toLp 2 ∘ fun ω j ↦ Y j ω)) := by ext; simp
  rw [hX, hY]
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  refine IndepFun.comp (HasGaussianLaw.indepFun_of_covariance_inner ?_ fun x y ↦ ?_)
    (by fun_prop) (by fun_prop)
  · exact hXY.map_equiv (.prodCongr (PiLp.continuousLinearEquiv 2 ℝ (fun _ ↦ ℝ)).symm
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ ↦ ℝ)).symm)
  exact covariance_inner_eval_eq_zero
    (fun k ↦ (hXY.fst.eval k).varianceExists)
    (fun l ↦ (hXY.snd.eval l).varianceExists) h x y _

/-- If $(X, Y)$ is Gaussian, then $X$ and $Y$ are independent if $\mathrm{Cov}(X, Y) = 0$. -/
lemma HasGaussianLaw.indepFun_of_covariance_eq_zero {X Y : Ω → ℝ}
    (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P)
    (h : covariance X Y P (hXY.fst.varianceExists.covariance hXY.snd.varianceExists) = 0) :
    IndepFun X Y P :=
  hXY.indepFun_of_covariance_strongDual fun L₁ L₂ ↦ by
    simpa [Function.comp_def, ← toDual_symm_apply] using
      covariance_mul_const_mul_const_eq_zero h ((toDual ℝ ℝ).symm L₁) ((toDual ℝ ℝ).symm L₂)

end IndepFun

section AddSub

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SigmaAlgebra E] [BorelSpace E]
  [SecondCountableTopology E]

lemma iIndepFun.hasGaussianLaw_sum [CompleteSpace E] {ι : Type*} [Fintype ι] {X : ι → Ω → E}
    (hX1 : ∀ i, HasGaussianLaw (X i) P) (hX2 : iIndepFun X P) :
    HasGaussianLaw (∑ i, X i) P :=
  (hX2.hasGaussianLaw hX1).sum

lemma iIndepFun.hasGaussianLaw_fun_sum [CompleteSpace E] {ι : Type*} [Fintype ι] {X : ι → Ω → E}
    (hX1 : ∀ i, HasGaussianLaw (X i) P) (hX2 : iIndepFun X P) :
    HasGaussianLaw (fun ω ↦ ∑ i, X i ω) P :=
    (hX2.hasGaussianLaw hX1).fun_sum

lemma iIndepFun.hasGaussianLaw_add {X Y : Ω → E}
    (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P) (h : X ⟂ᵢ[P] Y) :
    HasGaussianLaw (X + Y) P :=
  (h.hasGaussianLaw hX hY).add

lemma iIndepFun.hasGaussianLaw_fun_add {X Y : Ω → E}
    (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P) (h : X ⟂ᵢ[P] Y) :
    HasGaussianLaw (fun ω ↦ X ω + Y ω) P :=
  (h.hasGaussianLaw hX hY).add

lemma iIndepFun.hasGaussianLaw_sub {X Y : Ω → E}
    (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P) (h : X ⟂ᵢ[P] Y) :
    HasGaussianLaw (X - Y) P :=
  (h.hasGaussianLaw hX hY).sub

lemma iIndepFun.hasGaussianLaw_fun_sub {X Y : Ω → E}
    (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P) (h : X ⟂ᵢ[P] Y) :
    HasGaussianLaw (fun ω ↦ X ω - Y ω) P :=
  (h.hasGaussianLaw hX hY).sub

/-- If `X` and `Y` are two Gaussian random variables such that `X` and `Y - X` are independent,
then `Y - X` is Gaussian.

This lemma is useful to prove that a process with independent increments and whose marginals
are Gaussian has Gaussian increments. -/
lemma IndepFun.hasGaussianLaw_sub_of_sub {X Y : Ω → E} (hX : HasGaussianLaw X P)
    (hY : HasGaussianLaw Y P) (h : IndepFun X (Y - X) P) :
    HasGaussianLaw (Y - X) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  rw [hasGaussianLaw_iff_charFunDual_map_eq (by fun_prop)]
  intro L
  have hx := hX.varianceExists_dual L
  have hy := hY.varianceExists_dual L
  have hv : VarianceExists (L ∘ (Y - X)) P := by
    rw [map_comp_sub]
    exact hy.sub hx
  refine ⟨hv, ?_⟩
  apply mul_left_cancel₀ (a := charFunDual (P.map X) L)
  · simp [hX.charFunDual_map_eq]
  rw [← h.charFunDual_map_add_eq_mul hX.aemeasurable (hY.aemeasurable.sub hX.aemeasurable)]
  have he : X + (Y - X) = Y := by ext; simp
  have he' : (L ∘ X) + (L ∘ (Y - X)) = L ∘ Y := by ext; simp
  have hi := (hasBochnerIntegral_integral hy.integrable.bochnerIntegralExists).unique
    (((hasBochnerIntegral_integral hx.integrable.bochnerIntegralExists).add
      (hasBochnerIntegral_integral hv.integrable.bochnerIntegralExists)).congr
        (ae_of_all _ fun ω ↦ congrFun he' ω))
  have hv' := (variance_congr (ae_of_all _ fun ω ↦ congrFun he'.symm ω) hy).trans
    ((h.comp L.continuous.measurable L.continuous.measurable).variance_add hx hv)
  simp only [he]
  rw [hX.charFunDual_map_eq, hY.charFunDual_map_eq, hi, hv', ← exp_add, sub_add_sub_comm,
    ← add_mul, ← ofReal_add, ← ofReal_add, ← add_div]

end AddSub

end ProbabilityTheory
