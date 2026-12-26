/-
Copyright (c) 2024 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Moritz Doll, Yi-Jing Tseng
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.Inversion

/-!
# Fourier transform on Schwartz functions

The Fourier transform acts on the whole Schwartz space as soon as each Schwartz
function has a target-valued Fourier integral at every frequency. The continuous linear
map accepts precisely this evidence. For a Banach target the transform and its inverse
are available using the usual notation.

## Main statements
* `SchwartzMap.fderivCLM_fourier_eq`: The derivative of the Fourier transform is given by the
  Fourier transform of the multiplication with `-(2 * π * Complex.I) • innerSL ℝ`.
* `SchwartzMap.lineDerivOp_fourier_eq`: The line derivative of the Fourier transform is given by the
  Fourier transform of the multiplication with `-(2 * π * Complex.I) • (inner ℝ · m)`.
* `SchwartzMap.hasBochnerIntegral_bilin_fourier_iff`: The Fourier transform is self-adjoint.
* `SchwartzMap.integral_inner_fourier_fourier`: Plancherel's theorem for Schwartz functions.

-/

@[expose] public section

open Real MeasureTheory MeasureTheory.Measure
open scoped FourierTransform ComplexInnerProductSpace

noncomputable section

namespace SchwartzMap

variable
  (𝕜 : Type*) [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace 𝕜 E] [SMulCommClass ℂ 𝕜 E]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [SigmaAlgebra V] [BorelSpace V]

section definition
open VectorFourier

/-- For a continuous-linear-map-valued function on a finite-dimensional source,
existence of the integral can be checked on a basis. -/
private lemma exists_clm_of_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : V → V →L[ℝ] W}
    (h : ∀ y, BochnerIntegralExists (fun x ↦ A x y) volume) :
    BochnerIntegralExists A volume := by
  let b := Module.finBasis ℝ V
  let P := fun i ↦ ContinuousLinearMap.smulRightL ℝ V W (b.coord i).toContinuousLinearMap
  have hs := BochnerIntegralExists.sum (s := Finset.univ) fun i _ ↦
    (h (b i)).continuousLinearMap (P i)
  refine hs.congr (ae_of_all _ fun x ↦ ?_)
  ext y
  simp only [Finset.sum_apply, Function.comp_apply, _root_.sum_apply]
  change (∑ i, b.repr y i • A x (b i)) = A x y
  simpa only [_root_.map_sum, map_smul] using congrArg (A x) (b.sum_repr y)

private lemma exists_cmlm_of_apply {n : ℕ} {A : V → V [×n]→L[ℝ] E}
    (h : ∀ m, BochnerIntegralExists (fun x ↦ A x m) volume) :
    BochnerIntegralExists A volume := by
  induction n with
  | zero =>
    let e := continuousMultilinearCurryFin0 ℝ V E
    have he := (h 0).continuousLinearMap e.symm.toLinearIsometry.toContinuousLinearMap
    refine he.congr (ae_of_all _ fun x ↦ ?_)
    exact e.symm_apply_apply (A x)
  | succ n ih =>
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ V) E
    have he : BochnerIntegralExists (fun x ↦ e (A x)) volume :=
      exists_clm_of_apply fun y ↦ ih (A := fun x ↦ e (A x) y) fun m ↦ h (Fin.cons y m)
    exact (he.continuousLinearMap e.symm.toLinearIsometry.toContinuousLinearMap).congr
      (ae_of_all _ fun x ↦ e.symm_apply_apply (A x))

/-- Scalar polynomial weights preserve Schwartz functions. Thus knowing all their
Fourier integrals also suffices for the multilinear moments needed for smoothness. -/
theorem fourierMoment_mem_fourierDomain (hF : ∀ f : 𝓢(V, E), ⇑f ∈ Real.fourierDomain V E)
    (f : 𝓢(V, E)) (n : ℕ) :
    (fun v ↦ fourierPowSMulRight (innerSL ℝ) f v n) ∈
      Real.fourierDomain V (V [×n]→L[ℝ] E) := by
  apply Real.mem_fourierDomain_iff.mpr
  intro w
  apply exists_cmlm_of_apply
  intro m
  let p := fun v : V ↦ ∏ i : Fin n, inner ℝ v (m i)
  have hp : p.HasTemperateGrowth := by
    unfold p
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; fun_prop
    | @insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (show (inner ℝ · (m a)).HasTemperateGrowth by fun_prop).mul ih
  let g := (-(2 * π * Complex.I)) ^ n • smulLeftCLM E p hp f
  have h := Real.mem_fourierDomain_iff.mp (hF g) w
  exact h.congr (ae_of_all _ fun _ ↦ rfl)

/-- The Fourier transform on the whole Schwartz space, provided that every Schwartz
function has target-valued Fourier integrals at all frequencies. -/
def fourierTransformCLM (hF : ∀ f : 𝓢(V, E), ⇑f ∈ Real.fourierDomain V E) :
    𝓢(V, E) →L[𝕜] 𝓢(V, E) := by
  let F := fun f : 𝓢(V, E) ↦ (⟨f, hF f⟩ : Real.fourierDomain V E)
  refine mkCLM (fun f ↦ 𝓕 (F f)) ?_ ?_ ?_ ?_
  · intro f g x
    exact (Real.hasFourierIntegral_fourier (F (f + g)) x).unique
      (HasFourierIntegral.add (Real.hasFourierIntegral_fourier (F f) x)
        (Real.hasFourierIntegral_fourier (F g) x))
  · intro c f x
    apply (Real.hasFourierIntegral_fourier (F (c • f)) x).unique
    refine ((Real.hasFourierIntegral_fourier (F f) x).smul_of_comm c).congr
      (ae_of_all _ fun y ↦ ?_)
    exact (smul_comm (𝐞 (-inner ℝ y x) : ℂ) c (f y)).symm
  · exact fun f ↦ contDiff_fourier (F f) (fun n _ ↦ integrable_pow_mul volume f n)
      (fun n _ ↦ fourierMoment_mem_fourierDomain hF f n)
  · rintro ⟨k, n⟩
    have hpow := integrable_pow_neg_integrablePower (volume : Measure V)
    let C := integral volume (fun x : V ↦ (1 + ‖x‖) ^
      (- (integrablePower (volume : Measure V) : ℝ))) hpow.bochnerIntegralExists
    have hC : 0 ≤ C := integral_nonneg (fun x ↦ by positivity) hpow.bochnerIntegralExists
    refine ⟨Finset.range (n + integrablePower (volume : Measure V) + 1) ×ˢ Finset.range (k + 1),
      (2 * π) ^ n * (2 * n + 2) ^ k * (Finset.range (n + 1) ×ˢ Finset.range (k + 1)).card *
        2 ^ integrablePower (volume : Measure V) * C * 2, by positivity,
      fun f x ↦ ?_⟩
    let A := fun p : ℕ × ℕ ↦ fun v : V ↦ ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 f v‖
    let M := fun p : ℕ × ℕ ↦ integral volume (A p)
      (f.integrable_pow_mul_iteratedFDeriv volume p.1 p.2).bochnerIntegralExists
    have hM : HasBochnerIntegral (fourierMomentSum f n k)
        (∑ p ∈ Finset.range (n + 1) ×ˢ Finset.range (k + 1), M p) volume := by
      have h : ∀ p, HasBochnerIntegral (A p) (M p) volume := fun p ↦
        hasBochnerIntegral_integral (f.integrable_pow_mul_iteratedFDeriv volume p.1 p.2
          ).bochnerIntegralExists
      refine (HasBochnerIntegral.sum (fun p _ ↦ h p)).congr (ae_of_all _ fun v ↦ ?_)
      simp only [fourierMomentSum, A, Finset.sum_apply]
    apply (pow_mul_norm_iteratedFDeriv_fourier_le (F f) (f.smooth ⊤)
      (K := ⊤) (fun k n _ _ ↦ integrable_pow_mul_iteratedFDeriv _ f k n)
      (fun n _ ↦ fourierMoment_mem_fourierDomain hF f n) le_top le_top hM x).trans
    simp only [mul_assoc]
    gcongr
    calc
    _ ≤ ∑ _ ∈ Finset.range (n + 1) ×ˢ Finset.range (k + 1),
        2 ^ integrablePower (volume : Measure V) * C * 2 *
          (Finset.range (n + integrablePower (volume : Measure V) + 1) ×ˢ Finset.range (k + 1)).sup
          (schwartzSeminormFamily 𝕜 V E) f := by
      gcongr with p
      apply (f.integral_pow_mul_iteratedFDeriv_le 𝕜 ..).trans
      simp only [mul_assoc, two_mul]
      gcongr
      · have : (0, p.2) ∈ Finset.range (n + integrablePower (volume : Measure V) + 1) ×ˢ
            Finset.range (k + 1) := by simp_all
        apply Seminorm.le_def.mp (Finset.le_sup (f := fun p ↦ SchwartzMap.seminorm 𝕜 p.1 p.2) this)
      · have : (p.1 + integrablePower (volume : Measure V), p.2) ∈ Finset.range
            (n + integrablePower (volume : Measure V) + 1) ×ˢ Finset.range (k + 1) := by simp_all
        apply Seminorm.le_def.mp (Finset.le_sup (f := fun p ↦ SchwartzMap.seminorm 𝕜 p.1 p.2) this)
    _ = _ := by simp [mul_assoc]

/-- The continuous map acts by the pointwise Fourier integral. -/
theorem hasFourierIntegral_fourierTransformCLM (hF : ∀ f : 𝓢(V, E), ⇑f ∈ Real.fourierDomain V E)
    (f : 𝓢(V, E)) (w : V) :
    HasFourierIntegral 𝐞 volume (innerₗ V) f w (fourierTransformCLM 𝕜 hF f w) :=
  Real.hasFourierIntegral_fourier ⟨f, hF f⟩ w

variable [CompleteSpace E]

theorem mem_fourierDomain (f : 𝓢(V, E)) : ⇑f ∈ Real.fourierDomain V E :=
  Real.mem_fourierDomain_iff_integrable.mpr f.integrable

instance instFourierTransform : FourierTransform 𝓢(V, E) 𝓢(V, E) where
  fourier f := fourierTransformCLM ℂ mem_fourierDomain f

instance instFourierAdd : FourierAdd 𝓢(V, E) 𝓢(V, E) where
  fourier_add := ContinuousLinearMap.map_add _

instance instFourierSMul : FourierSMul 𝕜 𝓢(V, E) 𝓢(V, E) where
  fourier_smul := (fourierTransformCLM 𝕜 mem_fourierDomain).map_smul

instance instContinuousFourier : ContinuousFourier 𝓢(V, E) 𝓢(V, E) where
  continuous_fourier := ContinuousLinearMap.continuous _

lemma fourier_coe (f : 𝓢(V, E)) :
    ⇑(𝓕 f : 𝓢(V, E)) = 𝓕 f.integrable.fourierInput := rfl

@[simp]
theorem fourierTransformCLM_apply (f : 𝓢(V, E)) :
    fourierTransformCLM 𝕜 mem_fourierDomain f = 𝓕 f := rfl

instance instFourierTransformInv : FourierTransformInv 𝓢(V, E) 𝓢(V, E) where
  fourierInv := (compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := V)))
      ∘L (fourierTransformCLM ℂ mem_fourierDomain)

instance instFourierInvAdd : FourierInvAdd 𝓢(V, E) 𝓢(V, E) where
  fourierInv_add := ContinuousLinearMap.map_add _

instance instFourierInvSMul : FourierInvSMul 𝕜 𝓢(V, E) 𝓢(V, E) where
  fourierInv_smul := ((compCLMOfContinuousLinearEquiv 𝕜 (D := V) (E := V) (F := E)
    (LinearIsometryEquiv.neg ℝ (E := V))) ∘L (fourierTransformCLM 𝕜 mem_fourierDomain)).map_smul

instance instContinuousFourierInv : ContinuousFourierInv 𝓢(V, E) 𝓢(V, E) where
  continuous_fourierInv := ContinuousLinearMap.continuous _

lemma fourierInv_coe (f : 𝓢(V, E)) :
    ⇑(𝓕⁻ f : 𝓢(V, E)) = 𝓕⁻ f.integrable.fourierInput := rfl

lemma fourierInv_apply_eq (f : 𝓢(V, E)) :
    𝓕⁻ f = (compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := V))) (𝓕 f) := by
  rfl

instance instFourierPair : FourierPair 𝓢(V, E) 𝓢(V, E) where
  fourierInv_fourier_eq := by
    intro f
    ext x
    exact Real.fourierDomain.fourierInv_fourier_eq f.integrable.fourierInput
      (𝓕 f).mem_fourierDomain f.continuous.continuousAt

instance instFourierInvPair : FourierInvPair 𝓢(V, E) 𝓢(V, E) where
  fourier_fourierInv_eq := by
    intro f
    ext x
    exact Real.fourierDomain.fourier_fourierInv_eq f.integrable.fourierInput
      (𝓕 f).mem_fourierDomain f.continuous.continuousAt

end definition

variable [CompleteSpace E]

section eval

variable {𝕜' : Type*} [NormedField 𝕜']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [CompleteSpace G] [NormedSpace ℂ G]
  [NormedSpace 𝕜' G] [SMulCommClass ℝ 𝕜' G]

variable (𝕜') in
theorem fourier_evalCLM_eq (f : 𝓢(V, F →L[ℝ] G)) (m : F) :
    𝓕 (SchwartzMap.evalCLM 𝕜' V G m f) = SchwartzMap.evalCLM 𝕜' V G m (𝓕 f) := by
  ext x
  exact (fourier_continuousLinearMap_apply f.integrable.fourierInput m x).symm

end eval

section deriv

/-- The derivative of the Fourier transform is given by the Fourier transform of the multiplication
with `-(2 * π * Complex.I) • innerSL ℝ`. -/
theorem fderivCLM_fourier_eq (f : 𝓢(V, E)) :
    fderivCLM 𝕜 V E (𝓕 f) = 𝓕 (-(2 * π * Complex.I) • smulRightCLM ℂ E (innerSL ℝ) f) := by
  ext1 x
  have h : Integrable (fun v : V ↦ ‖v‖ * ‖f v‖) := by
    simpa using f.integrable_pow_mul volume 1
  let g := -(2 * π * Complex.I) • smulRightCLM ℂ E (innerSL ℝ) f
  exact congrFun (fderiv_fourier f.integrable.fourierInput h g.mem_fourierDomain) x

/-- The Fourier transform of the derivative is given by multiplication of
`(2 * π * Complex.I) • innerSL ℝ` with the Fourier transform. -/
theorem fourier_fderivCLM_eq (f : 𝓢(V, E)) :
    𝓕 (fderivCLM 𝕜 V E f) = (2 * π * Complex.I) • smulRightCLM ℂ E (innerSL ℝ) (𝓕 f) := by
  ext x m
  have h := Real.fourier_fderiv f.integrable.fourierInput f.differentiable
    (fderivCLM ℝ V E f).integrable x
  have he := (Real.hasFourierIntegral_fourier
    (fderivCLM 𝕜 V E f).integrable.fourierInput x).unique h
  change 𝓕 (fderivCLM 𝕜 V E f).integrable.fourierInput x m = _
  rw [he]
  simp [innerSL_apply_apply ℝ]
  rfl

open LineDeriv

/-- The line derivative in direction `m` of the Fourier transform is given by the Fourier transform
of the multiplication with `-(2 * π * Complex.I) • (inner ℝ · m)`. -/
theorem lineDerivOp_fourier_eq (f : 𝓢(V, E)) (m : V) :
    ∂_{m} (𝓕 f) = 𝓕 (-(2 * π * Complex.I) • (smulLeftCLM E (inner ℝ · m)) f) := by
  change SchwartzMap.evalCLM ℝ V E m (fderivCLM ℝ V E (𝓕 f)) = _
  rw [fderivCLM_fourier_eq, ← fourier_evalCLM_eq]
  congr

/-- The Fourier transform of line derivative in direction `m` is given by multiplication of
`(2 * π * Complex.I) • (inner ℝ · m)` with the Fourier transform. -/
theorem fourier_lineDerivOp_eq (f : 𝓢(V, E)) (m : V) :
    𝓕 (∂_{m} f) = (2 * π * Complex.I) • (smulLeftCLM E (inner ℝ · m)) (𝓕 f) := by
  change 𝓕 (SchwartzMap.evalCLM ℝ V E m (fderivCLM ℝ V E f)) = _
  ext
  simp [fourier_evalCLM_eq ℝ, fourier_fderivCLM_eq, innerSL_apply_apply ℝ]

/-- The line derivative in direction `m` of the inverse Fourier transform is given by the inverse
Fourier transform of the multiplication with `(2 * π * Complex.I) • (inner ℝ · m)`. -/
theorem lineDerivOp_fourierInv_eq (f : 𝓢(V, E)) (m : V) :
    ∂_{m} (𝓕⁻ f) = 𝓕⁻ ((2 * π * Complex.I) • (smulLeftCLM E (inner ℝ · m)) f) := by
  simp [fourierInv_apply_eq, lineDerivOp_compCLMOfContinuousLinearEquiv, lineDerivOp_fourier_eq]

/-- The inverse Fourier transform of line derivative in direction `m` is given by multiplication of
`-(2 * π * Complex.I) • (inner ℝ · m)` with the inverse Fourier transform. -/
theorem fourierInv_lineDerivOp_eq (f : 𝓢(V, E)) (m : V) :
    𝓕⁻ (∂_{m} f) = -(2 * π * Complex.I) • (smulLeftCLM E (inner ℝ · m)) (𝓕⁻ f) := by
  have : (inner ℝ · m).HasTemperateGrowth := by fun_prop
  simp [fourierInv_apply_eq, fourier_lineDerivOp_eq,
    smulLeftCLM_compCLMOfContinuousLinearEquiv ℂ this, Function.comp_def, smulLeftCLM_fun_neg this]

end deriv

section fubini

variable
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

variable [CompleteSpace F]

/-- Self-adjointness of the Fourier transform for a bilinear pairing.
Either integral exists if and only if the other does, with the same value. -/
theorem hasBochnerIntegral_bilin_fourier_iff (f : 𝓢(V, E)) (g : 𝓢(V, F))
    (M : E →L[ℂ] F →L[ℂ] G) {z : G} :
    HasBochnerIntegral (fun ξ ↦ M (𝓕 f ξ) (g ξ)) z volume ↔
      HasBochnerIntegral (fun x ↦ M (f x) (𝓕 g x)) z volume := by
  refine VectorFourier.hasIntegral_fourierIntegral_swap (L := innerₗ V) M.flip
    continuous_fourierChar continuous_inner f.integrable g.integrable ?_ ?_
  · exact ae_of_all _ fun ξ ↦ (Real.hasFourierIntegral_fourier f.integrable.fourierInput ξ
      ).continuousSemilinearMap (M.flip (g ξ))
  · filter_upwards with x
    have h := Real.hasFourierIntegral_fourier g.integrable.fourierInput x
    refine (h.continuousSemilinearMap (M (f x))).congr (ae_of_all _ fun ξ ↦ ?_)
    simp only [ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.map_smul_of_tower, innerₗ_apply_apply, real_inner_comm ξ]
    rfl

/-- Self-adjointness for multiplication by scalars. -/
theorem integral_fourier_smul_eq (f : 𝓢(V, ℂ)) (g : 𝓢(V, F)) :
    integral volume (fun ξ ↦ 𝓕 f ξ • g ξ)
      (pairing (ContinuousLinearMap.lsmul ℂ ℂ) (𝓕 f) g).integrable.bochnerIntegralExists =
    integral volume (fun x ↦ f x • 𝓕 g x)
      (pairing (ContinuousLinearMap.lsmul ℂ ℂ) f (𝓕 g)).integrable.bochnerIntegralExists :=
  ((hasBochnerIntegral_bilin_fourier_iff f g (.lsmul ℂ ℂ)).mpr
    (hasBochnerIntegral_integral _)).integral_eq

theorem integral_fourier_mul_eq (f g : 𝓢(V, ℂ)) :
    integral volume (fun ξ ↦ 𝓕 f ξ * g ξ)
      (pairing (ContinuousLinearMap.mul ℂ ℂ) (𝓕 f) g).integrable.bochnerIntegralExists =
    integral volume (fun x ↦ f x * 𝓕 g x)
      (pairing (ContinuousLinearMap.mul ℂ ℂ) f (𝓕 g)).integrable.bochnerIntegralExists :=
  integral_fourier_smul_eq f g

/-- Self-adjointness of the inverse Fourier transform for a bilinear pairing. -/
theorem hasBochnerIntegral_bilin_fourierInv_iff (f : 𝓢(V, E)) (g : 𝓢(V, F))
    (M : E →L[ℂ] F →L[ℂ] G) {z : G} :
    HasBochnerIntegral (fun ξ ↦ M (𝓕⁻ f ξ) (g ξ)) z volume ↔
      HasBochnerIntegral (fun x ↦ M (f x) (𝓕⁻ g x)) z volume := by
  simpa using (hasBochnerIntegral_bilin_fourier_iff (𝓕⁻ f) (𝓕⁻ g) M (z := z)).symm

theorem integral_fourierInv_smul_eq (f : 𝓢(V, ℂ)) (g : 𝓢(V, F)) :
    integral volume (fun ξ ↦ 𝓕⁻ f ξ • g ξ)
      (pairing (ContinuousLinearMap.lsmul ℂ ℂ) (𝓕⁻ f) g).integrable.bochnerIntegralExists =
    integral volume (fun x ↦ f x • 𝓕⁻ g x)
      (pairing (ContinuousLinearMap.lsmul ℂ ℂ) f (𝓕⁻ g)).integrable.bochnerIntegralExists :=
  ((hasBochnerIntegral_bilin_fourierInv_iff f g (.lsmul ℂ ℂ)).mpr
    (hasBochnerIntegral_integral _)).integral_eq

theorem integral_fourierInv_mul_eq (f g : 𝓢(V, ℂ)) :
    integral volume (fun ξ ↦ 𝓕⁻ f ξ * g ξ)
      (pairing (ContinuousLinearMap.mul ℂ ℂ) (𝓕⁻ f) g).integrable.bochnerIntegralExists =
    integral volume (fun x ↦ f x * 𝓕⁻ g x)
      (pairing (ContinuousLinearMap.mul ℂ ℂ) f (𝓕⁻ g)).integrable.bochnerIntegralExists :=
  integral_fourierInv_smul_eq f g

theorem hasBochnerIntegral_sesq_fourier_iff (f : 𝓢(V, E)) (g : 𝓢(V, F))
    (M : E →L⋆[ℂ] F →L[ℂ] G) {z : G} :
    HasBochnerIntegral (fun ξ ↦ M (𝓕 f ξ) (g ξ)) z volume ↔
      HasBochnerIntegral (fun x ↦ M (f x) (𝓕⁻ g x)) z volume := by
  refine VectorFourier.hasIntegral_fourierIntegral_swap (L := innerₗ V) M.flip
    continuous_fourierChar continuous_inner f.integrable g.integrable ?_ ?_
  · exact ae_of_all _ fun ξ ↦ (Real.hasFourierIntegral_fourier f.integrable.fourierInput ξ
      ).continuousSemilinearMap (M.flip (g ξ))
  · filter_upwards with x
    have h := Real.hasFourierIntegral_fourierInv g.integrable.fourierInput x
    refine (h.continuousSemilinearMap (M (f x))).congr (ae_of_all _ fun ξ ↦ ?_)
    simp only [ContinuousLinearMap.flip_apply, Circle.smul_def,
      innerₗ_apply_apply, real_inner_comm ξ, map_smul, map_smulₛₗ,
      ← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv, inv_inv]
    rfl

/-- Plancherel's theorem for a sesquilinear pairing. -/
theorem hasBochnerIntegral_sesq_fourier_fourier_iff (f : 𝓢(V, E)) (g : 𝓢(V, F))
    (M : E →L⋆[ℂ] F →L[ℂ] G) {z : G} :
    HasBochnerIntegral (fun ξ ↦ M (𝓕 f ξ) (𝓕 g ξ)) z volume ↔
      HasBochnerIntegral (fun x ↦ M (f x) (g x)) z volume := by
  simpa using hasBochnerIntegral_sesq_fourier_iff f (𝓕 g) M (z := z)

end fubini

section L1

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem norm_fourier_apply_le_toLp_one (f : 𝓢(V, F)) (x : V) :
    ‖𝓕 f x‖ ≤ ‖f.toLp 1‖ := by
  rw [norm_toLp_one]
  exact VectorFourier.norm_fourierIntegral_le_integral_norm
    (Real.mem_fourierDomain_iff.mp f.mem_fourierDomain x)

theorem norm_fourier_toBoundedContinuousFunction_le_toLp_one (f : 𝓢(V, F)) :
    ‖(𝓕 f).toBoundedContinuousFunction‖ ≤ ‖f.toLp 1‖ := by
  rw [BoundedContinuousFunction.norm_le (by positivity)]
  simpa using norm_fourier_apply_le_toLp_one f

theorem norm_fourier_Lp_top_leq_toLp_one (f : 𝓢(V, F)) :
    ‖(𝓕 f).toLp ⊤‖ ≤ ‖f.toLp 1‖ :=
  norm_toLp_top_le.trans (seminorm_le_bound ℝ 0 0 _ (by positivity)
    (by simpa using norm_fourier_apply_le_toLp_one f))

end L1

section L2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Plancherel's theorem for Schwartz functions. -/
@[simp] theorem integral_inner_fourier_fourier (f g : 𝓢(V, H)) :
    integral volume (fun ξ ↦ ⟪𝓕 f ξ, 𝓕 g ξ⟫)
      (hasBochnerIntegral_inner_toL2 (𝓕 f) (𝓕 g)).bochnerIntegralExists =
    integral volume (fun x ↦ ⟪f x, g x⟫)
      (hasBochnerIntegral_inner_toL2 f g).bochnerIntegralExists :=
  ((hasBochnerIntegral_sesq_fourier_fourier_iff f g (innerSL ℂ)).mpr
    (hasBochnerIntegral_integral _)).integral_eq

theorem inner_fourier_toL2_eq (f g : 𝓢(V, H)) :
    ⟪(𝓕 f).toLp 2, (𝓕 g).toLp 2⟫ = ⟪f.toLp 2, g.toLp 2⟫ := by
  exact (inner_toL2_toL2_eq (𝓕 f) (𝓕 g) volume).trans
    ((integral_inner_fourier_fourier f g).trans (inner_toL2_toL2_eq f g volume).symm)

theorem integral_norm_sq_fourier (f : 𝓢(V, H)) :
    integral volume (fun ξ ↦ ‖𝓕 f ξ‖ ^ 2)
      ((memLp_two_iff_integrable_sq_norm (𝓕 f).continuous.aestronglyMeasurable).mp
        ((𝓕 f).memLp 2 volume)).bochnerIntegralExists =
    integral volume (fun x ↦ ‖f x‖ ^ 2)
      ((memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).mp
        (f.memLp 2 volume)).bochnerIntegralExists := by
  have h (g : 𝓢(V, H)) : HasBochnerIntegral (fun x ↦ ‖g x‖ ^ 2)
      (⟪g.toLp 2, g.toLp 2⟫).re volume := by
    refine ((hasBochnerIntegral_inner_toL2 g g).continuousLinearMap Complex.reCLM).congr ?_
    filter_upwards with x
    simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  rw [(h (𝓕 f)).integral_eq, (h f).integral_eq, inner_fourier_toL2_eq]

@[simp] theorem norm_fourier_toL2_eq (f : 𝓢(V, H)) :
    ‖(𝓕 f).toLp 2‖ = ‖f.toLp 2‖ := by
  simp_rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_fourier_toL2_eq]

end L2

end SchwartzMap
