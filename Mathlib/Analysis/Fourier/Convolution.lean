/-
Copyright (c) 2025 Moritz Doll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Doll, Yi-Jing Tseng
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Measure.Prod

/-! # The Fourier transform of the convolution

The convolution is specified by a function of which almost every value is the
corresponding integral. At each frequency where both input Fourier integrals
exist, the output integral exists and equals the pairing of their values.
-/

@[expose] public section

variable {𝕜 R E F F₁ F₂ F₃ : Type*}

namespace Real

open MeasureTheory

open scoped Convolution RealInnerProductSpace

variable [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedAddCommGroup F₁] [NormedAddCommGroup F₂] [NormedAddCommGroup F₃]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [SigmaAlgebra E] [BorelSpace E]
  [NormedSpace 𝕜 F₁] [NormedSpace 𝕜 F₂] [NormedSpace 𝕜 F₃]

/-- The norm of the integrand of the convolution is integrable if the functions are integrable. -/
theorem integrable_prod_sub (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) {f₁ : E → F₁} {f₂ : E → F₂}
    (hf₁ : Integrable f₁) (hf₂ : Integrable f₂) :
    Integrable (fun (p : E × E) ↦ ‖B‖ * (‖f₁ (p.1 - p.2)‖ * ‖f₂ p.2‖)) (volume.prod volume) := by
  rw [Measure.prod_eq_productBySections (volume : Measure E) volume]
  simpa [mul_comm] using (hf₂.norm.convolution_integrand (.mul ℝ ℝ) hf₁.norm).const_mul ‖B‖

open FourierTransform VectorFourier

variable [NormedSpace ℂ F₃]

/-- A change of variables and Fubini identify the Fourier integral of an a.e. convolution
with the integral of the symmetric sections. -/
theorem fourier_bilin_convolution_eq_integral (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) {f₁ : E → F₁}
    {f₂ : E → F₂} (hf₁ : Integrable f₁) (hf₂ : Integrable f₂) (ξ : E) {u v : E → F₃} {z : F₃}
    (hu : ∀ᵐ x, HasConvolutionAt f₁ f₂ x B volume (u x))
    (hv : ∀ᵐ y, HasBochnerIntegral (fun x ↦ 𝐞 (-inner ℝ (y + x) ξ) • B (f₁ x) (f₂ y))
      (v y) volume) :
    HasFourierIntegral 𝐞 volume (innerₗ E) u ξ z ↔ HasBochnerIntegral v z volume := by
  let _ : Measure.IsNegInvariant (volume : Measure E) :=
    ⟨(LinearIsometryEquiv.neg ℝ (E := E)).measurePreserving.map_eq⟩
  let K : E × E → F₃ := fun p ↦ 𝐞 (-inner ℝ p.1 ξ) • B (f₁ (p.1 - p.2)) (f₂ p.2)
  have h₁ : HasBochnerSectionIntegrals K (fun x ↦ 𝐞 (-inner ℝ x ξ) • u x) volume volume := by
    filter_upwards [hu] with x hx
    exact (HasConvolutionAt.flip B hx).smul_of_comm (𝐞 (-inner ℝ x ξ) : ℂ)
  have h₂ : HasBochnerSectionIntegrals (K ∘ Prod.swap) v volume volume := by
    filter_upwards [hv] with y hy
    refine (hy.comp_measurePreserving (measurePreserving_sub_right volume y)).congr ?_
    filter_upwards with x
    simp [K, add_comm y]
  refine h₁.swap_iff h₂ ?_
  have hB := hf₂.convolution_integrand B.flip hf₁
  refine hB.mono ?_ ?_
  · exact continuous_fourierChar.comp (by fun_prop) |>.aestronglyMeasurable.smul
      hB.aestronglyMeasurable
  · filter_upwards with ⟨x, y⟩ using by simp [K]

variable [NormedSpace ℂ F₁] [NormedSpace ℂ F₂]

open ContinuousLinearMap

/-- The Fourier transform of a convolution at a frequency where the two input transforms
exist. The input and output spaces need not be complete. -/
theorem fourier_bilin_convolution_eq (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) {f₁ : E → F₁} {f₂ : E → F₂}
    {ξ : E} {a : F₁} {b : F₂} {u : E → F₃}
    (hf₁ : HasFourierIntegral 𝐞 volume (innerₗ E) f₁ ξ a)
    (hf₂ : HasFourierIntegral 𝐞 volume (innerₗ E) f₂ ξ b)
    (hu : ∀ᵐ x, HasConvolutionAt f₁ f₂ x B volume (u x)) :
    HasFourierIntegral 𝐞 volume (innerₗ E) u ξ (B a b) := by
  refine hasBochnerIntegral_convolution B hf₁ hf₂ ?_
  filter_upwards [hu] with x hx
  refine (hx.smul_of_comm (𝐞 (-inner ℝ x ξ) : ℂ)).congr (ae_of_all _ fun t ↦ ?_)
  have hc : 𝐞 (-inner ℝ (x - t) ξ) * 𝐞 (-inner ℝ t ξ) = 𝐞 (-inner ℝ x ξ) := by
    rw [← AddChar.map_add_eq_mul, inner_sub_left]
    congr 1
    abel
  simp only [innerₗ_apply_apply, Circle.smul_def, map_smul, smul_apply,
    smul_smul, ← Circle.coe_mul, hc]

/-- Scalar-valued first factor. -/
theorem fourier_smul_convolution_eq {f₁ : E → ℂ} {f₂ : E → F₁} {ξ : E}
    {a : ℂ} {b : F₁} {u : E → F₁}
    (hf₁ : HasFourierIntegral 𝐞 volume (innerₗ E) f₁ ξ a)
    (hf₂ : HasFourierIntegral 𝐞 volume (innerₗ E) f₂ ξ b)
    (hu : ∀ᵐ x, HasConvolutionAt f₁ f₂ x (lsmul ℂ ℂ) volume (u x)) :
    HasFourierIntegral 𝐞 volume (innerₗ E) u ξ (a • b) :=
  fourier_bilin_convolution_eq (lsmul ℂ ℂ) hf₁ hf₂ hu

variable [NormedRing R] [NormedSpace ℂ R] [IsScalarTower ℂ R R] [SMulCommClass ℂ R R]

/-- Algebra-valued multiplication. -/
theorem fourier_mul_convolution_eq {f₁ f₂ : E → R} {ξ : E} {a b : R} {u : E → R}
    (hf₁ : HasFourierIntegral 𝐞 volume (innerₗ E) f₁ ξ a)
    (hf₂ : HasFourierIntegral 𝐞 volume (innerₗ E) f₂ ξ b)
    (hu : ∀ᵐ x, HasConvolutionAt f₁ f₂ x (mul ℂ R) volume (u x)) :
    HasFourierIntegral 𝐞 volume (innerₗ E) u ξ (a * b) :=
  fourier_bilin_convolution_eq (mul ℂ R) hf₁ hf₂ hu

end Real

namespace SchwartzMap

variable [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [SigmaAlgebra E]
  [BorelSpace E]
  [NormedAddCommGroup F₁] [NormedSpace ℂ F₁] [NormedSpace 𝕜 F₁] [SMulCommClass ℂ 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℂ F₂] [NormedSpace 𝕜 F₂] [SMulCommClass ℂ 𝕜 F₂]
  [NormedAddCommGroup F₃] [NormedSpace ℂ F₃] [NormedSpace 𝕜 F₃] [SMulCommClass ℂ 𝕜 F₃]

variable [CompleteSpace F₁] [CompleteSpace F₂] [CompleteSpace F₃]

open FourierTransform

open scoped Convolution

/-- The bilinear convolution of Schwartz functions.

The continuity in the left argument is provided in `SchwartzMap.convolution_continuous_left`. -/
noncomputable
def convolution (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) : 𝓢(E, F₁) →ₗ[𝕜] 𝓢(E, F₂) →L[𝕜] 𝓢(E, F₃) where
  toFun f := fourierInvCLM 𝕜 𝓢(E, F₃) ∘L pairing B (𝓕 f) ∘L fourierCLM 𝕜 𝓢(E, F₂)
  map_add' := by simp [FourierTransform.fourier_add]
  map_smul' := by simp [FourierTransform.fourier_smul]

@[simp]
theorem convolution_flip (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) (f : 𝓢(E, F₁)) (g : 𝓢(E, F₂)) :
    convolution B.flip g f = convolution B f g := rfl

/-- The convolution is continuous in the left argument.

Note that since `𝓢(E, F)` is not a normed space, uncurried and curried continuity do not
coincide. -/
@[fun_prop]
theorem convolution_continuous_left (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) (g : 𝓢(E, F₂)) :
    Continuous (convolution B · g) := (convolution B.flip g).continuous

theorem fourier_convolution (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) (f : 𝓢(E, F₁)) (g : 𝓢(E, F₂)) :
    𝓕 (convolution B f g) = pairing B (𝓕 f) (𝓕 g) := by simp [convolution]

open MeasureTheory

omit [CompleteSpace F₁] [CompleteSpace F₂] in
/-- Schwartz functions are in `L²`, so their convolution integral exists at every point. -/
theorem convolutionExists (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) (f : 𝓢(E, F₁)) (g : 𝓢(E, F₂)) :
    ConvolutionExists f g B volume := by
  let _ : Measure.IsNegInvariant (volume : Measure E) :=
    ⟨(LinearIsometryEquiv.neg ℝ (E := E)).measurePreserving.map_eq⟩
  exact (ConvolutionIntegrable.of_memLp_memLp B (f.memLp 2 volume)
    (g.memLp 2 volume)).convolutionExists

theorem fourier_convolution_apply (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃)
    (f : 𝓢(E, F₁)) (g : 𝓢(E, F₂)) (x : E) :
    VectorFourier.HasFourierIntegral Real.fourierChar volume (innerₗ E)
      (fun y ↦ (f ⋆[B] g) y (convolutionExists B f g y)) x (𝓕 (convolution B f g) x) := by
  rw [fourier_convolution, pairing_apply_apply]
  exact Real.fourier_bilin_convolution_eq B
    (Real.hasFourierIntegral_fourier f.integrable.fourierInput x)
    (Real.hasFourierIntegral_fourier g.integrable.fourierInput x)
    (ae_of_all _ fun y ↦ hasConvolutionAt_convolution B (convolutionExists B f g y))

/-- The Schwartz convolution agrees everywhere with the pointwise convolution. -/
theorem convolution_apply (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) (f : 𝓢(E, F₁)) (g : 𝓢(E, F₂)) (x : E) :
    convolution B f g x = (f ⋆[B] g) x (convolutionExists B f g x) := by
  let u := fun y ↦ (f ⋆[B] g) y (convolutionExists B f g y)
  have hu (y : E) : HasConvolutionAt f g y B volume (u y) :=
    hasConvolutionAt_convolution B (convolutionExists B f g y)
  have hui : Integrable u :=
    f.integrable.integrable_convolution B g.integrable (ae_of_all _ hu)
  have huc : Continuous u :=
    BddAbove.continuous_convolution_right_of_integrable B
      ⟨SchwartzMap.seminorm ℝ 0 0 g, fun _ ⟨y, hy⟩ ↦ hy ▸ norm_le_seminorm ℝ g y⟩
      f.integrable g.continuous hu
  have h := Real.hasBochnerIntegral_fourierInv_fourier hui (𝓕 (convolution B f g)).integrable
    (ae_of_all _ (fourier_convolution_apply B f g)) (huc.continuousAt (x := x))
  have he := (Real.hasFourierIntegral_fourierInv
    (𝓕 (convolution B f g)).integrable.fourierInput x).unique h
  change 𝓕⁻ (𝓕 (convolution B f g)) x = u x at he
  simpa only [FourierTransform.fourierInv_fourier_eq] using he

end SchwartzMap
