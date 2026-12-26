/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

/-! Exact domains and pointwise Fourier integrals. -/

open MeasureTheory VectorFourier Filter TopologicalSpace

open scoped FourierTransform Topology Convolution

/--
error: failed to synthesize
  FourierTransform (ℝ → ℂ) (ℝ → ℂ)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true`
command.
-/
#guard_msgs (whitespace := lax) in
#synth FourierTransform (ℝ → ℂ) (ℝ → ℂ)

/--
error: failed to synthesize
  FourierTransformInv (ℝ → ℂ) (ℝ → ℂ)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true`
command.
-/
#guard_msgs (whitespace := lax) in
#synth FourierTransformInv (ℝ → ℂ) (ℝ → ℂ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

example (f : Real.fourierDomain ℝ E) (w : ℝ) :
    𝓕 f w = fourierIntegral Real.fourierChar volume (innerₗ ℝ) f.val w
      (Real.mem_fourierDomain_iff.mp f.property w) :=
  rfl

example [CompleteSpace E] {f : ℝ → E} (hf : Integrable f) :
    Tendsto (𝓕 hf.fourierInput) (cocompact ℝ) (𝓝 (0 : E)) :=
  Real.zero_at_infty_fourier hf.fourierInput

example (w : ℝ) {μ : Measure ℝ} (hμ : ¬IsFiniteMeasure μ) :
    ¬FourierIntegralExists Real.fourierChar μ (innerₗ ℝ) (fun _ ↦ (1 : ℂ)) w := by
  intro h
  exact hμ ((integrable_const_iff_isFiniteMeasure one_ne_zero).mp
    ((Real.fourierIntegrand_integrable_iff w).mp h.integrable))

example (f : ℝ → ℂ) (x : ℝ) :
    HasConvolutionAt f 0 x (ContinuousLinearMap.mul ℂ ℂ) volume 0 :=
  hasConvolutionAt_zero_right

example (x : ℝ) {μ : Measure ℝ} (hμ : ¬IsFiniteMeasure μ) :
    ¬ConvolutionExistsAt (fun _ ↦ (1 : ℂ)) (fun _ ↦ (1 : ℂ)) x
      (ContinuousLinearMap.mul ℂ ℂ) μ := by
  intro h
  apply hμ
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℂ) ≠ 0)).mp
  simpa using h.integrable

example {f g u : ℝ → ℂ} {ξ : ℝ} {a b : ℂ}
    (hf : HasFourierIntegral Real.fourierChar volume (innerₗ ℝ) f ξ a)
    (hg : HasFourierIntegral Real.fourierChar volume (innerₗ ℝ) g ξ b)
    (hu : ∀ᵐ x, HasConvolutionAt f g x (ContinuousLinearMap.mul ℂ ℂ) volume (u x)) :
    HasFourierIntegral Real.fourierChar volume (innerₗ ℝ) u ξ (a * b) :=
  Real.fourier_mul_convolution_eq hf hg hu

example (f : ℝ → E) (μ : Measure ℝ) :
    FourierIntegralExists Real.fourierChar μ (innerₗ ℝ) f 0 ↔ BochnerIntegralExists f μ := by
  simp [FourierIntegralExists]

example {f u : ℝ → E} (hf : Integrable f) (hu : Integrable u)
    (h : ∀ᵐ w, HasFourierIntegral Real.fourierChar volume (innerₗ ℝ) f w (u w))
    (hv : ContinuousAt f 0) :
    HasBochnerIntegral u (f 0) volume := by
  simpa using Real.hasBochnerIntegral_fourierInv_fourier hf hu h hv

open scoped SchwartzMap

example :
    (∃! T : 𝓢(ℝ, E) →L[ℂ] 𝓢(ℝ, E), ∀ (f : 𝓢(ℝ, E)) (w : ℝ),
      HasFourierIntegral Real.fourierChar volume (innerₗ ℝ) f w (T f w)) ↔
      ∀ f : 𝓢(ℝ, E), ⇑f ∈ Real.fourierDomain ℝ E := by
  constructor
  · rintro ⟨T, hT, _⟩ f
    exact Real.mem_fourierDomain_iff.mpr fun w ↦ (hT f w).bochnerIntegralExists
  · intro hF
    refine ⟨SchwartzMap.fourierTransformCLM ℂ hF,
      SchwartzMap.hasFourierIntegral_fourierTransformCLM ℂ hF, ?_⟩
    intro T hT
    ext f w
    exact (hT f w).unique (SchwartzMap.hasFourierIntegral_fourierTransformCLM ℂ hF f w)
