/-
Copyright (c) 2024 Lawrence Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lawrence Wu
-/
module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.MellinTransform

/-!
# Mellin inversion formula

We derive the Mellin inversion formula as a consequence of the Fourier inversion formula.

## Main results
- `mellinInv_mellin_eq`: Mellin inversion recovers the value of a function at a point of
  continuity in the positive half-line.
-/

public section

open Real Complex Set MeasureTheory VectorFourier Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

open scoped FourierTransform RealInnerProductSpace Complex

private noncomputable def expPositive (x : ℝ) : Ioi (0 : ℝ) :=
  ⟨rexp x, mem_Ioi.mpr (Real.exp_pos x)⟩

private theorem continuous_expPositive : Continuous expPositive :=
  Real.continuous_exp.subtype_mk _

private theorem rexp_neg_deriv_aux :
    ∀ x ∈ univ, HasDerivWithinAt (rexp ∘ Neg.neg) (-rexp (-x)) univ x :=
  fun x _ ↦ mul_neg_one (rexp (-x)) ▸
    ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).hasDerivWithinAt

private theorem rexp_neg_image_aux : rexp ∘ Neg.neg '' univ = Ioi 0 := by
  rw [Set.image_comp, Set.image_univ_of_surjective neg_surjective, Set.image_univ, Real.range_exp]

private theorem rexp_neg_injOn_aux : univ.InjOn (rexp ∘ Neg.neg) :=
  Real.exp_injective.injOn.comp neg_injective.injOn (univ.mapsTo_univ _)

private theorem rexp_cexp_aux (x : ℝ) (s : ℂ) (f : E) :
    rexp (-x) • cexp (-↑x) ^ (s - 1) • f = cexp (-s * ↑x) • f := by
  change (rexp (-x) : ℂ) • _ = _ • f
  rw [← smul_assoc, smul_eq_mul]
  push_cast
  conv in cexp _ * _ => lhs; rw [← cpow_one (cexp _)]
  rw [← cpow_add _ _ (Complex.exp_ne_zero _), cpow_def_of_ne_zero (Complex.exp_ne_zero _),
    Complex.log_exp (by simp [pi_pos]) (by simpa using pi_nonneg)]
  ring_nf

/-- The Mellin integral gives a Fourier integral at the corresponding frequency in logarithmic
coordinates, without imposing any global domain assumption on the Fourier transform. -/
theorem HasMellin.hasFourierIntegral {f : Ioi (0 : ℝ) → E} {s : ℂ} {v : E} (h : HasMellin f s v) :
    HasFourierIntegral 𝐞 volume (innerₗ ℝ)
      (fun u : ℝ ↦ rexp (-s.re * u) • f ⟨rexp (-u), Real.exp_pos _⟩) (s.im / (2 * π)) v := by
  let f' : ℝ → E := Function.extend Subtype.val f 0
  have hf' (x : Ioi (0 : ℝ)) : f' x.val = f x :=
    Subtype.val_injective.extend_apply f _ x
  have hrestrict : (fun x : Ioi (0 : ℝ) ↦ f' x.val) = f := funext hf'
  rw [← hrestrict] at h ⊢
  have hi := (hasMellin_iff_hasBochnerIntegral (F := f')).mp h
  rw [← rexp_neg_image_aux, hasBochnerIntegral_image_iff_abs_deriv_smul
    MeasurableSet.univ rexp_neg_deriv_aux rexp_neg_injOn_aux, Measure.restrict_univ] at hi
  have hj : HasBochnerIntegral (fun u : ℝ ↦ cexp (-s * u) • f' (rexp (-u))) v volume := by
    simpa [rexp_cexp_aux] using hi
  refine hj.congr (ae_of_all _ (fun u ↦ ?_))
  change cexp (-s * u) • f' (rexp (-u)) =
    𝐞 (-⟪u, s.im / (2 * π)⟫) • (rexp (-s.re * u) • f' (rexp (-u)))
  rw [Circle.smul_def, Real.fourierChar_apply]
  trans Complex.exp (-s.im * u * I) • (rexp (-s.re * u) • f' (rexp (-u)))
  · conv => lhs; rw [← re_add_im s]
    rw [neg_add, add_mul, Complex.exp_add, mul_comm, ← smul_eq_mul, smul_assoc]
    norm_cast
    push_cast
    ring_nf
  congr
  simp [field]

/-- The value of the Mellin transform at an exponent as one checked Fourier integral. -/
theorem HasMellin.eq_fourier {f : Ioi (0 : ℝ) → E} {s : ℂ} {v : E} (h : HasMellin f s v) :
    v = VectorFourier.fourierIntegral 𝐞 volume (innerₗ ℝ)
      (fun u : ℝ ↦ rexp (-s.re * u) • f ⟨rexp (-u), Real.exp_pos _⟩) (s.im / (2 * π))
      h.hasFourierIntegral.bochnerIntegralExists :=
  h.hasFourierIntegral.integral_eq.symm

/-- A single value of the inverse Fourier integral suffices to recover the corresponding
inverse Mellin integral. -/
theorem hasMellinInv_of_fourierInv (σ : ℝ) (f : ℂ → E) (x : Ioi (0 : ℝ)) {v : E}
    (h : HasBochnerIntegral (fun y : ℝ ↦
      𝐞 ⟪y, -Real.log x.val⟫ • f (σ + 2 * π * y * I)) v volume) :
    HasMellinInv σ f x ((x.val : ℂ) ^ (-σ : ℂ) • v) := by
  have hi := Measure.hasBochnerIntegral_comp_inv_mul_left (2 * π)
    (ha := Real.two_pi_pos.ne'.isUnit) h
  rw [abs_of_pos Real.two_pi_pos] at hi
  have hj := hi.smul_of_comm ((x.val : ℂ) ^ (-σ : ℂ))
  rw [smul_comm] at hj
  refine hj.congr (ae_of_all _ (fun y ↦ ?_))
  have hx0 : (x.val : ℂ) ≠ 0 := ofReal_ne_zero.mpr x.property.ne'
  have hu : IsUnit (2 * π) := Real.two_pi_pos.ne'.isUnit
  have he : 2 * π * ((2 * π)⁻¹ * y) = y := by rw [mul_inv_cancel_left₀]
  have hc := congrArg Complex.ofReal he
  rw [ofReal_mul, ofReal_mul 2 π, ofReal_ofNat] at hc
  dsimp only
  rw [hc, neg_add, cpow_add _ _ hx0, mul_smul, Circle.smul_def,
    Real.fourierChar_apply]
  congr 2
  rw [cpow_def_of_ne_zero hx0, ← Complex.ofReal_log x.property.le]
  congr 1
  change ↑(2 * π * (-Real.log x.val * ((2 * π)⁻¹ * y))) * I = _
  rw [mul_left_comm, he]
  push_cast
  ring

theorem mellinInv_eq_fourierInv (σ : ℝ) (f : ℂ → E) (x : Ioi (0 : ℝ))
    (h : (fun y : ℝ ↦ f (σ + 2 * π * y * I)) ∈ fourierDomain ℝ E) :
    let F : fourierDomain ℝ E := ⟨fun y : ℝ ↦ f (σ + 2 * π * y * I), h⟩
    mellinInv σ f x (hasMellinInv_of_fourierInv σ f x
      (hasFourierIntegral_fourierInv F (-Real.log x.val))).mellinInvExists =
        (x.val : ℂ) ^ (-σ : ℂ) • 𝓕⁻ F (-Real.log x.val) := by
  exact (hasMellinInv_of_fourierInv σ f x
    (hasFourierIntegral_fourierInv ⟨_, h⟩ (-Real.log x.val))).mellinInv_eq

/-- Mellin inversion produces a target-valued integral at every point of continuity. Only
the values of the transform on the specified vertical line are required. -/
theorem hasMellinInv_mellin (σ : ℝ) (f : Ioi (0 : ℝ) → E) {x : Ioi (0 : ℝ)} {F : ℂ → E}
    (hM : ∀ y : ℝ, HasMellin f (σ + y * I) (F (σ + y * I)))
    (hF : VerticalIntegrable F σ) (hfx : ContinuousAt f x) :
    HasMellinInv σ F x (f x) := by
  let g := fun (u : ℝ) => rexp (-σ * u) • f (expPositive (-u))
  let G := fun (y : ℝ) ↦ F (σ + 2 * π * y * I)
  have hFourier (y : ℝ) : HasFourierIntegral 𝐞 volume (innerₗ ℝ) g y (G y) := by
    simpa [g, G, expPositive, mul_div_cancel_left₀] using
      (hM (2 * π * y)).hasFourierIntegral
  have hf : Integrable g := (fourierIntegrand_integrable_iff 0).mp (hFourier 0).integrable
  have hFf : Integrable G := by
    simpa [G, Function.comp_def, mul_comm _ (2 * π)] using
      hF.comp_mul_right' Real.two_pi_pos.ne'
  have hg : ContinuousAt g (-Real.log x.val) := by
    have hx : expPositive (- -Real.log x.val) = x :=
      Subtype.ext (by simp [expPositive, Real.exp_log x.property])
    refine ContinuousAt.fun_smul (by fun_prop) (ContinuousAt.comp (hx.symm ▸ hfx) ?_)
    exact continuous_expPositive.continuousAt.comp continuous_neg.continuousAt
  have hi := hasMellinInv_of_fourierInv σ F x
    (hasBochnerIntegral_fourierInv_fourier hf hFf (ae_of_all _ hFourier) hg)
  have he : (x.val : ℂ) ^ (-σ : ℂ) • g (-Real.log x.val) = f x := by
    have hx : expPositive (Real.log x.val) = x := Subtype.ext (Real.exp_log x.property)
    simp only [g, neg_neg, neg_mul_neg, hx]
    norm_cast
    rw [mul_comm σ, ← rpow_def_of_pos x.property, ← Complex.ofReal_cpow x.property.le]
    norm_cast
    have hpow : IsUnit (x.val ^ σ) := (rpow_pos_of_pos x.property σ).ne'.isUnit
    rw [← smul_assoc, smul_eq_mul, Real.rpow_neg x.property.le (hxy := hpow),
      inv_mul_cancel₀, one_smul]
  rwa [he] at hi

/-- Mellin inversion recovers the original value at a point of continuity. -/
theorem mellinInv_mellin_eq (σ : ℝ) (f : Ioi (0 : ℝ) → E) {x : Ioi (0 : ℝ)} {F : ℂ → E}
    (hM : ∀ y : ℝ, HasMellin f (σ + y * I) (F (σ + y * I)))
    (hF : VerticalIntegrable F σ) (hfx : ContinuousAt f x) :
    mellinInv σ F x (hasMellinInv_mellin σ f hM hF hfx).mellinInvExists = f x :=
  (hasMellinInv_mellin σ f hM hF hfx).mellinInv_eq
