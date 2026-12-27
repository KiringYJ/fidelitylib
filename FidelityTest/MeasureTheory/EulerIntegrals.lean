/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Probability.Distributions.Cauchy

/-!
# Domains of Euler, Gaussian and Cauchy integrals
-/

open MeasureTheory Real Set
open scoped NNReal

noncomputable section

example (z : ℂ) : ¬ BochnerIntegralExists (fun x : ℝ ↦ (x : ℂ) ^ z)
    (volume.restrict (Ioi 0)) :=
  not_bochnerIntegralExists_Ioi_cpow z

example (s : ℂ) (hs : s.re ≤ 0) :
    ¬ BochnerIntegralExists (fun x : ℝ ↦ ↑(exp (-x)) * (x : ℂ) ^ (s - 1))
      (volume.restrict (Ioi 0)) :=
  fun h ↦ hs.not_gt (Complex.GammaIntegral_convergent_iff.mp h.integrable)

/--
error: Type mismatch
  Complex.GammaIntegral 0
has type
  0 < Complex.re 0 → ℂ
-/
#guard_msgs (substring := true) in
example : ℂ := Complex.GammaIntegral 0

example (s : ℂ) : Complex.partialGamma s 0 (by interval_integral_exists) = 0 :=
  intervalIntegral.integral_same

example (s : ℂ) (hs : 0 < s.re) :
    Complex.GammaIntegral s hs = Complex.Gamma s (Complex.Gamma_regular_of_re_pos hs) :=
  (Complex.Gamma_eq_integral hs).symm

example (s : ℂ) :
    ¬ IntervalIntegrable (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) *
      (1 - (x : ℂ)) ^ ((0 : ℂ) - 1)) volume 0 1 := by
  rw [Complex.betaIntegral_convergent_iff]
  simp

/--
error: Type mismatch
  u.betaIntegral v
has type
  0 < u.re → 0 < v.re → ℂ
-/
#guard_msgs (substring := true) in
example (u v : ℂ) : ℂ := Complex.betaIntegral u v

example (v : ℂ) :
    ¬ IntervalIntegrable (fun x : ℝ ↦ (x : ℂ) ^ (Complex.I - 1) *
      (1 - (x : ℂ)) ^ (v - 1)) volume 0 1 := by
  rw [Complex.betaIntegral_convergent_iff]
  simp

example (u v : ℂ) (hu : 0 < u.re) (hv : 0 < v.re) :
    Complex.betaIntegral v u hv hu = Complex.betaIntegral u v hu hv :=
  Complex.betaIntegral_symm u v hu hv

example (b : ℝ) (hb : b ≤ 0) :
    ¬ BochnerIntegralExists (fun x : ℝ ↦ exp (-b * x ^ 2)) volume :=
  fun h ↦ hb.not_gt (integrable_exp_neg_mul_sq_iff.mp h.integrable)

example : ¬ BochnerIntegralExists (fun x : ℝ ↦ Complex.exp (-Complex.I * (x : ℂ) ^ 2)) volume :=
  fun h ↦ (lt_irrefl 0) (integrable_cexp_neg_mul_sq_iff.mp h.integrable)

example : integral volume (fun x : ℝ ↦ exp (-(1 : ℝ) * x ^ 2))
    (integrable_exp_neg_mul_sq zero_lt_one).bochnerIntegralExists = √π := by
  simpa only [div_one₀] using integral_gaussian 1 zero_lt_one

-- The radial substitution also applies to positive exponents smaller than one.
example : HasBochnerIntegral (fun z : ℂ ↦ exp (-‖z‖ ^ (1 / 2 : ℝ)))
    (π * Gamma (2 / (1 / 2 : ℝ) + 1) (Gamma_regular_of_pos (by positivity))) volume :=
  Complex.hasBochnerIntegral_exp_neg_rpow one_half_pos

example (x₀ : ℝ) {γ : ℝ≥0} (hγ : γ ≠ 0) :
    HasBochnerIntegral (ProbabilityTheory.cauchyPDFReal x₀ γ hγ) 1 volume :=
  ProbabilityTheory.hasBochnerIntegral_cauchyPDFReal x₀ hγ

-- The layer cake formula tolerates negative values on an exceptional null set.
example (p : ℝ) (hp : 0 < p) (f : ℝ → ℝ) (hf : Measurable f)
    (h : ∀ x : ℝ, x ≠ 0 → 0 ≤ f x) :
    ∫⁻ x, ENNReal.ofReal (f x ^ p) =
      ENNReal.ofReal p * ∫⁻ t in Ioi 0, volume {x : ℝ | t ≤ f x} * ENNReal.ofReal (t ^ (p - 1)) :=
  lintegral_rpow_eq_lintegral_meas_le_mul volume ((volume.ae_ne 0).mono h) hf.aemeasurable hp
