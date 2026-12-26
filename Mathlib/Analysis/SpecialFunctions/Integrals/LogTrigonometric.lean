/-
Copyright (c) 2025 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrability.LogMeromorphic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Integral of `log ∘ sin`

This file computes special values of the integral of `log ∘ sin`. Given that the indefinite integral
involves the dilogarithm, this can be seen as computing special values of `Li₂`.
-/

public section

open Filter Real MeasureTheory

open scoped Interval

private lemma hasIntervalIntegral_log_sin_pi {v : ℝ}
    (h : HasIntervalIntegral (fun x ↦ log (sin x)) v volume 0 (π / 2)) :
    HasIntervalIntegral (fun x ↦ log (sin x)) (v + v) volume 0 π := by
  have h' : HasIntervalIntegral (fun x ↦ log (sin x)) v volume (π - π) (π - π / 2) := by
    rwa [sub_self, show π - π / 2 = π / 2 by ring]
  exact h.trans (by simpa only [sin_pi_sub] using h'.comp_sub_left (d := π))

/--
The integral of `log ∘ sin` on `0 … π/2` equals `-log 2 * π / 2`.
-/
theorem integral_log_sin_zero_pi_div_two :
    intervalIntegral (fun x ↦ log (sin x)) 0 (π / 2) volume
      intervalIntegrable_log_sin.intervalIntegralExists = -log 2 * π / 2 := by
  obtain ⟨v, hv⟩ := (intervalIntegrable_log_sin (a := 0) (b := π / 2)).intervalIntegralExists
  change HasIntervalIntegral (fun x ↦ log (sin x)) v volume 0 (π / 2) at hv
  have hd : HasIntervalIntegral (fun x ↦ log (sin x)) (v + v) volume (2 * 0) (2 * (π / 2)) := by
    rw [mul_zero, mul_div_cancel₀]
    exact hasIntervalIntegral_log_sin_pi hv
  have h' : HasIntervalIntegral (fun x ↦ log (sin x)) v volume (π / 2 - π / 2) (π / 2 - 0) := by
    rwa [sub_self, sub_zero]
  have hc : HasIntervalIntegral (fun x ↦ log (cos x)) v volume 0 (π / 2) := by
    simpa only [sin_pi_div_two_sub] using h'.comp_sub_left (d := π / 2)
  have hconst : HasIntervalIntegral (fun _ ↦ log 2) (π / 2 * log 2) volume 0 (π / 2) := by
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
      hasIntervalIntegral_intervalIntegral (hasIntervalIntegral_const (μ := volume)
        (a := 0) (b := π / 2) (log 2)).intervalIntegralExists
  have hdouble := ((hd.comp_mul_left (by norm_num)).sub hconst).sub hc
  have he : v = (2 : ℝ)⁻¹ • (v + v) - π / 2 * log 2 - v := by
    apply hv.unique
    refine hdouble.congr_ae (EventuallyEq.symm ?_)
    apply ae_restrict_le_codiscreteWithin measurableSet_uIoc
    apply Filter.codiscreteWithin_mono (by tauto : Ι 0 (π / 2) ⊆ Set.univ)
    have t₀ : sin ⁻¹' {0}ᶜ ∈ Filter.codiscrete ℝ := by
      apply analyticOnNhd_sin.preimage_zero_mem_codiscrete (x := π / 2)
      simp
    have t₁ : cos ⁻¹' {0}ᶜ ∈ Filter.codiscrete ℝ := by
      apply analyticOnNhd_cos.preimage_zero_mem_codiscrete (x := 0)
      simp
    filter_upwards [t₀, t₁] with y h₁y h₂y
    have hs : sin y ≠ 0 := h₁y
    have ht : cos y ≠ 0 := h₂y
    simp only [Pi.sub_apply, sin_two_mul, log_mul (mul_ne_zero two_ne_zero hs) ht,
      log_mul two_ne_zero hs]
    ring
  rw [hv.intervalIntegral_eq]
  rw [smul_eq_mul] at he
  linarith

/--
The integral of `log ∘ sin` on `0 … π` equals `-log 2 * π`.
-/
theorem integral_log_sin_zero_pi :
    intervalIntegral (fun x ↦ log (sin x)) 0 π volume
      intervalIntegrable_log_sin.intervalIntegralExists = -log 2 * π := by
  have h := hasIntervalIntegral_log_sin_pi
    ((intervalIntegral_eq_iff_hasIntervalIntegral _).mp integral_log_sin_zero_pi_div_two)
  rw [h.intervalIntegral_eq]
  ring
