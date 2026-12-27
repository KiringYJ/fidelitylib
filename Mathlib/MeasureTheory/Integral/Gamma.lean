/-
Copyright (c) 2023 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Integrals involving the Gamma function

In this file, we collect several integrals over `ℝ` or `ℂ` that evaluate in terms of the
`Real.Gamma` function.

-/

public section

open Real Set MeasureTheory MeasureTheory.Measure

section real

/-- Scaling and a power substitution in Euler's integral. -/
theorem hasBochnerIntegral_rpow_mul_exp_neg_mul_rpow {p q b : ℝ}
    (hp : 0 < p) (hq : -1 < q) (hb : 0 < b) :
    HasBochnerIntegral (fun x : ℝ ↦ x ^ q * exp (-b * x ^ p))
      (b ^ (-(q + 1) / p) * (1 / p) * Gamma ((q + 1) / p)
        (Gamma_regular_of_pos (div_pos (by linarith) hp))) (volume.restrict (Ioi 0)) := by
  have ha : 0 < (q + 1) / p := div_pos (by linarith) hp
  have h := (hasBochnerIntegral_comp_rpow_Ioi _ hp.ne'
    (hasBochnerIntegral_rpow_mul_exp_neg_mul_Ioi ha hb)).smul (1 / p)
  have he : (1 / b) ^ ((q + 1) / p) = b ^ (-(q + 1) / p) := by
    rw [one_div₀, ← rpow_neg_one b (hx := hb.ne'.isUnit), ← rpow_mul hb.le, neg_one_mul, neg_div₀]
  rw [smul_eq_mul, he, ← mul_assoc, mul_comm (1 / p)] at h
  refine h.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Pi.smul_apply, smul_eq_mul, smul_eq_mul, abs_of_pos hp, ← mul_assoc,
    ← mul_assoc, ← mul_assoc (1 / p) p, one_div_mul_cancel, one_mul,
    ← rpow_mul hx.le, ← rpow_add hx, neg_mul]
  congr 2
  field_simp
  ring

theorem integral_rpow_mul_exp_neg_mul_rpow {p q b : ℝ} (hp : 0 < p) (hq : -1 < q) (hb : 0 < b) :
    integral (volume.restrict (Ioi 0)) (fun x : ℝ ↦ x ^ q * exp (-b * x ^ p))
      (hasBochnerIntegral_rpow_mul_exp_neg_mul_rpow hp hq hb).bochnerIntegralExists =
        b ^ (-(q + 1) / p) * (1 / p) * Gamma ((q + 1) / p)
          (Gamma_regular_of_pos (div_pos (by linarith) hp)) :=
  (hasBochnerIntegral_rpow_mul_exp_neg_mul_rpow hp hq hb).integral_eq

theorem hasBochnerIntegral_rpow_mul_exp_neg_rpow {p q : ℝ} (hp : 0 < p) (hq : -1 < q) :
    HasBochnerIntegral (fun x : ℝ ↦ x ^ q * exp (-x ^ p))
      ((1 / p) * Gamma ((q + 1) / p)
        (Gamma_regular_of_pos (div_pos (by linarith) hp))) (volume.restrict (Ioi 0)) := by
  simpa only [neg_one_mul, one_rpow, one_mul] using
    hasBochnerIntegral_rpow_mul_exp_neg_mul_rpow hp hq zero_lt_one

theorem integral_rpow_mul_exp_neg_rpow {p q : ℝ} (hp : 0 < p) (hq : -1 < q) :
    integral (volume.restrict (Ioi 0)) (fun x : ℝ ↦ x ^ q * exp (-x ^ p))
      (hasBochnerIntegral_rpow_mul_exp_neg_rpow hp hq).bochnerIntegralExists =
        (1 / p) * Gamma ((q + 1) / p)
          (Gamma_regular_of_pos (div_pos (by linarith) hp)) :=
  (hasBochnerIntegral_rpow_mul_exp_neg_rpow hp hq).integral_eq

theorem hasBochnerIntegral_exp_neg_rpow {p : ℝ} (hp : 0 < p) :
    HasBochnerIntegral (fun x : ℝ ↦ exp (-x ^ p))
      (Gamma (1 / p + 1) (Gamma_regular_of_pos (by positivity)))
      (volume.restrict (Ioi 0)) := by
  rw [Gamma_add_one (Gamma_regular_of_pos (one_div_pos.mpr hp))]
  simpa only [rpow_zero, one_mul, zero_add] using
    hasBochnerIntegral_rpow_mul_exp_neg_rpow hp neg_one_lt_zero

theorem integral_exp_neg_rpow {p : ℝ} (hp : 0 < p) :
    integral (volume.restrict (Ioi 0)) (fun x : ℝ ↦ exp (-x ^ p))
      (hasBochnerIntegral_exp_neg_rpow hp).bochnerIntegralExists =
        Gamma (1 / p + 1) (Gamma_regular_of_pos (by positivity)) :=
  (hasBochnerIntegral_exp_neg_rpow hp).integral_eq

theorem hasBochnerIntegral_exp_neg_mul_rpow {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    HasBochnerIntegral (fun x : ℝ ↦ exp (-b * x ^ p))
      (b ^ (-1 / p) * Gamma (1 / p + 1) (Gamma_regular_of_pos (by positivity)))
      (volume.restrict (Ioi 0)) := by
  rw [Gamma_add_one (Gamma_regular_of_pos (one_div_pos.mpr hp))]
  simpa only [rpow_zero, one_mul, zero_add, mul_assoc] using
    hasBochnerIntegral_rpow_mul_exp_neg_mul_rpow hp neg_one_lt_zero hb

theorem integral_exp_neg_mul_rpow {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    integral (volume.restrict (Ioi 0)) (fun x : ℝ ↦ exp (-b * x ^ p))
      (hasBochnerIntegral_exp_neg_mul_rpow hp hb).bochnerIntegralExists =
        b ^ (-1 / p) * Gamma (1 / p + 1) (Gamma_regular_of_pos (by positivity)) :=
  (hasBochnerIntegral_exp_neg_mul_rpow hp hb).integral_eq

end real

namespace Complex

/-- The factor `2π` arises by integrating the angular coordinate over `(-π, π)`. -/
theorem hasBochnerIntegral_radial {f : ℝ → ℝ} {v : ℝ}
    (hf : HasBochnerIntegral (fun r ↦ r * f r) v (volume.restrict (Ioi (0 : ℝ)))) :
    HasBochnerIntegral (fun z : ℂ ↦ f ‖z‖) (2 * π * v) volume := by
  have ht := hasBochnerIntegral_const_restrict (μ := volume) (s := Ioo (-π) π)
    (1 : ℝ) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  rw [volume_real_Ioo_of_le (by linarith [pi_nonneg]), smul_eq_mul, mul_one,
    sub_neg_eq_add, ← two_mul] at ht
  have hrt := hf.prod_smul ht
  rw [productBySections_restrict, ← volume_eq_productBySections, smul_eq_mul, mul_comm v] at hrt
  have h : HasBochnerIntegral (fun p ↦ f ‖measurableEquivRealProd.symm p‖)
      (2 * π * v) volume := by
    have he : volume.restrict _root_.polarCoord.symm.target = volume := by
      rw [OpenPartialHomeomorph.symm_target, Measure.restrict_congr_set
        polarCoord_source_ae_eq_univ, Measure.restrict_univ]
    rw [← he]
    apply (hasBochnerIntegral_target_iff_abs_det_fderiv_smul volume
      (f := _root_.polarCoord.symm) (fun p _ ↦ hasFDerivAt_polarCoord_symm p) _).mpr
    refine hrt.congr ?_
    filter_upwards [ae_restrict_mem _root_.polarCoord.open_target.measurableSet] with p hp
    simp only [measurableEquivRealProd_symm_polarCoord_symm_apply, norm_polarCoord_symm,
      det_fderivPolarCoordSymm, abs_of_pos hp.1, smul_eq_mul, mul_one]
  simpa only [Function.comp_def, MeasurableEquiv.symm_apply_apply] using
    h.comp_measurePreserving volume_preserving_equiv_real_prod

theorem hasBochnerIntegral_rpow_mul_exp_neg_mul_rpow {p q b : ℝ}
    (hp : 0 < p) (hq : -2 < q) (hb : 0 < b) :
    HasBochnerIntegral (fun z : ℂ ↦ ‖z‖ ^ q * rexp (-b * ‖z‖ ^ p))
      ((2 * π / p) * b ^ (-(q + 2) / p) * Real.Gamma ((q + 2) / p)
        (Real.Gamma_regular_of_pos (div_pos (by linarith) hp))) volume := by
  have hi := _root_.hasBochnerIntegral_rpow_mul_exp_neg_mul_rpow hp
    (show -1 < q + 1 by linarith) hb
  simp only [show q + 1 + 1 = q + 2 by ring] at hi
  have he : 2 * π * (b ^ (-(q + 2) / p) * (1 / p) * Real.Gamma ((q + 2) / p)
        (Real.Gamma_regular_of_pos (div_pos (by linarith) hp))) =
      (2 * π / p) * b ^ (-(q + 2) / p) * Real.Gamma ((q + 2) / p)
        (Real.Gamma_regular_of_pos (div_pos (by linarith) hp)) := by ring
  rw [← he]
  apply hasBochnerIntegral_radial (f := fun r ↦ r ^ q * rexp (-b * r ^ p))
  refine hi.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [rpow_add hx, rpow_one]
  ring

theorem integral_rpow_mul_exp_neg_mul_rpow {p q b : ℝ}
    (hp : 0 < p) (hq : -2 < q) (hb : 0 < b) :
    integral volume (fun z : ℂ ↦ ‖z‖ ^ q * rexp (-b * ‖z‖ ^ p))
      (hasBochnerIntegral_rpow_mul_exp_neg_mul_rpow hp hq hb).bochnerIntegralExists =
        (2 * π / p) * b ^ (-(q + 2) / p) * Real.Gamma ((q + 2) / p)
          (Real.Gamma_regular_of_pos (div_pos (by linarith) hp)) :=
  (hasBochnerIntegral_rpow_mul_exp_neg_mul_rpow hp hq hb).integral_eq

theorem hasBochnerIntegral_rpow_mul_exp_neg_rpow {p q : ℝ} (hp : 0 < p) (hq : -2 < q) :
    HasBochnerIntegral (fun z : ℂ ↦ ‖z‖ ^ q * rexp (-‖z‖ ^ p))
      ((2 * π / p) * Real.Gamma ((q + 2) / p)
        (Real.Gamma_regular_of_pos (div_pos (by linarith) hp))) volume := by
  simpa only [neg_one_mul, one_rpow, mul_one] using
    hasBochnerIntegral_rpow_mul_exp_neg_mul_rpow hp hq zero_lt_one

theorem integral_rpow_mul_exp_neg_rpow {p q : ℝ} (hp : 0 < p) (hq : -2 < q) :
    integral volume (fun z : ℂ ↦ ‖z‖ ^ q * rexp (-‖z‖ ^ p))
      (hasBochnerIntegral_rpow_mul_exp_neg_rpow hp hq).bochnerIntegralExists =
        (2 * π / p) * Real.Gamma ((q + 2) / p)
          (Real.Gamma_regular_of_pos (div_pos (by linarith) hp)) :=
  (hasBochnerIntegral_rpow_mul_exp_neg_rpow hp hq).integral_eq

theorem hasBochnerIntegral_exp_neg_mul_rpow {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    HasBochnerIntegral (fun z : ℂ ↦ rexp (-b * ‖z‖ ^ p))
      (π * b ^ (-2 / p) * Real.Gamma (2 / p + 1)
        (Real.Gamma_regular_of_pos (by positivity))) volume := by
  have h := hasBochnerIntegral_rpow_mul_exp_neg_mul_rpow hp (by norm_num : (-2 : ℝ) < 0) hb
  rw [Real.Gamma_add_one (Real.Gamma_regular_of_pos (div_pos two_pos hp))]
  simp only [rpow_zero, one_mul, zero_add] at h
  convert! h using 1
  ring

theorem integral_exp_neg_mul_rpow {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    integral volume (fun z : ℂ ↦ rexp (-b * ‖z‖ ^ p))
      (hasBochnerIntegral_exp_neg_mul_rpow hp hb).bochnerIntegralExists =
        π * b ^ (-2 / p) * Real.Gamma (2 / p + 1) (Real.Gamma_regular_of_pos (by positivity)) :=
  (hasBochnerIntegral_exp_neg_mul_rpow hp hb).integral_eq

theorem hasBochnerIntegral_exp_neg_rpow {p : ℝ} (hp : 0 < p) :
    HasBochnerIntegral (fun z : ℂ ↦ rexp (-‖z‖ ^ p))
      (π * Real.Gamma (2 / p + 1) (Real.Gamma_regular_of_pos (by positivity))) volume := by
  simpa only [neg_one_mul, one_rpow, mul_one] using
    hasBochnerIntegral_exp_neg_mul_rpow hp zero_lt_one

theorem integral_exp_neg_rpow {p : ℝ} (hp : 0 < p) :
    integral volume (fun z : ℂ ↦ rexp (-‖z‖ ^ p))
      (hasBochnerIntegral_exp_neg_rpow hp).bochnerIntegralExists =
        π * Real.Gamma (2 / p + 1) (Real.Gamma_regular_of_pos (by positivity)) :=
  (hasBochnerIntegral_exp_neg_rpow hp).integral_eq

end Complex
