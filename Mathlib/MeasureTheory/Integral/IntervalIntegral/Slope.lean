/-
Copyright (c) 2025 Yizheng Zhu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yizheng Zhu
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Some properties of the interval integral of `fun x ↦ slope f x (x + c)`, given a constant `c : ℝ`

This file proves that:
* `IntervalIntegrable.intervalIntegrable_slope`: If `f` is interval integrable on `a..(b + c)`
  where `a ≤ b` and `0 ≤ c`, then `fun x ↦ slope f x (x + c)` is interval integrable on `a..b`.
* `MonotoneOn.intervalIntegrable_slope`: If `f` is monotone on `a..(b + c)`
  where `a ≤ b` and `0 ≤ c`, then `fun x ↦ slope f x (x + c)` is interval integrable on `a..b`.
* `MonotoneOn.intervalIntegral_slope_le`:  If `f` is monotone on `a..(b + c)`
  where `a ≤ b` and `0 ≤ c`, then the interval integral of `fun x ↦ slope f x (x + c)` on `a..b` is
  at most `f (b + c) - f a`.

## Tags
interval integrable, interval integral, monotone, slope
-/

public section

open MeasureTheory Set

/-- If `f` is interval integrable on `a..(b + c)` where `a ≤ b` and `0 < c`, then the slope
from `x` to `x + c` is interval integrable on `a..b`. -/
theorem IntervalIntegrable.intervalIntegrable_slope {f : ℝ → ℝ} {a b c : ℝ}
    (hf : IntervalIntegrable f volume a (b + c)) (hab : a ≤ b) (hc : 0 < c) :
    IntervalIntegrable (fun x ↦ slope f x (x + c) (lt_add_of_pos_right x hc).ne) volume a b := by
  have hu := hc.ne'.isUnit
  simp only [slope, add_sub_cancel_left, vsub_eq_sub, smul_eq_mul]
  exact hf.comp_add_right c |>.mono_set (by grind [uIcc]) |>.sub (hf.mono_set (by grind [uIcc]))
    |>.const_mul (c := c⁻¹)

/-- If `f` is monotone on `a..(b + c)` where `a ≤ b` and `0 < c`, then the slope from `x` to
`x + c` is interval integrable on `a..b`. -/
theorem MonotoneOn.intervalIntegrable_slope {f : ℝ → ℝ} {a b c : ℝ}
    (hf : MonotoneOn f (Icc a (b + c))) (hab : a ≤ b) (hc : 0 < c) :
    IntervalIntegrable (fun x ↦ slope f x (x + c) (lt_add_of_pos_right x hc).ne) volume a b :=
  uIcc_of_le (show a ≤ b + c by linarith) ▸ hf |>.intervalIntegrable.intervalIntegrable_slope hab hc

/-- If `f` is monotone on `a..(b + c)` where `a ≤ b` and `0 < c`, then the integral on `a..b`
of the slope from `x` to `x + c` is at most `f (b + c) - f a`. -/
theorem MonotoneOn.intervalIntegral_slope_le {f : ℝ → ℝ} {a b c : ℝ}
    (hf : MonotoneOn f (Icc a (b + c))) (hab : a ≤ b) (hc : 0 < c) :
    intervalIntegral (fun x ↦ slope f x (x + c) (lt_add_of_pos_right x hc).ne) a b volume
      (hf.intervalIntegrable_slope hab hc).intervalIntegralExists ≤ f (b + c) - f a := by
  have hu := hc.ne'.isUnit
  rw [← uIcc_of_le (by linarith)] at hf
  have hf' := hf.intervalIntegrable (μ := volume)
  have h₁ : IntervalIntegrable f volume a b := hf'.mono_set (by grind [uIcc])
  have h₂ : IntervalIntegrable f volume (a + c) (b + c) := hf'.mono_set (by grind [uIcc])
  have h₃ : IntervalIntegrable f volume (a + c) a := hf'.mono_set (by grind [uIcc])
  have h₄ : IntervalIntegrable f volume b (b + c) := hf'.mono_set (by grind [uIcc])
  have ht : IntervalIntegrable (fun x ↦ f (x + c)) volume a b :=
    (IntervalIntegrable.comp_add_right_iff (by finiteness)).mpr h₂
  have hsum := (ht.sub h₁).intervalIntegralExists
  have hU : ∫ (x : ℝ) in b..b + c, f x ≤ c * f (b + c) := by
    grw [intervalIntegral.integral_mono_on (g := fun _ ↦ f (b + c))
          (by linarith) h₄ (by simp) (by intros; apply hf <;> grind [uIcc])]
    simp
  have ha := h₃.symm
  have hL : c * f a ≤ ∫ (x : ℝ) in a..a + c, f x := by
    grw [← intervalIntegral.integral_mono_on (f := fun _ ↦ f a)
            (by linarith) (by simp) h₃.symm (by intros; apply hf <;> grind [uIcc])]
    simp
  simp only [slope, add_sub_cancel_left, vsub_eq_sub, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul c⁻¹ (fun x ↦ f (x + c) - f x) hsum,
    intervalIntegral.integral_sub ht.intervalIntegralExists h₁.intervalIntegralExists,
    intervalIntegral.integral_comp_add_right f c h₂.intervalIntegralExists,
    intervalIntegral.integral_interval_sub_interval_comm'
      h₂.intervalIntegralExists h₁.intervalIntegralExists h₃.intervalIntegralExists]
  grw [hU, ← hL]
  rw [← mul_sub, inv_mul_cancel_left₀]
