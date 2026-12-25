/-
Copyright (c) 2025 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

meta import Batteries.Data.Float.Rat  -- shake: keep (for `#eval` sanity check)
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Positivity

import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Util.OpenTheorem

/-!
# Chudnovsky's formula for π

This file defines the infinite sum in Chudnovsky's formula for computing `π⁻¹`.
The identity `chudnovskySum_eq_pi_inv` still needs a proof in this library.

## Main definitions

* `chudnovskySum`: The infinite sum in Chudnovsky's formula

## Future work

* Use this formula to give approximations for `π`.
* Show that each imaginary quadratic field of class number 1 (corresponding to Heegner numbers)
  gives a Ramanujan type formula, and that this is the formula coming from 163,
  with `j ((1 + √-163) / 2) = -640320^3`, and the other magic constants coming from
  Eisenstein series.

## References
* [Milla, *A detailed proof of the Chudnovsky formula*][Milla_2018]
* [Chen and Glebov, *On Chudnovsky--Ramanujan type formulae*][Chen_Glebov_2018]

-/

@[expose] public section

open scoped Real
open Nat

/-- The numerator of the nth term in Chudnovsky's series -/
def chudnovskyNum (n : ℕ) : ℤ :=
  (-1 : ℤ) ^ n * (6 * n)! * (545140134 * n + 13591409)

/-- The denominator of the nth term in Chudnovsky's series -/
def chudnovskyDenom (n : ℕ) : ℕ :=
  (3 * n)! * (n)! ^ 3 * 640320 ^ (3 * n)

/-- The term at index `n` in Chudnovsky's series for `π⁻¹` -/
def chudnovskyTerm (n : ℕ) : ℚ :=
  Rat.fraction (chudnovskyNum n) (chudnovskyDenom n) (by unfold chudnovskyDenom; positivity)

-- Sanity check that when calculated in `Float` we get the right answer:
/-- info: 3.141593 -/
#guard_msgs in
set_option linter.hashCommand false in
#eval (1 : Float) / ((12 : Float) / (640320 : Float) ^ (1.5 : Float) *
  (List.ofFn fun n : Fin 37 => (chudnovskyTerm n).toFloat).sum)

private lemma factorial_add_le (i j : ℕ) :
    (i + j)! ≤ 2 ^ (i + j) * i ! * j ! := by
  rw [← Nat.add_choose_mul_factorial_mul_factorial]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))

private lemma chudnovsky_factorial_bound (n : ℕ) :
    (6 * n)! ≤ (2 ^ 11) ^ n * (3 * n)! * n ! ^ 3 := by
  have h₆ : (6 * n)! ≤ 2 ^ (6 * n) * (3 * n)! * (3 * n)! := by
    simpa only [show 3 * n + 3 * n = 6 * n by omega] using factorial_add_le (3 * n) (3 * n)
  have h₃ : (3 * n)! ≤ 2 ^ (3 * n) * n ! * (2 * n)! := by
    simpa only [show n + 2 * n = 3 * n by omega] using factorial_add_le n (2 * n)
  have h₂ : (2 * n)! ≤ 2 ^ (2 * n) * n ! * n ! := by
    simpa only [show n + n = 2 * n by omega] using factorial_add_le n n
  calc
    _ ≤ 2 ^ (6 * n) * (3 * n)! * (2 ^ (3 * n) * n ! * (2 ^ (2 * n) * n ! * n !)) :=
      h₆.trans (Nat.mul_le_mul_left _ (h₃.trans (Nat.mul_le_mul_left _ h₂)))
    _ = _ := by
      rw [← pow_mul, show 11 * n = 6 * n + 3 * n + 2 * n by omega, pow_add, pow_add]
      ring

private lemma chudnovsky_num_bound (n : ℕ) :
    (6 * n)! * (545140134 * n + 13591409) * 2 ^ n ≤ 558731543 * chudnovskyDenom n := by
  have h : 545140134 * n + 13591409 ≤ 558731543 * 2 ^ n := by
    have := Nat.lt_two_pow_self (n := n)
    omega
  calc
    _ ≤ (2 ^ 11) ^ n * (3 * n)! * n ! ^ 3 * (558731543 * 2 ^ n) * 2 ^ n :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (chudnovsky_factorial_bound n) h)
    _ = 558731543 * ((3 * n)! * n ! ^ 3 * (2 ^ 11 * 2 * 2) ^ n) := by
      rw [mul_pow, mul_pow]; ring
    _ ≤ _ := by
      unfold chudnovskyDenom
      rw [pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))

/-- The factorial quotient grows at most exponentially, with a base smaller than
the exponential factor in the denominator. -/
theorem summable_chudnovskyTerm : Summable (fun n ↦ (chudnovskyTerm n : ℝ)) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left
      558731543) fun n ↦ ?_
  have hd : 0 < chudnovskyDenom n := by unfold chudnovskyDenom; positivity
  have he : (chudnovskyTerm n : ℝ) * chudnovskyDenom n = chudnovskyNum n := by
    exact_mod_cast Rat.fraction_mul_den (chudnovskyNum n) (chudnovskyDenom n) hd.ne'
  have hd' : 0 < (chudnovskyDenom n : ℝ) := by exact_mod_cast hd
  rw [Real.norm_eq_abs, one_div₀, inv_pow₀, ← div_eq_mul_inv₀, le_div_iff₀ (by positivity),
    ← mul_le_mul_iff_left₀ hd', mul_right_comm, ← abs_of_pos hd', ← abs_mul, he]
  simp only [chudnovskyNum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, Int.cast_add, Int.cast_ofNat, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul, abs_of_nonneg (show (0 : ℝ) ≤ (6 * n)! by positivity),
    abs_of_nonneg (show (0 : ℝ) ≤ 545140134 * n + 13591409 by positivity), abs_of_pos hd']
  exact_mod_cast chudnovsky_num_bound n

/-- The infinite sum in Chudnovsky's formula for `π⁻¹` -/
noncomputable def chudnovskySum : ℝ :=
  12 / (640320 : ℝ) ^ (3 / 2 : ℝ) *
    tsum (fun n ↦ (chudnovskyTerm n : ℝ)) _ summable_chudnovskyTerm.hasUniqueSum

/-- **Chudnovsky's formula** for the reciprocal of π. See [Milla][Milla_2018, p. 2],
with the constant factor `12 / 640320 ^ (3 / 2 : ℝ)` taken outside the sum. -/
@[unproved]
theorem chudnovskySum_eq_pi_inv : chudnovskySum = π⁻¹ := by sorry
