/-
Copyright (c) 2025 Weijie Jiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Weijie Jiang
-/
module

public import Mathlib.Data.Nat.Monus
public import Mathlib.Combinatorics.Enumerative.Schroder
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Schröder Numbers Power Series

This file defines lemmas and theorems about the power series for large and small Schröder numbers.

## Main Definitions
* `PowerSeries.largeSchroderSeries`: The power series for large Schröder numbers.
* `PowerSeries.smallSchroderSeries`: The power series for small Schröder numbers.

## Main Results
* `largeSchroderSeries_eq_one_add_X_mul_largeSchroderSeries_add_X_mul_largeSchroderSeries_sq`:
  The functional equation for the large Schröder numbers power series.

## TODO

* Prove the small Schröder numbers power series.

-/

@[expose] public section

open Finset Nat

namespace PowerSeries

/-- The power series for large Schröder numbers -/
def largeSchroderSeries : PowerSeries ℕ :=
  PowerSeries.mk largeSchroder

@[simp]
lemma coeff_largeSchroderSeries (n : ℕ) :
    (coeff n) largeSchroderSeries = largeSchroder n := by
  simp [largeSchroderSeries]

@[simp]
lemma constantCoeff_largeSchroderSeries :
    constantCoeff largeSchroderSeries = 1 := by
  simp only [← coeff_zero_eq_constantCoeff_apply, coeff_largeSchroderSeries, largeSchroder_zero]

@[simp]
lemma coeff_X_mul_largeSchroderSeries (n : ℕ) (hn : 0 < n) :
    coeff n (X * largeSchroderSeries) = largeSchroder (n ∸ 1) := by
  simp only [coeff_mul, coeff_largeSchroderSeries,
    Nat.sum_antidiagonal_eq_sum_range_succ (coeff · X * largeSchroder ·),
    succ_eq_add_one]
  simp only [coeff_X, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range, lt_add_iff_pos_left,
    ite_eq_left_iff, not_lt, nonpos_iff_eq_zero]
  rintro rfl
  simp_all only [lt_self_iff_false]

lemma coeff_X_mul_largeSchroderSeriesSeries_sq (n : ℕ) (hn : 0 < n) :
    coeff n (X * largeSchroderSeries ^ 2) =
      ∑ i ∈ range n, largeSchroder i * largeSchroder (n ∸ 1 ∸ i) := by
  cases n with
  | zero => cases hn
  | succ n =>
    rw [coeff_succ_X_mul, pow_two, coeff_mul, Nat.succ_monus_one]
    simp only [coeff_largeSchroderSeries]
    exact Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ largeSchroder i * largeSchroder j) n

theorem largeSchroderSeries_eq_one_add_X_mul_largeSchroderSeries_add_X_mul_largeSchroderSeries_sq :
    largeSchroderSeries = 1 + X * largeSchroderSeries + X * largeSchroderSeries ^ 2 := by
  ext n
  by_cases hn : n = 0
  · aesop
  · have hn' : 0 < n := by omega
    simp only [coeff_largeSchroderSeries, map_add, coeff_one, hn, ↓reduceIte, zero_add]
    rw [coeff_X_mul_largeSchroderSeriesSeries_sq _ hn', coeff_X_mul_largeSchroderSeries _ hn',
      show n = n ∸ 1 + 1 by omega, largeSchroder_succ (n ∸ 1)]
    simp only [Nat.add_monus_cancel_right, Nat.add_left_cancel_iff]
    rw [Iic_eq_Icc, Nat.bot_eq_zero, ← range_succ_eq_Icc_zero]

end PowerSeries
