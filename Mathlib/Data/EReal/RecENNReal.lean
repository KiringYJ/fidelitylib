/-
Copyright (c) 2025 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov, Yi-Jing Tseng
-/
module

public import Mathlib.Data.EReal.Operations

/-! # The negative branch of the extended-real recursor -/

public section

open ENNReal

namespace EReal

/-- The negative branch applies to positive extended nonnegative reals, including infinity. -/
@[simp]
theorem recENNReal_neg_coe_ennreal {motive : EReal → Sort*} (coe : ∀ x : ℝ≥0∞, motive x)
    (neg_coe : ∀ x : ℝ≥0∞, 0 < x → motive (-x)) {x : ℝ≥0∞} (hx : 0 < x) :
    recENNReal coe neg_coe (-x) = neg_coe x hx := by
  suffices ∀ y : EReal, -↑x = y → (recENNReal coe neg_coe y : motive y) ≍ neg_coe x hx from
    heq_iff_eq.mp (this _ rfl)
  intro y hy
  have h : ¬0 ≤ y := by rw [← hy]; simpa using hx
  obtain rfl : (-y).toENNReal = x := by simp [← hy]
  rw [recENNReal, dite_eq_right h]
  suffices ∀ (z : ℝ≥0∞) (hz : 0 < z) (a : EReal) (e : a = -↑z),
      (e ▸ neg_coe z : 0 < z → motive a) hz ≍ neg_coe z hz from this _ hx _ hy.symm
  rintro _ _ _ rfl
  rfl

end EReal
