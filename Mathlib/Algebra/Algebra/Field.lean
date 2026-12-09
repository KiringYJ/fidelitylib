/-
Copyright (c) 2018 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau, Yury Kudryashov
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Data.Rat.Cast.CharZero

/-!
# The rational algebra map

In a division ring of characteristic zero, the map supplied by a rational algebra structure agrees
pointwise with the canonical rational cast.
-/

public section

/-- The map of the chosen rational algebra sends a rational to its canonical cast. -/
theorem Rat.algebraMap_eq_cast {K : Type*} [DivisionRing K] [CharZero K] [Algebra ℚ K]
    (q : ℚ) : algebraMap ℚ K q = Rat.cast q := by
  simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ K) q
