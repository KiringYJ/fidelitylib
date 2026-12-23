/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.NumberTheory.MaricaSchoenheim
import Mathlib.Util.ProofStatus

/-! # Graham's conjecture and the independent squarefree case -/

example (n : ℕ) (f : ℕ → ℕ) :
    n ≠ 0 → StrictMonoOn f (Set.Iio n) → ∃ i < n, ∃ j < n, (f i).gcd (f j) * n ≤ f i :=
  Nat.grahamConjecture n f

-- The same index works for every singleton, including one whose only value is zero.
example (f : ℕ → ℕ) : ∃ i < 1, ∃ j < 1, (f i).gcd (f j) * 1 ≤ f i :=
  ⟨0, by decide, 0, by decide, by simp⟩

example (f : ℕ → ℕ) : ¬ ∃ i < 0, ∃ j < 0, (f i).gcd (f j) * 0 ≤ f i := by
  simp

/-- info: Nat.grahamConjecture — Unproved -/
#guard_msgs in
#status Nat.grahamConjecture

/-- info: Nat.grahamConjecture_of_squarefree — Unconditional -/
#guard_msgs in
#status Nat.grahamConjecture_of_squarefree
