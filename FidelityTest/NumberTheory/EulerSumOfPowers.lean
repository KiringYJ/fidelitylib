/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Counterexamples.EulerSumOfPowers
import Mathlib.Util.ProofStatus

/-! # Euler's refuted claim and the domain of the Lander–Parkin–Selfridge conjecture -/

open Counterexample

example : ¬ ∀ n, SumOfPowersConjectureFor n := sumOfPowersConjecture_false

example (k m n : ℕ) :
    0 < k → 0 < m → 0 < n → ExistsEqualSumsOfLikePowersFor ℕ k m n → k ≤ m + n :=
  landerParkinSelfridgeConjecture k m n

-- The unguarded statement fails for two empty lists.
example : ¬ (ExistsEqualSumsOfLikePowersFor ℕ 1 0 0 → 1 ≤ 0 + 0) := by
  intro h
  exact Nat.not_succ_le_zero 0 (h ⟨[], [], by simp⟩)

-- Without disjointness, the identical singleton sums would violate the bound for cubes.
example : ¬ ExistsEqualSumsOfLikePowersFor ℕ 3 1 1 := by
  rintro ⟨x, y, hx, hy, _, _, hd, he⟩
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hx
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hy
  have hab : a ^ 3 = b ^ 3 := by simpa using he
  have : a = b := Nat.pow_left_injective (by decide : 3 ≠ 0) hab
  simp [this] at hd

-- Repetition within a side and a common factor across the lists are allowed.
example : ExistsEqualSumsOfLikePowersFor ℕ 1 2 1 :=
  ⟨[2, 2], [4], by norm_num⟩

/-- info: sumOfPowersConjecture_false — Unconditional -/
#guard_msgs in
#status sumOfPowersConjecture_false

/-- info: landerParkinSelfridgeConjecture — Unproved -/
#guard_msgs in
#status landerParkinSelfridgeConjecture

/-- info: landerParkinSelfridgeConjecture_of_sumOfPowersConjectureWith — Unconditional -/
#guard_msgs in
#status landerParkinSelfridgeConjecture_of_sumOfPowersConjectureWith
