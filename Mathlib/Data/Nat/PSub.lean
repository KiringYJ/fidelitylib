/-
Copyright (c) 2017 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro
-/
module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Monus

/-!
# Partial predecessor and partial subtraction on the natural numbers

`Nat.ppred` is the partial inverse of `Nat.succ` and returns `none` at zero.
`Nat.psub m n` returns `some k` when `k + n = m` and `none` when `m < n`.
Defaulting an absent result to zero gives `m ∸ 1` for `Nat.ppred m`
and `m ∸ n` for `Nat.psub m n`.
Compiled calls to `Nat.psub` use an order check followed by monus.
-/

@[expose] public section

namespace Nat

/-- Partial predecessor operation. Returns `ppred n = some m`
  if `n = m + 1`, otherwise `none`. -/
def ppred : ℕ → Option ℕ
  | 0 => none
  | n + 1 => some n

@[simp]
theorem ppred_zero : ppred 0 = none := rfl

@[simp]
theorem ppred_succ {n : ℕ} : ppred (succ n) = some n := rfl

@[simp]
theorem ppred_eq_some {m : ℕ} : ∀ {n}, ppred n = some m ↔ succ m = n
  | 0 => by constructor <;> intro h <;> contradiction
  | n + 1 => by constructor <;> intro h <;> injection h <;> subst m <;> rfl

@[simp]
theorem ppred_eq_none : ∀ {n : ℕ}, ppred n = none ↔ n = 0
  | 0 => by simp
  | n + 1 => by constructor <;> intro <;> contradiction

/-- Defaulting the absent predecessor to zero gives monus by one. -/
theorem monus_one_eq_ppred_getD (n : ℕ) : n ∸ 1 = (ppred n).getD 0 := by
  cases n <;> rfl

/-- A positive natural number has a predecessor given by monus by one. -/
theorem ppred_eq_some_monus_one {n : ℕ} (h : 0 < n) : ppred n = some (n ∸ 1) := by
  cases n with
  | zero => simp at h
  | succ n => rfl

/-- Partial subtraction operation. Returns `psub m n = some k`
  if `k + n = m`, otherwise `none`. -/
def psub (m : ℕ) : ℕ → Option ℕ
  | 0 => some m
  | n + 1 => psub m n >>= ppred

@[simp]
theorem psub_zero {m : ℕ} : psub m 0 = some m := rfl

@[simp]
theorem psub_succ {m n : ℕ} : psub m (succ n) = psub m n >>= ppred := rfl

theorem psub_eq_some {m : ℕ} : ∀ {n k}, psub m n = some k ↔ k + n = m
  | 0, k => by simp [eq_comm]
  | n + 1, k => by
    apply Option.bind_eq_some_iff.trans
    simp only [psub_eq_some, ppred_eq_some]
    simp [add_comm, add_left_comm]

theorem psub_eq_none {m n : ℕ} : psub m n = none ↔ m < n := by
  rcases s : psub m n with _ | k
  · simp only [true_iff]
    refine lt_of_not_ge fun h => ?_
    obtain ⟨k, e⟩ := le.dest h
    injection s.symm.trans (psub_eq_some.2 <| (add_comm _ _).trans e)
  · have hle : n ≤ m := (psub_eq_some.1 s) ▸ Nat.le_add_left n k
    simp [not_lt.2 hle]

/-- When the subtrahend is at most the minuend, the partial difference is their monus. -/
theorem psub_eq_some_monus {m n : ℕ} (h : n ≤ m) : psub m n = some (m ∸ n) :=
  psub_eq_some.2 (Nat.monus_add_cancel_of_le h)

theorem psub_add (m n k) :
    psub m (n + k) = (do psub (← psub m n) k) := by
    induction k with
    | zero => simp
    | succ n ih => simp only [ih, add_succ, psub_succ, bind_assoc]

/-- Defaulting an absent partial difference to zero gives monus. -/
theorem monus_eq_psub_getD (m n : ℕ) : m ∸ n = (psub m n).getD 0 := by
  by_cases h : n ≤ m
  · rw [psub_eq_some_monus h]
    rfl
  · have hlt := lt_of_not_ge h
    rw [psub_eq_none.2 hlt]
    exact Nat.monus_eq_zero_iff_le.2 (le_of_lt hlt)

/-- Efficient implementation of `Nat.psub` used by the compiler. -/
@[inline]
def Internal.psubFast (m n : ℕ) : Option ℕ :=
  if n ≤ m then some (m ∸ n) else none

@[csimp]
theorem Internal.psub_eq_psubFast : @psub = @Internal.psubFast := by
  funext m n
  rw [Internal.psubFast]
  split_ifs with h
  · exact psub_eq_some_monus h
  · exact psub_eq_none.2 (lt_of_not_ge h)

end Nat
