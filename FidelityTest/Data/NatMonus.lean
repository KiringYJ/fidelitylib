/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Data.Nat.Monus.Lemmas

#guard (3 : ℕ) ∸ 5 = 0
#guard (5 : ℕ) ∸ 5 = 0
#guard (5 : ℕ) ∸ 3 = 2

example : (2 : ℕ) ∸ 5 = 0 := by simp only [Nat.reduceMonus]
#guard ((3 : ℕ) : Int) - ((5 : ℕ) : Int) = -2

example {α : Type*} [LE α] [Add α] [Monus α] (a b c : α) :
    a ∸ b ≤ c ↔ a ≤ b + c := Monus.monus_le_iff a b c

example (a b c : ℕ) : a ∸ b ≤ c ↔ a ≤ b + c := Nat.monus_le_iff
example (a : ℕ) : Nat.monus a 0 = a := by simp

example (a b : ℕ) : a ∸ b ≤ a := by lia
example (a b : ℕ) : Nat.monus a b ∸ 1 ≤ a := by lia
example (a b : ℕ) : Nat.monus a b ≤ a := by grind

example (a b : ℕ) (h : b ≤ a) : ((a ∸ b : ℕ) : Int) = (a : Int) - (b : Int) :=
  Nat.intCast_monus_of_le h
