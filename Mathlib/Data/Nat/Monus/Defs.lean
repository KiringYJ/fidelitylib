/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Init.Data.Nat.Lemmas
public import Mathlib.Order.Monus
import Mathlib.Tactic.Linter.Header

/-!
# Definition of natural monus

The natural monus is available to the foundational quotient implementation and arithmetic tactics.
The instance specifies it on every pair of natural numbers by its order law.
-/

@[expose] public section

namespace Nat

/-- The least `c` such that `a ≤ b + c`.

Marked `@[instance_reducible]` (matching core `Nat.add` and `Nat.mul`) so instance and implicit
definitional checks fold numeral monus without unfolding `Nat.monus` at reducible transparency or
in `simp` discrimination trees. -/
@[instance_reducible, inline] def monus (a b : Nat) : Nat := Nat.sub a b

instance : Monus Nat where
  monus := Nat.monus
  monus_le_iff _ _ _ := Nat.sub_le_iff_le_add'

@[simp, lia =] theorem monus_eq (a b : Nat) : Nat.monus a b = a ∸ b := rfl

theorem monus_le (n m : Nat) : n ∸ m ≤ n :=
  (Monus.monus_le_iff n m n).mpr (Nat.le_add_left n m)

theorem monus_lt {a b : Nat} (ha : 0 < a) (hb : 0 < b) : a ∸ b < a :=
  Nat.sub_lt ha hb

theorem monus_add_cancel_of_le {a b : Nat} (h : b ≤ a) : (a ∸ b) + b = a :=
  Nat.sub_add_cancel h

theorem monus_monus_cancel_of_le {a b : Nat} (h : b ≤ a) : a ∸ (a ∸ b) = b :=
  Nat.sub_sub_self h

theorem mod_eq_monus_mod {a b : Nat} (h : b ≤ a) : a % b = (a ∸ b) % b :=
  Nat.mod_eq_sub_mod h

/-- The two linear arithmetic cases for a natural monus. -/
theorem monus_cases [m : Monus Nat] (a b : Nat) :
    (a ≤ b ∧ a ∸ b = 0) ∨ (b ≤ a ∧ b + (a ∸ b) = a) := by
  have canonical (c : Nat) : Nat.monus a b ≤ c ↔ a ≤ b + c := Nat.sub_le_iff_le_add'
  have hEq : a ∸ b = Nat.monus a b := by
    apply Nat.le_antisymm
    · exact (m.monus_le_iff ..).mpr ((canonical _).mp (Nat.le_refl _))
    · exact (canonical _).mpr ((m.monus_le_iff ..).mp (Nat.le_refl _))
  rw [hEq]
  rcases Nat.le_total a b with h | h
  · exact Or.inl ⟨h, Nat.sub_eq_zero_of_le h⟩
  · exact Or.inr ⟨h, Nat.add_sub_cancel' h⟩

theorem monus_le_monus_left {n m : Nat} (h : n ≤ m) (k : Nat) : k ∸ m ≤ k ∸ n :=
  Nat.sub_le_sub_left h k

theorem monus_le_monus_right {n m : Nat} (h : n ≤ m) (k : Nat) : n ∸ k ≤ m ∸ k :=
  Nat.sub_le_sub_right h k

theorem monus_lt_monus_left {k m n : Nat} (h₁ : k < m) (h₂ : k < n) : m ∸ n < m ∸ k :=
  Nat.sub_lt_sub_left h₁ h₂

theorem monus_lt_monus_right {a b c : Nat} (h₁ : c ≤ a) (h₂ : a < b) : a ∸ c < b ∸ c :=
  Nat.sub_lt_sub_right h₁ h₂

end Nat
