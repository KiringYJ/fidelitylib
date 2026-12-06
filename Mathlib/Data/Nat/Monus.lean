/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.Data.Nat.Monus.Defs
public meta import Mathlib.Data.Nat.Monus.Defs
public import Mathlib.Data.Nat.Notation
public meta import Lean.Meta.Tactic.Simp.Simproc

/-!
# Natural monus

The natural monus `a ∸ b` is the least natural number `c` with `a ≤ b + c`.
For a signed difference of natural numbers, cast the operands to `Int` before subtracting.
-/

@[expose] public section

namespace Nat

variable {a b c : ℕ}

/-- Natural monus is the additive residual for every pair of natural numbers. -/
theorem monus_le_iff : a ∸ b ≤ c ↔ a ≤ b + c :=
  Monus.monus_le_iff a b c

/-- The simp normal form of a natural monus inequality puts the subtrahend last. -/
@[simp] theorem monus_le_iff_le_add : a ∸ b ≤ c ↔ a ≤ c + b := by
  rw [monus_le_iff, Nat.add_comm b c]

theorem lt_monus_iff : c < a ∸ b ↔ b + c < a := by
  rw [← Nat.not_le, ← Nat.not_le, monus_le_iff]

@[simp] theorem monus_eq_zero_iff_le : a ∸ b = 0 ↔ a ≤ b :=
  Nat.sub_eq_zero_iff_le

@[simp] theorem monus_zero (a : ℕ) : a ∸ 0 = a := rfl

/-- Monus from zero vanishes. Simp tries this before the conditional `Nat.monus_eq_zero_of_le`,
which would otherwise rewrite `0 ∸ b` after discharging `0 ≤ b`. -/
@[simp high] theorem zero_monus (b : ℕ) : 0 ∸ b = 0 := Nat.zero_sub b

@[simp] theorem monus_self (a : ℕ) : a ∸ a = 0 := Nat.sub_self a

@[simp] theorem monus_lt_self_iff : a ∸ b < a ↔ 0 < a ∧ 0 < b := by
  constructor
  · intro h
    refine ⟨Nat.zero_lt_of_lt h, Nat.pos_of_ne_zero ?_⟩
    rintro rfl
    simp at h
  · exact fun ⟨ha, hb⟩ => monus_lt ha hb

@[simp] theorem succ_monus_succ (a b : ℕ) : a.succ ∸ b.succ = a ∸ b :=
  Nat.succ_sub_succ_eq_sub a b

@[simp] theorem succ_monus_one (a : ℕ) : a.succ ∸ 1 = a := rfl

theorem monus_succ (a b : ℕ) : a ∸ b.succ = (a ∸ b) ∸ 1 := rfl

theorem monus_monus (a b c : ℕ) : (a ∸ b) ∸ c = a ∸ (b + c) :=
  Nat.sub_sub a b c

attribute [simp] monus_add_cancel_of_le

@[simp] theorem add_monus_cancel_of_le (h : b ≤ a) : b + (a ∸ b) = a :=
  Nat.add_sub_cancel' h

theorem monus_lt_monus_iff_right (h : c ≤ a) : a ∸ c < b ∸ c ↔ a < b := by
  rw [lt_monus_iff, add_monus_cancel_of_le h]

@[simp] theorem add_monus_cancel_right (a b : ℕ) : (a + b) ∸ b = a :=
  Nat.add_sub_cancel a b

@[simp] theorem add_monus_cancel_left (a b : ℕ) : (a + b) ∸ a = b :=
  Nat.add_sub_cancel_left a b

theorem monus_eq_iff_eq_add (h : b ≤ a) : a ∸ b = c ↔ a = b + c :=
  Nat.sub_eq_iff_eq_add' h

/-- If `b ≤ a`, the natural monus agrees with the signed difference after casting. -/
theorem intCast_monus_of_le (h : b ≤ a) : ((a ∸ b : ℕ) : Int) = (a : Int) - (b : Int) :=
  Int.ofNat_sub h

grind_pattern [lia] monus_cases => a ∸ b

end Nat

public meta section

namespace Nat

open Lean Meta Simp in
/-- Simplify a natural monus of two numerals. -/
dsimproc [simp] reduceMonus ((_ : ℕ) ∸ _) := fun e => do
  let_expr Monus.monus _ _ _ _ a b := e | return .continue
  let some n ← getNatValue? a | return .continue
  let some m ← getNatValue? b | return .continue
  let canonical := mkApp2 (mkConst ``Nat.monus) a b
  unless ← withNewMCtxDepth (withTransparency .all (isDefEq e canonical)) do
    return .continue
  return .done (toExpr (Nat.monus n m))

end Nat
