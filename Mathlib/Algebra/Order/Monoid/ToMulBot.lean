/-
Copyright (c) 2016 Jeremy Avigad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Avigad, Leonardo de Moura, Mario Carneiro, Johannes Hölzl
-/
module

public import Mathlib.Algebra.Order.GroupWithZero.Canonical
public import Mathlib.Algebra.Order.Monoid.Unbundled.TypeTags
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop

/-!
# `WithZero (Multiplicative α)` is equivalent to `Multiplicative (WithBot α)`

Making an additive monoid multiplicative then adding a zero is the same as adding a bottom
element then making it multiplicative.
-/

@[expose] public section


universe u

variable {α : Type u}

namespace WithZero

variable [Add α]

/-- Making an additive monoid multiplicative then adding a zero is the same as adding a bottom
element then making it multiplicative. -/
def toMulBot : WithZero (Multiplicative α) ≃* Multiplicative (WithBot α) where
  toEquiv := toWithBot.trans <| Multiplicative.toAdd.withBotCongr.trans Multiplicative.ofAdd
  map_mul' a b := by
    induction a using WithZero.recZeroCoe <;> induction b using WithZero.recZeroCoe <;> rfl

@[simp]
theorem toMulBot_zero : toMulBot (0 : WithZero (Multiplicative α)) = Multiplicative.ofAdd ⊥ :=
  rfl

@[simp]
theorem toMulBot_coe (x : Multiplicative α) :
    toMulBot ↑x = Multiplicative.ofAdd (↑x.toAdd : WithBot α) :=
  rfl

@[simp]
theorem toMulBot_symm_bot : toMulBot.symm (Multiplicative.ofAdd (⊥ : WithBot α)) = 0 :=
  rfl

@[simp]
theorem toMulBot_coe_ofAdd (x : α) :
    toMulBot.symm (Multiplicative.ofAdd (x : WithBot α)) = Multiplicative.ofAdd x :=
  rfl

variable [Preorder α] (a b : WithZero (Multiplicative α))

@[simp]
theorem toMulBot_le : toMulBot a ≤ toMulBot b ↔ a ≤ b := by
  change WithBot.map Multiplicative.toAdd (toWithBot a) ≤
    WithBot.map Multiplicative.toAdd (toWithBot b) ↔ a ≤ b
  exact (WithBot.map_le_iff _ Multiplicative.toAdd_le).trans toWithBot_le_toWithBot

@[simp]
theorem toMulBot_lt : toMulBot a < toMulBot b ↔ a < b := by
  simp only [lt_iff_le_not_ge, toMulBot_le]

theorem toMulBot_strictMono : StrictMono (@toMulBot α _) :=
  fun a b h ↦ (toMulBot_lt a b).2 h

end WithZero
