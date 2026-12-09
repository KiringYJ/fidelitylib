/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.Order.Hom.Basic
import Mathlib.Order.Lattice
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Order.Nat

/-!
# Strict transport between an order and its `OrderDual`

These tests ensure that `OrderDual α` (`αᵒᵈ`) is definitionally distinct from `α` even under full
unfolding, so raw values of `α` and `αᵒᵈ` cannot be mixed silently in either direction or in
either operand order of `<` and `≤`, while explicit transport via `OrderDual.toDual`,
`OrderDual.ofDual`, `OrderIso.dualDual`, lattice duality, dual `OrderHom`s, and `@[to_dual]`
continue to work cleanly.
-/

open OrderDual

/-! ### Raw values cannot cross the `OrderDual` boundary -/

/--
error: Type mismatch
  n
has type
  ℕ
but is expected to have type
  ℕᵒᵈ
-/
#guard_msgs in
example (n : ℕ) : ℕᵒᵈ := n

/--
error: Type mismatch
  d
has type
  ℕᵒᵈ
but is expected to have type
  ℕ
-/
#guard_msgs in
example (d : ℕᵒᵈ) : ℕ := d

/--
error: Type mismatch
  d
has type
  ℕᵒᵈ
but is expected to have type
  ℕ
-/
#guard_msgs in
example (n : ℕ) (d : ℕᵒᵈ) : Prop := n < d

/--
error: Type mismatch
  n
has type
  ℕ
but is expected to have type
  ℕᵒᵈ
-/
#guard_msgs in
example (d : ℕᵒᵈ) (n : ℕ) : Prop := d < n

/--
error: Type mismatch
  d
has type
  ℕᵒᵈ
but is expected to have type
  ℕ
-/
#guard_msgs in
example (n : ℕ) (d : ℕᵒᵈ) : Prop := n ≤ d

/--
error: Type mismatch
  n
has type
  ℕ
but is expected to have type
  ℕᵒᵈ
-/
#guard_msgs in
example (d : ℕᵒᵈ) (n : ℕ) : Prop := d ≤ n

/-! ### `ℕ` and `ℕᵒᵈ` are not definitionally equal even under full unfolding -/

/--
error: Tactic `rfl` failed: The left-hand side
  ℕ
is not definitionally equal to the right-hand side
  ℕᵒᵈ

⊢ ℕ = ℕᵒᵈ
-/
#guard_msgs in
example : ℕ = ℕᵒᵈ := by with_unfolding_all rfl

/-! ### Positive controls -/

example : (3 : ℕ) < 5 := by decide
example : ¬ (5 : ℕ) ≤ 3 := by decide
example : (3 : ℕ) < ofDual (toDual (5 : ℕ)) := by decide
example : ofDual (toDual (3 : ℕ)) ≤ (5 : ℕ) := by decide

example : toDual (5 : ℕ) < toDual 3 :=
  OrderDual.toDual_lt_toDual.mpr (by decide)

example : toDual (5 : ℕ) ≤ toDual 3 :=
  OrderDual.toDual_le_toDual.mpr (by decide)

example : ¬ toDual (3 : ℕ) < toDual 5 := by
  rw [OrderDual.toDual_lt_toDual]
  decide

example : ¬ toDual (3 : ℕ) ≤ toDual 5 := by
  rw [OrderDual.toDual_le_toDual]
  decide

example : ofDual (toDual (3 : ℕ)) = 3 := rfl
example : ofDual (toDual (5 : ℕ)) = 5 := rfl

section OrderFree

variable {α : Type*}

example (a : α) : ofDual (toDual a) = a := ofDual_toDual a
example (d : αᵒᵈ) : toDual (ofDual d) = d := toDual_ofDual d
example {a b : α} (h : toDual a = toDual b) : a = b := toDual.injective h
example {d₁ d₂ : αᵒᵈ} (h : ofDual d₁ = ofDual d₂) : d₁ = d₂ := ofDual.injective h

noncomputable example {motive : αᵒᵈ → Sort*} (h : ∀ a : α, motive (toDual a)) (d : αᵒᵈ) :
    motive d :=
  OrderDual.rec h d

example {p : αᵒᵈ → Prop} (h : ∀ a : α, p (toDual a)) (d : αᵒᵈ) : p d :=
  OrderDual.rec h d

end OrderFree

/-! ### `OrderIso.dualDual` forward and inverse maps -/

section DualDual

variable {α : Type*} [LE α]

example (a : α) : OrderIso.dualDual α a = toDual (toDual a) := rfl
example (a : αᵒᵈᵒᵈ) : (OrderIso.dualDual α).symm a = ofDual (ofDual a) := rfl

example : OrderIso.dualDual ℕ 3 ≤ OrderIso.dualDual ℕ 5 := by
  rw [(OrderIso.dualDual ℕ).le_iff_le]
  decide

example : (OrderIso.dualDual ℕ).symm (toDual (toDual 3)) = 3 := rfl
example : (OrderIso.dualDual ℕ).symm (toDual (toDual 5)) = 5 := rfl

end DualDual

/-! ### Lattice and bounded-order duality -/

example : toDual ((3 : ℕ) ⊔ 5) = toDual (3 : ℕ) ⊓ toDual 5 := rfl
example : toDual ((3 : ℕ) ⊓ 5) = toDual (3 : ℕ) ⊔ toDual 5 := rfl
example : ofDual (toDual (3 : ℕ) ⊓ toDual 5) = 5 := by decide
example : ofDual (toDual (3 : ℕ) ⊔ toDual 5) = 3 := by decide
example : toDual (⊥ : ℕ) = (⊤ : ℕᵒᵈ) := rfl
example : ofDual (⊤ : ℕᵒᵈ) = (⊥ : ℕ) := rfl

/-! ### Dual `OrderHom` -/

example (f : ℕ →o ℕ) (x : ℕ) : f.dual (toDual x) = toDual (f x) := rfl

example :
    let f : ℕ →o ℕ := ⟨(· + 1), fun _ _ h => Nat.add_le_add_right h 1⟩
    f.dual (toDual 5) ≤ f.dual (toDual 3) := by
  intro f
  exact f.dual.monotone (OrderDual.toDual_le_toDual.mpr (by decide))

/-! ### `@[to_dual]`-generated declarations -/

@[to_dual strict_dual_inf_le]
private theorem strict_dual_le_sup {α : Type*} [SemilatticeSup α] (a b : α) :
    a ≤ a ⊔ b := le_sup_left

example : (3 : ℕ) ⊓ 5 ≤ 3 := strict_dual_inf_le 3 5
example : (3 : ℕ) ≤ 3 ⊔ 5 := strict_dual_le_sup 3 5
