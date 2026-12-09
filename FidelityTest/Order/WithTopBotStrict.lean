/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.Data.ENat.Defs
import Mathlib.Data.EReal.Basic
import Mathlib.Order.Hom.WithTopBot

/-!
# Strict boundaries for adjoined endpoints

These regressions keep `WithBot` and `WithTop` distinct over the same carrier and exercise their
named duality maps, order map lifts, and extended-number consumers.
-/

open OrderDual

private def expectTop (x : WithTop ℕ) := x
private def expectBot (x : WithBot ℕ) := x

/--
error: Type mismatch
  x
has type
  WithBot ℕ
but is expected to have type
  WithTop ℕ
-/
#guard_msgs in
example (x : WithBot ℕ) : WithTop ℕ := x

/--
error: Type mismatch
  x
has type
  WithTop ℕ
but is expected to have type
  WithBot ℕ
-/
#guard_msgs in
example (x : WithTop ℕ) : WithBot ℕ := x

/--
error: Application type mismatch: The argument
  ⊥
has type
  WithBot ℕ
but is expected to have type
  WithTop ℕ
in the application
  expectTop ⊥
-/
#guard_msgs in
example : WithTop ℕ := expectTop (⊥ : WithBot ℕ)

/--
error: Application type mismatch: The argument
  ⊤
has type
  WithTop ℕ
but is expected to have type
  WithBot ℕ
in the application
  expectBot ⊤
-/
#guard_msgs in
example : WithBot ℕ := expectBot (⊤ : WithTop ℕ)

/--
error: Tactic `rfl` failed: The left-hand side
  WithBot ℕ
is not definitionally equal to the right-hand side
  WithTop ℕ

⊢ WithBot ℕ = WithTop ℕ
-/
#guard_msgs in
example : WithBot ℕ = WithTop ℕ := by with_unfolding_all rfl

/-! ### Fresh endpoints and eliminators -/

example : (↑(⊤ : WithTop ℕ) : WithTop (WithTop ℕ)) < ⊤ := WithTop.coe_lt_top _
example : (⊥ : WithBot (WithBot ℕ)) < ↑(⊥ : WithBot ℕ) := WithBot.bot_lt_coe _

example (a : ℕ) : WithTop.recTopCoe (C := fun _ => ℕ) 0 Nat.succ ↑a = a.succ :=
  WithTop.recTopCoe_coe (C := fun _ => ℕ) 0 Nat.succ a
example : WithTop.recTopCoe (C := fun _ : WithTop ℕ => ℕ) 0 Nat.succ ⊤ = 0 := by simp
example (a : ℕ) : WithBot.recBotCoe (C := fun _ => ℕ) 0 Nat.succ ↑a = a.succ :=
  WithBot.recBotCoe_coe (C := fun _ => ℕ) 0 Nat.succ a
example : WithBot.recBotCoe (C := fun _ : WithBot ℕ => ℕ) 0 Nat.succ ⊥ = 0 := by simp

/-! ### Duality maps -/

section Duality

variable {α β : Type*}

example : WithBot.toDual (⊥ : WithBot α) = ⊤ := WithBot.toDual_bot
example : WithTop.toDual (⊤ : WithTop α) = ⊥ := WithTop.toDual_top
example : WithBot.ofDual (⊥ : WithBot αᵒᵈ) = ⊤ := WithBot.ofDual_bot
example : WithTop.ofDual (⊤ : WithTop αᵒᵈ) = ⊥ := WithTop.ofDual_top

example (a : α) : WithBot.toDual (↑a : WithBot α) = ↑(toDual a) := WithBot.toDual_apply_coe a
example (a : α) : WithTop.toDual (↑a : WithTop α) = ↑(toDual a) := WithTop.toDual_apply_coe a
example (a : αᵒᵈ) : WithBot.ofDual (↑a : WithBot αᵒᵈ) = ↑(ofDual a) := WithBot.ofDual_apply_coe a
example (a : αᵒᵈ) : WithTop.ofDual (↑a : WithTop αᵒᵈ) = ↑(ofDual a) := WithTop.ofDual_apply_coe a

example : WithBot.toDual.symm = WithTop.ofDual (α := α) := WithBot.toDual_symm
example : WithTop.toDual.symm = WithBot.ofDual (α := α) := WithTop.toDual_symm

example [LE α] (x y : WithBot α) : x.toDual ≤ y.toDual ↔ y ≤ x := WithBot.toDual_le_toDual_iff
example [LE α] (x y : WithTop α) : x.toDual ≤ y.toDual ↔ y ≤ x := WithTop.toDual_le_toDual_iff
example [LT α] (x y : WithBot α) : x.toDual < y.toDual ↔ y < x := WithBot.toDual_lt_toDual_iff
example [LT α] (x y : WithTop α) : x.toDual < y.toDual ↔ y < x := WithTop.toDual_lt_toDual_iff

example (f : α → β) (x : WithBot α) :
    (x.map f).toDual = x.toDual.map (toDual ∘ f ∘ ofDual) := WithBot.toDual_map f x
example (f : α → β) (x : WithTop α) :
    (x.map f).toDual = x.toDual.map (toDual ∘ f ∘ ofDual) := WithTop.toDual_map f x
example (f : αᵒᵈ → βᵒᵈ) (x : WithBot αᵒᵈ) :
    (x.map f).ofDual = x.ofDual.map (ofDual ∘ f ∘ toDual) := WithBot.ofDual_map f x
example (f : αᵒᵈ → βᵒᵈ) (x : WithTop αᵒᵈ) :
    (x.map f).ofDual = x.ofDual.map (ofDual ∘ f ∘ toDual) := WithTop.ofDual_map f x

example [LE α] : (WithTop.toDualBotEquiv : WithTop αᵒᵈ → (WithBot α)ᵒᵈ) =
    toDual ∘ WithTop.ofDual := WithTop.coe_toDualBotEquiv
example [LE α] : (WithBot.toDualTopEquiv : WithBot αᵒᵈ → (WithTop α)ᵒᵈ) =
    toDual ∘ WithBot.ofDual := WithBot.coe_toDualTopEquiv

end Duality

/-! ### Order maps and extended-number consumers -/

example (f : ℕ →o ℕ) : f.withTopMap ⊤ = ⊤ := rfl
example (f : ℕ →o ℕ) (a : ℕ) : f.withTopMap ↑a = ↑(f a) := rfl
example (f : ℕ →o ℕ) : f.withBotMap ⊥ = ⊥ := rfl
example (f : ℕ →o ℕ) (a : ℕ) : f.withBotMap ↑a = ↑(f a) := rfl

example : ENat.recTopCoe (C := fun _ => ℕ) 0 Nat.succ ⊤ = 0 := by simp
example (a : ℕ) : ENat.recTopCoe (C := fun _ => ℕ) 0 Nat.succ ↑a = a + 1 := by simp

example : EReal.rec (motive := fun _ => ℕ) 0 (fun _ => 1) 2 ⊥ = 0 := by simp
example (a : ℝ) : EReal.rec (motive := fun _ => ℕ) 0 (fun _ => 1) 2 ↑a = 1 := by simp
example : EReal.rec (motive := fun _ => ℕ) 0 (fun _ => 1) 2 ⊤ = 2 := by simp
example (a : ℝ) : (⊥ : EReal) < EReal.orderEmbedding a ∧ EReal.orderEmbedding a < ⊤ :=
  ⟨EReal.bot_lt_coe a, EReal.coe_lt_top a⟩
