/-
Copyright (c) 2014 Parikshit Khanna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Parikshit Khanna, Jeremy Avigad, Leonardo de Moura, Floris van Doorn, Mario Carneiro
-/
module

public import Mathlib.Data.Nat.Monus.Lemmas
public import Batteries.Data.List.Perm
public import Mathlib.Tactic.Common
public import Batteries.Data.List.Lemmas
public import Mathlib.Tactic.Attr.Core

/-!
# Counting in lists

This file proves basic properties of `List.countP` and `List.count`, which count the number of
elements of a list satisfying a predicate and equal to a given element respectively.
-/

public section

assert_not_exists Monoid Set.range

open Nat

variable {α β : Type*}

namespace List

@[simp]
theorem countP_lt_length_iff {l : List α} {p : α → Bool} :
    l.countP p < l.length ↔ ∃ a ∈ l, p a = false := by
  simp [Nat.lt_iff_le_and_ne, countP_le_length]

variable [BEq α] [LawfulBEq α] {l l₁ l₂ : List α}

@[simp]
theorem count_lt_length_iff {a : α} : l.count a < l.length ↔ ∃ b ∈ l, b ≠ a := by simp [count]

lemma countP_erase (p : α → Bool) (l : List α) (a : α) :
    countP p (l.erase a) = countP p l ∸ if a ∈ l ∧ p a then 1 else 0 := by
  have hlen (l : List α) (a : α) :
      (l.erase a).length = if a ∈ l then l.length ∸ 1 else l.length := length_erase
  rw [countP_eq_length_filter, ← erase_filter, countP_eq_length_filter, hlen]
  simp only [mem_filter]
  split_ifs <;> simp

lemma count_diff (a : α) (l₁ : List α) :
    ∀ l₂, count a (l₁.diff l₂) = count a l₁ ∸ count a l₂
  | [] => rfl
  | b :: l₂ => by
    have hcount : count a (l₁.erase b) = count a l₁ ∸ (if b == a then 1 else 0) := count_erase
    simp only [diff_cons, count_diff, hcount, beq_iff_eq, Nat.monus_right_comm, count_cons,
      Nat.monus_add_eq]

lemma countP_diff (hl : l₂ <+~ l₁) (p : α → Bool) :
    countP p (l₁.diff l₂) = countP p l₁ ∸ countP p l₂ := by
  refine (Nat.monus_eq_of_eq_add ?_).symm
  rw [← countP_append]
  exact ((subperm_append_diff_self_of_count_le <| subperm_ext_iff.1 hl).symm.trans
    perm_append_comm).countP_eq _

@[simp]
theorem count_map_of_injective [BEq β] [LawfulBEq β] (l : List α) (f : α → β)
    (hf : Function.Injective f) (x : α) : count (f x) (map f l) = count x l := by
  simp only [count, countP_map]
  unfold Function.comp
  simp only [hf.beq_eq]

end List
