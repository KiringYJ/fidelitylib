/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.Data.List.Perm.Basic

/-!
Single-import regression test for `Mathlib.Data.List.Perm.Basic` verifying that named
`List.union` / `List.inter` membership, recursion, and permutation congruence lemmas are
available to `simp` and `grind` while retired `Union`/`Inter` instances remain rejected.
-/

/-- error: failed to synthesize
  Union (List ℕ)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs in
#synth Union (List ℕ)

/-- error: failed to synthesize
  Inter (List ℕ)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs in
#synth Inter (List ℕ)

example {α : Type*} [BEq α] (l : List α) : ([] : List α).union l = l := by simp
example {α : Type*} [BEq α] (l : List α) : ([] : List α).union l = l := by grind
example {α : Type*} [BEq α] (a : α) (l₁ l₂ : List α) :
    (a :: l₁).union l₂ = (l₁.union l₂).insert a := by simp
example {α : Type*} [BEq α] (a : α) (l₁ l₂ : List α) :
    (a :: l₁).union l₂ = (l₁.union l₂).insert a := by grind

example {α : Type*} [BEq α] [LawfulBEq α] {x : α} {l₁ l₂ : List α} :
    x ∈ l₁.union l₂ ↔ x ∈ l₁ ∨ x ∈ l₂ := by simp

example {α : Type*} [BEq α] [LawfulBEq α] {x : α} {l₁ l₂ : List α} :
    x ∈ l₁.union l₂ ↔ x ∈ l₁ ∨ x ∈ l₂ := by grind

example {α : Type*} [BEq α] [LawfulBEq α] {x : α} {l₁ l₂ : List α} :
    x ∈ l₁.inter l₂ ↔ x ∈ l₁ ∧ x ∈ l₂ := by simp

example {α : Type*} [BEq α] [LawfulBEq α] {x : α} {l₁ l₂ : List α} :
    x ∈ l₁.inter l₂ ↔ x ∈ l₁ ∧ x ∈ l₂ := by grind

example {α : Type*} [BEq α] [LawfulBEq α] {l₁ l₂ t₁ t₂ : List α}
    (p₁ : l₁.Perm l₂) (p₂ : t₁.Perm t₂) : (l₁.union t₁).Perm (l₂.union t₂) :=
  p₁.union_congr p₂

example {α : Type*} [BEq α] [LawfulBEq α] {l₁ l₂ t₁ t₂ : List α}
    (p₁ : l₁.Perm l₂) (p₂ : t₁.Perm t₂) : (l₁.inter t₁).Perm (l₂.inter t₂) :=
  p₁.inter_congr p₂
