/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Batteries.Data.List.Lemmas
public import Mathlib.Init

/-!
# Basic lemmas for `List.union` and `List.inter`

This module provides named-operation lemmas and `simp`/`grind` rules for `List.union` and
`List.inter` without depending on the retired `Union (List α)` and `Inter (List α)` instances.
It sits directly above `Batteries.Data.List.Lemmas` and `Mathlib.Init` so lightweight entrypoints
that re-export `Batteries.Data.List.Lemmas` expose these replacements without importing
`Mathlib.Data.List.Basic`.
-/

public section

namespace List

variable {α : Type*}

theorem union_eq_foldr [BEq α] (l₁ l₂ : List α) : l₁.union l₂ = l₁.foldr .insert l₂ := rfl

@[simp, grind =]
theorem nil_union_eq [BEq α] (l : List α) : ([] : List α).union l = l := rfl

@[simp, grind =]
theorem cons_union_eq [BEq α] (a : α) (l₁ l₂ : List α) :
    (a :: l₁).union l₂ = (l₁.union l₂).insert a := rfl

@[simp, grind =]
theorem mem_union [BEq α] [LawfulBEq α] {x : α} {l₁ l₂ : List α} :
    x ∈ l₁.union l₂ ↔ x ∈ l₁ ∨ x ∈ l₂ := by
  induction l₁ with
  | nil => simp
  | cons a l₁ ih => simp [ih, or_assoc]

theorem inter_eq_filter [BEq α] (l₁ l₂ : List α) : l₁.inter l₂ = l₁.filter (elem · l₂) := rfl

@[simp, grind =]
theorem mem_inter [BEq α] [LawfulBEq α] {x : α} {l₁ l₂ : List α} :
    x ∈ l₁.inter l₂ ↔ x ∈ l₁ ∧ x ∈ l₂ := by
  simp [inter_eq_filter, mem_filter]

end List
