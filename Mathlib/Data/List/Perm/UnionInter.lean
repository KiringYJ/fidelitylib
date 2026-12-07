/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Batteries.Data.List.Perm
public import Mathlib.Data.List.UnionInter

/-!
# Permutation congruence lemmas for `List.union` and `List.inter`

This module provides named-operation permutation congruence lemmas for `List.union` and
`List.inter` without depending on the retired `Union (List α)` and `Inter (List α)` instances.
It sits directly above `Batteries.Data.List.Perm` and `Mathlib.Data.List.UnionInter` so
lightweight entrypoints that re-export `Batteries.Data.List.Perm` expose these replacements
without importing `Mathlib.Data.List.Perm.Basic`.
-/

public section

namespace List

variable {α : Type*}

theorem Perm.union_congr_right [BEq α] [LawfulBEq α] {l₁ l₂ : List α} (t : List α)
    (h : l₁ ~ l₂) : l₁.union t ~ l₂.union t := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact ih.insert a
  | swap => exact perm_insert_swap _ _ _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem Perm.union_congr_left [BEq α] [LawfulBEq α] (l : List α) {t₁ t₂ : List α}
    (h : t₁ ~ t₂) : l.union t₁ ~ l.union t₂ := by
  induction l with
  | nil => exact h
  | cons a _ ih => exact ih.insert a

theorem Perm.union_congr [BEq α] [LawfulBEq α] {l₁ l₂ t₁ t₂ : List α}
    (p₁ : l₁ ~ l₂) (p₂ : t₁ ~ t₂) : l₁.union t₁ ~ l₂.union t₂ :=
  (p₁.union_congr_right t₁).trans (p₂.union_congr_left l₂)

theorem Perm.inter_congr_right [BEq α] {l₁ l₂ : List α} (t : List α) (h : l₁ ~ l₂) :
    l₁.inter t ~ l₂.inter t :=
  h.filter _

theorem Perm.inter_congr_left [BEq α] [LawfulBEq α] (l : List α) {t₁ t₂ : List α}
    (h : t₁ ~ t₂) : l.inter t₁ = l.inter t₂ :=
  filter_congr fun a _ => by simpa using h.mem_iff (a := a)

theorem Perm.inter_congr [BEq α] [LawfulBEq α] {l₁ l₂ t₁ t₂ : List α}
    (p₁ : l₁ ~ l₂) (p₂ : t₁ ~ t₂) : l₁.inter t₁ ~ l₂.inter t₂ :=
  p₂.inter_congr_left l₂ ▸ p₁.inter_congr_right t₁

end List
