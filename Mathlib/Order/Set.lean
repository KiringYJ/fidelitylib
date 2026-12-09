/-
Copyright (c) 2022 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Data.Set.Image
public import Mathlib.Order.TypeTags

/-! # `Set.range` on `WithBot` and `WithTop` -/

public section

open Set

variable {α β : Type*}

theorem WithBot.range_eq (f : WithBot α → β) :
    range f = insert (f ⊥) (range (f ∘ WithBot.some : α → β)) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    cases x with
    | bot => exact Or.inl rfl
    | coe a => exact Or.inr ⟨a, rfl⟩
  · rintro (rfl | ⟨a, rfl⟩)
    · exact ⟨⊥, rfl⟩
    · exact ⟨a, rfl⟩

theorem WithTop.range_eq (f : WithTop α → β) :
    range f = insert (f ⊤) (range (f ∘ WithTop.some : α → β)) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    cases x with
    | top => exact Or.inl rfl
    | coe a => exact Or.inr ⟨a, rfl⟩
  · rintro (rfl | ⟨a, rfl⟩)
    · exact ⟨⊤, rfl⟩
    · exact ⟨a, rfl⟩
