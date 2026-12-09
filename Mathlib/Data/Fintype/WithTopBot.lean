/-
Copyright (c) 2025 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel
-/
module

public import Mathlib.Data.Fintype.Option
public import Mathlib.Order.TypeTags

/-!
# Fintype instances for `WithTop α` and `WithBot α`
-/

public section

variable {α : Type*}

@[to_dual]
instance [Fintype α] : Fintype (WithTop α) :=
  Fintype.ofEquiv (Option α)
    ⟨fun | none => ⊤ | some a => a,
     WithTop.recTopCoe none Option.some,
     fun | none => rfl | some _ => rfl,
     fun | ⊤ => rfl | (_ : α) => rfl⟩

@[to_dual]
instance [Finite α] : Finite (WithTop α) :=
  have := Fintype.ofFinite α
  Finite.of_fintype _
