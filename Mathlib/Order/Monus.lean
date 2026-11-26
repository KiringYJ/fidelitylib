/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Init.Prelude
import Mathlib.Tactic.Linter.Header

/-!
# Additive residual (monus)

`a ∸ b` denotes the monus of `a` by `b`. Its defining relation is
`a ∸ b ≤ c ↔ a ≤ b + c`, with `b` as the left summand. This formulation
also applies when addition is noncommutative.
-/

@[expose] public section

universe u

/-- An additive residual for left translation. -/
class Monus (α : Type u) [LE α] [Add α] where
  /-- The residual of `a` by `b`, written `a ∸ b`. -/
  monus : α → α → α
  /-- The defining order relation for the residual. -/
  monus_le_iff (a b c : α) : monus a b ≤ c ↔ a ≤ b + c

@[inherit_doc] infixl:65 " ∸ " => Monus.monus
