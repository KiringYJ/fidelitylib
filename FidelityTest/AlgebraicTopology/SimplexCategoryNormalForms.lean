/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.NormalForms

/-!
# Checked evaluation of the `standardσ` normal forms

`SimplexCategoryGenRel.simplicialEvalσ` was the raw recursive lift of the order map of a composite
of degeneracies. It is defined for every list of natural numbers, so it also returns values on
non-admissible lists and on out-of-bounds indices, where it does not describe a simplex-map
evaluation. The lift is private now, and the public evaluation statement is
`SimplexCategoryGenRel.mem_isAdmissible_iff`, which reads membership in the admissible list off the
order map of `standardσ` itself.

These regressions pin the privacy of the raw lift, the degenerate normal form `m = 0`, `L = [0]`
whose two source indices are both sent to `0`, and a genuine repeated adjacent value at `L = [1]`.
-/

namespace SimplexCategoryGenRel

open CategoryTheory

/-! ### The raw lift is not public -/

-- The recursive lift is implementation-only: importing the module does not expose it.
/--
error: Unknown constant `SimplexCategoryGenRel.simplicialEvalσ`
-/
#guard_msgs in
#check SimplexCategoryGenRel.simplicialEvalσ

/-! ### The degenerate normal form `[0]` -/

/-- `[0]` is `0`-admissible and generates `σ 0 : [1] ⟶ [0]`. Both indices of the source simplex
are sent to `0`. -/
example :
    ((toSimplexCategory.map (standardσ [0] (m₁ := 1) (m₂ := 0) (by decide))).toOrderHom
        (⟨0, by decide⟩ : Fin (1 + 1)) : ℕ) = 0 ∧
      ((toSimplexCategory.map (standardσ [0] (m₁ := 1) (m₂ := 0) (by decide))).toOrderHom
        (⟨1, by decide⟩ : Fin (1 + 1)) : ℕ) = 0 := by
  decide

/-- The public criterion detects the entry `0` of `[0]`. -/
example :
    (0 : ℕ) ∈ [0] ↔
      ((toSimplexCategory.map (standardσ [0] (m₁ := 1) (m₂ := 0) (by decide))).toOrderHom
          (⟨0, by decide⟩ : Fin (1 + 1)) : ℕ) =
        ((toSimplexCategory.map (standardσ [0] (m₁ := 1) (m₂ := 0) (by decide))).toOrderHom
          (⟨1, by decide⟩ : Fin (1 + 1)) : ℕ) :=
  mem_isAdmissible_iff (L := [0]) (m₂ := 0) (m₁ := 1)
    (IsAdmissible.singleton (by decide)) (by decide) 0 (by decide)

/-! ### A nonempty admissible list -/

/-- `[1]` is `1`-admissible and generates `σ 1 ≫ σ 0 : [2] ⟶ [0]`. Its order map is `0 ↦ 0`,
`1 ↦ 1`, `2 ↦ 1`, so the entry is a genuine repeated adjacent value. -/
example :
    ((toSimplexCategory.map (standardσ [1] (m₁ := 2) (m₂ := 1) (by decide))).toOrderHom
        (⟨0, by decide⟩ : Fin (2 + 1)) : ℕ) = 0 ∧
      ((toSimplexCategory.map (standardσ [1] (m₁ := 2) (m₂ := 1) (by decide))).toOrderHom
        (⟨1, by decide⟩ : Fin (2 + 1)) : ℕ) = 1 ∧
      ((toSimplexCategory.map (standardσ [1] (m₁ := 2) (m₂ := 1) (by decide))).toOrderHom
        (⟨2, by decide⟩ : Fin (2 + 1)) : ℕ) = 1 := by
  decide

/-- The public criterion detects that single entry. -/
example :
    (1 : ℕ) ∈ [1] ↔
      ((toSimplexCategory.map (standardσ [1] (m₁ := 2) (m₂ := 1) (by decide))).toOrderHom
          (⟨1, by decide⟩ : Fin (2 + 1)) : ℕ) =
        ((toSimplexCategory.map (standardσ [1] (m₁ := 2) (m₂ := 1) (by decide))).toOrderHom
          (⟨2, by decide⟩ : Fin (2 + 1)) : ℕ) :=
  mem_isAdmissible_iff (L := [1]) (m₂ := 1) (m₁ := 2)
    (IsAdmissible.singleton (by decide)) (by decide) 1 (by decide)

/-- The criterion rejects the index `0` of `[1]`: the order map moves there, so the index is not an
entry of the list. -/
example :
    ((toSimplexCategory.map (standardσ [1] (m₁ := 2) (m₂ := 1) (by decide))).toOrderHom
        (⟨0, by decide⟩ : Fin (2 + 1)) : ℕ) ≠
      ((toSimplexCategory.map (standardσ [1] (m₁ := 2) (m₂ := 1) (by decide))).toOrderHom
        (⟨1, by decide⟩ : Fin (2 + 1)) : ℕ) := by
  have h := (mem_isAdmissible_iff (L := [1]) (m₂ := 1) (m₁ := 2)
    (IsAdmissible.singleton (by decide)) (by decide) 0 (by decide)).not
  simpa using h

/-! ### The checked domain -/

/-- `[1]` is not `0`-admissible, so the checked evaluation is unavailable there: the raw recursion
would still compute, but no `standardσ` membership statement applies. -/
example : ¬ IsAdmissible 0 [1] := by
  rw [isAdmissible_singleton_iff]
  decide

end SimplexCategoryGenRel
