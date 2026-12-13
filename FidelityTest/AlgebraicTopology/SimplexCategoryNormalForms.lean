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
evaluation. The lift is private now, and the public statements are the recovery criterion
`mem_standardσ_iff` and the injectivity `standardσ_injective`.

These regressions pin the privacy of the raw lift, the degenerate normal form `m = 0`, `L = [0]`
whose two source indices are both sent to `0`, the entry of `L = [1]` as a genuine repeated adjacent
value, the rejection of the non-entry `0` of `[1]`, and the injectivity on two admissible lists of
the same length.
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

/-- The recovery criterion detects the entry `0` of `[0]`. -/
example :
    ((toSimplexCategory.map (standardσ [0] (m₁ := 1) (m₂ := 0) (by decide))).toOrderHom
        (⟨0, by decide⟩ : Fin (1 + 1)) : ℕ) =
      ((toSimplexCategory.map (standardσ [0] (m₁ := 1) (m₂ := 0) (by decide))).toOrderHom
        (⟨1, by decide⟩ : Fin (1 + 1)) : ℕ) := by
  have h := (mem_standardσ_iff (L := [0]) (m := 0) (n := 1) (IsAdmissible.singleton (by decide))
    (by decide) ⟨0, by decide⟩).mp (by decide : (0 : ℕ) ∈ [0])
  simp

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

/-- The recovery criterion detects that single entry. -/
example :
    ((toSimplexCategory.map (standardσ [1] (m₁ := 2) (m₂ := 1) (by decide))).toOrderHom
        (⟨1, by decide⟩ : Fin (2 + 1)) : ℕ) =
      ((toSimplexCategory.map (standardσ [1] (m₁ := 2) (m₂ := 1) (by decide))).toOrderHom
        (⟨2, by decide⟩ : Fin (2 + 1)) : ℕ) := by
  have h := (mem_standardσ_iff (L := [1]) (m := 1) (n := 2) (IsAdmissible.singleton (by decide))
    (by decide) ⟨1, by decide⟩).mp (by decide : (1 : ℕ) ∈ [1])
  simpa using h

/-- The criterion rejects the index `0` of `[1]`: the order map moves there, so the index is not an
entry of the list. -/
example :
    ((toSimplexCategory.map (standardσ [1] (m₁ := 2) (m₂ := 1) (by decide))).toOrderHom
        (⟨0, by decide⟩ : Fin (2 + 1)) : ℕ) ≠
      ((toSimplexCategory.map (standardσ [1] (m₁ := 2) (m₂ := 1) (by decide))).toOrderHom
        (⟨1, by decide⟩ : Fin (2 + 1)) : ℕ) := by
  have h := (mem_standardσ_iff (L := [1]) (m := 1) (n := 2) (IsAdmissible.singleton (by decide))
    (by decide) ⟨0, by decide⟩).not
  simpa using h

/-! ### The normal form as a term -/

/-- The normal form of `standardσ [0]` is `[0]`. -/
example : normalForm (m := 0) (b := 1) (standardσ (m₁ := 1) (m₂ := 0) [0] (by decide)) = [0] :=
  normalForm_eq_of_standardσ _ (IsAdmissible.singleton (by decide)) (by decide) rfl

/-- The normal form of `standardσ [1]` is `[1]`. -/
example : normalForm (m := 1) (b := 1) (standardσ (m₁ := 2) (m₂ := 1) [1] (by decide)) = [1] :=
  normalForm_eq_of_standardσ _ (IsAdmissible.singleton (by decide)) (by decide) rfl

/-- The normal form of the identity is empty. -/
example : normalForm (m := 0) (b := 0) (𝟙 (mk 0)) = [] :=
  normalForm_eq_of_standardσ _ (L := []) (IsAdmissible.nil 0) rfl rfl

/-! ### The normal form of a `P_σ` morphism -/

/-- The normal form of the degeneracy `σ 0 : [2] ⟶ [1]` is `[0]`. -/
example : normalForm (m := 1) (b := 1) (σ (0 : Fin (1 + 1))) = [0] :=
  normalForm_eq_of_standardσ (m := 1) (b := 1) (f := σ (0 : Fin (1 + 1))) (L := [0])
    (IsAdmissible.singleton (by decide)) rfl (by simp [standardσ])

/-- `normalForm_spec` records admissibility, the length, and the representation of the morphism. -/
example : IsAdmissible 1 (normalForm (m := 1) (b := 1) (σ (0 : Fin (1 + 1)))) ∧
    (normalForm (m := 1) (b := 1) (σ (0 : Fin (1 + 1)))).length = 1 := by
  obtain ⟨h₁, h₂, -⟩ := normalForm_spec (σ (0 : Fin (1 + 1))) (P_σ.σ (0 : Fin (1 + 1)))
  exact ⟨h₁, h₂⟩

/-- Any admissible list of length one that represents `σ 0` is `[0]`: the normal form is unique. -/
example (L : List ℕ) (hL : IsAdmissible 1 L) (hlen : L.length = 1)
    (h : ∃ hk : 1 + L.length = 1 + 1,
      toSimplexHom (σ (0 : Fin (1 + 1))) = toSimplexHom (standardσ L hk)) : L = [0] := by
  have huniq := existsUnique_normalForm_P_σ (m := 1) (b := 1) (σ (0 : Fin (1 + 1)))
    (P_σ.σ (0 : Fin (1 + 1)))
  have hspec := normalForm_spec (m := 1) (b := 1) (σ (0 : Fin (1 + 1)))
    (P_σ.σ (0 : Fin (1 + 1)))
  have hLNF : L = normalForm (m := 1) (b := 1) (σ (0 : Fin (1 + 1))) :=
    huniq.unique ⟨hL, hlen, h⟩ hspec
  have hwf : normalForm (m := 1) (b := 1) (σ (0 : Fin (1 + 1))) = [0] :=
    normalForm_eq_of_standardσ (m := 1) (b := 1) (f := σ (0 : Fin (1 + 1))) (L := [0])
      (IsAdmissible.singleton (by decide)) rfl (by simp [standardσ])
  exact hLNF.trans hwf

/-! ### Injectivity of the normal form -/

/-- Two admissible lists of the same length with different entries give different normal forms. -/
example : standardσ (m₁ := 2) (m₂ := 1) [0] (by decide) ≠
    standardσ (m₁ := 2) (m₂ := 1) [1] (by decide) := by
  intro h
  have := (standardσ_injective (L := [0]) (L' := [1]) (IsAdmissible.singleton (by decide))
    (IsAdmissible.singleton (by decide)) (by decide) (by decide)).mp h
  simp at this

/-! ### The checked domain -/

/-- `[1]` is not `0`-admissible, so the checked evaluation is unavailable there: the raw recursion
would still compute, but no `standardσ` statement applies. -/
example : ¬ IsAdmissible 0 [1] := by
  rw [isAdmissible_singleton_iff]
  decide

end SimplexCategoryGenRel
