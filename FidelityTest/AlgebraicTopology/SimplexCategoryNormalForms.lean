/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.NormalForms

/-!
# Checked simplicial words and their normal forms

Exercise the public constructors, composition of nonstandard words and reconstruction
in the category presented by generators and relations.
-/

namespace SimplexCategoryGenRel

open CategoryTheory

/-- error: Unknown constant `SimplexCategoryGenRel.simplicialEvalσ` -/
#guard_msgs in
#check SimplexCategoryGenRel.simplicialEvalσ

/-! ### Generator bounds and source coordinates -/

/--
error: Tactic `decide` proved that the proposition
  IsσWord 0 [1]
is false
-/
#guard_msgs in
example : mk 1 ⟶ mk 0 := standardσ [1] rfl (by decide)

/--
error: Tactic `decide` proved that the proposition
  IsσWord 1 [2]
is false
-/
#guard_msgs in
example : mk 2 ⟶ mk 1 := standardσ [2] rfl (by decide)

/--
error: Tactic `decide` proved that the proposition
  2 < (toSimplexCategory.obj (mk 1)).len + 1
is false
-/
#guard_msgs in
example : Fin 1 :=
  (toSimplexCategory.map (standardσ [0] (m₁ := 1) (m₂ := 0) rfl (by decide))).toOrderHom
    ⟨2, by decide⟩

example (j : Fin 2) :
    (toSimplexCategory.map (standardσ [0] (m₁ := 1) (m₂ := 0) rfl (by decide))).toOrderHom j =
      0 := by
  fin_cases j <;> decide

example : standardσ [1] (m₁ := 2) (m₂ := 1) rfl (by decide) = σ (1 : Fin 2) :=
  Category.id_comp (σ (1 : Fin 2))

example (j : Fin 3) :
    (toSimplexCategory.map (standardσ [1] (m₁ := 2) (m₂ := 1) rfl (by decide))).toOrderHom j =
      if j = 0 then 0 else 1 := by
  fin_cases j <;> decide

example {m n : ℕ} {L : List ℕ} (hk : m + L.length = n) (hw : IsσWord m L) :
    Monotone (toSimplexCategory.map (standardσ L hk hw)).toOrderHom :=
  OrderHom.monotone _

/-! ### Valid words need not be standard -/

example : ¬ IsAdmissible 0 [0, 0] := by simp

example : standardσ [0] (m₁ := 2) (m₂ := 1) rfl (by decide) ≫
    standardσ [0] (m₁ := 1) (m₂ := 0) rfl (by decide) =
    standardσ [0, 0] rfl (by decide) :=
  standardσ_comp_standardσ [0] [0] rfl rfl (by decide) (by decide)

private theorem repeated_word : standardσ [0, 0] (m₁ := 2) (m₂ := 0) rfl (by decide) =
    standardσ [0, 1] rfl (by decide) :=
  (standardσ_simplicialInsert (m := 0) [0] (.singleton (by decide)) 0 (by decide) 2 rfl).symm

example : normalForm (standardσ [0, 0] (m₁ := 2) (m₂ := 0) rfl (by decide))
    (P_σ.standardσ _ _) = [0, 1] := by
  have h : IsAdmissible 0 [0, 1] := by simp
  have h' : P_σ (standardσ [0, 0] (m₁ := 2) (m₂ := 0) rfl (by decide)) :=
    P_σ.standardσ _ _
  exact normalForm_eq_of_standardσ _ h' h rfl (congrArg _ repeated_word)

example : P_σ (standardσ [1, 0] (m₁ := 3) (m₂ := 1) rfl (by decide)) :=
  P_σ.standardσ _ _

/-! ### Recovery in the presented category -/

example : normalForm (𝟙 (mk 0)) (.id _) = [] :=
  normalForm_standardσ (IsAdmissible.nil 0) rfl

example (j : Fin 2) :
    j.val ∈ normalForm (σ (1 : Fin 2)) (P_σ.σ _) ↔ j = 1 := by
  erw [mem_normalForm_iff _ _ j]
  fin_cases j <;> decide

example : standardσ [0] (m₁ := 2) (m₂ := 1) rfl (by decide) ≠
    standardσ [1] rfl (by decide) := by
  intro h
  have he := (standardσ_injective (L := [0]) (L' := [1]) (m := 1) (.singleton (by decide))
    (.singleton (by decide)) rfl rfl).mp h
  simp at he

example {m b : ℕ} (f : mk (m + b) ⟶ mk m) (hf : P_σ f) :
    (normalForm f hf).length = b := by
  obtain ⟨_, hk, _⟩ := normalForm_spec f hf
  exact Nat.add_left_cancel hk

example {x y : SimplexCategoryGenRel} (f : x ⟶ y) (hf : P_σ f)
    (L : List ℕ) (hL : IsAdmissible y.len L) (hk : y.len + L.length = x.len)
    (he : f = standardσ L hk hL.isσWord) : L = normalForm f hf :=
  (existsUnique_normalForm_P_σ f hf).unique ⟨hL, hk, he⟩ (normalForm_spec f hf)

example {x y z : SimplexCategoryGenRel} (f : x ⟶ y) (hf : P_σ f) (g : y ⟶ z) :
    ∃ L : List ℕ, ∃ hL : IsAdmissible y.len L, ∃ hk : y.len + L.length = x.len,
      f ≫ g = standardσ L hk hL.isσWord ≫ g := by
  obtain ⟨hL, hk, he⟩ := normalForm_spec f hf
  exact ⟨_, hL, hk, he =≫ g⟩

/-- A constant endomorphism of `[1]` has a repeated pair but cannot be a σ-word. -/
example : ¬ P_σ (σ (0 : Fin 1) ≫ δ (0 : Fin 2)) := by
  intro hf
  obtain ⟨L, hL, hk, he⟩ := exists_normal_form_P_σ _ hf
  have hnil : L = [] := List.eq_nil_of_length_eq_zero (by simp at hk; omega)
  subst L
  have h : σ (0 : Fin 1) ≫ δ (0 : Fin 2) = 𝟙 (mk 1) := he
  have heq := congrArg (fun f : mk 1 ⟶ mk 1 =>
    ((toSimplexCategory.map f).toOrderHom 0).val) h
  exact (by decide : ((toSimplexCategory.map (σ (0 : Fin 1) ≫ δ (0 : Fin 2))).toOrderHom 0).val ≠
    ((toSimplexCategory.map (𝟙 (mk 1))).toOrderHom 0).val) heq

/-! ### Coface bounds and basic words -/

/--
error: Tactic `decide` proved that the proposition
  IsδWord 0 [2]
is false
-/
#guard_msgs in
example : mk 0 ⟶ mk 1 := standardδ [2] rfl (by decide)

/--
error: Tactic `decide` proved that the proposition
  IsδWord 0 [1, 3]
is false
-/
#guard_msgs in
example : mk 0 ⟶ mk 2 := standardδ [1, 3] rfl (by decide)

example : normalFormδ (𝟙 (mk 0)) (.id _) = [] :=
  normalFormδ_standardδ (m := 0) (IsAdmissible.nil 1) rfl

example : standardδ [2] (m := 1) (n := 2) rfl (by decide) = δ (2 : Fin 3) :=
  Category.comp_id (δ (2 : Fin 3))

/-! ### Coface concatenation and recovery -/

example : ¬ IsAdmissible 1 [0, 0] := by simp

example : standardδ [0, 0] (m := 0) (n := 2) rfl (by decide) =
    standardδ [0, 1] rfl (by decide) :=
  (standardδ_simplicialInsert (m := 0) [0] (.singleton (by decide)) 0 (by decide) 2 rfl).symm

example : normalFormδ (standardδ [0, 0] (m := 0) (n := 2) rfl (by decide))
    (P_δ.standardδ _ _) = [0, 1] :=
  normalFormδ_eq_of_standardδ _ (P_δ.standardδ _ _) (by simp) rfl (by decide)

example : standardδ [1] (m := 2) (n := 3) rfl (by decide) ≫
    standardδ [2, 0] (m := 3) (n := 5) rfl (by decide) =
    standardδ [1, 2, 0] rfl (by decide) :=
  standardδ_comp_standardδ [1] [2, 0] rfl rfl (by decide) (by decide)

private def cofaceComposite : mk 2 ⟶ mk 5 :=
  standardδ [1, 2, 0] rfl (by decide)

example : List.ofFn (toSimplexCategory.map cofaceComposite).toOrderHom = [1, 4, 5] := by decide

private theorem cofaceComposite_mem : P_δ cofaceComposite := by
  unfold cofaceComposite
  exact P_δ.standardδ _ _

example : normalFormδ cofaceComposite cofaceComposite_mem = [0, 2, 3] :=
  normalFormδ_eq_of_standardδ _ cofaceComposite_mem (by simp) rfl (by decide)

example {x y : SimplexCategoryGenRel} (f : x ⟶ y) (hf : P_δ f)
    (L : List ℕ) (hL : IsAdmissible (x.len + 1) L) (hk : x.len + L.length = y.len)
    (he : f = standardδ L hk hL.isδWord) : L = normalFormδ f hf :=
  (existsUnique_normalForm_P_δ f hf).unique ⟨hL, hk, he⟩ (normalFormδ_spec f hf)

example {x y z : SimplexCategoryGenRel} (f : x ⟶ y) (hf : P_δ f) (g : y ⟶ z) :
    ∃ L : List ℕ, ∃ hL : IsAdmissible (x.len + 1) L, ∃ hk : x.len + L.length = y.len,
      f ≫ g = standardδ L hk hL.isδWord ≫ g := by
  obtain ⟨hL, hk, he⟩ := normalFormδ_spec f hf
  exact ⟨_, hL, hk, he =≫ g⟩

/-- The constant endomorphism of `[1]` with value `1`. -/
private def constantEndomorphism : mk 1 ⟶ mk 1 :=
  σ (0 : Fin 1) ≫ δ (0 : Fin 2)

example : 0 ∈ omittedIndices constantEndomorphism :=
  (mem_omittedIndices_iff constantEndomorphism ⟨0, by decide⟩).2 (by
    intro k he
    have h : ((toSimplexCategory.map constantEndomorphism).toOrderHom k).val ≠ 0 := by
      change Fin 2 at k
      fin_cases k <;> decide
    exact h (congrArg Fin.val he))

example : ¬ P_δ constantEndomorphism := by
  intro hf
  obtain ⟨L, hL, hk, he⟩ := exists_normal_form_P_δ _ hf
  have hnil : L = [] := List.eq_nil_of_length_eq_zero (by simp at hk; omega)
  subst L
  have h : constantEndomorphism = 𝟙 (mk 1) := he
  exact (by decide :
    toSimplexCategory.map constantEndomorphism ≠ toSimplexCategory.map (𝟙 (mk 1))) (congrArg _ h)

end SimplexCategoryGenRel
