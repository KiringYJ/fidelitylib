/-
Copyright (c) 2025 Robin Carlier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robin Carlier
-/
module

public import Mathlib.Data.Nat.Monus
public import Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.EpiMono
/-! # Normal forms for morphisms in `SimplexCategoryGenRel`.

The codegeneracy `σ i : [m + 1] ⟶ [m]` identifies the vertices `i` and `i + 1`.
For a word `L = [i₀, …, i_{b-1}]`, `IsσWord m L` requires `iₖ ≤ m + k` at every step.
Then `standardσ` forms the composite `σ i_{b-1} ≫ ⋯ ≫ σ i₀ : [m + b] ⟶ [m]`.
The empty word represents the identity.

A standard expression also has strictly increasing indices (`IsAdmissible m L`).
The simplicial identities allow us to insert a generator into a standard expression
(`standardσ_simplicialInsert`). For any composite `f` of codegeneracies (`P_σ f`),
`normalForm` lists the positions at which the induced order map has equal adjacent
values. The theorems `normalForm_standardσ` and `normalForm_spec` give the two inverse
laws in `SimplexCategoryGenRel`, and `existsUnique_normalForm_P_σ` gives uniqueness.

## References

* [Stacks Project, §14.2](https://stacks.math.columbia.edu/tag/0164)
* [Kerodon, proof of Proposition 1.1.2.13](https://kerodon.net/tag/04FT)

## TODOs

- Show that every `P_δ` morphism admits a unique normal form.
-/

@[expose] public section

namespace SimplexCategoryGenRel

open CategoryTheory

section AdmissibleLists
-- Impl. note: We are not bundling admissible lists as a subtype of `List ℕ` so that it remains
-- easier to perform inductive constructions and proofs on such lists, and we instead bundle
-- propositions asserting that various List constructions produce admissible lists.

variable (m : ℕ)
/-- A list of natural numbers `[i₀, ⋯, iₙ]` is said to be `m`-admissible (for `m : ℕ`) if
`i₀ < ⋯ < iₙ` and `iₖ ≤ m + k` for all `k`. This would suggest the definition
`L.IsChain (· < ·) ∧ ∀ k, (h : k < L.length) → L[k] ≤ m + k`.
However, we instead define `IsAdmissible` inductively and show, in
`isAdmissible_iff_isChain_and_le`, that this is equivalent to the non-inductive definition.
-/
@[mk_iff]
inductive IsAdmissible : (m : ℕ) → (L : List ℕ) → Prop
  | nil (m : ℕ) : IsAdmissible m []
  | singleton {m a} (ha : a ≤ m) : IsAdmissible m [a]
  | cons_cons {m a b L'} (hab : a < b) (hbL : IsAdmissible (m + 1) (b :: L'))
      (ha : a ≤ m) : IsAdmissible m (a :: b :: L')

attribute [simp, grind ←] IsAdmissible.nil
attribute [grind →] IsAdmissible.cons_cons

section IsAdmissible

variable {m a b : ℕ} {L : List ℕ}

@[simp, grind =]
theorem isAdmissible_singleton_iff : IsAdmissible m [a] ↔ a ≤ m :=
  ⟨fun | .singleton h => h, .singleton⟩

@[simp, grind =]
theorem isAdmissible_cons_cons_iff : IsAdmissible m (a :: b :: L) ↔
    a < b ∧ IsAdmissible (m + 1) (b :: L) ∧ a ≤ m :=
  ⟨fun | .cons_cons hab hbL ha => ⟨hab, hbL, ha⟩, by grind⟩

theorem isAdmissible_cons_iff : IsAdmissible m (a :: L) ↔
    a ≤ m ∧ ((_ : 0 < L.length) → a < L[0]) ∧ IsAdmissible (m + 1) L := by
  cases L <;> grind

theorem isAdmissible_iff_isChain_and_le : IsAdmissible m L ↔
    L.IsChain (· < ·) ∧ ∀ k, (h : k < L.length) → L[k] ≤ m + k := by
  induction L using List.twoStepInduction generalizing m with
  | nil => simp
  | singleton _ => simp
  | cons_cons a b L _ ih =>
    rw [isAdmissible_cons_cons_iff, ih, List.isChain_cons_cons]
    constructor
    · rintro ⟨hab, ⟨chain, below⟩, ha⟩
      refine ⟨⟨hab, chain⟩, ?_⟩
      intro k hk
      cases k with
      | zero => exact ha
      | succ k =>
        simpa only [List.getElem_cons_succ, ← Nat.add_assoc, Nat.add_right_comm m 1 k] using
          below k (Nat.lt_of_succ_lt_succ hk)
    · rintro ⟨⟨hab, chain⟩, below⟩
      refine ⟨hab, ⟨chain, fun k hk => ?_⟩, below 0 (Nat.zero_lt_succ _)⟩
      simpa only [List.getElem_cons_succ, ← Nat.add_assoc, Nat.add_right_comm m 1 k] using
        below (k + 1) (Nat.succ_lt_succ hk)

theorem isAdmissible_iff_pairwise_and_le : IsAdmissible m L ↔
    L.Pairwise (· < ·) ∧ ∀ k, (h : k < L.length) → L[k] ≤ m + k := by
  rw [isAdmissible_iff_isChain_and_le, List.isChain_iff_pairwise]

theorem isAdmissible_of_isChain_of_forall_getElem_le {m L} (hL : L.IsChain (· < ·))
    (hL₂ : ∀ k, (h : k < L.length) → L[k] ≤ m + k) : IsAdmissible m L :=
  isAdmissible_iff_isChain_and_le.mpr ⟨hL, hL₂⟩

namespace IsAdmissible

@[grind →] theorem isChain {m L} (hL : IsAdmissible m L) :
    L.IsChain (· < ·) := (isAdmissible_iff_isChain_and_le.mp hL).1

@[grind →] theorem le {m} {L : List ℕ} (hL : IsAdmissible m L) : ∀ k (h : k < L.length),
    L[k] ≤ m + k := (isAdmissible_iff_isChain_and_le.mp hL).2

/-- The tail of an `m`-admissible list is (m+1)-admissible. -/
@[grind →] lemma of_cons {m a L} (h : IsAdmissible m (a :: L)) :
    IsAdmissible (m + 1) L := by cases L <;> grind

lemma cons {m a L} (hL : IsAdmissible (m + 1) L) (ha : a ≤ m)
    (ha' : (_ : 0 < L.length) → a < L[0]) : IsAdmissible m (a :: L) := by cases L <;> grind

theorem sortedLT {m L} (hL : IsAdmissible m L) : L.SortedLT :=
  hL.isChain.sortedLT

/-- If `(a :: l)` is `m`-admissible then a is less than all elements of `l` -/
@[grind →]
lemma head_lt {m a L} (hL : IsAdmissible m (a :: L)) :
    ∀ a' ∈ L, a < a' := fun _ => L.rel_of_pairwise_cons hL.sortedLT.pairwise

@[grind →] lemma getElem_lt {m L} (hL : IsAdmissible m L)
    {k : ℕ} {hk : k < L.length} : L[k] < m + L.length := by
  grw [hL.le, hk]

/-- An element of an `m`-admissible list, as an element of the appropriate `Fin` -/
@[simps]
def getElemAsFin {m L} (hl : IsAdmissible m L) (k : ℕ)
    (hK : k < L.length) : Fin (m + k + 1) :=
  Fin.mk L[k] <| Nat.le_iff_lt_add_one.mp (by grind)

/-- The head of an `m`-admissible list. -/
@[simps!]
def head {m a L} (hl : IsAdmissible m (a :: L)) : Fin (m + 1) :=
  hl.getElemAsFin 0 (by grind)

theorem mono {n} (hmn : m ≤ n) (hL : IsAdmissible m L) : IsAdmissible n L :=
  isAdmissible_of_isChain_of_forall_getElem_le (by grind) (by grind)

end IsAdmissible

end IsAdmissible

/-- The construction `simplicialInsert` describes inserting an element in a list of integer and
moving it to its "right place" according to the simplicial relations. Somewhat miraculously,
the algorithm is the same for the first or the fifth simplicial relations, making it "valid"
when we treat the list as a normal form for a morphism satisfying `P_δ`, or for a morphism
satisfying `P_σ`!

This is similar in nature to `List.orderedInsert`, but note that we increment one of the element
every time we perform an exchange, making it a different construction. -/
@[local grind]
def simplicialInsert (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: l => if a < b then a :: b :: l else b :: simplicialInsert (a + 1) l

/-- `simplicialInsert` just adds one to the length. -/
lemma simplicialInsert_length (a : ℕ) (L : List ℕ) :
    (simplicialInsert a L).length = L.length + 1 := by
  induction L generalizing a <;> grind

/-- `simplicialInsert` preserves admissibility -/
theorem simplicialInsert_isAdmissible (L : List ℕ) (hL : IsAdmissible (m + 1) L) (j : ℕ)
    (hj : j ≤ m) :
    IsAdmissible m <| simplicialInsert j L := by
  induction L generalizing j m with
  | nil => exact IsAdmissible.singleton hj
  | cons a L h_rec => cases L <;> grind

end AdmissibleLists

section NormalFormsP_σ

/-- A word in codegeneracies with target `[m]`. Each generator index is bounded by
the dimension of its target. A word need not be in increasing order. -/
def IsσWord (m : ℕ) (L : List ℕ) : Prop :=
  ∀ k : Fin L.length, L[k.val] ≤ m + k.val

instance (m : ℕ) (L : List ℕ) : Decidable (IsσWord m L) := by
  unfold IsσWord
  infer_instance

variable {m n : ℕ} {a : ℕ} {L : List ℕ}

@[simp]
lemma isσWord_nil (m : ℕ) : IsσWord m [] := fun k => Fin.elim0 k

@[simp]
lemma isσWord_cons_iff : IsσWord m (a :: L) ↔ a ≤ m ∧ IsσWord (m + 1) L := by
  constructor
  · intro h
    refine ⟨h ⟨0, by simp⟩, fun k => ?_⟩
    simpa [Nat.add_right_comm m 1, ← Nat.add_assoc] using h ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
  · rintro ⟨ha, hL⟩ ⟨_ | k, hk⟩
    · exact ha
    · simpa [Nat.add_right_comm m 1, ← Nat.add_assoc] using hL ⟨k, Nat.lt_of_succ_lt_succ hk⟩

lemma IsAdmissible.isσWord (h : IsAdmissible m L) : IsσWord m L :=
  fun k => h.le k.val k.isLt

/-- Concatenation in list order composes words in the opposite order. -/
lemma IsσWord.append {L' : List ℕ} (h : IsσWord m L) (h' : IsσWord n L')
    (hn : m + L.length = n) : IsσWord m (L ++ L') := by
  induction L generalizing m with
  | nil => simpa [← hn] using h'
  | cons a L ih =>
    obtain ⟨ha, ht⟩ := isσWord_cons_iff.mp h
    exact isσWord_cons_iff.mpr ⟨ha, ih ht (by simp at hn; omega)⟩

/-- The composite `σ i_{b-1} ≫ ⋯ ≫ σ i₀ : [n] ⟶ [m]` encoded by a bounded word
`L = [i₀, …, i_{b-1}]`. For `IsAdmissible m L` this is its standard expression. -/
def standardσ (L : List ℕ) {m₁ m₂ : ℕ} (h : m₂ + L.length = m₁) (hw : IsσWord m₂ L) :
    mk m₁ ⟶ mk m₂ :=
  match L with
  | [] => eqToHom (by grind)
  | a :: t => standardσ t (m₂ := m₂ + 1) (by grind) (isσWord_cons_iff.mp hw).2 ≫
      σ ⟨a, Nat.lt_succ_of_le (isσWord_cons_iff.mp hw).1⟩

@[simp]
lemma standardσ_nil (m : ℕ) : standardσ [] rfl (isσWord_nil m) = 𝟙 (mk m) := rfl

@[simp, reassoc]
lemma standardσ_cons (L : List ℕ) (a : ℕ) (h : m + (a :: L).length = n)
    (hw : IsσWord m (a :: L)) :
    standardσ (a :: L) h hw =
      standardσ L (m₂ := m + 1) (by grind) (isσWord_cons_iff.mp hw).2 ≫
        σ ⟨a, Nat.lt_succ_of_le (isσWord_cons_iff.mp hw).1⟩ := rfl

@[reassoc]
lemma standardσ_comp_standardσ (L₁ L₂ : List ℕ) {m₁ m₂ m₃ : ℕ}
    (h : m₂ + L₁.length = m₁) (h' : m₃ + L₂.length = m₂)
    (hw : IsσWord m₂ L₁) (hw' : IsσWord m₃ L₂) :
    standardσ L₁ h hw ≫ standardσ L₂ h' hw' =
      standardσ (L₂ ++ L₁) (by grind) (hw'.append hw h') := by
  induction L₂ generalizing m₃ with
  | nil =>
    obtain rfl : m₃ = m₂ := by grind
    simp
  | cons a t ih =>
    simp only [List.cons_append, standardσ_cons, ← Category.assoc]
    rw [ih (m₃ := m₃ + 1) (by grind) (isσWord_cons_iff.mp hw').2]

lemma P_σ.standardσ (h : m + L.length = n) (hw : IsσWord m L) :
    P_σ (standardσ L h hw) := by
  induction L generalizing m with
  | nil =>
    obtain rfl : m = n := by grind
    exact .id _
  | cons a t ih =>
    rw [standardσ_cons]
    exact .comp_of _ _ (ih _ _) (.σ _)

variable (L : List ℕ)

/- This recursion on naturals is used only in the proof of `mem_standardσ_iff`.
The agreement lemma applies to every bounded word at each source vertex. -/
@[local grind]
private def simplicialEvalσ (L : List ℕ) : ℕ → ℕ :=
  fun j ↦ match L with
  | [] => j
  | a :: L => if a < simplicialEvalσ L j then simplicialEvalσ L j ∸ 1 else simplicialEvalσ L j

@[grind ←]
private lemma simplicialEvalσ_of_le_mem (j : ℕ) (hj : ∀ k ∈ L, j ≤ k) :
    simplicialEvalσ L j = j := by
  induction L with | nil => grind | cons _ _ _ => simp only [List.forall_mem_cons] at hj; grind

private lemma simplicialEvalσ_monotone (L : List ℕ) : Monotone (simplicialEvalσ L) := by
  induction L <;> grind [Monotone]

set_option backward.isDefEq.respectTransparency false in
private lemma simplicialEvalσ_of_isσWord
    (m₁ m₂ : ℕ) (hL : IsσWord m₂ L) (hk : m₂ + L.length = m₁)
    (j : ℕ) (hj : j < m₁ + 1) :
    (toSimplexCategory.map <| standardσ L hk hL).toOrderHom ⟨j, hj⟩ =
    simplicialEvalσ L j := by
  induction L generalizing m₁ m₂ with
  | nil =>
    obtain rfl : m₁ = m₂ := by grind
    simp [simplicialEvalσ]
  | cons a L h_rec =>
    simp only [List.length_cons] at hk
    subst hk
    let a₀ : Fin (m₂ + 1) := ⟨a, Nat.lt_succ_of_le (isσWord_cons_iff.mp hL).1⟩
    have aux (t : Fin (m₂ + 2)) :
        (a₀.predAbove t : ℕ) = if a < ↑t then (t : ℕ) ∸ 1 else ↑t := by
      simp only [Fin.predAbove, a₀]
      split_ifs with h₁ h₂ h₂
      · rfl
      · simp only [Fin.lt_def, Fin.val_castSucc] at h₁; grind
      · simp only [Fin.lt_def, Fin.val_castSucc, not_lt] at h₁; grind
      · rfl
    have := h_rec _ _ (isσWord_cons_iff.mp hL).2 (by grind) hj
    simpa only [toSimplexCategory_obj_mk, SimplexCategory.len_mk, standardσ_cons, Functor.map_comp,
      toSimplexCategory_map_σ, SimplexCategory.σ, SimplexCategory.mkHom,
      SimplexCategory.comp_toOrderHom, SimplexCategory.Hom.toOrderHom_mk, OrderHom.comp_coe,
      Function.comp_apply, Fin.predAboveOrderHom_coe, simplicialEvalσ, a₀, ← this] using aux _

/-- Inserting a codegeneracy into a standard expression preserves its composite. -/
lemma standardσ_simplicialInsert (hL : IsAdmissible (m + 1) L) (j : ℕ) (hj : j < m + 1)
    (m₁ : ℕ) (hm₁ : m + L.length + 1 = m₁) :
    standardσ (m₂ := m) (simplicialInsert j L) (m₁ := m₁)
      (by simpa only [simplicialInsert_length, add_assoc])
      (simplicialInsert_isAdmissible m L hL j (Nat.le_of_lt_succ hj)).isσWord =
    standardσ L (by grind) hL.isσWord ≫ σ ⟨j, hj⟩ := by
  induction L generalizing m j with
  | nil => simp [standardσ, simplicialInsert]
  | cons a L ih =>
    have ha : a < m + 2 := Nat.lt_succ_of_le (isAdmissible_cons_iff.mp hL).1
    by_cases h : j < a
    · simp [simplicialInsert, h]
    · have hja := Nat.le_of_lt_succ hj
      have h₁ := ih hL.of_cons (j + 1) (Nat.succ_lt_succ hj) (by simp at hm₁; omega)
      simp only [simplicialInsert, h, ite_false, standardσ_cons, h₁, Category.assoc]
      rw [σ_comp_σ_nat a j (by omega) hj (by omega)]

/-- Every composite of codegeneracies has an admissible expression with the same endpoints. -/
theorem exists_normal_form_P_σ {x y : SimplexCategoryGenRel} (f : x ⟶ y) (hf : P_σ f) :
    ∃ L : List ℕ, ∃ hL : IsAdmissible y.len L, ∃ hk : y.len + L.length = x.len,
      f = standardσ L hk hL.isσWord := by
  induction hf with
  | id n => exact ⟨[], .nil _, rfl, rfl⟩
  | of f hf =>
    cases hf with | @σ m k =>
    exact ⟨[k.val], .singleton k.is_le, rfl, (Category.id_comp (σ k)).symm⟩
  | comp_of g g' hg hg' ih =>
    cases hg' with | @σ m k =>
    obtain ⟨L, hL, hk, rfl⟩ := ih
    exact ⟨simplicialInsert k.val L, simplicialInsert_isAdmissible m _ hL _ k.is_le,
      by simp [simplicialInsert_length] at hk ⊢; omega,
      (standardσ_simplicialInsert L hL k k.prop _ (by simp at hk; omega)).symm⟩

section MemIsAdmissible

private lemma IsAdmissible.simplicialEvalσ_succ_getElem
    (hL : IsAdmissible m L) {k : ℕ} {hk : k < L.length} :
    simplicialEvalσ L L[k] = simplicialEvalσ L (L[k] + 1) := by
  induction L generalizing m k with
  | nil => exact (Nat.not_lt_zero k hk).elim
  | cons a L ih =>
    cases k with
    | zero =>
      have hs : ∀ t ∈ L, a + 1 ≤ t := hL.head_lt
      have ha := simplicialEvalσ_of_le_mem L a fun t ht => Nat.le_of_lt (hL.head_lt t ht)
      have ha₁ := simplicialEvalσ_of_le_mem L (a + 1) hs
      simp only [List.getElem_cons_zero, simplicialEvalσ, ha, ha₁, lt_irrefl, ite_false,
        Nat.lt_succ_self, ite_true, Nat.succ_monus_one]
    | succ k =>
      exact congrArg (fun n => if a < n then n ∸ 1 else n)
        (ih hL.of_cons (k := k) (hk := Nat.lt_of_succ_lt_succ hk))

local grind_pattern IsAdmissible.simplicialEvalσ_succ_getElem =>
  IsAdmissible m L, simplicialEvalσ L L[k]

private lemma mem_isAdmissible_of_lt_and_eval_eq_eval_add_one (hL : IsAdmissible m L)
    (j : ℕ) (hj₁ : j < m + L.length) (hj₂ : simplicialEvalσ L j = simplicialEvalσ L (j + 1)) :
    j ∈ L := by
  induction L generalizing m with
  | nil => grind
  | cons a L h_rec =>
    have := simplicialEvalσ_monotone L (a := a + 1)
    rcases lt_trichotomy j a with h | h | h <;> grind

private lemma lt_and_eval_eq_eval_add_one_of_mem_isAdmissible
    (hL : IsAdmissible m L) (j : ℕ) (hj : j ∈ L) :
    j < m + L.length ∧ simplicialEvalσ L j = simplicialEvalσ L (j + 1) := by
  grind [List.mem_iff_getElem]

/-- Implementation detail: membership in an admissible list is detected by the raw lift. -/
private lemma mem_isAdmissible_iff_eval (hL : IsAdmissible m L) (j : ℕ) :
    j ∈ L ↔ j < m + L.length ∧ simplicialEvalσ L j = simplicialEvalσ L (j + 1) := by
  grind [lt_and_eval_eq_eval_add_one_of_mem_isAdmissible,
    mem_isAdmissible_of_lt_and_eval_eq_eval_add_one]

end MemIsAdmissible

end NormalFormsP_σ

section CanonicalNormalForm

variable {m n : ℕ} {x y : SimplexCategoryGenRel}

/-- An admissible word consists precisely of the positions of adjacent equal values. -/
theorem mem_standardσ_iff (L : List ℕ) (hL : IsAdmissible m L) (hk : m + L.length = n)
    (j : Fin n) :
    j.val ∈ L ↔
      (toSimplexCategory.map (standardσ L hk hL.isσWord)).toOrderHom j.castSucc =
        (toSimplexCategory.map (standardσ L hk hL.isσWord)).toOrderHom j.succ := by
  erw [Fin.ext_iff, simplicialEvalσ_of_isσWord L n m hL.isσWord hk j.val
    (Nat.lt_succ_of_lt j.isLt), simplicialEvalσ_of_isσWord L n m hL.isσWord hk (j.val + 1)
    (Nat.succ_lt_succ j.isLt), mem_isAdmissible_iff_eval L hL j.val]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

/-- The standard expression of a composite of codegeneracies, in increasing index order.
The source positions at which consecutive vertices have the same image determine the word. -/
def normalForm (f : x ⟶ y) (_hf : P_σ f) : List ℕ :=
  ((Finset.univ.filter fun j : Fin x.len =>
    (toSimplexCategory.map f).toOrderHom j.castSucc =
      (toSimplexCategory.map f).toOrderHom j.succ).image Fin.val).sort

/-- Read off the entries of the standard expression from the order map. -/
theorem mem_normalForm_iff (f : x ⟶ y) (hf : P_σ f) (j : Fin x.len) :
    j.val ∈ normalForm f hf ↔
      (toSimplexCategory.map f).toOrderHom j.castSucc =
        (toSimplexCategory.map f).toOrderHom j.succ := by
  rw [normalForm, Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, hval⟩
    simpa only [show k = j from Fin.ext hval] using (Finset.mem_filter.mp hk).2
  · exact fun h => ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩, rfl⟩

/-- Taking the normal form recovers an admissible word. -/
theorem normalForm_standardσ {L : List ℕ} (hL : IsAdmissible m L) (hk : m + L.length = n) :
    normalForm (standardσ L hk hL.isσWord) (P_σ.standardσ hk hL.isσWord) = L := by
  refine List.Subset.antisymm_of_sortedLT ?_ ?_ (Finset.sortedLT_sort _) hL.sortedLT
  · intro a ha
    rw [normalForm, Finset.mem_sort, Finset.mem_image] at ha
    obtain ⟨j, hj, rfl⟩ := ha
    exact (mem_standardσ_iff L hL hk j).mpr (Finset.mem_filter.mp hj).2
  · intro a ha
    have ha_lt : a < n := by
      obtain ⟨k, hk', rfl⟩ := List.mem_iff_getElem.mp ha
      rw [← hk]
      exact hL.getElem_lt (k := k)
    exact (mem_normalForm_iff _ _ ⟨a, ha_lt⟩).mpr ((mem_standardσ_iff L hL hk ⟨a, ha_lt⟩).mp ha)

/-- Equality of order maps suffices to identify the normal form of a composite. -/
theorem normalForm_eq_of_standardσ (f : mk n ⟶ mk m) (hf : P_σ f) {L : List ℕ}
    (hL : IsAdmissible m L) (hk : m + L.length = n)
    (he : toSimplexCategory.map f = toSimplexCategory.map (standardσ L hk hL.isσWord)) :
    normalForm f hf = L := by
  refine Eq.trans ?_ (normalForm_standardσ hL hk)
  unfold normalForm
  rw [he]

/-- Admissible words with the same endpoints represent the same arrow exactly when equal. -/
theorem standardσ_injective {L L' : List ℕ} (hL : IsAdmissible m L) (hL' : IsAdmissible m L')
    (hk : m + L.length = n) (hk' : m + L'.length = n) :
    standardσ L hk hL.isσWord = standardσ L' hk' hL'.isσWord ↔ L = L' := by
  constructor
  · intro h
    exact (normalForm_standardσ hL hk).symm.trans
      (normalForm_eq_of_standardσ _ _ hL' hk' (congrArg _ h))
  · rintro rfl
    rfl

/-- The normal form is admissible, has the prescribed length, and reconstructs the
original morphism in `SimplexCategoryGenRel`. -/
theorem normalForm_spec (f : x ⟶ y) (hf : P_σ f) :
    ∃ hL : IsAdmissible y.len (normalForm f hf), ∃ hk : y.len + (normalForm f hf).length = x.len,
      f = standardσ (normalForm f hf) hk hL.isσWord := by
  obtain ⟨L, hL, hk, rfl⟩ := exists_normal_form_P_σ f hf
  erw [normalForm_standardσ hL hk]
  exact ⟨hL, hk, rfl⟩

/-- Each composite of codegeneracies has a unique admissible word. -/
theorem existsUnique_normalForm_P_σ (f : x ⟶ y) (hf : P_σ f) :
    ∃! L : List ℕ, ∃ hL : IsAdmissible y.len L, ∃ hk : y.len + L.length = x.len,
      f = standardσ L hk hL.isσWord := by
  refine ⟨normalForm f hf, normalForm_spec f hf, ?_⟩
  rintro L ⟨hL, hk, rfl⟩
  exact (normalForm_standardσ hL hk).symm

end CanonicalNormalForm

end SimplexCategoryGenRel
