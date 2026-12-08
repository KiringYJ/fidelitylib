/-
Copyright (c) 2014 Jeremy Avigad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Avigad, Mario Carneiro
-/
module

public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Basic

/-!
# Order dual

This file defines `OrderDual α`, a type wrapper reversing the meaning of all inequalities,
with notation `αᵒᵈ`.

## Notation

`αᵒᵈ` is notation for `OrderDual α`.

## Implementation notes

`OrderDual α` is a distinct structure type from `α`, so values of `α` and `αᵒᵈ` are not
definitionally interchangeable. Convert explicitly using:
* `OrderDual.toDual : α ≃ αᵒᵈ` and `OrderDual.ofDual : αᵒᵈ ≃ α`
-/

@[expose] public section

assert_not_exists Lex

variable {α : Type*}

/-- Type wrapper to equip a type with the dual order: `≤` means `≥` and `<` means `>`. `αᵒᵈ` is
notation for `OrderDual α`.

`OrderDual α` is distinct from `α`; convert explicitly using `OrderDual.toDual` and
`OrderDual.ofDual`. -/
structure OrderDual (α : Type*) : Type _ where
  /-- Underlying constructor of `OrderDual α`. Prefer `OrderDual.toDual`. -/
  toDual' ::
  /-- Underlying projection of `OrderDual α`. Prefer `OrderDual.ofDual`. -/
  ofDual' : α

@[inherit_doc]
notation:max α "ᵒᵈ" => OrderDual α

namespace OrderDual

/-- `toDual` is the equivalence from `α` to its order dual `αᵒᵈ`. -/
def toDual : α ≃ αᵒᵈ where
  toFun := toDual'
  invFun := ofDual'
  left_inv _ := rfl
  right_inv _ := rfl

/-- `ofDual` is the equivalence from `αᵒᵈ` to `α`. -/
def ofDual : αᵒᵈ ≃ α where
  toFun := ofDual'
  invFun := toDual'
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem toDual_symm_eq : (@toDual α).symm = ofDual := rfl
@[simp] theorem ofDual_symm_eq : (@ofDual α).symm = toDual := rfl
@[simp] theorem toDual_ofDual (a : αᵒᵈ) : toDual (ofDual a) = a := rfl
@[simp] theorem ofDual_toDual (a : α) : ofDual (toDual a) = a := rfl

@[simp] theorem toDual_trans_ofDual : (toDual (α := α)).trans ofDual = Equiv.refl _ := rfl
@[simp] theorem ofDual_trans_toDual : (ofDual (α := α)).trans toDual = Equiv.refl _ := rfl
@[simp] theorem toDual_comp_ofDual : (toDual (α := α)) ∘ ofDual = id := rfl
@[simp] theorem ofDual_comp_toDual : (ofDual (α := α)) ∘ toDual = id := rfl

theorem toDual_inj {a b : α} : toDual a = toDual b ↔ a = b := by simp
theorem ofDual_inj {a b : αᵒᵈ} : ofDual a = ofDual b ↔ a = b := by simp

@[ext] lemma ext {a b : αᵒᵈ} (h : ofDual a = ofDual b) : a = b := ofDual_inj.mp h

instance (α : Type*) [h : Nonempty α] : Nonempty αᵒᵈ :=
  h.elim fun a ↦ ⟨toDual a⟩

instance (α : Type*) [Subsingleton α] : Subsingleton αᵒᵈ :=
  ⟨fun a b ↦ ext (Subsingleton.elim (ofDual a) (ofDual b))⟩

instance (α : Type*) [h : LE α] : LE αᵒᵈ :=
  ⟨fun a b ↦ h.le (ofDual b) (ofDual a)⟩

instance (α : Type*) [h : LT α] : LT αᵒᵈ :=
  ⟨fun a b ↦ h.lt (ofDual b) (ofDual a)⟩

instance (α : Type*) [h : Ord α] : Ord αᵒᵈ :=
  ⟨fun a b ↦ h.compare (ofDual b) (ofDual a)⟩

@[to_dual]
instance (α : Type*) [h : Min α] : Max αᵒᵈ :=
  ⟨fun a b ↦ toDual (h.min (ofDual a) (ofDual b))⟩

instance [LE α] [T : IsTrans α LE.le] : IsTrans αᵒᵈ LE.le where
  trans _ _ _ hab hbc := T.trans _ _ _ hbc hab

instance [LT α] [T : IsTrans α LT.lt] : IsTrans αᵒᵈ LT.lt where
  trans _ _ _ hab hbc := T.trans _ _ _ hbc hab

instance [LT α] [T : @Std.Trichotomous α LT.lt] : @Std.Trichotomous αᵒᵈ LT.lt where
  trichotomous _ _ h₁ h₂ := ext (T.trichotomous _ _ h₁ h₂).symm

instance (α : Type*) [Preorder α] : Preorder αᵒᵈ where
  le_refl a := le_refl (ofDual a)
  le_trans _ _ _ hab hbc := hbc.trans hab
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge

instance (α : Type*) [PartialOrder α] : PartialOrder αᵒᵈ where
  le_antisymm _ _ hab hba := ext (le_antisymm hba hab)

instance (α : Type*) [DecidableEq α] : DecidableEq αᵒᵈ :=
  fun a b ↦ decidable_of_iff (ofDual a = ofDual b) ofDual_inj

instance (α : Type*) [LT α] [h : DecidableLT α] : DecidableLT (αᵒᵈ) :=
  fun a b ↦ h (ofDual b) (ofDual a)

instance (α : Type*) [LE α] [h : DecidableLE α] : DecidableLE (αᵒᵈ) :=
  fun a b ↦ h (ofDual b) (ofDual a)

instance (α : Type*) [LinearOrder α] : LinearOrder αᵒᵈ where
  le_total a b := le_total (ofDual b) (ofDual a)
  min_def a b := by
    change toDual (max (ofDual a) (ofDual b)) = if ofDual b ≤ ofDual a then a else b
    rw [max_def']
    split_ifs <;> rfl
  max_def a b := by
    change toDual (min (ofDual a) (ofDual b)) = if ofDual b ≤ ofDual a then b else a
    rw [min_def']
    split_ifs <;> rfl
  toDecidableLE := inferInstance
  toDecidableLT := inferInstance
  toDecidableEq := inferInstance
  compare_eq_compareOfLessAndEq a b := by
    change compare (ofDual b) (ofDual a) =
      compareOfLessAndEq (α := αᵒᵈ) a b
    rw [LinearOrder.compare_eq_compareOfLessAndEq]
    unfold compareOfLessAndEq
    simp only [ofDual_inj, eq_comm]
    rfl

instance [h : Inhabited α] : Inhabited αᵒᵈ := ⟨toDual h.default⟩

instance [h : Nontrivial α] : Nontrivial αᵒᵈ :=
  let ⟨a, b, hab⟩ := h
  ⟨toDual a, toDual b, mt toDual_inj.mp hab⟩

instance [h : Unique α] : Unique αᵒᵈ where
  default := toDual h.default
  uniq a := ext (h.uniq (ofDual a))

@[to_dual self, simp]
theorem toDual_le_toDual [LE α] {a b : α} : toDual a ≤ toDual b ↔ b ≤ a := .rfl

@[to_dual self, simp]
theorem toDual_lt_toDual [LT α] {a b : α} : toDual a < toDual b ↔ b < a := .rfl

@[to_dual self, simp]
theorem ofDual_le_ofDual [LE α] {a b : αᵒᵈ} : ofDual a ≤ ofDual b ↔ b ≤ a := .rfl

@[to_dual self, simp]
theorem ofDual_lt_ofDual [LT α] {a b : αᵒᵈ} : ofDual a < ofDual b ↔ b < a := .rfl

@[to_dual toDual_le]
theorem le_toDual [LE α] {a : αᵒᵈ} {b : α} : a ≤ toDual b ↔ b ≤ ofDual a := .rfl

@[to_dual toDual_lt]
theorem lt_toDual [LT α] {a : αᵒᵈ} {b : α} : a < toDual b ↔ b < ofDual a := .rfl

@[simp]
theorem toDual_compare_toDual [Ord α] (a b : α) :
    compare (toDual a) (toDual b) = compare b a := rfl

@[simp]
theorem ofDual_compare_ofDual [Ord α] (a b : αᵒᵈ) :
    compare (ofDual a) (ofDual b) = compare b a := rfl

@[simp] protected theorem «forall» {p : αᵒᵈ → Prop} : (∀ a, p a) ↔ ∀ a, p (toDual a) :=
  ⟨fun h a ↦ h (toDual a), fun h a ↦ h (ofDual a)⟩

@[simp] protected theorem «exists» {p : αᵒᵈ → Prop} : (∃ a, p a) ↔ ∃ a, p (toDual a) :=
  ⟨fun ⟨a, ha⟩ ↦ ⟨ofDual a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨toDual a, ha⟩⟩

@[to_dual self] alias ⟨_, _root_.LE.le.dual⟩ := toDual_le_toDual
@[to_dual self] alias ⟨_, _root_.LT.lt.dual⟩ := toDual_lt_toDual
@[to_dual self] alias ⟨_, _root_.LE.le.ofDual⟩ := ofDual_le_ofDual
@[to_dual self] alias ⟨_, _root_.LT.lt.ofDual⟩ := ofDual_lt_ofDual

end OrderDual

/-! ### `DenselyOrdered` for `OrderDual` -/

instance OrderDual.denselyOrdered (α : Type*) [LT α] [h : DenselyOrdered α] :
    DenselyOrdered αᵒᵈ :=
  ⟨fun a b ha ↦
    let ⟨c, hc₁, hc₂⟩ := @exists_between α _ h (ofDual b) (ofDual a) ha
    ⟨toDual c, hc₂, hc₁⟩⟩

@[simp]
theorem denselyOrdered_orderDual [LT α] : DenselyOrdered αᵒᵈ ↔ DenselyOrdered α :=
  ⟨fun h ↦ ⟨fun a b hab ↦
    let ⟨c, hc₁, hc₂⟩ := @exists_between αᵒᵈ _ h (OrderDual.toDual b) (OrderDual.toDual a) hab
    ⟨OrderDual.ofDual c, hc₂, hc₁⟩⟩,
   @OrderDual.denselyOrdered α _⟩

/-! ### Pushing order definitions through `Equiv` -/

namespace Equiv

variable {β : Type*} (e : α ≃ β)

/-- Transfer `Top` across an `Equiv`. -/
protected abbrev top [Top β] : Top α where
  top := e.symm ⊤

lemma top_def [Top β] :
    letI := e.top
    ⊤ = e.symm ⊤ := rfl

/-- Transfer `Bot` across an `Equiv`. -/
protected abbrev bot [Bot β] : Bot α where
  bot := e.symm ⊥

lemma bot_def [Bot β] :
    letI := e.bot
    ⊥ = e.symm ⊥ := rfl

/-- Transfer `Compl` across an `Equiv`. -/
protected abbrev compl [Compl β] : Compl α where
  compl a := e.symm (e a)ᶜ

lemma compl_def [Compl β] (a : α) :
    letI := e.compl
    aᶜ = e.symm (e a)ᶜ := rfl

/-- Transfer `SDiff` across an `Equiv`. -/
protected abbrev sdiff [SDiff β] : SDiff α where
  sdiff a b := e.symm (e a \ e b)

lemma sdiff_def [SDiff β] (a b : α) :
    letI := e.sdiff
    a \ b = e.symm (e a \ e b) := rfl

/-- Transfer `HImp` across an `Equiv`. -/
protected abbrev himp [HImp β] : HImp α where
  himp a b := e.symm (e a ⇨ e b)

lemma himp_def [HImp β] (a b : α) :
    letI := e.himp
    a ⇨ b = e.symm (e a ⇨ e b) := rfl

/-- Transfer `HNot` across an `Equiv`. -/
protected abbrev hnot [HNot β] : HNot α where
  hnot a := e.symm (￢e a)

lemma hnot_def [HNot β] (a : α) :
    letI := e.hnot
    ￢a = e.symm (￢e a) := rfl

end Equiv
