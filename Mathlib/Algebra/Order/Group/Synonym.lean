/-
Copyright (c) 2021 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov, Yaël Dillies
-/
module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Notation.Defs
public import Mathlib.Order.Lex
public import Mathlib.Order.OrderDual

/-!
# Group structure on the order type synonyms

Transfer algebraic instances from `α` to `αᵒᵈ`, `Lex α`, and `Colex α`.
-/

public section


open OrderDual

variable {α β : Type*}

/-! ### `OrderDual` -/

namespace OrderDual

@[to_additive] instance [One α] : One αᵒᵈ := ⟨toDual 1⟩

@[to_additive] instance [Mul α] : Mul αᵒᵈ := ⟨fun a b => toDual (ofDual a * ofDual b)⟩

@[to_additive] instance [Inv α] : Inv αᵒᵈ := ⟨fun a => toDual (ofDual a)⁻¹⟩

@[to_additive] instance [Div α] : Div αᵒᵈ := ⟨fun a b => toDual (ofDual a / ofDual b)⟩

@[to_additive (attr := to_additive) (reorder := 1 2) OrderDual.instSMul]
instance [Pow α β] : Pow αᵒᵈ β := ⟨fun a b => toDual (ofDual a ^ b)⟩

@[to_additive (attr := to_additive) (reorder := 1 2) OrderDual.instSMul']
instance [Pow α β] : Pow α βᵒᵈ := ⟨fun a b => a ^ ofDual b⟩

@[to_additive] instance [Semigroup α] : Semigroup αᵒᵈ where
  mul_assoc a b c := congrArg toDual (mul_assoc (ofDual a) (ofDual b) (ofDual c))

@[to_additive] instance [CommSemigroup α] : CommSemigroup αᵒᵈ where
  mul_comm a b := congrArg toDual (mul_comm (ofDual a) (ofDual b))

@[to_additive]
instance [Mul α] [IsLeftCancelMul α] : IsLeftCancelMul αᵒᵈ where
  mul_left_cancel _ _ _ h := ext (mul_left_cancel (toDual_inj.mp h))

@[to_additive]
instance [Mul α] [IsRightCancelMul α] : IsRightCancelMul αᵒᵈ where
  mul_right_cancel _ _ _ h := ext (mul_right_cancel (toDual_inj.mp h))

@[to_additive]
instance [Mul α] [IsCancelMul α] : IsCancelMul αᵒᵈ where

@[to_additive]
instance [LeftCancelSemigroup α] : LeftCancelSemigroup αᵒᵈ where

@[to_additive]
instance [RightCancelSemigroup α] : RightCancelSemigroup αᵒᵈ where

@[to_additive]
instance [MulOneClass α] : MulOneClass αᵒᵈ where
  one_mul a := ext (one_mul (ofDual a))
  mul_one a := ext (mul_one (ofDual a))

@[to_additive]
instance [Monoid α] : Monoid αᵒᵈ where
  npow n a := toDual (ofDual a ^ n)
  npow_zero a := ext (pow_zero (ofDual a))
  npow_succ n a := ext (pow_succ (ofDual a) n)

@[to_additive]
instance [CommMonoid α] : CommMonoid αᵒᵈ where

@[to_additive]
instance [LeftCancelMonoid α] : LeftCancelMonoid αᵒᵈ where

@[to_additive]
instance [RightCancelMonoid α] : RightCancelMonoid αᵒᵈ where

@[to_additive]
instance [CancelMonoid α] : CancelMonoid αᵒᵈ where

@[to_additive]
instance [CancelCommMonoid α] : CancelCommMonoid αᵒᵈ where

@[to_additive]
instance [InvolutiveInv α] : InvolutiveInv αᵒᵈ where
  inv_inv a := ext (inv_inv (ofDual a))

@[to_additive]
instance [DivInvMonoid α] : DivInvMonoid αᵒᵈ where
  div_eq_mul_inv a b := ext (div_eq_mul_inv (ofDual a) (ofDual b))
  zpow n a := toDual (ofDual a ^ n)
  zpow_zero' a := ext (zpow_zero (ofDual a))
  zpow_succ' n a := ext (DivInvMonoid.zpow_succ' n (ofDual a))
  zpow_neg' n a := ext (DivInvMonoid.zpow_neg' n (ofDual a))

@[to_additive]
instance [DivisionMonoid α] : DivisionMonoid αᵒᵈ where
  mul_inv_rev a b := ext (mul_inv_rev (ofDual a) (ofDual b))
  inv_eq_of_mul _ _ h := ext (inv_eq_of_mul_eq_one_right (toDual_inj.mp h))

@[to_additive]
instance [DivisionCommMonoid α] : DivisionCommMonoid αᵒᵈ where

@[to_additive]
instance [Group α] : Group αᵒᵈ where
  inv_mul_cancel a := ext (inv_mul_cancel (ofDual a))

@[to_additive]
instance [CommGroup α] : CommGroup αᵒᵈ where

end OrderDual

@[to_additive (attr := simp)]
theorem toDual_one [One α] : toDual (1 : α) = 1 := rfl

@[to_additive (attr := simp)]
theorem ofDual_one [One α] : (ofDual 1 : α) = 1 := rfl

@[to_additive (attr := simp)] lemma toDual_eq_one [One α] {a : α} : toDual a = 1 ↔ a = 1 :=
  toDual_inj
@[to_additive (attr := simp)] lemma ofDual_eq_one [One α] {a : αᵒᵈ} : ofDual a = 1 ↔ a = 1 :=
  ⟨fun h => ext h, fun h => by rw [h]; rfl⟩

@[to_additive (attr := simp)]
theorem toDual_mul [Mul α] (a b : α) : toDual (a * b) = toDual a * toDual b := rfl

@[to_additive (attr := simp)]
theorem ofDual_mul [Mul α] (a b : αᵒᵈ) : ofDual (a * b) = ofDual a * ofDual b := rfl

@[to_additive (attr := simp)]
theorem toDual_inv [Inv α] (a : α) : toDual a⁻¹ = (toDual a)⁻¹ := rfl

@[to_additive (attr := simp)]
theorem ofDual_inv [Inv α] (a : αᵒᵈ) : ofDual a⁻¹ = (ofDual a)⁻¹ := rfl

@[to_additive (attr := simp)]
theorem toDual_div [Div α] (a b : α) : toDual (a / b) = toDual a / toDual b := rfl

@[to_additive (attr := simp)]
theorem ofDual_div [Div α] (a b : αᵒᵈ) : ofDual (a / b) = ofDual a / ofDual b := rfl

@[to_additive (attr := simp, to_additive) (reorder := 1 2, 4 5) toDual_smul]
theorem toDual_pow [Pow α β] (a : α) (b : β) : toDual (a ^ b) = toDual a ^ b := rfl

@[to_additive (attr := simp, to_additive) (reorder := 1 2, 4 5) ofDual_smul]
theorem ofDual_pow [Pow α β] (a : αᵒᵈ) (b : β) : ofDual (a ^ b) = ofDual a ^ b := rfl

@[to_additive (attr := simp, to_additive) (reorder := 1 2, 4 5) toDual_smul']
theorem pow_toDual [Pow α β] (a : α) (b : β) : a ^ toDual b = a ^ b := rfl

@[to_additive (attr := simp, to_additive) (reorder := 1 2, 4 5) ofDual_smul']
theorem pow_ofDual [Pow α β] (a : α) (b : βᵒᵈ) : a ^ ofDual b = a ^ b := rfl

section Monoid
variable [Monoid α]

@[to_additive (attr := simp)]
lemma isLeftRegular_toDual {a : α} : IsLeftRegular (toDual a) ↔ IsLeftRegular a :=
  ⟨fun h _ _ hxy => toDual_inj.mp (h (congrArg toDual hxy)),
    fun h _ _ hxy => ext (h (toDual_inj.mp hxy))⟩

@[to_additive (attr := simp)]
lemma isLeftRegular_ofDual {a : αᵒᵈ} : IsLeftRegular (ofDual a) ↔ IsLeftRegular a :=
  ⟨fun h _ _ hxy => ext (h (toDual_inj.mp hxy)),
    fun h _ _ hxy => toDual_inj.mp (h (congrArg toDual hxy))⟩

@[to_additive (attr := simp)]
lemma isRightRegular_toDual {a : α} : IsRightRegular (toDual a) ↔ IsRightRegular a :=
  ⟨fun h _ _ hxy => toDual_inj.mp (h (congrArg toDual hxy)),
    fun h _ _ hxy => ext (h (toDual_inj.mp hxy))⟩

@[to_additive (attr := simp)]
lemma isRightRegular_ofDual {a : αᵒᵈ} : IsRightRegular (ofDual a) ↔ IsRightRegular a :=
  ⟨fun h _ _ hxy => ext (h (toDual_inj.mp hxy)),
    fun h _ _ hxy => toDual_inj.mp (h (congrArg toDual hxy))⟩

@[to_additive (attr := simp)]
lemma isRegular_toDual {a : α} : IsRegular (toDual a) ↔ IsRegular a :=
  ⟨fun ⟨hl, hr⟩ => ⟨isLeftRegular_toDual.mp hl, isRightRegular_toDual.mp hr⟩,
    fun ⟨hl, hr⟩ => ⟨isLeftRegular_toDual.mpr hl, isRightRegular_toDual.mpr hr⟩⟩

@[to_additive (attr := simp)]
lemma isRegular_ofDual {a : αᵒᵈ} : IsRegular (ofDual a) ↔ IsRegular a :=
  ⟨fun ⟨hl, hr⟩ => ⟨isLeftRegular_ofDual.mp hl, isRightRegular_ofDual.mp hr⟩,
    fun ⟨hl, hr⟩ => ⟨isLeftRegular_ofDual.mpr hl, isRightRegular_ofDual.mpr hr⟩⟩

end Monoid

/-! ### Lexicographical order -/


namespace Lex

set_option backward.inferInstanceAs.wrap.instances false in
@[to_additive] instance [One α] : One (Lex α) := inferInstanceAs <| One α

set_option backward.inferInstanceAs.wrap.instances false in
@[to_additive] instance [Mul α] : Mul (Lex α) := inferInstanceAs <| Mul α

set_option backward.inferInstanceAs.wrap.instances false in
@[to_additive] instance [Inv α] : Inv (Lex α) := inferInstanceAs <| Inv α

set_option backward.inferInstanceAs.wrap.instances false in
@[to_additive] instance [Div α] : Div (Lex α) := inferInstanceAs <| Div α

set_option backward.inferInstanceAs.wrap.instances false in
@[to_additive (attr := to_additive) (reorder := 1 2) instSMul]
instance [Pow α β] : Pow (Lex α) β := inferInstanceAs <| Pow α β

set_option backward.inferInstanceAs.wrap.instances false in
@[to_additive (attr := to_additive) (reorder := 1 2) instSMul']
instance [Pow α β] : Pow α (Lex β) := inferInstanceAs <| Pow α β

@[to_additive]
instance [Semigroup α] : Semigroup (Lex α) := inferInstanceAs <| Semigroup α

@[to_additive]
instance [CommSemigroup α] : CommSemigroup (Lex α) := inferInstanceAs <| CommSemigroup α

@[to_additive]
instance [Mul α] [IsLeftCancelMul α] : IsLeftCancelMul (Lex α) :=
  inferInstanceAs <| IsLeftCancelMul α

@[to_additive]
instance [Mul α] [IsRightCancelMul α] : IsRightCancelMul (Lex α) :=
  inferInstanceAs <| IsRightCancelMul α

@[to_additive]
instance [Mul α] [IsCancelMul α] : IsCancelMul (Lex α) :=
  inferInstanceAs <| IsCancelMul α

@[to_additive]
instance [LeftCancelSemigroup α] : LeftCancelSemigroup (Lex α) :=
  inferInstanceAs <| LeftCancelSemigroup α

@[to_additive]
instance [RightCancelSemigroup α] : RightCancelSemigroup (Lex α) :=
  inferInstanceAs <| RightCancelSemigroup α

@[to_additive]
instance [MulOneClass α] : MulOneClass (Lex α) := inferInstanceAs <| MulOneClass α

@[to_additive]
instance [Monoid α] : Monoid (Lex α) := inferInstanceAs <| Monoid α

@[to_additive]
instance [CommMonoid α] : CommMonoid (Lex α) := inferInstanceAs <| CommMonoid α

@[to_additive]
instance [LeftCancelMonoid α] : LeftCancelMonoid (Lex α) := inferInstanceAs <| LeftCancelMonoid α

@[to_additive]
instance [RightCancelMonoid α] : RightCancelMonoid (Lex α) := inferInstanceAs <| RightCancelMonoid α

@[to_additive]
instance [CancelMonoid α] : CancelMonoid (Lex α) := inferInstanceAs <| CancelMonoid α

@[to_additive]
instance [CancelCommMonoid α] : CancelCommMonoid (Lex α) := inferInstanceAs <| CancelCommMonoid α

@[to_additive]
instance [InvolutiveInv α] : InvolutiveInv (Lex α) := inferInstanceAs <| InvolutiveInv α

@[to_additive]
instance [DivInvMonoid α] : DivInvMonoid (Lex α) := inferInstanceAs <| DivInvMonoid α

@[to_additive]
instance [DivisionMonoid α] : DivisionMonoid (Lex α) := inferInstanceAs <| DivisionMonoid α

@[to_additive]
instance [DivisionCommMonoid α] : DivisionCommMonoid (Lex α) :=
  inferInstanceAs <| DivisionCommMonoid α

@[to_additive]
instance [Group α] : Group (Lex α) := inferInstanceAs <| Group α

@[to_additive]
instance [CommGroup α] : CommGroup (Lex α) := inferInstanceAs <| CommGroup α

end Lex

@[to_additive (attr := simp)]
theorem toLex_one [One α] : toLex (1 : α) = 1 := rfl

@[to_additive (attr := simp)]
theorem toLex_eq_one [One α] {a : α} : toLex a = 1 ↔ a = 1 := .rfl

@[to_additive (attr := simp)]
theorem ofLex_one [One α] : (ofLex 1 : α) = 1 := rfl

@[to_additive (attr := simp)]
theorem ofLex_eq_one [One α] {a : Lex α} : ofLex a = 1 ↔ a = 1 := .rfl

@[to_additive (attr := simp)]
theorem toLex_mul [Mul α] (a b : α) : toLex (a * b) = toLex a * toLex b := rfl

@[to_additive (attr := simp)]
theorem ofLex_mul [Mul α] (a b : Lex α) : ofLex (a * b) = ofLex a * ofLex b := rfl

@[to_additive (attr := simp)]
theorem toLex_inv [Inv α] (a : α) : toLex a⁻¹ = (toLex a)⁻¹ := rfl

@[to_additive (attr := simp)]
theorem ofLex_inv [Inv α] (a : Lex α) : ofLex a⁻¹ = (ofLex a)⁻¹ := rfl

@[to_additive (attr := simp)]
theorem toLex_div [Div α] (a b : α) : toLex (a / b) = toLex a / toLex b := rfl

@[to_additive (attr := simp)]
theorem ofLex_div [Div α] (a b : Lex α) : ofLex (a / b) = ofLex a / ofLex b := rfl

@[to_additive (attr := simp, to_additive) (reorder := 1 2, 4 5) toLex_smul]
theorem toLex_pow [Pow α β] (a : α) (b : β) : toLex (a ^ b) = toLex a ^ b := rfl

@[to_additive (attr := simp, to_additive) (reorder := 1 2, 4 5) ofLex_smul]
theorem ofLex_pow [Pow α β] (a : Lex α) (b : β) : ofLex (a ^ b) = ofLex a ^ b := rfl

@[to_additive (attr := simp, to_additive) (reorder := 1 2, 4 5) toLex_smul']
theorem pow_toLex [Pow α β] (a : α) (b : β) : a ^ toLex b = a ^ b := rfl

@[to_additive (attr := simp, to_additive) (reorder := 1 2, 4 5) ofLex_smul']
theorem pow_ofLex [Pow α β] (a : α) (b : Lex β) : a ^ ofLex b = a ^ b := rfl

section Monoid
variable [Monoid α]

@[to_additive (attr := simp)]
lemma isLeftRegular_toLex {a : α} : IsLeftRegular (toLex a) ↔ IsLeftRegular a := .rfl

@[to_additive (attr := simp)]
lemma isLeftRegular_ofLex {a : Lex α} : IsLeftRegular (ofLex a) ↔ IsLeftRegular a := .rfl

@[to_additive (attr := simp)]
lemma isRightRegular_toLex {a : α} : IsRightRegular (toLex a) ↔ IsRightRegular a := .rfl

@[to_additive (attr := simp)]
lemma isRightRegular_ofLex {a : Lex α} : IsRightRegular (ofLex a) ↔ IsRightRegular a := .rfl

@[to_additive (attr := simp)]
lemma isRegular_toLex {a : α} : IsRegular (toLex a) ↔ IsRegular a := .rfl

@[to_additive (attr := simp)]
lemma isRegular_ofLex {a : Lex α} : IsRegular (ofLex a) ↔ IsRegular a := .rfl

end Monoid

/-! ### Colexicographical order -/


namespace Colex

set_option backward.inferInstanceAs.wrap.instances false in
@[to_additive] instance [One α] : One (Colex α) := inferInstanceAs <| One α

set_option backward.inferInstanceAs.wrap.instances false in
@[to_additive] instance [Mul α] : Mul (Colex α) := inferInstanceAs <| Mul α

set_option backward.inferInstanceAs.wrap.instances false in
@[to_additive] instance [Inv α] : Inv (Colex α) := inferInstanceAs <| Inv α

set_option backward.inferInstanceAs.wrap.instances false in
@[to_additive] instance [Div α] : Div (Colex α) := inferInstanceAs <| Div α

set_option backward.inferInstanceAs.wrap.instances false in
@[to_additive (attr := to_additive) (reorder := 1 2) instSMul]
instance [Pow α β] : Pow (Colex α) β := inferInstanceAs <| Pow α β

set_option backward.inferInstanceAs.wrap.instances false in
@[to_additive (attr := to_additive) (reorder := 1 2) instSMul']
instance [Pow α β] : Pow α (Colex β) := inferInstanceAs <| Pow α β

@[to_additive]
instance [Semigroup α] : Semigroup (Colex α) := inferInstanceAs <| Semigroup α

@[to_additive]
instance [CommSemigroup α] : CommSemigroup (Colex α) := inferInstanceAs <| CommSemigroup α

@[to_additive]
instance [Mul α] [IsLeftCancelMul α] : IsLeftCancelMul (Colex α) :=
  inferInstanceAs <| IsLeftCancelMul α

@[to_additive]
instance [Mul α] [IsRightCancelMul α] : IsRightCancelMul (Colex α) :=
  inferInstanceAs <| IsRightCancelMul α

@[to_additive]
instance [Mul α] [IsCancelMul α] : IsCancelMul (Colex α) :=
  inferInstanceAs <| IsCancelMul α

@[to_additive]
instance [LeftCancelSemigroup α] : LeftCancelSemigroup (Colex α) :=
  inferInstanceAs <| LeftCancelSemigroup α

@[to_additive]
instance [RightCancelSemigroup α] : RightCancelSemigroup (Colex α) :=
  inferInstanceAs <| RightCancelSemigroup α

@[to_additive]
instance [MulOneClass α] : MulOneClass (Colex α) := inferInstanceAs <| MulOneClass α

@[to_additive]
instance [Monoid α] : Monoid (Colex α) := inferInstanceAs <| Monoid α

@[to_additive]
instance [CommMonoid α] : CommMonoid (Colex α) := inferInstanceAs <| CommMonoid α

@[to_additive]
instance [LeftCancelMonoid α] : LeftCancelMonoid (Colex α) := inferInstanceAs <| LeftCancelMonoid α

@[to_additive]
instance [RightCancelMonoid α] : RightCancelMonoid (Colex α) :=
  inferInstanceAs <| RightCancelMonoid α

@[to_additive]
instance [CancelMonoid α] : CancelMonoid (Colex α) := inferInstanceAs <| CancelMonoid α

@[to_additive]
instance [CancelCommMonoid α] : CancelCommMonoid (Colex α) := inferInstanceAs <| CancelCommMonoid α

@[to_additive]
instance [InvolutiveInv α] : InvolutiveInv (Colex α) := inferInstanceAs <| InvolutiveInv α

@[to_additive]
instance [DivInvMonoid α] : DivInvMonoid (Colex α) := inferInstanceAs <| DivInvMonoid α

@[to_additive]
instance [DivisionMonoid α] : DivisionMonoid (Colex α) := inferInstanceAs <| DivisionMonoid α

@[to_additive]
instance [DivisionCommMonoid α] : DivisionCommMonoid (Colex α) :=
  inferInstanceAs <| DivisionCommMonoid α

@[to_additive]
instance [Group α] : Group (Colex α) := inferInstanceAs <| Group α

@[to_additive]
instance [CommGroup α] : CommGroup (Colex α) := inferInstanceAs <| CommGroup α

end Colex

@[to_additive (attr := simp)]
theorem toColex_one [One α] : toColex (1 : α) = 1 := rfl

@[to_additive (attr := simp)]
theorem toColex_eq_one [One α] {a : α} : toColex a = 1 ↔ a = 1 := .rfl

@[to_additive (attr := simp)]
theorem ofColex_one [One α] : (ofColex 1 : α) = 1 := rfl

@[to_additive (attr := simp)]
theorem ofColex_eq_one [One α] {a : Colex α} : ofColex a = 1 ↔ a = 1 := .rfl

@[to_additive (attr := simp)]
theorem toColex_mul [Mul α] (a b : α) : toColex (a * b) = toColex a * toColex b := rfl

@[to_additive (attr := simp)]
theorem ofColex_mul [Mul α] (a b : Colex α) : ofColex (a * b) = ofColex a * ofColex b := rfl

@[to_additive (attr := simp)]
theorem toColex_inv [Inv α] (a : α) : toColex a⁻¹ = (toColex a)⁻¹ := rfl

@[to_additive (attr := simp)]
theorem ofColex_inv [Inv α] (a : Colex α) : ofColex a⁻¹ = (ofColex a)⁻¹ := rfl

@[to_additive (attr := simp)]
theorem toColex_div [Div α] (a b : α) : toColex (a / b) = toColex a / toColex b := rfl

@[to_additive (attr := simp)]
theorem ofColex_div [Div α] (a b : Colex α) : ofColex (a / b) = ofColex a / ofColex b := rfl

@[to_additive (attr := simp, to_additive) (reorder := 1 2, 4 5) toColex_smul]
theorem toColex_pow [Pow α β] (a : α) (b : β) : toColex (a ^ b) = toColex a ^ b := rfl

@[to_additive (attr := simp, to_additive) (reorder := 1 2, 4 5) ofColex_smul]
theorem ofColex_pow [Pow α β] (a : Colex α) (b : β) : ofColex (a ^ b) = ofColex a ^ b := rfl

@[to_additive (attr := simp, to_additive) (reorder := 1 2, 4 5) toColex_smul']
theorem pow_toColex [Pow α β] (a : α) (b : β) : a ^ toColex b = a ^ b := rfl

@[to_additive (attr := simp, to_additive) (reorder := 1 2, 4 5) ofColex_smul']
theorem pow_ofColex [Pow α β] (a : α) (b : Colex β) : a ^ ofColex b = a ^ b := rfl

section Monoid
variable [Monoid α]

@[to_additive (attr := simp)]
lemma isLeftRegular_toColex {a : α} : IsLeftRegular (toColex a) ↔ IsLeftRegular a := .rfl

@[to_additive (attr := simp)]
lemma isLeftRegular_ofColex {a : Colex α} : IsLeftRegular (ofColex a) ↔ IsLeftRegular a := .rfl

@[to_additive (attr := simp)]
lemma isRightRegular_toColex {a : α} : IsRightRegular (toColex a) ↔ IsRightRegular a := .rfl

@[to_additive (attr := simp)]
lemma isRightRegular_ofColex {a : Colex α} : IsRightRegular (ofColex a) ↔ IsRightRegular a := .rfl

@[to_additive (attr := simp)]
lemma isRegular_toColex {a : α} : IsRegular (toColex a) ↔ IsRegular a := .rfl

@[to_additive (attr := simp)]
lemma isRegular_ofColex {a : Colex α} : IsRegular (ofColex a) ↔ IsRegular a := .rfl

end Monoid
