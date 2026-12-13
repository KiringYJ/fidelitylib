/-
Copyright (c) 2020 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.Algebra.Group.Units.Defs
public import Mathlib.Basic.Nontrivial.Defs
public import Mathlib.Basic.Logic.Basic
public import Batteries.Tactic.SeqFocus
meta import Mathlib.Lean.Elab.PriorityIndependent.ExplicitTheorems

/-!
# Typeclasses for groups with an adjoined zero element

This file provides just the typeclass definitions, and the projection lemmas that expose their
members.

## Main definitions

* `GroupWithZero`
* `CommGroupWithZero`
-/

public section

assert_not_exists DenselyOrdered Ring

universe u u_2

/-- Typeclass for expressing that a type `M₀` with multiplication and a zero satisfies
`0 * a = 0` and `a * 0 = 0` for all `a : M₀`. -/
class MulZeroClass (M₀ : Type u) extends Mul M₀, Zero M₀ where
  /-- Zero is a left absorbing element for multiplication -/
  zero_mul : field_type% (M₀) [toMul toZero] .{u}
    let zero := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ toZero);
    let mul := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ toMul);
    ∀ a : M₀, Eq.{(u + 1)} M₀ (mul zero a) zero
  end_field
  /-- Zero is a right absorbing element for multiplication -/
  mul_zero : field_type% (M₀) [toMul toZero] .{u}
    let zero := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ toZero);
    let mul := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ toMul);
    ∀ a : M₀, Eq.{(u + 1)} M₀ (mul a zero) zero
  end_field

export MulZeroClass (zero_mul mul_zero)
attribute [simp] zero_mul mul_zero

explicit_class
/-- A mixin for left cancellative multiplication by nonzero elements. -/
(iff := isLeftCancelMulZero_iff)
IsLeftCancelMulZero.{u} (M₀ : Type u) [mul : Mul.{u} M₀] [zero : Zero.{u} M₀]
    let z := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ zero); : Prop where
  /-- Multiplication by a nonzero element is left cancellative. -/
  protected mul_left_cancel_of_ne_zero :
    ∀ {a : M₀}, Ne.{(u + 1)} M₀ a z → IsLeftRegular.{u} M₀ mul a
end_class

explicit_theorem
/-- Left multiplication by a nonzero element is cancellative in `IsLeftCancelMulZero`. -/
mul_left_cancel₀.{u} {M₀ : Type u} [mul : Mul.{u} M₀] [zero : Zero.{u} M₀]
    [cancel : IsLeftCancelMulZero.{u} M₀ mul zero]
    let multiply := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ mul);
    let z := OfNat.ofNat.{u} M₀ Nat.zero (Zero.toOfNat0.{u} M₀ zero);
    {a : M₀} {b : M₀} {c : M₀}
    (ha : Ne.{(u + 1)} M₀ a z)
    (h : Eq.{(u + 1)} M₀ (multiply a b) (multiply a c)) : Eq.{(u + 1)} M₀ b c :=
  IsLeftCancelMulZero.mul_left_cancel_of_ne_zero.{u} M₀ mul zero cancel a ha b c h
end_theorem

explicit_theorem
mul_right_injective₀.{u} {M₀ : Type u} [mul : Mul.{u} M₀] [zero : Zero.{u} M₀]
    [cancel : IsLeftCancelMulZero.{u} M₀ mul zero]
    let multiply := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ mul);
    let z := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ zero);
    {a : M₀} (ha : Ne.{(u + 1)} M₀ a z) :
    Function.Injective.{(u + 1), (u + 1)} M₀ M₀ (fun x : M₀ => multiply a x) :=
  fun b : M₀ => fun c : M₀ => mul_left_cancel₀.{u} M₀ mul zero cancel a b c ha
end_theorem

explicit_theorem
mul_right_inj'.{u} {M₀ : Type u} [mul : Mul.{u} M₀] [zero : Zero.{u} M₀]
    [cancel : IsLeftCancelMulZero.{u} M₀ mul zero]
    let multiply := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ mul);
    let z := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ zero);
    {a : M₀} {b : M₀} {c : M₀} (ha : Ne.{(u + 1)} M₀ a z) :
    Iff (Eq.{(u + 1)} M₀ (multiply a b) (multiply a c)) (Eq.{(u + 1)} M₀ b c) :=
  Function.Injective.eq_iff.{(u + 1), (u + 1)} M₀ M₀ (fun x : M₀ => multiply a x)
    (mul_right_injective₀.{u} M₀ mul zero cancel a ha) b c
end_theorem

explicit_theorem @[simp]
mul_eq_mul_left_iff.{u} {M₀ : Type u} [mulZero : MulZeroClass.{u} M₀]
    let mul := MulZeroClass.toMul.{u} M₀ mulZero;
    let zero := MulZeroClass.toZero.{u} M₀ mulZero;
    [cancel : IsLeftCancelMulZero.{u} M₀ mul zero]
    let multiply := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ mul);
    let z := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ zero);
    let eq := Eq.{(u + 1)} M₀;
    {a : M₀} {b : M₀} {c : M₀}
    let productsEqualAt := fun x : M₀ => eq (multiply x b) (multiply x c);
    let productsEqual := eq (multiply a b) (multiply a c);
    let factorsEqual := eq b c;
    let factorZero := eq a z;
    let equalOrZero := Or factorsEqual factorZero;
    let atZero := Eq.trans.{(u + 1)} M₀ (multiply z b) z (multiply z c)
      (MulZeroClass.zero_mul.{u} M₀ mulZero b)
      (Eq.symm.{(u + 1)} M₀ (multiply z c) z (MulZeroClass.zero_mul.{u} M₀ mulZero c)); :
    Iff productsEqual equalOrZero :=
  Iff.intro productsEqual equalOrZero
    (fun h : productsEqual =>
      Iff.mpr equalOrZero (∀ ha : Not factorZero, factorsEqual)
        (Classical.or_iff_not_imp_right factorsEqual factorZero)
        (fun ha : Not factorZero => mul_left_cancel₀.{u} M₀ mul zero cancel a b c ha h))
    (fun h : equalOrZero =>
      Or.elim factorsEqual factorZero productsEqual h
        (fun hbc : factorsEqual => congrArg.{(u + 1), (u + 1)} M₀ M₀ b c (multiply a) hbc)
        (fun ha : factorZero =>
          Eq.ndrec.{0, (u + 1)} M₀ z productsEqualAt atZero a (Eq.symm.{(u + 1)} M₀ a z ha)))
end_theorem

explicit_class
/-- A mixin for right cancellative multiplication by nonzero elements. -/
(iff := isRightCancelMulZero_iff)
IsRightCancelMulZero.{u} (M₀ : Type u) [mul : Mul.{u} M₀] [zero : Zero.{u} M₀]
    let z := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ zero); : Prop where
  /-- Multiplication by a nonzero element is right cancellative. -/
  protected mul_right_cancel_of_ne_zero :
    ∀ {a : M₀}, Ne.{(u + 1)} M₀ a z → IsRightRegular.{u} M₀ mul a
end_class

explicit_theorem
/-- Right multiplication by a nonzero element is cancellative in `IsRightCancelMulZero`. -/
mul_right_cancel₀.{u} {M₀ : Type u} [mul : Mul.{u} M₀] [zero : Zero.{u} M₀]
    [cancel : IsRightCancelMulZero.{u} M₀ mul zero]
    let multiply := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ mul);
    let z := OfNat.ofNat.{u} M₀ Nat.zero (Zero.toOfNat0.{u} M₀ zero);
    {a : M₀} {b : M₀} {c : M₀}
    (hb : Ne.{(u + 1)} M₀ b z)
    (h : Eq.{(u + 1)} M₀ (multiply a b) (multiply c b)) : Eq.{(u + 1)} M₀ a c :=
  IsRightCancelMulZero.mul_right_cancel_of_ne_zero.{u} M₀ mul zero cancel b hb a c h
end_theorem

explicit_theorem
mul_left_injective₀.{u} {M₀ : Type u} [mul : Mul.{u} M₀] [zero : Zero.{u} M₀]
    [cancel : IsRightCancelMulZero.{u} M₀ mul zero]
    let multiply := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ mul);
    let z := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ zero);
    {b : M₀} (hb : Ne.{(u + 1)} M₀ b z) :
    Function.Injective.{(u + 1), (u + 1)} M₀ M₀ (fun a : M₀ => multiply a b) :=
  fun a : M₀ => fun c : M₀ => mul_right_cancel₀.{u} M₀ mul zero cancel a b c hb
end_theorem

explicit_theorem
mul_left_inj'.{u} {M₀ : Type u} [mul : Mul.{u} M₀] [zero : Zero.{u} M₀]
    [cancel : IsRightCancelMulZero.{u} M₀ mul zero]
    let multiply := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ mul);
    let z := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ zero);
    {a : M₀} {b : M₀} {c : M₀} (hc : Ne.{(u + 1)} M₀ c z) :
    Iff (Eq.{(u + 1)} M₀ (multiply a c) (multiply b c)) (Eq.{(u + 1)} M₀ a b) :=
  Function.Injective.eq_iff.{(u + 1), (u + 1)} M₀ M₀ (fun a : M₀ => multiply a c)
    (mul_left_injective₀.{u} M₀ mul zero cancel c hc) a b
end_theorem

explicit_theorem @[simp]
mul_eq_mul_right_iff.{u} {M₀ : Type u} [mulZero : MulZeroClass.{u} M₀]
    let mul := MulZeroClass.toMul.{u} M₀ mulZero;
    let zero := MulZeroClass.toZero.{u} M₀ mulZero;
    [cancel : IsRightCancelMulZero.{u} M₀ mul zero]
    let multiply := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ mul);
    let z := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ zero);
    let eq := Eq.{(u + 1)} M₀;
    {a : M₀} {b : M₀} {c : M₀}
    let productsEqualAt := fun x : M₀ => eq (multiply a x) (multiply b x);
    let productsEqual := eq (multiply a c) (multiply b c);
    let factorsEqual := eq a b;
    let factorZero := eq c z;
    let equalOrZero := Or factorsEqual factorZero;
    let atZero := Eq.trans.{(u + 1)} M₀ (multiply a z) z (multiply b z)
      (MulZeroClass.mul_zero.{u} M₀ mulZero a)
      (Eq.symm.{(u + 1)} M₀ (multiply b z) z (MulZeroClass.mul_zero.{u} M₀ mulZero b)); :
    Iff productsEqual equalOrZero :=
  Iff.intro productsEqual equalOrZero
    (fun h : productsEqual =>
      Iff.mpr equalOrZero (∀ hc : Not factorZero, factorsEqual)
        (Classical.or_iff_not_imp_right factorsEqual factorZero)
        (fun hc : Not factorZero => mul_right_cancel₀.{u} M₀ mul zero cancel a c b hc h))
    (fun h : equalOrZero =>
      Or.elim factorsEqual factorZero productsEqual h
        (fun hab : factorsEqual =>
          congrArg.{(u + 1), (u + 1)} M₀ M₀ a b (fun x : M₀ => multiply x c) hab)
        (fun hc : factorZero =>
          Eq.ndrec.{0, (u + 1)} M₀ z productsEqualAt atZero c (Eq.symm.{(u + 1)} M₀ c z hc)))
end_theorem

/-- A mixin for cancellative multiplication by nonzero elements. -/
class IsCancelMulZero (M₀ : Type u) [Mul M₀] [Zero M₀] : Prop
  extends field_type% (M₀ mul zero) [] .{u} IsLeftCancelMulZero.{u} M₀ mul zero end_field,
    field_type% (M₀ mul zero) [] .{u} IsRightCancelMulZero.{u} M₀ mul zero end_field

explicit_theorem
/-- Cancellation by nonzero factors is equivalent to left and right cancellation. -/
isCancelMulZero_iff.{u} (M₀ : Type u) [_ as mul : Mul.{u} M₀] [_ as zero : Zero.{u} M₀]
    let both := IsCancelMulZero.{u} M₀ mul zero;
    let left := IsLeftCancelMulZero.{u} M₀ mul zero;
    let right := IsRightCancelMulZero.{u} M₀ mul zero; :
    Iff both (And left right) :=
  Iff.intro both (And left right)
    (fun h : both => And.intro left right
      (IsCancelMulZero.toIsLeftCancelMulZero.{u} M₀ mul zero h)
      (IsCancelMulZero.toIsRightCancelMulZero.{u} M₀ mul zero h))
    (fun h : And left right =>
      IsCancelMulZero.mk.{u} M₀ mul zero (And.left left right h) (And.right left right h))
end_theorem

explicit_theorem
isCancelMulZero_iff_forall_isRegular.{u} {M₀ : Type u} [mul : Mul.{u} M₀] [zero : Zero.{u} M₀]
    let z := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ zero);
    let ne := Ne.{(u + 1)} M₀;
    let cancel := IsCancelMulZero.{u} M₀ mul zero;
    let regular := IsRegular.{u} M₀ mul;
    let rule := ∀ {a : M₀}, ∀ h : ne a z, regular a; :
    Iff cancel rule :=
  Iff.intro cancel rule
    (fun laws : cancel => fun a : M₀ => fun h : ne a z =>
      IsRegular.mk.{u} M₀ mul a
        (IsLeftCancelMulZero.mul_left_cancel_of_ne_zero.{u} M₀ mul zero
          (IsCancelMulZero.toIsLeftCancelMulZero.{u} M₀ mul zero laws) a h)
        (IsRightCancelMulZero.mul_right_cancel_of_ne_zero.{u} M₀ mul zero
          (IsCancelMulZero.toIsRightCancelMulZero.{u} M₀ mul zero laws) a h))
    (fun h : rule =>
      IsCancelMulZero.mk.{u} M₀ mul zero
        (IsLeftCancelMulZero.mk.{u} M₀ mul zero
          (fun a : M₀ => fun ha : ne a z => IsRegular.left.{u} M₀ mul a (h a ha)))
        (IsRightCancelMulZero.mk.{u} M₀ mul zero
          (fun a : M₀ => fun ha : ne a z => IsRegular.right.{u} M₀ mul a (h a ha))))
end_theorem

explicit_class
/-- Predicate typeclass for expressing that `a * b = 0` implies `a = 0` or `b = 0`
for all `a` and `b` of type `M₀`. It is weaker than `IsCancelMulZero` in general,
but equivalent to it if `M₀` is a (not necessarily unital or associative) ring. -/
(iff := noZeroDivisors_iff)
NoZeroDivisors.{u_2} (M₀ : Type u_2) [mul : Mul.{u_2} M₀] [zero : Zero.{u_2} M₀]
    let z := OfNat.ofNat.{u_2} M₀ 0 (Zero.toOfNat0.{u_2} M₀ zero);
    let multiply := HMul.hMul.{u_2, u_2, u_2} M₀ M₀ M₀ (instHMul.{u_2} M₀ mul);
    let eq := Eq.{(u_2 + 1)} M₀; : Prop where
  /-- For all `a` and `b` of `M₀`, `a * b = 0` implies `a = 0` or `b = 0`. -/
  eq_zero_or_eq_zero_of_mul_eq_zero :
    ∀ {a : M₀}, ∀ {b : M₀}, eq (multiply a b) z → Or (eq a z) (eq b z)
end_class

export NoZeroDivisors (eq_zero_or_eq_zero_of_mul_eq_zero)
/-- A type `S₀` is a "semigroup with zero” if it is a semigroup with zero element, and `0` is left
and right absorbing. -/
class SemigroupWithZero (S₀ : Type u) extends Semigroup S₀, MulZeroClass S₀

/-- A typeclass for non-associative monoids with zero elements. -/
class MulZeroOneClass (M₀ : Type u) extends MulOneClass M₀, MulZeroClass M₀

/-- A type `M₀` is a “monoid with zero” if it is a monoid with zero element, and `0` is left
and right absorbing. -/
class MonoidWithZero (M₀ : Type u) extends Monoid M₀, MulZeroOneClass M₀, SemigroupWithZero M₀

explicit_theorem
/-- If `x` is multiplicative with respect to `f`, then so is any `x^n`. -/
pow_mul_apply_eq_pow_mul.{u, v} {M₀ : Type u} [monoidZero : MonoidWithZero.{u} M₀]
    {M : Type v} [monoid : Monoid.{v} M]
    let sourceMonoid := MonoidWithZero.toMonoid.{u} M₀ monoidZero;
    let sourceMulZeroOne := MonoidWithZero.toMulZeroOneClass.{u} M₀ monoidZero;
    let sourceMulZero := MulZeroOneClass.toMulZeroClass.{u} M₀ sourceMulZeroOne;
    let sourceMul := MulZeroClass.toMul.{u} M₀ sourceMulZero;
    let targetMulOne := Monoid.toMulOneClass.{v} M monoid;
    let targetMul := MulOne.toMul.{v} M (MulOneClass.toMulOne.{v} M targetMulOne);
    let sourceSemigroup := Monoid.toSemigroup.{u} M₀ sourceMonoid;
    let targetSemigroup := Monoid.toSemigroup.{v} M monoid;
    let sourceMulOne := Monoid.toMulOneClass.{u} M₀ sourceMonoid;
    let sourceOne := OfNat.ofNat.{u} M₀ 1 (One.toOfNat1.{u} M₀
      (MulOne.toOne.{u} M₀ (MulOneClass.toMulOne.{u} M₀ sourceMulOne)));
    let targetOne := OfNat.ofNat.{v} M 1 (One.toOfNat1.{v} M
      (MulOne.toOne.{v} M (MulOneClass.toMulOne.{v} M targetMulOne)));
    let multiplySource := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ sourceMul);
    let multiplyTarget := HMul.hMul.{v, v, v} M M M (instHMul.{v} M targetMul);
    let powerSource := HPow.hPow.{u, 0, u} M₀ Nat M₀
      (instHPow.{u, 0} M₀ Nat (NPow.toPow.{u} M₀ (Monoid.toNPow.{u} M₀ sourceMonoid)));
    let powerTarget := HPow.hPow.{v, 0, v} M Nat M
      (instHPow.{v, 0} M Nat (NPow.toPow.{v} M (Monoid.toNPow.{v} M monoid)));
    let eq := Eq.{(v + 1)} M;
    (f : ∀ y : M₀, M) {x : M₀}
    let fx := f x;
    (hx : ∀ y : M₀, eq (f (multiplySource x y)) (multiplyTarget fx (f y)))
    let sourcePower := powerSource x;
    let targetPower := powerTarget fx;
    let sourceProduct := fun k : Nat => fun y : M₀ => multiplySource (sourcePower k) y;
    let targetProduct := fun k : Nat => fun b : M => multiplyTarget (targetPower k) b;
    let sourceTrans := Eq.trans.{(u + 1)} M₀;
    let targetTrans := Eq.trans.{(v + 1)} M;
    let targetSymm := Eq.symm.{(v + 1)} M;
    let sourceCongr := congrArg.{(u + 1), (u + 1)} M₀ M₀;
    let targetCongr := congrArg.{(v + 1), (v + 1)} M M;
    let mapCongr := congrArg.{(u + 1), (v + 1)} M₀ M;
    let sourceBase := fun y : M₀ =>
      sourceTrans (sourceProduct 0 y) (multiplySource sourceOne y) y
        (sourceCongr (sourcePower 0) sourceOne (fun t : M₀ => multiplySource t y)
          (pow_zero.{u} M₀ sourceMonoid x))
        (one_mul.{u} M₀ sourceMulOne y);
    let targetBase := fun b : M =>
      targetTrans (targetProduct 0 b) (multiplyTarget targetOne b) b
        (targetCongr (targetPower 0) targetOne (fun t : M => multiplyTarget t b)
          (pow_zero.{v} M monoid fx))
        (one_mul.{v} M targetMulOne b);
    let sourceStep := fun k : Nat => fun y : M₀ =>
      sourceTrans (sourceProduct (Nat.succ k) y)
        (multiplySource (multiplySource x (sourcePower k)) y)
        (multiplySource x (sourceProduct k y))
        (sourceCongr (sourcePower (Nat.succ k)) (multiplySource x (sourcePower k))
          (fun t : M₀ => multiplySource t y) (pow_succ'.{u} M₀ sourceMonoid x k))
        (mul_assoc.{u} M₀ sourceSemigroup x (sourcePower k) y);
    let targetStep := fun k : Nat => fun b : M =>
      targetTrans (targetProduct (Nat.succ k) b)
        (multiplyTarget (multiplyTarget fx (targetPower k)) b)
        (multiplyTarget fx (targetProduct k b))
        (targetCongr (targetPower (Nat.succ k)) (multiplyTarget fx (targetPower k))
          (fun t : M => multiplyTarget t b) (pow_succ'.{v} M monoid fx k))
        (mul_assoc.{v} M targetSemigroup fx (targetPower k) b);
    let goal := fun k : Nat => ∀ y : M₀, eq (f (sourceProduct k y)) (targetProduct k (f y));
    (n : Nat) :
    ∀ y : M₀, eq (f (multiplySource (sourcePower n) y)) (multiplyTarget (targetPower n) (f y)) :=
  Nat.rec.{0} goal
    (fun y : M₀ =>
      targetTrans (f (sourceProduct 0 y)) (f y) (targetProduct 0 (f y))
        (mapCongr (sourceProduct 0 y) y f (sourceBase y))
        (targetSymm (targetProduct 0 (f y)) (f y) (targetBase (f y))))
    (fun k : Nat => fun ih : goal k => fun y : M₀ =>
      targetTrans (f (sourceProduct (Nat.succ k) y)) (f (multiplySource x (sourceProduct k y)))
        (targetProduct (Nat.succ k) (f y))
        (mapCongr (sourceProduct (Nat.succ k) y) (multiplySource x (sourceProduct k y))
          f (sourceStep k y))
        (targetTrans (f (multiplySource x (sourceProduct k y)))
          (multiplyTarget fx (f (sourceProduct k y))) (targetProduct (Nat.succ k) (f y))
          (hx (sourceProduct k y))
          (targetTrans (multiplyTarget fx (f (sourceProduct k y)))
            (multiplyTarget fx (targetProduct k (f y))) (targetProduct (Nat.succ k) (f y))
            (targetCongr (f (sourceProduct k y)) (targetProduct k (f y))
              (multiplyTarget fx) (ih y))
            (targetSymm (targetProduct (Nat.succ k) (f y))
              (multiplyTarget fx (targetProduct k (f y))) (targetStep k (f y))))))
    n
end_theorem

/-- A type `M` is a commutative “monoid with zero” if it is a commutative monoid with zero
element, and `0` is left and right absorbing. -/
class CommMonoidWithZero (M₀ : Type u_2) extends CommMonoid M₀, MonoidWithZero M₀

-- see Note [lower instance priority]
explicit_instance (priority := 10)
IsLeftCancelMulZero.to_noZeroDivisors.{u} (M₀ : Type u) [mulZero : MulZeroClass.{u} M₀]
    let mul := MulZeroClass.toMul.{u} M₀ mulZero;
    let zero := MulZeroClass.toZero.{u} M₀ mulZero;
    [cancel : IsLeftCancelMulZero.{u} M₀ mul zero]
    let multiply := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ mul);
    let z := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ zero);
    let eq := Eq.{(u + 1)} M₀; :
    NoZeroDivisors.{u} M₀ mul zero :=
  NoZeroDivisors.mk.{u} M₀ mul zero (fun x : M₀ => fun y : M₀ => fun h : eq (multiply x y) z =>
    Iff.mpr (Or (eq x z) (eq y z)) (∀ hx : Not (eq x z), eq y z)
      (Classical.or_iff_not_imp_left (eq x z) (eq y z))
      (fun hx : Not (eq x z) => mul_left_cancel₀.{u} M₀ mul zero cancel x y z hx
        (Eq.trans.{(u + 1)} M₀ (multiply x y) z (multiply x z) h
          (Eq.symm.{(u + 1)} M₀ (multiply x z) z (MulZeroClass.mul_zero.{u} M₀ mulZero x)))))
end_theorem

-- see Note [lower instance priority]
explicit_instance (priority := 10)
IsRightCancelMulZero.to_noZeroDivisors.{u} (M₀ : Type u) [mulZero : MulZeroClass.{u} M₀]
    let mul := MulZeroClass.toMul.{u} M₀ mulZero;
    let zero := MulZeroClass.toZero.{u} M₀ mulZero;
    [cancel : IsRightCancelMulZero.{u} M₀ mul zero]
    let multiply := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ mul);
    let z := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ zero);
    let eq := Eq.{(u + 1)} M₀; :
    NoZeroDivisors.{u} M₀ mul zero :=
  NoZeroDivisors.mk.{u} M₀ mul zero (fun x : M₀ => fun y : M₀ => fun h : eq (multiply x y) z =>
    Iff.mpr (Or (eq x z) (eq y z)) (∀ hy : Not (eq y z), eq x z)
      (Classical.or_iff_not_imp_right (eq x z) (eq y z))
      (fun hy : Not (eq y z) => mul_right_cancel₀.{u} M₀ mul zero cancel x y z hy
        (Eq.trans.{(u + 1)} M₀ (multiply x y) z (multiply z y) h
          (Eq.symm.{(u + 1)} M₀ (multiply z y) z (MulZeroClass.zero_mul.{u} M₀ mulZero y)))))
end_theorem

explicit_theorem
IsLeftCancelMulZero.to_isRightCancelMulZero.{u} {M₀ : Type u}
    [comm : CommMagma.{u} M₀] [zero : Zero.{u} M₀]
    let mul := CommMagma.toMul.{u} M₀ comm;
    [cancel : IsLeftCancelMulZero.{u} M₀ mul zero]
    let multiply := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ mul);
    let z := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ zero);
    let eq := Eq.{(u + 1)} M₀;
    let trans := Eq.trans.{(u + 1)} M₀;
    let swap := mul_comm.{u} M₀ comm; :
    IsRightCancelMulZero.{u} M₀ mul zero :=
  IsRightCancelMulZero.mk.{u} M₀ mul zero
    (fun a : M₀ => fun ha : Ne.{(u + 1)} M₀ a z => fun b : M₀ => fun c : M₀ =>
      fun h : eq (multiply b a) (multiply c a) =>
        mul_left_cancel₀.{u} M₀ mul zero cancel a b c ha
          (trans (multiply a b) (multiply b a) (multiply a c) (swap a b)
            (trans (multiply b a) (multiply c a) (multiply a c) h (swap c a))))
end_theorem

explicit_theorem
IsRightCancelMulZero.to_isLeftCancelMulZero.{u} {M₀ : Type u}
    [comm : CommMagma.{u} M₀] [zero : Zero.{u} M₀]
    let mul := CommMagma.toMul.{u} M₀ comm;
    [cancel : IsRightCancelMulZero.{u} M₀ mul zero]
    let multiply := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ mul);
    let z := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ zero);
    let eq := Eq.{(u + 1)} M₀;
    let trans := Eq.trans.{(u + 1)} M₀;
    let swap := mul_comm.{u} M₀ comm; :
    IsLeftCancelMulZero.{u} M₀ mul zero :=
  IsLeftCancelMulZero.mk.{u} M₀ mul zero
    (fun a : M₀ => fun ha : Ne.{(u + 1)} M₀ a z => fun b : M₀ => fun c : M₀ =>
      fun h : eq (multiply a b) (multiply a c) =>
        mul_right_cancel₀.{u} M₀ mul zero cancel b a c ha
          (trans (multiply b a) (multiply a b) (multiply c a) (swap b a)
            (trans (multiply a b) (multiply a c) (multiply c a) h (swap a c))))
end_theorem

explicit_theorem
IsLeftCancelMulZero.to_isCancelMulZero.{u} {M₀ : Type u}
    [comm : CommMagma.{u} M₀] [zero : Zero.{u} M₀]
    let mul := CommMagma.toMul.{u} M₀ comm;
    [cancel : IsLeftCancelMulZero.{u} M₀ mul zero] :
    IsCancelMulZero.{u} M₀ mul zero :=
  IsCancelMulZero.mk.{u} M₀ mul zero cancel
    (IsLeftCancelMulZero.to_isRightCancelMulZero.{u} M₀ comm zero cancel)
end_theorem

explicit_theorem
IsRightCancelMulZero.to_isCancelMulZero.{u} {M₀ : Type u}
    [comm : CommMagma.{u} M₀] [zero : Zero.{u} M₀]
    let mul := CommMagma.toMul.{u} M₀ comm;
    [cancel : IsRightCancelMulZero.{u} M₀ mul zero] :
    IsCancelMulZero.{u} M₀ mul zero :=
  IsCancelMulZero.mk.{u} M₀ mul zero
    (IsRightCancelMulZero.to_isLeftCancelMulZero.{u} M₀ comm zero cancel) cancel
end_theorem

/-- A monoid with a zero distinct from one in which every nonzero element is a unit.
Inversion, division and integer powers are operations on its group of units. -/
class GroupWithZero (G₀ : Type u) extends MonoidWithZero G₀, Nontrivial G₀ where
  /-- Every nonzero element is a unit. -/
  isUnit_of_ne_zero : field_type% (G₀) [toMonoidWithZero] .{u}
    let zero := MonoidWithZero.toZero.{u} G₀ toMonoidWithZero;
    let z := OfNat.ofNat.{u} G₀ 0 (Zero.toOfNat0.{u} G₀ zero);
    let monoid := MonoidWithZero.toMonoid.{u} G₀ toMonoidWithZero;
    ∀ {a : G₀}, Ne.{(u + 1)} G₀ a z → IsUnit.{u} G₀ monoid a
  end_field

/-- A commutative monoid with a zero distinct from one whose nonzero elements are units. -/
class CommGroupWithZero (G₀ : Type u_2) extends CommMonoidWithZero G₀, GroupWithZero G₀

namespace Units

explicit_def noncomputable
/-- Construct a unit from a nonzero element. Its value is definitionally the given element.
Use unit operations for inversion and integer powers, and `divp` for an ambient numerator. -/
@[expose] mk0.{u} {G₀ : Type u} [group : GroupWithZero.{u} G₀]
    let withZero := GroupWithZero.toMonoidWithZero.{u} G₀ group;
    let monoid := MonoidWithZero.toMonoid.{u} G₀ withZero;
    let zero := MulZeroClass.toZero.{u} G₀ (MulZeroOneClass.toMulZeroClass.{u} G₀
      (MonoidWithZero.toMulZeroOneClass.{u} G₀ withZero));
    let z := OfNat.ofNat.{u} G₀ 0 (Zero.toOfNat0.{u} G₀ zero);
    (a : G₀) (ha : Ne.{(u + 1)} G₀ a z) : Units.{u} G₀ monoid :=
  IsUnit.unit.{u} G₀ monoid a (GroupWithZero.isUnit_of_ne_zero.{u} G₀ group a ha)
end_def

explicit_theorem @[simp]
val_mk0.{u} {G₀ : Type u} [group : GroupWithZero.{u} G₀]
    let withZero := GroupWithZero.toMonoidWithZero.{u} G₀ group;
    let monoid := MonoidWithZero.toMonoid.{u} G₀ withZero;
    let zero := MulZeroClass.toZero.{u} G₀ (MulZeroOneClass.toMulZeroClass.{u} G₀
      (MonoidWithZero.toMulZeroOneClass.{u} G₀ withZero));
    let z := OfNat.ofNat.{u} G₀ 0 (Zero.toOfNat0.{u} G₀ zero);
    {a : G₀} (ha : Ne.{(u + 1)} G₀ a z)
    let value := Units.val.{u} G₀ monoid (Units.mk0.{u} G₀ group a ha); :
    Eq.{(u + 1)} G₀ value a :=
  rfl.{(u + 1)} G₀ value
end_theorem

end Units

explicit_theorem
eq_zero_or_one_of_sq_eq_self.{u} {M₀ : Type u} [monoidZero : MonoidWithZero.{u} M₀]
    let monoid := MonoidWithZero.toMonoid.{u} M₀ monoidZero;
    let mulZeroOne := MonoidWithZero.toMulZeroOneClass.{u} M₀ monoidZero;
    let mulZero := MulZeroOneClass.toMulZeroClass.{u} M₀ mulZeroOne;
    let mulOne := MulZeroOneClass.toMulOneClass.{u} M₀ mulZeroOne;
    let mul := MulZeroClass.toMul.{u} M₀ mulZero;
    let zero := MulZeroClass.toZero.{u} M₀ mulZero;
    [cancel : IsRightCancelMulZero.{u} M₀ mul zero]
    let power := HPow.hPow.{u, 0, u} M₀ Nat M₀
      (instHPow.{u, 0} M₀ Nat (NPow.toPow.{u} M₀ (Monoid.toNPow.{u} M₀ monoid)));
    let multiply := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ mul);
    let z := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ zero);
    let one := MulOne.toOne.{u} M₀ (MulOneClass.toMulOne.{u} M₀ mulOne);
    let o := OfNat.ofNat.{u} M₀ 1 (One.toOfNat1.{u} M₀ one);
    let two := OfNat.ofNat.{0} Nat 2 (instOfNatNat 2);
    let eq := Eq.{(u + 1)} M₀;
    let trans := Eq.trans.{(u + 1)} M₀;
    let symm := Eq.symm.{(u + 1)} M₀;
    {x : M₀} (hx : eq (power x two) x)
    let zeroOrOne := Or (eq x z) (eq x o); :
    zeroOrOne :=
  Iff.mpr zeroOrOne (∀ h : Ne.{(u + 1)} M₀ x z, eq x o)
    (Classical.or_iff_not_imp_left (eq x z) (eq x o))
    (fun h : Ne.{(u + 1)} M₀ x z =>
      mul_right_cancel₀.{u} M₀ mul zero cancel x x o h
        (trans (multiply x x) x (multiply o x)
          (trans (multiply x x) (power x two) x
            (symm (power x two) (multiply x x) (sq.{u} M₀ monoid x)) hx)
          (symm (multiply o x) x (one_mul.{u} M₀ mulOne x))))
end_theorem

explicit_theorem
mul_eq_zero_of_left.{u} {M₀ : Type u} [mulZero : MulZeroClass.{u} M₀]
    let mul := MulZeroClass.toMul.{u} M₀ mulZero;
    let zero := MulZeroClass.toZero.{u} M₀ mulZero;
    let multiply := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ mul);
    let z := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ zero);
    let eq := Eq.{(u + 1)} M₀;
    {a : M₀} (h : eq a z) (b : M₀) : eq (multiply a b) z :=
  Eq.ndrec.{0, (u + 1)} M₀ z (fun x : M₀ => eq (multiply x b) z)
    (MulZeroClass.zero_mul.{u} M₀ mulZero b) a (Eq.symm.{(u + 1)} M₀ a z h)
end_theorem

explicit_theorem
mul_eq_zero_of_right.{u} {M₀ : Type u} [mulZero : MulZeroClass.{u} M₀]
    let mul := MulZeroClass.toMul.{u} M₀ mulZero;
    let zero := MulZeroClass.toZero.{u} M₀ mulZero;
    let multiply := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ mul);
    let z := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ zero);
    let eq := Eq.{(u + 1)} M₀;
    (a : M₀) {b : M₀} (h : eq b z) : eq (multiply a b) z :=
  Eq.ndrec.{0, (u + 1)} M₀ z (fun x : M₀ => eq (multiply a x) z)
    (MulZeroClass.mul_zero.{u} M₀ mulZero a) b (Eq.symm.{(u + 1)} M₀ b z h)
end_theorem

explicit_theorem
noZeroDivisors_iff_right_eq_zero_of_mul.{u} {M₀ : Type u} [mulZero : MulZeroClass.{u} M₀]
    let mul := MulZeroClass.toMul.{u} M₀ mulZero;
    let zero := MulZeroClass.toZero.{u} M₀ mulZero;
    let multiply := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ mul);
    let z := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ zero);
    let eq := Eq.{(u + 1)} M₀;
    let ne := Ne.{(u + 1)} M₀;
    let noZero := NoZeroDivisors.{u} M₀ mul zero;
    let rule := ∀ x : M₀, ∀ hx : ne x z, ∀ y : M₀, ∀ h : eq (multiply x y) z, eq y z; :
    Iff noZero rule :=
  Iff.intro noZero rule
    (fun instanceProof : noZero => fun x : M₀ => fun hx : ne x z => fun y : M₀ =>
      fun h : eq (multiply x y) z =>
        Or.resolve_left (eq x z) (eq y z)
          (NoZeroDivisors.eq_zero_or_eq_zero_of_mul_eq_zero.{u} M₀ mul zero
            instanceProof x y h) hx)
    (fun ruleProof : rule =>
      NoZeroDivisors.mk.{u} M₀ mul zero
        (fun a : M₀ => fun b : M₀ => fun h : eq (multiply a b) z =>
          Iff.mpr (Or (eq a z) (eq b z)) (∀ ha : ne a z, eq b z)
            (Classical.or_iff_not_imp_left (eq a z) (eq b z))
            (fun ha : ne a z => ruleProof a ha b h)))
end_theorem

explicit_theorem
noZeroDivisors_iff_left_eq_zero_of_mul.{u} {M₀ : Type u} [mulZero : MulZeroClass.{u} M₀]
    let mul := MulZeroClass.toMul.{u} M₀ mulZero;
    let zero := MulZeroClass.toZero.{u} M₀ mulZero;
    let multiply := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ mul);
    let z := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ zero);
    let eq := Eq.{(u + 1)} M₀;
    let ne := Ne.{(u + 1)} M₀;
    let noZero := NoZeroDivisors.{u} M₀ mul zero;
    let rule := ∀ x : M₀, ∀ hx : ne x z, ∀ y : M₀, ∀ h : eq (multiply y x) z, eq y z; :
    Iff noZero rule :=
  Iff.intro noZero rule
    (fun instanceProof : noZero => fun x : M₀ => fun hx : ne x z => fun y : M₀ =>
      fun h : eq (multiply y x) z =>
        Or.resolve_right (eq y z) (eq x z)
          (NoZeroDivisors.eq_zero_or_eq_zero_of_mul_eq_zero.{u} M₀ mul zero
            instanceProof y x h) hx)
    (fun ruleProof : rule =>
      NoZeroDivisors.mk.{u} M₀ mul zero
        (fun a : M₀ => fun b : M₀ => fun h : eq (multiply a b) z =>
          Iff.mpr (Or (eq a z) (eq b z)) (∀ hb : ne b z, eq a z)
            (Classical.or_iff_not_imp_right (eq a z) (eq b z))
            (fun hb : ne b z => ruleProof b hb a h)))
end_theorem

explicit_theorem
noZeroDivisors_iff_eq_zero_of_mul.{u} {M₀ : Type u} [mulZero : MulZeroClass.{u} M₀]
    let mul := MulZeroClass.toMul.{u} M₀ mulZero;
    let zero := MulZeroClass.toZero.{u} M₀ mulZero;
    let multiply := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ mul);
    let z := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ zero);
    let eq := Eq.{(u + 1)} M₀;
    let ne := Ne.{(u + 1)} M₀;
    let noZero := NoZeroDivisors.{u} M₀ mul zero;
    let rightAt := fun x : M₀ => ∀ y : M₀, ∀ h : eq (multiply x y) z, eq y z;
    let leftAt := fun x : M₀ => ∀ y : M₀, ∀ h : eq (multiply y x) z, eq y z;
    let rightRule := ∀ x : M₀, ∀ hx : ne x z, ∀ y : M₀, ∀ h : eq (multiply x y) z, eq y z;
    let leftRule := ∀ x : M₀, ∀ hx : ne x z, ∀ y : M₀, ∀ h : eq (multiply y x) z, eq y z;
    let both := ∀ x : M₀, ∀ hx : ne x z,
      And (∀ y : M₀, ∀ h : eq (multiply x y) z, eq y z)
        (∀ y : M₀, ∀ h : eq (multiply y x) z, eq y z);
    let rightIff := noZeroDivisors_iff_right_eq_zero_of_mul.{u} M₀ mulZero;
    let leftIff := noZeroDivisors_iff_left_eq_zero_of_mul.{u} M₀ mulZero; :
    Iff noZero both :=
  Iff.intro noZero both
    (fun instanceProof : noZero => fun x : M₀ => fun hx : ne x z =>
      And.intro (rightAt x) (leftAt x)
        (Iff.mp noZero rightRule rightIff instanceProof x hx)
        (Iff.mp noZero leftRule leftIff instanceProof x hx))
    (fun rules : both =>
      Iff.mpr noZero rightRule rightIff
        (fun x : M₀ => fun hx : ne x z => And.left (rightAt x) (leftAt x) (rules x hx)))
end_theorem

explicit_theorem
/-- If `α` has no zero divisors, then the product of two elements equals zero iff one of them
equals zero. -/
@[simp] mul_eq_zero.{u} {M₀ : Type u} [mulZero : MulZeroClass.{u} M₀]
    let mul := MulZeroClass.toMul.{u} M₀ mulZero;
    let zero := MulZeroClass.toZero.{u} M₀ mulZero;
    [noZero : NoZeroDivisors.{u} M₀ mul zero]
    let multiply := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ mul);
    let z := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ zero);
    let eq := Eq.{(u + 1)} M₀;
    {a : M₀} {b : M₀}
    let productZero := eq (multiply a b) z;
    let factorZero := Or (eq a z) (eq b z); :
    Iff productZero factorZero :=
  Iff.intro productZero factorZero
    (NoZeroDivisors.eq_zero_or_eq_zero_of_mul_eq_zero.{u} M₀ mul zero noZero a b)
    (fun h : factorZero =>
      Or.elim (eq a z) (eq b z) productZero h
        (fun ha : eq a z => mul_eq_zero_of_left.{u} M₀ mulZero a ha b)
        (mul_eq_zero_of_right.{u} M₀ mulZero a b))
end_theorem

explicit_theorem
/-- If `α` has no zero divisors, then the product of two elements equals zero iff one of them
equals zero. -/
@[simp] zero_eq_mul.{u} {M₀ : Type u} [mulZero : MulZeroClass.{u} M₀]
    let mul := MulZeroClass.toMul.{u} M₀ mulZero;
    let zero := MulZeroClass.toZero.{u} M₀ mulZero;
    [noZero : NoZeroDivisors.{u} M₀ mul zero]
    let multiply := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ mul);
    let z := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ zero);
    let eq := Eq.{(u + 1)} M₀;
    {a : M₀} {b : M₀}
    let product := multiply a b;
    let factorZero := Or (eq a z) (eq b z); :
    Iff (eq z product) factorZero :=
  Iff.trans (eq z product) (eq product z) factorZero
    (eq_comm.{(u + 1)} M₀ z product) (mul_eq_zero.{u} M₀ mulZero noZero a b)
end_theorem

explicit_theorem
/-- If `α` has no zero divisors, then the product of two elements is nonzero iff both of them
are nonzero. -/
mul_ne_zero_iff.{u} {M₀ : Type u} [mulZero : MulZeroClass.{u} M₀]
    let mul := MulZeroClass.toMul.{u} M₀ mulZero;
    let zero := MulZeroClass.toZero.{u} M₀ mulZero;
    [noZero : NoZeroDivisors.{u} M₀ mul zero]
    let multiply := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ mul);
    let z := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ zero);
    let eq := Eq.{(u + 1)} M₀;
    let ne := Ne.{(u + 1)} M₀;
    {a : M₀} {b : M₀}
    let product := multiply a b;
    let factorZero := Or (eq a z) (eq b z); :
    Iff (ne product z) (And (ne a z) (ne b z)) :=
  Iff.trans (Not (eq product z)) (Not factorZero) (And (ne a z) (ne b z))
    (Iff.not (eq product z) factorZero (mul_eq_zero.{u} M₀ mulZero noZero a b))
    (not_or (eq a z) (eq b z))
end_theorem

explicit_theorem
/-- If `α` has no zero divisors, then for elements `a, b : α`, `a * b` equals zero iff so is
`b * a`. -/
mul_eq_zero_comm.{u} {M₀ : Type u} [mulZero : MulZeroClass.{u} M₀]
    let mul := MulZeroClass.toMul.{u} M₀ mulZero;
    let zero := MulZeroClass.toZero.{u} M₀ mulZero;
    [noZero : NoZeroDivisors.{u} M₀ mul zero]
    let multiply := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ mul);
    let z := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ zero);
    let eq := Eq.{(u + 1)} M₀;
    {a : M₀} {b : M₀}
    let forwardZero := eq (multiply a b) z;
    let reverseZero := eq (multiply b a) z;
    let forwardFactors := Or (eq a z) (eq b z);
    let reverseFactors := Or (eq b z) (eq a z); :
    Iff forwardZero reverseZero :=
  Iff.trans forwardZero forwardFactors reverseZero
    (mul_eq_zero.{u} M₀ mulZero noZero a b)
    (Iff.trans forwardFactors reverseFactors reverseZero (or_comm (eq a z) (eq b z))
      (Iff.symm reverseZero reverseFactors (mul_eq_zero.{u} M₀ mulZero noZero b a)))
end_theorem

explicit_theorem
/-- If `α` has no zero divisors, then for elements `a, b : α`, `a * b` is nonzero iff so is
`b * a`. -/
mul_ne_zero_comm.{u} {M₀ : Type u} [mulZero : MulZeroClass.{u} M₀]
    let mul := MulZeroClass.toMul.{u} M₀ mulZero;
    let zero := MulZeroClass.toZero.{u} M₀ mulZero;
    [noZero : NoZeroDivisors.{u} M₀ mul zero]
    let multiply := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ mul);
    let z := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ zero);
    let eq := Eq.{(u + 1)} M₀;
    let ne := Ne.{(u + 1)} M₀;
    {a : M₀} {b : M₀} :
    Iff (ne (multiply a b) z) (ne (multiply b a) z) :=
  Iff.not (eq (multiply a b) z) (eq (multiply b a) z)
    (mul_eq_zero_comm.{u} M₀ mulZero noZero a b)
end_theorem

explicit_theorem
mul_self_eq_zero.{u} {M₀ : Type u} [mulZero : MulZeroClass.{u} M₀]
    let mul := MulZeroClass.toMul.{u} M₀ mulZero;
    let zero := MulZeroClass.toZero.{u} M₀ mulZero;
    [noZero : NoZeroDivisors.{u} M₀ mul zero]
    let multiply := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ mul);
    let z := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ zero);
    let eq := Eq.{(u + 1)} M₀;
    {a : M₀} :
    Iff (eq (multiply a a) z) (eq a z) :=
  Iff.trans (eq (multiply a a) z) (Or (eq a z) (eq a z)) (eq a z)
    (mul_eq_zero.{u} M₀ mulZero noZero a a) (or_self_iff (eq a z))
end_theorem

explicit_theorem
zero_eq_mul_self.{u} {M₀ : Type u} [mulZero : MulZeroClass.{u} M₀]
    let mul := MulZeroClass.toMul.{u} M₀ mulZero;
    let zero := MulZeroClass.toZero.{u} M₀ mulZero;
    [noZero : NoZeroDivisors.{u} M₀ mul zero]
    let multiply := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ mul);
    let z := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ zero);
    let eq := Eq.{(u + 1)} M₀;
    {a : M₀} :
    Iff (eq z (multiply a a)) (eq a z) :=
  Iff.trans (eq z (multiply a a)) (Or (eq a z) (eq a z)) (eq a z)
    (zero_eq_mul.{u} M₀ mulZero noZero a a) (or_self_iff (eq a z))
end_theorem

explicit_theorem
mul_self_ne_zero.{u} {M₀ : Type u} [mulZero : MulZeroClass.{u} M₀]
    let mul := MulZeroClass.toMul.{u} M₀ mulZero;
    let zero := MulZeroClass.toZero.{u} M₀ mulZero;
    [noZero : NoZeroDivisors.{u} M₀ mul zero]
    let multiply := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ mul);
    let z := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ zero);
    let eq := Eq.{(u + 1)} M₀;
    let ne := Ne.{(u + 1)} M₀;
    {a : M₀} :
    Iff (ne (multiply a a) z) (ne a z) :=
  Iff.not (eq (multiply a a) z) (eq a z) (mul_self_eq_zero.{u} M₀ mulZero noZero a)
end_theorem

explicit_theorem
zero_ne_mul_self.{u} {M₀ : Type u} [mulZero : MulZeroClass.{u} M₀]
    let mul := MulZeroClass.toMul.{u} M₀ mulZero;
    let zero := MulZeroClass.toZero.{u} M₀ mulZero;
    [noZero : NoZeroDivisors.{u} M₀ mul zero]
    let multiply := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ mul);
    let z := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ zero);
    let eq := Eq.{(u + 1)} M₀;
    let ne := Ne.{(u + 1)} M₀;
    {a : M₀} :
    Iff (ne z (multiply a a)) (ne a z) :=
  Iff.not (eq z (multiply a a)) (eq a z) (zero_eq_mul_self.{u} M₀ mulZero noZero a)
end_theorem

explicit_theorem
mul_eq_zero_iff_left.{u} {M₀ : Type u} [mulZero : MulZeroClass.{u} M₀]
    let mul := MulZeroClass.toMul.{u} M₀ mulZero;
    let zero := MulZeroClass.toZero.{u} M₀ mulZero;
    [noZero : NoZeroDivisors.{u} M₀ mul zero]
    let multiply := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ mul);
    let z := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ zero);
    let eq := Eq.{(u + 1)} M₀;
    let ne := Ne.{(u + 1)} M₀;
    {a : M₀} {b : M₀} (ha : ne a z)
    let productZero := eq (multiply a b) z;
    let factorZero := Or (eq a z) (eq b z); :
    Iff productZero (eq b z) :=
  Iff.trans productZero factorZero (eq b z)
    (mul_eq_zero.{u} M₀ mulZero noZero a b) (or_iff_right (eq a z) (eq b z) ha)
end_theorem

explicit_theorem
mul_eq_zero_iff_right.{u} {M₀ : Type u} [mulZero : MulZeroClass.{u} M₀]
    let mul := MulZeroClass.toMul.{u} M₀ mulZero;
    let zero := MulZeroClass.toZero.{u} M₀ mulZero;
    [noZero : NoZeroDivisors.{u} M₀ mul zero]
    let multiply := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ mul);
    let z := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ zero);
    let eq := Eq.{(u + 1)} M₀;
    let ne := Ne.{(u + 1)} M₀;
    {a : M₀} {b : M₀} (hb : ne b z)
    let productZero := eq (multiply a b) z;
    let factorZero := Or (eq a z) (eq b z); :
    Iff productZero (eq a z) :=
  Iff.trans productZero factorZero (eq a z)
    (mul_eq_zero.{u} M₀ mulZero noZero a b) (or_iff_left (eq b z) (eq a z) hb)
end_theorem

explicit_theorem
mul_ne_zero_iff_left.{u} {M₀ : Type u} [mulZero : MulZeroClass.{u} M₀]
    let mul := MulZeroClass.toMul.{u} M₀ mulZero;
    let zero := MulZeroClass.toZero.{u} M₀ mulZero;
    [noZero : NoZeroDivisors.{u} M₀ mul zero]
    let multiply := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ mul);
    let z := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ zero);
    let eq := Eq.{(u + 1)} M₀;
    let ne := Ne.{(u + 1)} M₀;
    {a : M₀} {b : M₀} (ha : ne a z) :
    Iff (ne (multiply a b) z) (ne b z) :=
  Iff.not (eq (multiply a b) z) (eq b z)
    (mul_eq_zero_iff_left.{u} M₀ mulZero noZero a b ha)
end_theorem

explicit_theorem
mul_ne_zero_iff_right.{u} {M₀ : Type u} [mulZero : MulZeroClass.{u} M₀]
    let mul := MulZeroClass.toMul.{u} M₀ mulZero;
    let zero := MulZeroClass.toZero.{u} M₀ mulZero;
    [noZero : NoZeroDivisors.{u} M₀ mul zero]
    let multiply := HMul.hMul.{u, u, u} M₀ M₀ M₀ (instHMul.{u} M₀ mul);
    let z := OfNat.ofNat.{u} M₀ 0 (Zero.toOfNat0.{u} M₀ zero);
    let eq := Eq.{(u + 1)} M₀;
    let ne := Ne.{(u + 1)} M₀;
    {a : M₀} {b : M₀} (hb : ne b z) :
    Iff (ne (multiply a b) z) (ne a z) :=
  Iff.not (eq (multiply a b) z) (eq a z)
    (mul_eq_zero_iff_right.{u} M₀ mulZero noZero a b hb)
end_theorem
