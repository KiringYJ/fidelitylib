/-
Copyright (c) 2018 Patrick Massot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Massot, Johannes Hölzl
-/
module

public import Mathlib.Analysis.Normed.Field.DivisionRing
meta import Mathlib.Lean.Elab.PriorityIndependent.ExplicitTheorems

/-!
# Normed fields

A normed field is a field with a multiplicative norm inducing its metric.
The division ring lemmas, including the discrete case, are in
`Mathlib.Analysis.Normed.Field.DivisionRing`.

The classes `NontriviallyNormedField` and `DenselyNormedField` describe how the norm
takes values above and below one. `AbsoluteValue.toNormedField` equips a field
with the norm coming from a real absolute value.
-/

@[expose] public section

universe u_3

/-- A normed field is a field with a norm satisfying ‖x y‖ = ‖x‖ ‖y‖. -/
class NormedField (α : Type u_3) extends Norm α, Field α, MetricSpace α where
  /-- The distance is induced by the norm. -/
  dist_eq : field_type% (α) [toNorm toField toMetricSpace] .{u_3}
    let ring := CommRing.toRing.{u_3} α (Field.toCommRing.{u_3} α toField);
    let monoid := AddCommMonoid.toAddMonoid.{u_3} α
      (Semiring.toAddCommMonoid.{u_3} α (Ring.toSemiring.{u_3} α ring));
    let add := HAdd.hAdd.{u_3, u_3, u_3} α α α
      (instHAdd.{u_3} α (AddMonoid.toAdd.{u_3} α monoid));
    let neg := Neg.neg.{u_3} α (Ring.toNeg.{u_3} α ring);
    let metric := MetricSpace.toPseudoMetricSpace.{u_3} α toMetricSpace;
    let dist := Dist.dist.{u_3} α (PseudoMetricSpace.toDist.{u_3} α metric);
    ∀ x : α, ∀ y : α, Eq.{1} Real (dist x y) (Norm.norm.{u_3} α toNorm (add (neg x) y))
  end_field
  /-- The norm is multiplicative. -/
  protected norm_mul : field_type% (α) [toNorm toField] .{u_3}
    let ring := CommRing.toRing.{u_3} α (Field.toCommRing.{u_3} α toField);
    let monoid := Semiring.toMonoid.{u_3} α (Ring.toSemiring.{u_3} α ring);
    let mul := HMul.hMul.{u_3, u_3, u_3} α α α
      (instHMul.{u_3} α (Monoid.toMul.{u_3} α monoid));
    let prod := HMul.hMul.{0, 0, 0} Real Real Real (instHMul.{0} Real Real.instMul);
    let norm := Norm.norm.{u_3} α toNorm;
    ∀ a : α, ∀ b : α, Eq.{1} Real (norm (mul a b)) (prod (norm a) (norm b))
  end_field

-- see Note [lower instance priority]
attribute [instance 10] NormedField.toField

/-- A nontrivially normed field is a normed field in which there is an element of norm different
from `0` and `1`. This makes it possible to bring any element arbitrarily close to `0` by
multiplication by the powers of any element, and thus to relate algebra and topology. -/
class NontriviallyNormedField (α : Type u_3) extends NormedField α where
  /-- The norm attains a value exceeding 1. -/
  non_trivial : field_type% (α) [toNormedField] .{u_3}
    let norm := Norm.norm.{u_3} α (NormedField.toNorm.{u_3} α toNormedField);
    let one := OfNat.ofNat.{0} Real 1 (One.toOfNat1.{0} Real Real.instOne);
    Exists.{(u_3 + 1)} α (fun x : α => LT.lt.{0} Real Real.instLT one (norm x))
  end_field

/-- A densely normed field is a normed field for which the image of the norm is dense in `ℝ≥0`,
which means it is also nontrivially normed. However, not all nontrivially normed fields are densely
normed; in particular, the `Padic`s exhibit this fact. -/
class DenselyNormedField (α : Type u_3) extends NormedField α where
  /-- The range of the norm is dense in the collection of nonnegative real numbers. -/
  lt_norm_lt : field_type% (α) [toNormedField] .{u_3}
    let norm := Norm.norm.{u_3} α (NormedField.toNorm.{u_3} α toNormedField);
    let zero := OfNat.ofNat.{0} Real 0 (Zero.toOfNat0.{0} Real Real.instZero);
    let lt := LT.lt.{0} Real Real.instLT;
    ∀ x : Real, ∀ y : Real, (LE.le.{0} Real Real.instLE zero x) → (lt x y) →
      Exists.{(u_3 + 1)} α (fun a : α => And (lt x (norm a)) (lt (norm a) y))
  end_field

explicit_instance computable
/-- A densely normed field is always a nontrivially normed field.
See note [lower instance priority]. -/
(priority := 100) DenselyNormedField.toNontriviallyNormedField.{u_1} {α : Type u_1}
    [_ as denseField : DenselyNormedField.{u_1} α]
    let field := DenselyNormedField.toNormedField.{u_1} α denseField;
    let norm := Norm.norm.{u_1} α (NormedField.toNorm.{u_1} α field);
    let lt := LT.lt.{0} Real Real.instLT;
    let one := OfNat.ofNat.{0} Real 1 (One.toOfNat1.{0} Real Real.instOne);
    let two := OfNat.ofNat.{0} Real 2 (instOfNatAtLeastTwo.{0} Real 2 Real.instNatCast
      (Nat.instAtLeastTwoHAddOfNatOfNeZero 1 (Nat.instNeZeroSucc 0)));
    let addMonoidWithOne := AddGroupWithOne.toAddMonoidWithOne.{0} Real
      (Ring.toAddGroupWithOne.{0} Real Real.instRing);
    let add := AddSemigroup.toAdd.{0} Real (AddMonoid.toAddSemigroup.{0} Real
      (AddMonoidWithOne.toAddMonoid.{0} Real addMonoidWithOne));
    let addLeftMono := IsOrderedAddMonoid.toAddLeftMono.{0} Real Real.instAddCommMonoid
      Real.instPreorder Real.instIsOrderedAddMonoid;
    let addLeftReflectLE := AddGroup.addLeftReflectLE_of_addLeftMono.{0} Real Real.instAddGroup
      (Preorder.toLE.{0} Real (PartialOrder.toPreorder.{0} Real Real.partialOrder)) addLeftMono;
    let addLeftCancel := instIsLeftCancelAddOfAddLeftReflectLE.{0} Real add Real.partialOrder
      addLeftReflectLE;
    let addLeftStrictMono := IsLeftCancelAdd.addLeftStrictMono_of_addLeftMono.{0} Real add
      addLeftCancel Real.partialOrder addLeftMono;
    let oneNeZero := NeZero.one.{0} Real (instMulZeroOneClassOfSemiring.{0} Real Real.semiring)
      Real.instNontrivial;
    let zeroLeOne := zero_le_one.{0} Real Real.instZero Real.instOne Real.instLE
      Real.instZeroLEOneClass;
    let oneLtTwo := one_lt_two.{0} Real addMonoidWithOne Real.partialOrder
      Real.instZeroLEOneClass oneNeZero addLeftStrictMono;
    let aboveOne := fun x : α => lt one (norm x);
    let belowTwo := fun x : α => lt (norm x) two; :
    NontriviallyNormedField.{u_1} α :=
  NontriviallyNormedField.mk.{u_1} α field
    (Exists.imp.{(u_1 + 1)} α (fun x : α => And (aboveOne x) (belowTwo x)) aboveOne
      (fun x : α => fun h : And (aboveOne x) (belowTwo x) => And.left (aboveOne x) (belowTwo x) h)
      (DenselyNormedField.lt_norm_lt.{u_1} α denseField one two zeroLeOne oneLtTwo))
end_theorem

-- see Note [lower instance priority]
explicit_instance computable (priority := 100) NormedField.toNormedDivisionRing.{u_1}
    {α : Type u_1} [_ as normedField : NormedField.{u_1} α]
    let field := NormedField.toField.{u_1} α normedField; :
    NormedDivisionRing.{u_1} α :=
  NormedDivisionRing.mk.{u_1} α (NormedField.toNorm.{u_1} α normedField)
    (Field.toDivisionRing.{u_1} α field) (NormedField.toMetricSpace.{u_1} α normedField)
    (NormedField.dist_eq.{u_1} α normedField) (NormedField.norm_mul.{u_1} α normedField)
end_theorem

-- see Note [lower instance priority]
explicit_instance computable (priority := 100) NormedField.toNormedCommRing.{u_1}
    {α : Type u_1} [_ as normedField : NormedField.{u_1} α]
    let norm := NormedField.toNorm.{u_1} α normedField;
    let normValue := Norm.norm.{u_1} α norm;
    let commRing := Field.toCommRing.{u_1} α (NormedField.toField.{u_1} α normedField);
    let ring := CommRing.toRing.{u_1} α commRing;
    let mul := HMul.hMul.{u_1, u_1, u_1} α α α
      (instHMul.{u_1} α (Monoid.toMul.{u_1} α (Semiring.toMonoid.{u_1} α
        (Ring.toSemiring.{u_1} α ring))));
    let realMul := HMul.hMul.{0, 0, 0} Real Real Real (instHMul.{0} Real Real.instMul); :
    NormedCommRing.{u_1} α :=
  NormedCommRing.mk.{u_1} α
    (NormedRing.mk.{u_1} α norm ring (NormedField.toMetricSpace.{u_1} α normedField)
      (NormedField.dist_eq.{u_1} α normedField)
      (fun a : α => fun b : α =>
        Eq.le.{0} Real Real.instPreorder (normValue (mul a b))
          (realMul (normValue a) (normValue b)) (NormedField.norm_mul.{u_1} α normedField a b)))
    (CommRing.mul_comm.{u_1} α commRing)
end_theorem

namespace NormedField

explicit_theorem
exists_one_lt_norm.{u_1} (α : Type u_1)
    [_ as field : NontriviallyNormedField.{u_1} α] :
    Exists.{(u_1 + 1)} α
      (fun x : α =>
        LT.lt.{0} Real Real.instLT (OfNat.ofNat.{0} Real 1 (One.toOfNat1.{0} Real Real.instOne))
          (Norm.norm.{u_1} α
            (NormedField.toNorm.{u_1} α
              (NontriviallyNormedField.toNormedField.{u_1} α field)) x)) :=
  NontriviallyNormedField.non_trivial.{u_1} α field
end_theorem

explicit_theorem
exists_one_lt_nnnorm.{u_1} (α : Type u_1)
    [_ as field : NontriviallyNormedField.{u_1} α]
    let lt :=
      LT.lt.{0} NNReal
        (Preorder.toLT.{0} NNReal (PartialOrder.toPreorder.{0} NNReal NNReal.instPartialOrder));
    let addGroup :=
      NonUnitalSeminormedRing.toSeminormedAddCommGroup.{u_1} α
        (NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{u_1} α
          (SeminormedCommRing.toNonUnitalSeminormedCommRing.{u_1} α
            (NormedCommRing.toSeminormedCommRing.{u_1} α
              (NormedField.toNormedCommRing.{u_1} α
                (NontriviallyNormedField.toNormedField.{u_1} α field)))));
    let nnnorm :=
      NNNorm.nnnorm.{u_1} α
        (SeminormedAddGroup.toNNNorm.{u_1} α
          (SeminormedAddCommGroup.toSeminormedAddGroup.{u_1} α addGroup)); :
    Exists.{(u_1 + 1)} α
      (fun x : α =>
        lt (OfNat.ofNat.{0} NNReal 1 (One.toOfNat1.{0} NNReal NNReal.instOne)) (nnnorm x)) :=
  NormedField.exists_one_lt_norm.{u_1} α field
end_theorem

explicit_theorem
exists_one_lt_enorm.{u_1} (α : Type u_1)
    [_ as inst : NontriviallyNormedField.{u_1} α]
    let field := NontriviallyNormedField.toNormedField.{u_1} α inst;
    let ring := NormedField.toNormedCommRing.{u_1} α field;
    let lt :=
      LT.lt.{0} NNReal
        (Preorder.toLT.{0} NNReal (PartialOrder.toPreorder.{0} NNReal NNReal.instPartialOrder));
    let lt' :=
      LT.lt.{0} ENNReal
        (Preorder.toLT.{0} ENNReal (PartialOrder.toPreorder.{0} ENNReal ENNReal.instPartialOrder));
    let addGroup :=
      NonUnitalSeminormedRing.toSeminormedAddCommGroup.{u_1} α
        (NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{u_1} α
          (SeminormedCommRing.toNonUnitalSeminormedCommRing.{u_1} α
            (NormedCommRing.toSeminormedCommRing.{u_1} α ring)));
    let nnnorm :=
      NNNorm.nnnorm.{u_1} α
        (SeminormedAddGroup.toNNNorm.{u_1} α
          (SeminormedAddCommGroup.toSeminormedAddGroup.{u_1} α addGroup));
    let enorm :=
      ENorm.enorm.{u_1} α
        (NNNorm.toENorm.{u_1} α
          (SeminormedAddGroup.toNNNorm.{u_1} α
            (SeminormedAddCommGroup.toSeminormedAddGroup.{u_1} α addGroup))); :
    Exists.{(u_1 + 1)} α
      (fun x : α =>
        lt' (OfNat.ofNat.{0} ENNReal 1 (One.toOfNat1.{0} ENNReal ENNReal.instOne)) (enorm x)) :=
  Exists.imp.{(u_1 + 1)} α
    (fun x : α => lt (OfNat.ofNat.{0} NNReal 1 (One.toOfNat1.{0} NNReal NNReal.instOne)) (nnnorm x))
    (fun x : α =>
      lt' (OfNat.ofNat.{0} ENNReal 1 (One.toOfNat1.{0} ENNReal ENNReal.instOne)) (enorm x))
    (fun x : α =>
      Iff.mpr
        (lt' (ENNReal.ofNNReal (OfNat.ofNat.{0} NNReal 1 (One.toOfNat1.{0} NNReal NNReal.instOne)))
          (ENNReal.ofNNReal (nnnorm x)))
        (lt (OfNat.ofNat.{0} NNReal 1 (One.toOfNat1.{0} NNReal NNReal.instOne)) (nnnorm x))
        (ENNReal.coe_lt_coe (OfNat.ofNat.{0} NNReal 1 (One.toOfNat1.{0} NNReal NNReal.instOne))
          (nnnorm x))) (NormedField.exists_one_lt_nnnorm.{u_1} α inst)
end_theorem

explicit_theorem
exists_lt_norm.{u_1} (α : Type u_1)
    [_ as inst : NontriviallyNormedField.{u_1} α]
    (r : Real)
    let lt := LT.lt.{0} Real Real.instLT;
    let monoid := Semiring.toMonoid.{0} Real Real.semiring;
    let normed := NontriviallyNormedField.toNormedField.{u_1} α inst;
    let order := PartialOrder.toPreorder.{0} Real Real.partialOrder;
    let orderLT := Preorder.toLT.{0} Real order;
    let normedRing := NormedField.toNormedCommRing.{u_1} α normed;
    let lt' := LT.lt.{0} Real orderLT;
    let normedDivision := NormedField.toNormedDivisionRing.{u_1} α normed;
    let norm := Norm.norm.{u_1} α (NormedField.toNorm.{u_1} α normed);
    let semifield := Field.toSemifield.{u_1} α (NormedField.toField.{u_1} α normed);
    let pow :=
      HPow.hPow.{0, 0, 0} Real Nat Real
        (instHPow.{0, 0} Real Nat (NPow.toPow.{0} Real (Monoid.toNPow.{0} Real Real.instMonoid)));
    let seminormedCommRing := NormedCommRing.toSeminormedCommRing.{u_1} α normedRing;
    let pow' :=
      HPow.hPow.{0, 0, 0} Real Nat Real
        (instHPow.{0, 0} Real Nat (NPow.toPow.{0} Real (Monoid.toNPow.{0} Real monoid)));
    let semiring := CommSemiring.toSemiring.{u_1} α (Semifield.toCommSemiring.{u_1} α semifield);
    let seminormedRing := SeminormedCommRing.toSeminormedRing.{u_1} α seminormedCommRing;
    let monoid' := Semiring.toMonoid.{u_1} α semiring;
    let norm' := Norm.norm.{u_1} α (SeminormedRing.toNorm.{u_1} α seminormedRing);
    let monoid'' :=
      Semiring.toMonoid.{u_1} α
        (Ring.toSemiring.{u_1} α (SeminormedRing.toRing.{u_1} α seminormedRing));
    let pow'' :=
      HPow.hPow.{u_1, 0, u_1} α Nat α
        (instHPow.{u_1, 0} α Nat (NPow.toPow.{u_1} α (Monoid.toNPow.{u_1} α monoid')));
    let pow''' :=
      HPow.hPow.{u_1, 0, u_1} α Nat α
        (instHPow.{u_1, 0} α Nat (NPow.toPow.{u_1} α (Monoid.toNPow.{u_1} α monoid''))); :
    Exists.{(u_1 + 1)} α (fun x : α => lt r (norm x)) :=
  Exists.casesOn.{(u_1 + 1)} α
    (fun x : α => lt (OfNat.ofNat.{0} Real 1 (One.toOfNat1.{0} Real Real.instOne)) (norm x))
    (fun _x :
      Exists.{(u_1 + 1)} α
        (fun x : α => lt (OfNat.ofNat.{0} Real 1 (One.toOfNat1.{0} Real Real.instOne)) (norm x)) =>
      Exists.{(u_1 + 1)} α (fun x : α => lt r (norm x)))
    (NormedField.exists_one_lt_norm.{u_1} α inst)
    (fun w : α =>
      fun hw : lt (OfNat.ofNat.{0} Real 1 (One.toOfNat1.{0} Real Real.instOne)) (norm w) =>
        Exists.casesOn.{1} Nat (fun n : Nat => lt' r (pow' (norm w) n))
          (fun _x : Exists.{1} Nat (fun n : Nat => lt' r (pow' (norm w) n)) =>
            Exists.{(u_1 + 1)} α (fun x : α => lt r (norm x)))
          (pow_unbounded_of_one_lt.{0} Real Real.semiring Real.partialOrder
            Real.instIsStrictOrderedRing Real.instArchimedean (norm w)
            (AddGroup.existsAddOfLE.{0} Real Real.instAddGroup (Preorder.toLE.{0} Real order)) r hw)
          (fun n : Nat =>
            fun hn : lt' r (pow' (norm w) n) =>
              Exists.intro.{(u_1 + 1)} α (fun x : α => lt r (norm x)) (pow'' w n)
                (Eq.mpr.{0} (lt r (norm' (pow''' w n))) (lt r (pow (norm' w) n))
                  (congrArg.{1, 1} Real Prop (norm' (pow''' w n)) (pow (norm' w) n)
                    (fun s : Real => lt r s)
                    (norm_pow.{u_1} α seminormedRing
                      (NormedDivisionRing.to_normOneClass.{u_1} α normedDivision)
                      (NormedDivisionRing.toNormMulClass.{u_1} α normedDivision) w n)) hn)))
end_theorem

explicit_theorem
exists_lt_nnnorm.{u_1} (α : Type u_1)
    [_ as field : NontriviallyNormedField.{u_1} α]
    (r : NNReal)
    let lt :=
      LT.lt.{0} NNReal
        (Preorder.toLT.{0} NNReal (PartialOrder.toPreorder.{0} NNReal NNReal.instPartialOrder));
    let addGroup :=
      NonUnitalSeminormedRing.toSeminormedAddCommGroup.{u_1} α
        (NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{u_1} α
          (SeminormedCommRing.toNonUnitalSeminormedCommRing.{u_1} α
            (NormedCommRing.toSeminormedCommRing.{u_1} α
              (NormedField.toNormedCommRing.{u_1} α
                (NontriviallyNormedField.toNormedField.{u_1} α field)))));
    let nnnorm :=
      NNNorm.nnnorm.{u_1} α
        (SeminormedAddGroup.toNNNorm.{u_1} α
          (SeminormedAddCommGroup.toSeminormedAddGroup.{u_1} α addGroup)); :
    Exists.{(u_1 + 1)} α (fun x : α => lt r (nnnorm x)) :=
  NormedField.exists_lt_norm.{u_1} α field (NNReal.toReal r)
end_theorem

explicit_theorem
exists_lt_enorm.{u_1} (α : Type u_1)
    [_ as inst : NontriviallyNormedField.{u_1} α]
    {r : ENNReal}
    (hr : Ne.{1} ENNReal r (Top.top.{0} ENNReal ENNReal.instTop))
    let normed := NontriviallyNormedField.toNormedField.{u_1} α inst;
    let order := PartialOrder.toPreorder.{0} NNReal NNReal.instPartialOrder;
    let order' := PartialOrder.toPreorder.{0} ENNReal ENNReal.instPartialOrder;
    let orderLT := Preorder.toLT.{0} NNReal order;
    let orderLT' := Preorder.toLT.{0} ENNReal order';
    let normedRing := NormedField.toNormedCommRing.{u_1} α normed;
    let lt := LT.lt.{0} NNReal orderLT;
    let lt' := LT.lt.{0} ENNReal orderLT';
    let seminormedCommRing := NormedCommRing.toSeminormedCommRing.{u_1} α normedRing;
    let nonUnitalCommRing :=
      SeminormedCommRing.toNonUnitalSeminormedCommRing.{u_1} α seminormedCommRing;
    let seminormedAddCommGroup :=
      NonUnitalSeminormedRing.toSeminormedAddCommGroup.{u_1} α
        (NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{u_1} α nonUnitalCommRing);
    let seminormedAddGroup :=
      SeminormedAddCommGroup.toSeminormedAddGroup.{u_1} α seminormedAddCommGroup;
    let nnnorm := NNNorm.nnnorm.{u_1} α (SeminormedAddGroup.toNNNorm.{u_1} α seminormedAddGroup);
    let enorm :=
      ENorm.enorm.{u_1} α
        (NNNorm.toENorm.{u_1} α (SeminormedAddGroup.toNNNorm.{u_1} α seminormedAddGroup)); :
    Exists.{(u_1 + 1)} α (fun x : α => lt' r (enorm x)) :=
  Eq.mp.{0}
    (Exists.{(u_1 + 1)} α (fun x : α => lt' (ENNReal.ofNNReal (ENNReal.toNNReal r)) (enorm x)))
    (Exists.{(u_1 + 1)} α (fun x : α => lt' r (enorm x)))
    (congrArg.{1, 1} ENNReal Prop (ENNReal.ofNNReal (ENNReal.toNNReal r)) r
      (fun s : ENNReal => Exists.{(u_1 + 1)} α (fun x : α => lt' s (enorm x)))
      (ENNReal.coe_toNNReal r hr))
    (Exists.imp.{(u_1 + 1)} α (fun x : α => lt (ENNReal.toNNReal r) (nnnorm x))
      (fun x : α => lt' (ENNReal.ofNNReal (ENNReal.toNNReal r)) (enorm x))
      (fun x : α =>
        fun hx : lt (ENNReal.toNNReal r) (nnnorm x) =>
          Iff.mpr (lt' (ENNReal.ofNNReal (ENNReal.toNNReal r)) (ENNReal.ofNNReal (nnnorm x)))
            (lt (ENNReal.toNNReal r) (nnnorm x))
            (ENNReal.coe_lt_coe (ENNReal.toNNReal r) (nnnorm x)) hx)
      (NormedField.exists_lt_nnnorm.{u_1} α inst (ENNReal.toNNReal r)))
end_theorem

explicit_theorem
exists_norm_lt.{u_1} (α : Type u_1) [_ as inst : NontriviallyNormedField.{u_1} α] {r : Real}
    let lt := LT.lt.{0} Real Real.instLT;
    let zero := OfNat.ofNat.{0} Real 0 (Zero.toOfNat0.{0} Real Real.instZero);
    (hr : lt zero r)
    let normed := NontriviallyNormedField.toNormedField.{u_1} α inst;
    let norm := Norm.norm.{u_1} α (NormedField.toNorm.{u_1} α normed);
    let group :=
      DivisionRing.toGroupWithZero.{u_1} α
        (Field.toDivisionRing.{u_1} α (NormedField.toField.{u_1} α normed));
    let groupWithZero := GroupWithZero.toMonoidWithZero.{u_1} α group;
    let monoid := MonoidWithZero.toMonoid.{u_1} α groupWithZero;
    let fieldZero :=
      OfNat.ofNat.{u_1} α 0
        (Zero.toOfNat0.{u_1} α
          (MulZeroClass.toZero.{u_1} α
            (MulZeroOneClass.toMulZeroClass.{u_1} α
              (MonoidWithZero.toMulZeroOneClass.{u_1} α groupWithZero))));
    let neZero := fun w : α => Ne.{(u_1 + 1)} α w fieldZero;
    let normedDivision := NormedField.toNormedDivisionRing.{u_1} α normed;
    let normedRing := NormedField.toNormedCommRing.{u_1} α normed;
    let normedAddGroup :=
      NormedAddCommGroup.toNormedAddGroup.{u_1} α
        (NonUnitalNormedRing.toNormedAddCommGroup.{u_1} α
          (NonUnitalNormedCommRing.toNonUnitalNormedRing.{u_1} α
            (NormedCommRing.toNonUnitalNormedCommRing.{u_1} α normedRing)));
    let realGroup := DivisionRing.toGroupWithZero.{0} Real Real.instDivisionRing;
    let realOrder := PartialOrder.toPreorder.{0} Real Real.partialOrder;
    let realMulZero := instMulZeroClassOfSemiring.{0} Real Real.semiring;
    let realMul := MulZeroClass.toMul.{0} Real realMulZero;
    let realZero := MulZeroClass.toZero.{0} Real realMulZero;
    let posReflect :=
      PosMulReflectLE.toPosMulReflectLT.{0} Real realMulZero Real.partialOrder
        (PosMulStrictMono.toPosMulReflectLE.{0} Real realMul realZero Real.linearOrder
          (IsStrictOrderedRing.toPosMulStrictMono.{0} Real Real.semiring Real.partialOrder
            Real.instIsStrictOrderedRing));
    let reflectPos :=
      MulPosReflectLE.toMulPosReflectLT.{0} Real realMulZero Real.partialOrder
        (MulPosStrictMono.toMulPosReflectLE.{0} Real realMul realZero Real.linearOrder
          (IsStrictOrderedRing.toMulPosStrictMono.{0} Real Real.semiring Real.partialOrder
            Real.instIsStrictOrderedRing));
    let realInv := fun s : Real => fun hs : lt zero s =>
      Checked.inv.{0} Real Real.instMonoid s
        (GroupWithZero.isUnit_of_ne_zero.{0} Real realGroup s
          (ne_of_gt.{0} Real realOrder s zero hs));
    let fieldInv := Checked.inv.{u_1} α monoid;
    let small := fun s : Real => And (lt zero s) (lt s r);
    let target := fun x : α => small (norm x);
    let aboveInv := fun w : α => lt (realInv r hr) (norm w); :
    Exists.{(u_1 + 1)} α (fun x : α => And (lt zero (norm x)) (lt (norm x) r)) :=
  Exists.elim.{(u_1 + 1)} α aboveInv (Exists.{(u_1 + 1)} α target)
    (NormedField.exists_lt_norm.{u_1} α inst (realInv r hr))
    (fun w : α => fun hw : aboveInv w =>
      have hw₀ : lt zero (norm w) :=
        LT.lt.trans.{0} Real Real.instPreorder zero (realInv r hr) (norm w)
          (inv_pos_of_pos.{0} Real realGroup Real.partialOrder posReflect r hr) hw;
      have unit : IsUnit.{u_1} α monoid w :=
        GroupWithZero.isUnit_of_ne_zero.{u_1} α group w
          (Iff.mp (lt zero (norm w)) (neZero w)
            (norm_pos_iff.{u_1} α normedAddGroup w) hw₀);
      Exists.intro.{(u_1 + 1)} α target (fieldInv w unit)
        (Eq.mpr.{0} (small (norm (fieldInv w unit))) (small (realInv (norm w) hw₀))
          (congrArg.{1, 1} Real Prop (norm (fieldInv w unit)) (realInv (norm w) hw₀)
            small
            (norm_inv.{u_1} α normedDivision w unit))
          (And.intro (lt zero (realInv (norm w) hw₀)) (lt (realInv (norm w) hw₀) r)
            (inv_pos_of_pos.{0} Real realGroup Real.partialOrder posReflect (norm w) hw₀)
            (Iff.mp (aboveInv w) (lt (realInv (norm w) hw₀) r)
              (inv_lt_comm₀.{0} Real realGroup Real.partialOrder posReflect reflectPos
                r (norm w) hr hw₀) hw))))
end_theorem

explicit_theorem
exists_nnnorm_lt.{u_1} (α : Type u_1)
    [_ as inst : NontriviallyNormedField.{u_1} α]
    {r : NNReal}
    let zero := OfNat.ofNat.{0} NNReal 0 (Zero.toOfNat0.{0} NNReal NNReal.instZero);
    let lt :=
      LT.lt.{0} NNReal
        (Preorder.toLT.{0} NNReal (PartialOrder.toPreorder.{0} NNReal NNReal.instPartialOrder));
    (hr : lt zero r)
    let field := NontriviallyNormedField.toNormedField.{u_1} α inst;
    let ring := NormedField.toNormedCommRing.{u_1} α field;
    let addGroup :=
      NonUnitalSeminormedRing.toSeminormedAddCommGroup.{u_1} α
        (NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{u_1} α
          (SeminormedCommRing.toNonUnitalSeminormedCommRing.{u_1} α
            (NormedCommRing.toSeminormedCommRing.{u_1} α ring)));
    let nnnorm :=
      NNNorm.nnnorm.{u_1} α
        (SeminormedAddGroup.toNNNorm.{u_1} α
          (SeminormedAddCommGroup.toSeminormedAddGroup.{u_1} α addGroup)); :
    Exists.{(u_1 + 1)} α (fun x : α => And (lt zero (nnnorm x)) (lt (nnnorm x) r)) :=
  NormedField.exists_norm_lt.{u_1} α inst
    (Subtype.val.{1} Real
      (fun r' : Real =>
        LE.le.{0} Real Real.instLE (OfNat.ofNat.{0} Real 0 (Zero.toOfNat0.{0} Real Real.instZero))
          r') r) hr
end_theorem

explicit_theorem
/-- TODO: merge with `_root_.exists_enorm_lt`. -/
exists_enorm_lt.{u_1} (α : Type u_1)
    [_ as inst : NontriviallyNormedField.{u_1} α]
    {r : ENNReal}
    let order := PartialOrder.toPreorder.{0} ENNReal ENNReal.instPartialOrder;
    let literal := OfNat.ofNat.{0} ENNReal 0 (Zero.toOfNat0.{0} ENNReal ENNReal.instZero);
    let orderLT := Preorder.toLT.{0} ENNReal order;
    let lt := LT.lt.{0} ENNReal orderLT;
    (hr : lt literal r)
    let normed := NontriviallyNormedField.toNormedField.{u_1} α inst;
    let order' := PartialOrder.toPreorder.{0} NNReal NNReal.instPartialOrder;
    let literal' := OfNat.ofNat.{0} NNReal 0 (Zero.toOfNat0.{0} NNReal NNReal.instZero);
    let orderLT' := Preorder.toLT.{0} NNReal order';
    let normedRing := NormedField.toNormedCommRing.{u_1} α normed;
    let lt' := LT.lt.{0} NNReal orderLT';
    let seminormedCommRing := NormedCommRing.toSeminormedCommRing.{u_1} α normedRing;
    let nonUnitalCommRing :=
      SeminormedCommRing.toNonUnitalSeminormedCommRing.{u_1} α seminormedCommRing;
    let seminormedAddCommGroup :=
      NonUnitalSeminormedRing.toSeminormedAddCommGroup.{u_1} α
        (NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{u_1} α nonUnitalCommRing);
    let seminormedAddGroup :=
      SeminormedAddCommGroup.toSeminormedAddGroup.{u_1} α seminormedAddCommGroup;
    let nnnorm := NNNorm.nnnorm.{u_1} α (SeminormedAddGroup.toNNNorm.{u_1} α seminormedAddGroup);
    let enorm :=
      ENorm.enorm.{u_1} α
        (NNNorm.toENorm.{u_1} α (SeminormedAddGroup.toNNNorm.{u_1} α seminormedAddGroup)); :
    Exists.{(u_1 + 1)} α (fun x : α => And (lt literal (enorm x)) (lt (enorm x) r)) :=
  ENNReal.recTopCoe.{0}
    (fun r' : ENNReal =>
      (lt literal r') →
        Exists.{(u_1 + 1)} α (fun x : α => And (lt literal (enorm x)) (lt (enorm x) r')))
    (fun _x : lt literal (Top.top.{0} ENNReal ENNReal.instTop) =>
      Exists.imp.{(u_1 + 1)} α
        (fun x : α =>
          lt (OfNat.ofNat.{0} ENNReal 1 (One.toOfNat1.{0} ENNReal ENNReal.instOne)) (enorm x))
        (fun x : α =>
          And (lt literal (enorm x)) (lt (enorm x) (Top.top.{0} ENNReal ENNReal.instTop)))
        (fun x : α =>
          fun hx :
            lt (OfNat.ofNat.{0} ENNReal 1 (One.toOfNat1.{0} ENNReal ENNReal.instOne)) (enorm x) =>
            And.intro (lt literal (enorm x)) (lt (enorm x) (Top.top.{0} ENNReal ENNReal.instTop))
              (LE.le.trans_lt.{0} ENNReal order literal
                (OfNat.ofNat.{0} ENNReal 1 (One.toOfNat1.{0} ENNReal ENNReal.instOne)) (enorm x)
                (zero_le_one.{0} ENNReal ENNReal.instZero ENNReal.instOne
                  (Preorder.toLE.{0} ENNReal order)
                  (IsOrderedRing.toZeroLEOneClass.{0} ENNReal
                    (CommSemiring.toSemiring.{0} ENNReal ENNReal.instCommSemiring)
                    ENNReal.instPartialOrder ENNReal.instIsOrderedRing)) hx)
              (ENNReal.coe_lt_top (nnnorm x))) (NormedField.exists_one_lt_enorm.{u_1} α inst))
    (fun r' : NNReal =>
      fun hr' : lt literal (ENNReal.ofNNReal r') =>
        Exists.imp.{(u_1 + 1)} α (fun x : α => And (lt' literal' (nnnorm x)) (lt' (nnnorm x) r'))
          (fun x : α => And (lt literal (enorm x)) (lt (enorm x) (ENNReal.ofNNReal r')))
          (fun x : α =>
            And.imp (lt' literal' (nnnorm x)) (lt literal (enorm x)) (lt' (nnnorm x) r')
              (lt (enorm x) (ENNReal.ofNNReal r'))
              (Iff.mpr (lt literal (ENNReal.ofNNReal (nnnorm x))) (lt' literal' (nnnorm x))
                (ENNReal.coe_pos (nnnorm x)))
              (Iff.mpr (lt (ENNReal.ofNNReal (nnnorm x)) (ENNReal.ofNNReal r')) (lt' (nnnorm x) r')
                (ENNReal.coe_lt_coe (nnnorm x) r')))
          (NormedField.exists_nnnorm_lt.{u_1} α inst r'
            (Iff.mp (lt literal (ENNReal.ofNNReal r')) (lt' literal' r') (ENNReal.coe_pos r') hr')))
    r hr
end_theorem

explicit_theorem
exists_norm_lt_one.{u_1} (α : Type u_1)
    [_ as inst : NontriviallyNormedField.{u_1} α]
    let lt := LT.lt.{0} Real Real.instLT;
    let field := NontriviallyNormedField.toNormedField.{u_1} α inst;
    let norm := Norm.norm.{u_1} α (NormedField.toNorm.{u_1} α field); :
    Exists.{(u_1 + 1)} α
      (fun x : α =>
        And (lt (OfNat.ofNat.{0} Real 0 (Zero.toOfNat0.{0} Real Real.instZero)) (norm x))
          (lt (norm x) (OfNat.ofNat.{0} Real 1 (One.toOfNat1.{0} Real Real.instOne)))) :=
  NormedField.exists_norm_lt.{u_1} α inst
    (OfNat.ofNat.{0} Real 1 (One.toOfNat1.{0} Real Real.instOne))
    (one_pos.{0} Real Real.instZero Real.instOne Real.partialOrder Real.instZeroLEOneClass
      (NeZero.one.{0} Real (instMulZeroOneClassOfSemiring.{0} Real Real.semiring)
        Real.instNontrivial))
end_theorem

explicit_theorem
exists_nnnorm_lt_one.{u_1} (α : Type u_1)
    [_ as inst : NontriviallyNormedField.{u_1} α]
    let field := NontriviallyNormedField.toNormedField.{u_1} α inst;
    let ring := NormedField.toNormedCommRing.{u_1} α field;
    let lt :=
      LT.lt.{0} NNReal
        (Preorder.toLT.{0} NNReal (PartialOrder.toPreorder.{0} NNReal NNReal.instPartialOrder));
    let addGroup :=
      NonUnitalSeminormedRing.toSeminormedAddCommGroup.{u_1} α
        (NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{u_1} α
          (SeminormedCommRing.toNonUnitalSeminormedCommRing.{u_1} α
            (NormedCommRing.toSeminormedCommRing.{u_1} α ring)));
    let nnnorm :=
      NNNorm.nnnorm.{u_1} α
        (SeminormedAddGroup.toNNNorm.{u_1} α
          (SeminormedAddCommGroup.toSeminormedAddGroup.{u_1} α addGroup)); :
    Exists.{(u_1 + 1)} α
      (fun x : α =>
        And (lt (OfNat.ofNat.{0} NNReal 0 (Zero.toOfNat0.{0} NNReal NNReal.instZero)) (nnnorm x))
          (lt (nnnorm x) (OfNat.ofNat.{0} NNReal 1 (One.toOfNat1.{0} NNReal NNReal.instOne)))) :=
  NormedField.exists_norm_lt_one.{u_1} α inst
end_theorem

explicit_theorem
exists_enorm_lt_one.{u_1} (α : Type u_1)
    [_ as inst : NontriviallyNormedField.{u_1} α]
    let field := NontriviallyNormedField.toNormedField.{u_1} α inst;
    let ring := NormedField.toNormedCommRing.{u_1} α field;
    let targetOps :=
      instMulZeroOneClassOfSemiring.{0} ENNReal
        (CommSemiring.toSemiring.{0} ENNReal ENNReal.instCommSemiring);
    let lt :=
      LT.lt.{0} ENNReal
        (Preorder.toLT.{0} ENNReal (PartialOrder.toPreorder.{0} ENNReal ENNReal.instPartialOrder));
    let addGroup :=
      NonUnitalSeminormedRing.toSeminormedAddCommGroup.{u_1} α
        (NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{u_1} α
          (SeminormedCommRing.toNonUnitalSeminormedCommRing.{u_1} α
            (NormedCommRing.toSeminormedCommRing.{u_1} α ring)));
    let enorm :=
      ENorm.enorm.{u_1} α
        (NNNorm.toENorm.{u_1} α
          (SeminormedAddGroup.toNNNorm.{u_1} α
            (SeminormedAddCommGroup.toSeminormedAddGroup.{u_1} α addGroup))); :
    Exists.{(u_1 + 1)} α
      (fun x : α =>
        And (lt (OfNat.ofNat.{0} ENNReal 0 (Zero.toOfNat0.{0} ENNReal ENNReal.instZero)) (enorm x))
          (lt (enorm x) (OfNat.ofNat.{0} ENNReal 1 (One.toOfNat1.{0} ENNReal ENNReal.instOne)))) :=
  NormedField.exists_enorm_lt.{u_1} α inst
    (OfNat.ofNat.{0} ENNReal 1 (One.toOfNat1.{0} ENNReal ENNReal.instOne))
    (one_pos.{0} ENNReal ENNReal.instZero ENNReal.instOne ENNReal.instPartialOrder
      (IsOrderedRing.toZeroLEOneClass.{0} ENNReal
        (CommSemiring.toSemiring.{0} ENNReal ENNReal.instCommSemiring) ENNReal.instPartialOrder
        ENNReal.instIsOrderedRing) (NeZero.one.{0} ENNReal targetOps ENNReal.instNontrivial))
end_theorem

explicit_instance
nhdsNE_neBot.{u_1} {α : Type u_1}
    [_ as inst : NontriviallyNormedField.{u_1} α]
    (x : α)
    let eq := Eq.{(u_1 + 1)} α;
    let neBot := Filter.NeBot.{u_1} α;
    let gt := GT.gt.{0} Real Real.instLT;
    let lt := LT.lt.{0} Real Real.instLT;
    let normed := NontriviallyNormedField.toNormedField.{u_1} α inst;
    let compl := Compl.compl.{u_1} (Set.{u_1} α) (Set.instCompl.{u_1} α);
    let literal := OfNat.ofNat.{0} Real 0 (Zero.toOfNat0.{0} Real Real.instZero);
    let mem := Membership.mem.{u_1, u_1} α (Set.{u_1} α) (Set.instMembership.{u_1} α);
    let singleton := Singleton.singleton.{u_1, u_1} α (Set.{u_1} α) (Set.instSingletonSet.{u_1} α);
    let field := NormedField.toField.{u_1} α normed;
    let normedRing := NormedField.toNormedCommRing.{u_1} α normed;
    let norm := Norm.norm.{u_1} α (NormedField.toNorm.{u_1} α normed);
    let semifield := Field.toSemifield.{u_1} α field;
    let division := Field.toDivisionRing.{u_1} α field;
    let seminormedCommRing := NormedCommRing.toSeminormedCommRing.{u_1} α normedRing;
    let ring := DivisionRing.toRing.{u_1} α division;
    let semiring := CommSemiring.toSemiring.{u_1} α (Semifield.toCommSemiring.{u_1} α semifield);
    let seminormedRing := SeminormedCommRing.toSeminormedRing.{u_1} α seminormedCommRing;
    let nonUnitalCommRing :=
      SeminormedCommRing.toNonUnitalSeminormedCommRing.{u_1} α seminormedCommRing;
    let metric := SeminormedRing.toPseudoMetricSpace.{u_1} α seminormedRing;
    let normedAddCommGroup :=
      NonUnitalNormedRing.toNormedAddCommGroup.{u_1} α
        (NonUnitalNormedCommRing.toNonUnitalNormedRing.{u_1} α
          (NormedCommRing.toNonUnitalNormedCommRing.{u_1} α normedRing));
    let dist := Dist.dist.{u_1} α (PseudoMetricSpace.toDist.{u_1} α metric);
    let add :=
      HAdd.hAdd.{u_1, u_1, u_1} α α α
        (instHAdd.{u_1} α (Distrib.toAdd.{u_1} α (instDistribOfSemiring.{u_1} α semiring)));
    let normedAddGroup := NormedAddCommGroup.toNormedAddGroup.{u_1} α normedAddCommGroup;
    let topology :=
      UniformSpace.toTopologicalSpace.{u_1} α (PseudoMetricSpace.toUniformSpace.{u_1} α metric);
    let seminormedAddCommGroup :=
      NonUnitalSeminormedRing.toSeminormedAddCommGroup.{u_1} α
        (NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{u_1} α nonUnitalCommRing);
    let nhdsIn := nhdsWithin.{u_1} α topology x;
    let norm' := Norm.norm.{u_1} α (NormedAddGroup.toNorm.{u_1} α normedAddGroup);
    let metric' := SeminormedAddCommGroup.toPseudoMetricSpace.{u_1} α seminormedAddCommGroup;
    let norm'' := Norm.norm.{u_1} α (SeminormedAddCommGroup.toNorm.{u_1} α seminormedAddCommGroup);
    let dist' := Dist.dist.{u_1} α (PseudoMetricSpace.toDist.{u_1} α metric');
    let sub :=
      HSub.hSub.{u_1, u_1, u_1} α α α
        (instHSub.{u_1} α
          (SubNegMonoid.toSub.{u_1} α
            (AddGroup.toSubNegMonoid.{u_1} α
              (AddCommGroup.toAddGroup.{u_1} α
                (SeminormedAddCommGroup.toAddCommGroup.{u_1} α seminormedAddCommGroup)))));
    let literal' :=
      OfNat.ofNat.{u_1} α 0
        (Zero.toOfNat0.{u_1} α
          (NegZeroClass.toZero.{u_1} α
            (SubNegZeroMonoid.toNegZeroClass.{u_1} α
              (SubtractionMonoid.toSubNegZeroMonoid.{u_1} α
                (AddGroup.toSubtractionMonoid.{u_1} α
                  (NormedAddGroup.toAddGroup.{u_1} α normedAddGroup))))));
    let literal'' :=
      OfNat.ofNat.{u_1} α 0
        (Zero.toOfNat0.{u_1} α
          (AddZero.toZero.{u_1} α
            (AddZeroClass.toAddZero.{u_1} α
              (AddMonoid.toAddZeroClass.{u_1} α
                (SubNegMonoid.toAddMonoid.{u_1} α
                  (SubNegZeroMonoid.toSubNegMonoid.{u_1} α
                    (SubtractionMonoid.toSubNegZeroMonoid.{u_1} α
                      (AddGroup.toSubtractionMonoid.{u_1} α
                        (NormedAddGroup.toAddGroup.{u_1} α normedAddGroup)))))))));
    let add' :=
      HAdd.hAdd.{u_1, u_1, u_1} α α α
        (instHAdd.{u_1} α
          (AddZero.toAdd.{u_1} α
            (AddZeroClass.toAddZero.{u_1} α
              (AddMonoid.toAddZeroClass.{u_1} α
                (SubNegMonoid.toAddMonoid.{u_1} α
                  (SubNegZeroMonoid.toSubNegMonoid.{u_1} α
                    (SubtractionMonoid.toSubNegZeroMonoid.{u_1} α
                      (AddGroup.toSubtractionMonoid.{u_1} α
                        (NormedAddGroup.toAddGroup.{u_1} α normedAddGroup))))))))); :
    neBot (nhdsIn (compl (singleton x))) :=
  Iff.mp (mem (closure.{u_1} α topology (compl (singleton x))) x)
    (neBot (nhdsIn (compl (singleton x))))
    (mem_closure_iff_nhdsWithin_neBot.{u_1} α topology x (compl (singleton x)))
    (Iff.mpr (mem (closure.{u_1} α topology (compl (singleton x))) x)
      (∀ ε : Real,
        (gt ε literal) →
          Exists.{(u_1 + 1)} α (fun b : α => And (mem (compl (singleton x)) b) (lt (dist x b) ε)))
      (Metric.mem_closure_iff.{u_1} α metric (compl (singleton x)) x)
      (fun ε : Real =>
        fun ε0 : gt ε literal =>
          Exists.elim.{(u_1 + 1)} α (fun x' : α => And (lt literal (norm x')) (lt (norm x') ε))
            (Exists.{(u_1 + 1)} α (fun b : α => And (mem (compl (singleton x)) b) (lt
              (dist x b) ε)))
            (NormedField.exists_norm_lt.{u_1} α inst ε ε0)
            (fun b : α =>
              fun hb : And (lt literal (norm b)) (lt (norm b) ε) =>
                Exists.intro.{(u_1 + 1)} α
                  (fun b' : α => And (mem (compl (singleton x)) b') (lt (dist x b') ε)) (add x b)
                  (And.intro (mem (compl (singleton x)) (add x b)) (lt (dist x (add x b)) ε)
                    (fun heq : mem (singleton x) (add x b) =>
                      Iff.mp (lt literal (norm' b)) (Ne.{(u_1 + 1)} α b literal')
                        (norm_pos_iff.{u_1} α normedAddGroup b)
                        (And.left (lt literal (norm b)) (lt (norm b) ε) hb)
                        (Iff.mp (eq (add' x b) x) (eq b literal'')
                          (add_eq_left.{u_1} α
                            (SubNegMonoid.toAddMonoid.{u_1} α
                              (SubNegZeroMonoid.toSubNegMonoid.{u_1} α
                                (SubtractionMonoid.toSubNegZeroMonoid.{u_1} α
                                  (AddGroup.toSubtractionMonoid.{u_1} α
                                    (NormedAddGroup.toAddGroup.{u_1} α normedAddGroup)))))
                            (AddLeftCancelSemigroup.toIsLeftCancelAdd.{u_1} α
                              (AddLeftCancelMonoid.toAddLeftCancelSemigroup.{u_1} α
                                (AddCancelCommMonoid.toAddLeftCancelMonoid.{u_1} α
                                  (AddCommGroup.toAddCancelCommMonoid.{u_1} α
                                    (Ring.toAddCommGroup.{u_1} α ring))))) x b)
                          (Iff.mp (mem (singleton x) (add' x b)) (eq (add' x b) x)
                            (Set.mem_singleton_iff.{u_1} α (add' x b) x) heq)))
                    (Eq.mpr.{0} (lt (dist x (add x b)) ε) (lt (norm'' b) ε)
                      (congrArg.{1, 1} Real Prop (dist x (add x b)) (norm'' b)
                        (fun d : Real => lt d ε)
                        (Eq.trans.{1} Real (dist x (add x b)) (dist (add x b) x) (norm'' b)
                          (dist_comm.{u_1} α metric x (add x b))
                          (Eq.trans.{1} Real (dist' (add x b) x) (norm'' (sub (add x b) x))
                            (norm'' b) (dist_eq_norm.{u_1} α seminormedAddCommGroup (add x b) x)
                            (congrArg.{(u_1 + 1), 1} α Real (sub (add x b) x) b norm''
                              (add_sub_cancel_left.{u_1} α
                                (Ring.toAddCommGroup.{u_1} α ring) x b)))))
                      (And.right (lt literal (norm b)) (lt (norm b) ε) hb))))))
end_theorem

explicit_instance
nhdsWithin_isUnit_neBot.{u_1} {α : Type u_1}
    [_ as inst : NontriviallyNormedField.{u_1} α]
    let eq := Eq.{(u_1 + 1)} α;
    let normed := NontriviallyNormedField.toNormedField.{u_1} α inst;
    let compl := Compl.compl.{u_1} (Set.{u_1} α) (Set.instCompl.{u_1} α);
    let mem := Membership.mem.{u_1, u_1} α (Set.{u_1} α) (Set.instMembership.{u_1} α);
    let singleton := Singleton.singleton.{u_1, u_1} α (Set.{u_1} α) (Set.instSingletonSet.{u_1} α);
    let field := NormedField.toField.{u_1} α normed;
    let normedRing := NormedField.toNormedCommRing.{u_1} α normed;
    let semifield := Field.toSemifield.{u_1} α field;
    let division := Field.toDivisionRing.{u_1} α field;
    let seminormedCommRing := NormedCommRing.toSeminormedCommRing.{u_1} α normedRing;
    let group := DivisionRing.toGroupWithZero.{u_1} α division;
    let semiring := CommSemiring.toSemiring.{u_1} α (Semifield.toCommSemiring.{u_1} α semifield);
    let seminormedRing := SeminormedCommRing.toSeminormedRing.{u_1} α seminormedCommRing;
    let monoidWithZero := GroupWithZero.toMonoidWithZero.{u_1} α group;
    let monoid := Semiring.toMonoid.{u_1} α semiring;
    let isUnit := IsUnit.{u_1} α monoid;
    let monoid' := MonoidWithZero.toMonoid.{u_1} α monoidWithZero;
    let metric := SeminormedRing.toPseudoMetricSpace.{u_1} α seminormedRing;
    let isUnit' := IsUnit.{u_1} α monoid';
    let literal :=
      OfNat.ofNat.{u_1} α 0
        (Zero.toOfNat0.{u_1} α
          (MulZeroClass.toZero.{u_1} α (instMulZeroClassOfSemiring.{u_1} α semiring)));
    let topology :=
      UniformSpace.toTopologicalSpace.{u_1} α (PseudoMetricSpace.toUniformSpace.{u_1} α metric);
    let literal' :=
      OfNat.ofNat.{u_1} α 0
        (Zero.toOfNat0.{u_1} α
          (MulZeroClass.toZero.{u_1} α
            (MulZeroOneClass.toMulZeroClass.{u_1} α
              (MonoidWithZero.toMulZeroOneClass.{u_1} α monoidWithZero))));
    let nhdsIn := nhdsWithin.{u_1} α topology literal; :
    Filter.NeBot.{u_1} α (nhdsIn (Set.ofPred.{u_1} α (fun x : α => isUnit x))) :=
  Filter.NeBot.mono.{u_1} α (nhdsIn (compl (singleton literal)))
    (nhdsIn (Set.ofPred.{u_1} α (fun x : α => isUnit x)))
    (NormedField.nhdsNE_neBot.{u_1} α inst literal)
    (nhdsWithin_mono.{u_1} α topology literal (compl (singleton literal))
      (Set.ofPred.{u_1} α (fun x : α => isUnit x))
      (fun x : α =>
        fun hx : mem (compl (singleton literal)) x =>
          Iff.mpr (isUnit' x) (Ne.{(u_1 + 1)} α x literal') (isUnit_iff_ne_zero.{u_1} α group x)
            (fun h : eq x literal' =>
              hx
                (Iff.mpr (mem (singleton literal) x) (eq x literal)
                  (Set.mem_singleton_iff.{u_1} α x literal) h))))
end_theorem

explicit_theorem
exists_lt_norm_lt.{u_1} (α : Type u_1)
    [_ as field : DenselyNormedField.{u_1} α]
    {r₁ : Real} {r₂ : Real}
    (h₀ :
      LE.le.{0} Real Real.instLE (OfNat.ofNat.{0} Real 0 (Zero.toOfNat0.{0} Real Real.instZero)) r₁)
    let lt := LT.lt.{0} Real Real.instLT;
    (h : lt r₁ r₂)
    let norm :=
      Norm.norm.{u_1} α
        (NormedField.toNorm.{u_1} α (DenselyNormedField.toNormedField.{u_1} α field)); :
    Exists.{(u_1 + 1)} α (fun x : α => And (lt r₁ (norm x)) (lt (norm x) r₂)) :=
  DenselyNormedField.lt_norm_lt.{u_1} α field r₁ r₂ h₀ h
end_theorem

explicit_theorem
exists_lt_nnnorm_lt.{u_1} (α : Type u_1)
    [_ as inst : DenselyNormedField.{u_1} α]
    {r₁ : NNReal}
    {r₂ : NNReal}
    let order := PartialOrder.toPreorder.{0} NNReal NNReal.instPartialOrder;
    let orderLT := Preorder.toLT.{0} NNReal order;
    let lt := LT.lt.{0} NNReal orderLT;
    (h : lt r₁ r₂)
    let le := LE.le.{0} Real Real.instLE;
    let normed := DenselyNormedField.toNormedField.{u_1} α inst;
    let literal := OfNat.ofNat.{0} Real 0 (Zero.toOfNat0.{0} Real Real.instZero);
    let normedRing := NormedField.toNormedCommRing.{u_1} α normed;
    let seminormedCommRing := NormedCommRing.toSeminormedCommRing.{u_1} α normedRing;
    let nonUnitalCommRing :=
      SeminormedCommRing.toNonUnitalSeminormedCommRing.{u_1} α seminormedCommRing;
    let seminormedAddCommGroup :=
      NonUnitalSeminormedRing.toSeminormedAddCommGroup.{u_1} α
        (NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{u_1} α nonUnitalCommRing);
    let seminormedAddGroup :=
      SeminormedAddCommGroup.toSeminormedAddGroup.{u_1} α seminormedAddCommGroup;
    let nnnorm := NNNorm.nnnorm.{u_1} α (SeminormedAddGroup.toNNNorm.{u_1} α seminormedAddGroup); :
    Exists.{(u_1 + 1)} α (fun x : α => And (lt r₁ (nnnorm x)) (lt (nnnorm x) r₂)) :=
  NormedField.exists_lt_norm_lt.{u_1} α inst
    (Subtype.val.{1} Real (fun r : Real => le literal r) r₁)
    (Subtype.val.{1} Real (fun r : Real => le literal r) r₂)
    (Subtype.prop.{1} Real (fun r : Real => le literal r) r₁) h
end_theorem

explicit_instance
denselyOrdered_range_norm.{u_1} (α : Type u_1)
    [_ as inst : DenselyNormedField.{u_1} α]
    let lt := LT.lt.{0} Real Real.instLT;
    let le := LE.le.{0} Real Real.instLE;
    let normed := DenselyNormedField.toNormedField.{u_1} α inst;
    let literal := OfNat.ofNat.{0} Real 0 (Zero.toOfNat0.{0} Real Real.instZero);
    let mem := Membership.mem.{0, 0} Real (Set.{0} Real) (Set.instMembership.{0} Real);
    let normedRing := NormedField.toNormedCommRing.{u_1} α normed;
    let norm := Norm.norm.{u_1} α (NormedField.toNorm.{u_1} α normed);
    let range := Set.range.{0, (u_1 + 1)} Real α norm;
    let seminormedCommRing := NormedCommRing.toSeminormedCommRing.{u_1} α normedRing;
    let rangeType := Set.Elem.{0} Real range;
    let nonUnitalCommRing :=
      SeminormedCommRing.toNonUnitalSeminormedCommRing.{u_1} α seminormedCommRing;
    let rangeLT := Subtype.instLT.{0} Real Real.instLT (fun x : Real => mem range x);
    let seminormedAddCommGroup :=
      NonUnitalSeminormedRing.toSeminormedAddCommGroup.{u_1} α
        (NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{u_1} α nonUnitalCommRing);
    let seminormedAddGroup :=
      SeminormedAddCommGroup.toSeminormedAddGroup.{u_1} α seminormedAddCommGroup;
    let lt' := LT.lt.{0} rangeType rangeLT;
    let norm' := Norm.norm.{u_1} α (SeminormedAddGroup.toNorm.{u_1} α seminormedAddGroup);
    let range' := Set.range.{0, (u_1 + 1)} Real α norm'; :
    DenselyOrdered.{0} rangeType rangeLT :=
  DenselyOrdered.mk.{0} rangeType rangeLT
    (fun a : rangeType =>
      fun b : rangeType =>
        fun hxy : lt' a b =>
          Exists.elim.{(u_1 + 1)} α
            (fun x : α =>
              And (lt (Subtype.val.{1} Real (fun x' : Real => mem range x') a) (norm x))
                (lt (norm x) (Subtype.val.{1} Real (fun x' : Real => mem range x') b)))
            (Exists.{1} rangeType (fun a' : rangeType => And (lt' a a') (lt' a' b)))
            (NormedField.exists_lt_norm_lt.{u_1} α inst
              (Subtype.val.{1} Real (fun x : Real => mem range x) a)
              (Subtype.val.{1} Real (fun x : Real => mem range x) b)
              (Iff.mpr (∀ a' : Real, (mem range' a') → le literal a')
                (∀ i : α, le literal (norm' i))
                (Set.forall_mem_range.{0, (u_1 + 1)} Real α norm' (fun y : Real => le literal y))
                (fun x : α => norm_nonneg.{u_1} α seminormedAddGroup x)
                (Subtype.val.{1} Real (fun x : Real => mem range x) a)
                (Subtype.property.{1} Real (fun x : Real => mem range x) a)) hxy)
            (fun z : α =>
              fun hz :
                And (lt (Subtype.val.{1} Real (fun x : Real => mem range x) a) (norm z))
                  (lt (norm z) (Subtype.val.{1} Real (fun x : Real => mem range x) b)) =>
                Exists.intro.{1} rangeType (fun a' : rangeType => And (lt' a a') (lt' a' b))
                  (Subtype.mk.{1} Real (fun x : Real => mem range x) (norm z)
                    (Set.mem_range_self.{0, (u_1 + 1)} Real α norm z)) hz))
end_theorem

explicit_instance
denselyOrdered_range_nnnorm.{u_1} (α : Type u_1)
    [_ as inst : DenselyNormedField.{u_1} α]
    let normed := DenselyNormedField.toNormedField.{u_1} α inst;
    let order := PartialOrder.toPreorder.{0} NNReal NNReal.instPartialOrder;
    let mem := Membership.mem.{0, 0} NNReal (Set.{0} NNReal) (Set.instMembership.{0} NNReal);
    let normedRing := NormedField.toNormedCommRing.{u_1} α normed;
    let orderLT := Preorder.toLT.{0} NNReal order;
    let lt := LT.lt.{0} NNReal orderLT;
    let seminormedCommRing := NormedCommRing.toSeminormedCommRing.{u_1} α normedRing;
    let nonUnitalCommRing :=
      SeminormedCommRing.toNonUnitalSeminormedCommRing.{u_1} α seminormedCommRing;
    let seminormedAddCommGroup :=
      NonUnitalSeminormedRing.toSeminormedAddCommGroup.{u_1} α
        (NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{u_1} α nonUnitalCommRing);
    let seminormedAddGroup :=
      SeminormedAddCommGroup.toSeminormedAddGroup.{u_1} α seminormedAddCommGroup;
    let nnnorm := NNNorm.nnnorm.{u_1} α (SeminormedAddGroup.toNNNorm.{u_1} α seminormedAddGroup);
    let range := Set.range.{0, (u_1 + 1)} NNReal α nnnorm;
    let rangeType := Set.Elem.{0} NNReal range;
    let rangeLT := Subtype.instLT.{0} NNReal orderLT (fun x : NNReal => mem range x);
    let lt' := LT.lt.{0} rangeType rangeLT; :
    DenselyOrdered.{0} rangeType rangeLT :=
  DenselyOrdered.mk.{0} rangeType rangeLT
    (fun a : rangeType =>
      fun b : rangeType =>
        fun hxy : lt' a b =>
          Exists.elim.{(u_1 + 1)} α
            (fun x : α =>
              And (lt (Subtype.val.{1} NNReal (fun x' : NNReal => mem range x') a) (nnnorm x))
                (lt (nnnorm x) (Subtype.val.{1} NNReal (fun x' : NNReal => mem range x') b)))
            (Exists.{1} rangeType (fun a' : rangeType => And (lt' a a') (lt' a' b)))
            (NormedField.exists_lt_nnnorm_lt.{u_1} α inst
              (Subtype.val.{1} NNReal (fun x : NNReal => mem range x) a)
              (Subtype.val.{1} NNReal (fun x : NNReal => mem range x) b) hxy)
            (fun z : α =>
              fun hz :
                And (lt (Subtype.val.{1} NNReal (fun x : NNReal => mem range x) a) (nnnorm z))
                  (lt (nnnorm z) (Subtype.val.{1} NNReal (fun x : NNReal => mem range x) b)) =>
                Exists.intro.{1} rangeType (fun a' : rangeType => And (lt' a a') (lt' a' b))
                  (Subtype.mk.{1} NNReal (fun x : NNReal => mem range x) (nnnorm z)
                    (Set.mem_range_self.{0, (u_1 + 1)} NNReal α nnnorm z)) hz))
end_theorem

end NormedField

explicit_def computable
/-- A normed field is nontrivially normed
provided that the norm of some nonzero element is not one. -/
@[expose] NontriviallyNormedField.ofNormNeOne.{u_3} {𝕜 : Type u_3} [h' : NormedField.{u_3} 𝕜]
    let field := NormedField.toField.{u_3} 𝕜 h';
    let semiring :=
      CommSemiring.toSemiring.{u_3} 𝕜
        (Semifield.toCommSemiring.{u_3} 𝕜 (Field.toSemifield.{u_3} 𝕜 field));
    let fieldZero :=
      OfNat.ofNat.{u_3} 𝕜 0
        (Zero.toOfNat0.{u_3} 𝕜
          (MulZeroClass.toZero.{u_3} 𝕜 (instMulZeroClassOfSemiring.{u_3} 𝕜 semiring)));
    let one := OfNat.ofNat.{0} Real 1 (One.toOfNat1.{0} Real Real.instOne);
    let norm := Norm.norm.{u_3} 𝕜 (NormedField.toNorm.{u_3} 𝕜 h');
    let nz := fun x : 𝕜 => Ne.{(u_3 + 1)} 𝕜 x fieldZero;
    let normNeOne := fun x : 𝕜 => Ne.{1} Real (norm x) one;
    let witness := fun x : 𝕜 => And (nz x) (normNeOne x);
    (h : Exists.{(u_3 + 1)} 𝕜
      (fun x : 𝕜 => And (Ne.{(u_3 + 1)} 𝕜 x fieldZero) (Ne.{1} Real (norm x) one)))
    let lt := LT.lt.{0} Real Real.instLT;
    let zero := OfNat.ofNat.{0} Real 0 (Zero.toOfNat0.{0} Real Real.instZero);
    let normedDivision := NormedField.toNormedDivisionRing.{u_3} 𝕜 h';
    let group := DivisionRing.toGroupWithZero.{u_3} 𝕜 (Field.toDivisionRing.{u_3} 𝕜 field);
    let monoid := Semiring.toMonoid.{u_3} 𝕜 semiring;
    let normedRing := NormedField.toNormedCommRing.{u_3} 𝕜 h';
    let normedAddGroup :=
      NormedAddCommGroup.toNormedAddGroup.{u_3} 𝕜
        (NonUnitalNormedRing.toNormedAddCommGroup.{u_3} 𝕜
          (NonUnitalNormedCommRing.toNonUnitalNormedRing.{u_3} 𝕜
            (NormedCommRing.toNonUnitalNormedCommRing.{u_3} 𝕜 normedRing)));
    let realGroup := DivisionRing.toGroupWithZero.{0} Real Real.instDivisionRing;
    let realOrder := PartialOrder.toPreorder.{0} Real Real.partialOrder;
    let realMulZero := instMulZeroClassOfSemiring.{0} Real Real.semiring;
    let posReflect :=
      PosMulReflectLE.toPosMulReflectLT.{0} Real realMulZero Real.partialOrder
        (PosMulStrictMono.toPosMulReflectLE.{0} Real
          (MulZeroClass.toMul.{0} Real realMulZero) (MulZeroClass.toZero.{0} Real realMulZero)
          Real.linearOrder
          (IsStrictOrderedRing.toPosMulStrictMono.{0} Real Real.semiring Real.partialOrder
            Real.instIsStrictOrderedRing));
    let fieldInv := Checked.inv.{u_3} 𝕜 monoid;
    let realInv := fun s : Real => fun hs : lt zero s =>
      Checked.inv.{0} Real Real.instMonoid s
        (GroupWithZero.isUnit_of_ne_zero.{0} Real realGroup s
          (ne_of_gt.{0} Real realOrder s zero hs));
    let aboveOne := fun x : 𝕜 => lt one (norm x);
    let target := Exists.{(u_3 + 1)} 𝕜 aboveOne; :
    NontriviallyNormedField.{u_3} 𝕜 :=
  NontriviallyNormedField.mk.{u_3} 𝕜 h'
    (Exists.elim.{(u_3 + 1)} 𝕜 witness target h
      (fun x : 𝕜 => fun hx : witness x =>
        Or.elim (lt (norm x) one) (aboveOne x) target
          (Ne.lt_or_gt.{0} Real Real.linearOrder (norm x) one
            (And.right (nz x) (normNeOne x) hx))
          (fun hxlt : lt (norm x) one =>
            have hx0 : nz x := And.left (nz x) (normNeOne x) hx;
            have unit : IsUnit.{u_3} 𝕜 monoid x :=
              GroupWithZero.isUnit_of_ne_zero.{u_3} 𝕜 group x hx0;
            have hpos : lt zero (norm x) :=
              Iff.mpr (lt zero (norm x)) (nz x) (norm_pos_iff.{u_3} 𝕜 normedAddGroup x) hx0;
            Exists.intro.{(u_3 + 1)} 𝕜 aboveOne (fieldInv x unit)
              (Eq.mpr.{0} (aboveOne (fieldInv x unit)) (lt one (realInv (norm x) hpos))
                (congrArg.{1, 1} Real Prop (norm (fieldInv x unit)) (realInv (norm x) hpos)
                  (fun s : Real => lt one s)
                  (norm_inv.{u_3} 𝕜 normedDivision x unit))
                (Iff.mpr (lt one (realInv (norm x) hpos)) (lt (norm x) one)
                  (one_lt_inv₀.{0} Real realGroup Real.partialOrder posReflect (norm x) hpos)
                  hxlt)))
          (fun hxgt : aboveOne x => Exists.intro.{(u_3 + 1)} 𝕜 aboveOne x hxgt)))
end_def

attribute [instance_reducible] NontriviallyNormedField.ofNormNeOne

explicit_instance computable Real.normedField : NormedField.{0} Real :=
  NormedField.mk.{0} Real (NormedAddCommGroup.toNorm.{0} Real Real.normedAddCommGroup)
    Real.instField (NormedAddCommGroup.toMetricSpace.{0} Real Real.normedAddCommGroup)
    (NormedAddCommGroup.dist_eq.{0} Real Real.normedAddCommGroup)
    (abs_mul.{0} Real Real.instRing Real.linearOrder Real.instIsOrderedRing)
end_theorem

explicit_instance computable Real.denselyNormedField
    let norm := Norm.norm.{0} Real (NormedField.toNorm.{0} Real Real.normedField);
    let lt := LT.lt.{0} Real Real.instLT;
    let le := LE.le.{0} Real Real.instLE;
    let zero := OfNat.ofNat.{0} Real 0 (Zero.toOfNat0.{0} Real Real.instZero);
    let mulZero := instMulZeroClassOfSemiring.{0} Real Real.semiring;
    let strictMono := IsStrictOrderedRing.toPosMulStrictMono.{0} Real Real.semiring
      Real.partialOrder Real.instIsStrictOrderedRing;
    let reflectLE := PosMulStrictMono.toPosMulReflectLE.{0} Real
      (MulZeroClass.toMul.{0} Real mulZero) (MulZeroClass.toZero.{0} Real mulZero)
      Real.linearOrder strictMono;
    let reflectLT := PosMulReflectLE.toPosMulReflectLT.{0} Real mulZero Real.partialOrder
      reflectLE;
    let dense := LinearOrderedSemiField.toDenselyOrdered.{0} Real
      (Field.toSemifield.{0} Real Real.instField) Real.partialOrder reflectLT
      Real.instIsStrictOrderedRing; :
    DenselyNormedField.{0} Real :=
  DenselyNormedField.mk.{0} Real Real.normedField
    (fun lower : Real => fun upper : Real => fun nonneg : le zero lower =>
      fun h : lt lower upper =>
        Exists.imp.{1} Real (fun a : Real => And (lt lower a) (lt a upper))
          (fun a : Real => And (lt lower (norm a)) (lt (norm a) upper))
          (fun a : Real => fun between : And (lt lower a) (lt a upper) =>
            Eq.substr.{1} Real (fun x : Real => And (lt lower x) (lt x upper)) a (norm a)
              (Real.norm_of_nonneg a
                (le_trans.{0} Real Real.instPreorder zero lower a nonneg
                  (LT.lt.le.{0} Real Real.instPreorder lower a
                    (And.left (lt lower a) (lt a upper) between)))) between)
          (exists_between.{0} Real Real.instLT dense lower upper h))
end_theorem

namespace Real

explicit_theorem
toNNReal_mul_nnnorm
    {x : Real}
    (y : Real)
    (hx :
      LE.le.{0} Real Real.instLE
        (OfNat.ofNat.{0} Real 0 (Zero.toOfNat0.{0} Real Real.instZero)) x)
    let eq := Eq.{1} NNReal;
    let rmul := HMul.hMul.{0, 0, 0} Real Real Real (instHMul.{0} Real Real.instMul);
    let nmul :=
      HMul.hMul.{0, 0, 0} NNReal NNReal NNReal
        (instHMul.{0} NNReal
          (Distrib.toMul.{0} NNReal (instDistribOfSemiring.{0} NNReal NNReal.instSemiring)));
    let addGroup :=
      NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
        (NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
          (SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
            (NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing)));
    let group := SeminormedAddCommGroup.toSeminormedAddGroup.{0} Real addGroup;
    let nnnorm := NNNorm.nnnorm.{0} Real (SeminormedAddGroup.toNNNorm.{0} Real group);
    let norm := Norm.norm.{0} Real (SeminormedAddGroup.toNorm.{0} Real group);
    let normMul :=
      nnnorm_mul.{0} Real addGroup Real.instMul
        (NormedDivisionRing.toNormMulClass.{0} Real
          (NormedField.toNormedDivisionRing.{0} Real Real.normedField));
    let hxNorm :=
      NNReal.eq (Real.toNNReal x) (nnnorm x)
        (Eq.trans.{1} Real (NNReal.toReal (Real.toNNReal x)) x (norm x)
          (congrArg.{1, 1} NNReal Real (Real.toNNReal x) (NNReal.mk x hx)
            NNReal.toReal (Real.toNNReal_of_nonneg x hx))
          (Eq.symm.{1} Real (norm x) x (Real.norm_of_nonneg x hx))); :
    eq (nmul (Real.toNNReal x) (nnnorm y)) (nnnorm (rmul x y)) :=
  Eq.trans.{1} NNReal
    (nmul (Real.toNNReal x) (nnnorm y))
    (nmul (nnnorm x) (nnnorm y))
    (nnnorm (rmul x y))
    (congrArg.{1, 1} NNReal NNReal (Real.toNNReal x) (nnnorm x)
      (fun a : NNReal => nmul a (nnnorm y)) hxNorm)
    (Eq.symm.{1} NNReal (nnnorm (rmul x y)) (nmul (nnnorm x) (nnnorm y))
      (normMul x y))
end_theorem

explicit_theorem
nnnorm_mul_toNNReal
    (x : Real)
    {y : Real}
    (hy :
      LE.le.{0} Real Real.instLE
        (OfNat.ofNat.{0} Real 0 (Zero.toOfNat0.{0} Real Real.instZero)) y)
    let eq := Eq.{1} NNReal;
    let rmul := HMul.hMul.{0, 0, 0} Real Real Real (instHMul.{0} Real Real.instMul);
    let nmul :=
      HMul.hMul.{0, 0, 0} NNReal NNReal NNReal
        (instHMul.{0} NNReal
          (Distrib.toMul.{0} NNReal (instDistribOfSemiring.{0} NNReal NNReal.instSemiring)));
    let addGroup :=
      NonUnitalSeminormedRing.toSeminormedAddCommGroup.{0} Real
        (NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing.{0} Real
          (SeminormedCommRing.toNonUnitalSeminormedCommRing.{0} Real
            (NormedCommRing.toSeminormedCommRing.{0} Real Real.normedCommRing)));
    let group := SeminormedAddCommGroup.toSeminormedAddGroup.{0} Real addGroup;
    let nnnorm := NNNorm.nnnorm.{0} Real (SeminormedAddGroup.toNNNorm.{0} Real group);
    let norm := Norm.norm.{0} Real (SeminormedAddGroup.toNorm.{0} Real group);
    let normMul :=
      nnnorm_mul.{0} Real addGroup Real.instMul
        (NormedDivisionRing.toNormMulClass.{0} Real
          (NormedField.toNormedDivisionRing.{0} Real Real.normedField));
    let hyNorm :=
      NNReal.eq (Real.toNNReal y) (nnnorm y)
        (Eq.trans.{1} Real (NNReal.toReal (Real.toNNReal y)) y (norm y)
          (congrArg.{1, 1} NNReal Real (Real.toNNReal y) (NNReal.mk y hy)
            NNReal.toReal (Real.toNNReal_of_nonneg y hy))
          (Eq.symm.{1} Real (norm y) y (Real.norm_of_nonneg y hy))); :
    eq (nmul (nnnorm x) (Real.toNNReal y)) (nnnorm (rmul x y)) :=
  Eq.trans.{1} NNReal
    (nmul (nnnorm x) (Real.toNNReal y))
    (nmul (nnnorm x) (nnnorm y))
    (nnnorm (rmul x y))
    (congrArg.{1, 1} NNReal NNReal (Real.toNNReal y) (nnnorm y)
      (nmul (nnnorm x)) hyNorm)
    (Eq.symm.{1} NNReal (nnnorm (rmul x y)) (nmul (nnnorm x) (nnnorm y))
      (normMul x y))
end_theorem

end Real

/-! ### Induced normed structures -/

explicit_abbrev
/-- An injective non-unital ring homomorphism from a `DivisionRing` to a `NormedRing` induces a
`NormedDivisionRing` structure on the domain.

See note [reducible non-instances] -/
NormedDivisionRing.induced.{u_3, u_4, u_5}
    {F : Type u_3} (R : Type u_4) (S : Type u_5)
    [_ as funLike : FunLike.{(u_3 + 1), (u_4 + 1), (u_5 + 1)} F R S]
    [_ as divisionR : DivisionRing.{u_4} R]
    [_ as normedDivisionS : NormedDivisionRing.{u_5} S]
    let divisionS := NormedDivisionRing.toDivisionRing.{u_5} S normedDivisionS;
    let ringR := DivisionRing.toRing.{u_4} R divisionR;
    let ringS := DivisionRing.toRing.{u_5} S divisionS;
    let semiringR := NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{u_4} R
      (NonAssocRing.toNonUnitalNonAssocRing.{u_4} R (Ring.toNonAssocRing.{u_4} R ringR));
    let semiringS := NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{u_5} S
      (NonAssocRing.toNonUnitalNonAssocRing.{u_5} S (Ring.toNonAssocRing.{u_5} S ringS));
    [_ as hom : NonUnitalRingHomClass.{u_3, u_4, u_5} F R S semiringR semiringS funLike]
    (f : F)
    let map := DFunLike.coe.{(u_3 + 1), (u_4 + 1), (u_5 + 1)} F R (fun _x : R => S) funLike f;
    (hf : Function.Injective.{(u_4 + 1), (u_5 + 1)} R S map)
    let normedAddS := NormedAddCommGroup.toNormedAddGroup.{u_5} S
      (NonUnitalNormedRing.toNormedAddCommGroup.{u_5} S
        (NormedRing.toNonUnitalNormedRing.{u_5} S
          (NormedDivisionRing.toNormedRing.{u_5} S normedDivisionS)));
    let additiveHom := NonUnitalRingHomClass.toAddMonoidHomClass.{u_3, u_4, u_5}
      F R S semiringR semiringS funLike hom;
    let inducedAdd := NormedAddCommGroup.induced.{u_3, u_4, u_5} F R S funLike
      (Ring.toAddCommGroup.{u_4} R ringR) normedAddS additiveHom f hf;
    let normS := Norm.norm.{u_5} S (NormedDivisionRing.toNorm.{u_5} S normedDivisionS);
    let mulR := Distrib.toMul.{u_4} R (NonUnitalNonAssocSemiring.toDistrib.{u_4} R semiringR);
    let mulS := Distrib.toMul.{u_5} S (NonUnitalNonAssocSemiring.toDistrib.{u_5} S semiringS);
    let productR := Mul.mul.{u_4} R mulR;
    let productS := Mul.mul.{u_5} S mulS;
    let productReal := Mul.mul.{0} Real Real.instMul;
    let multiplicativeHom := NonUnitalRingHomClass.toMulHomClass.{u_3, u_4, u_5}
      F R S semiringR semiringS funLike hom; :
    NormedDivisionRing.{u_4} R :=
  NormedDivisionRing.mk.{u_4} R (NormedAddCommGroup.toNorm.{u_4} R inducedAdd) divisionR
    (NormedAddCommGroup.toMetricSpace.{u_4} R inducedAdd)
    (NormedAddCommGroup.dist_eq.{u_4} R inducedAdd)
    (fun x : R => fun y : R =>
      Eq.trans.{1} Real (normS (map (productR x y))) (normS (productS (map x) (map y)))
        (productReal (normS (map x)) (normS (map y)))
        (congrArg.{(u_5 + 1), 1} S Real (map (productR x y)) (productS (map x) (map y)) normS
          (map_mul.{u_4, u_5, u_3} R S F mulR mulS funLike multiplicativeHom f x y))
        (NormedDivisionRing.norm_mul.{u_5} S normedDivisionS (map x) (map y)))
end_def

explicit_abbrev
/-- An injective non-unital ring homomorphism from a `Field` to a `NormedRing` induces a
`NormedField` structure on the domain.

See note [reducible non-instances] -/
NormedField.induced.{u_3, u_4, u_5}
    {F : Type u_3} (R : Type u_4) (S : Type u_5)
    [_ as funLike : FunLike.{(u_3 + 1), (u_4 + 1), (u_5 + 1)} F R S]
    [_ as fieldR : Field.{u_4} R] [_ as normedFieldS : NormedField.{u_5} S]
    let fieldS := NormedField.toField.{u_5} S normedFieldS;
    let semiringR := NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{u_4} R
      (NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{u_4} R
        (NonUnitalCommRing.toNonUnitalNonAssocCommRing.{u_4} R
          (CommRing.toNonUnitalCommRing.{u_4} R (Field.toCommRing.{u_4} R fieldR))));
    let semiringS := NonUnitalNonAssocRing.toNonUnitalNonAssocSemiring.{u_5} S
      (NonUnitalNonAssocCommRing.toNonUnitalNonAssocRing.{u_5} S
        (NonUnitalCommRing.toNonUnitalNonAssocCommRing.{u_5} S
          (CommRing.toNonUnitalCommRing.{u_5} S (Field.toCommRing.{u_5} S fieldS))));
    [_ as hom : NonUnitalRingHomClass.{u_3, u_4, u_5} F R S semiringR semiringS funLike]
    (f : F)
    let map := DFunLike.coe.{(u_3 + 1), (u_4 + 1), (u_5 + 1)} F R (fun _x : R => S) funLike f;
    (hf : Function.Injective.{(u_4 + 1), (u_5 + 1)} R S map)
    let inducedDivision := NormedDivisionRing.induced.{u_3, u_4, u_5} F R S funLike
      (Field.toDivisionRing.{u_4} R fieldR) (NormedField.toNormedDivisionRing.{u_5} S normedFieldS)
      hom f hf; :
    NormedField.{u_4} R :=
  NormedField.mk.{u_4} R (NormedDivisionRing.toNorm.{u_4} R inducedDivision) fieldR
    (NormedDivisionRing.toMetricSpace.{u_4} R inducedDivision)
    (NormedDivisionRing.dist_eq.{u_4} R inducedDivision)
    (NormedDivisionRing.norm_mul.{u_4} R inducedDivision)
end_def

namespace SubfieldClass

explicit_instance computable
/--
If `s` is a subfield of a normed field `F`, then `s` is equipped with an induced normed
field structure.
-/
toNormedField.{u_3, u_4} {S : Type u_3} {F : Type u_4}
    [_ as setLike : SetLike.{u_3, u_4} S F] [_ as normedField : NormedField.{u_4} F]
    let field := NormedField.toField.{u_4} F normedField;
    let division := Field.toDivisionRing.{u_4} F field;
    [_ as subfield : SubfieldClass.{u_3, u_4} S F division setLike]
    (s : S)
    let mem := Membership.mem.{u_4, u_3} F S (SetLike.instMembership.{u_3, u_4} S F setLike);
    let member := fun x : F => mem s x;
    let carrier := Subtype.{(u_4 + 1)} F member;
    let ring := Ring.toNonAssocRing.{u_4} F (DivisionRing.toRing.{u_4} F division);
    let subring := SubfieldClass.toSubringClass.{u_3, u_4} S F division setLike subfield;
    let carrierRing := SubringClass.toNonAssocRing.{u_4, u_3} F S ring setLike subring s;
    let carrierSemiring := NonAssocRing.toNonAssocSemiring.{u_4} carrier carrierRing;
    let semiring := NonAssocRing.toNonAssocSemiring.{u_4} F ring;
    let carrierField := SubfieldClass.toField.{u_3, u_4} S F field setLike subfield s;
    let homType := RingHom.{u_4, u_4} carrier F carrierSemiring semiring;
    let funLike := RingHom.instFunLike.{u_4, u_4} carrier F carrierSemiring semiring;
    let ringHom := RingHom.instRingHomClass.{u_4, u_4} carrier F carrierSemiring semiring;
    let hom := RingHomClass.toNonUnitalRingHomClass.{u_4, u_4, u_4}
      homType carrier F funLike carrierSemiring semiring ringHom;
    let inclusion := SubringClass.subtype.{u_4, u_3} F S ring setLike subring s;
    let induced := NormedField.induced.{u_4, u_4, u_4} homType carrier F funLike carrierField
      normedField hom inclusion (Subtype.val_injective.{(u_4 + 1)} F member);
    let normedRing := NormedCommRing.toNormedRing.{u_4} F
      (NormedField.toNormedCommRing.{u_4} F normedField);
    let norm := NormedRing.toNorm.{u_4} carrier
      (SubringClass.toNormedRing.{u_3, u_4} S F setLike normedRing subring s);
    let metric :=
      Subtype.metricSpace.{u_4} F member (NormedField.toMetricSpace.{u_4} F normedField); :
    NormedField.{u_4} carrier :=
  NormedField.mk.{u_4} carrier norm carrierField metric
    (NormedField.dist_eq.{u_4} carrier induced) (NormedField.norm_mul.{u_4} carrier induced)
end_theorem

end SubfieldClass

namespace AbsoluteValue

explicit_def noncomputable
/-- A real absolute value on a field determines a `NormedField` structure. -/
@[expose]
toNormedField.{u_3} {K : Type u_3} [_ as field : Field.{u_3} K]
    let semiring := CommSemiring.toSemiring.{u_3} K
      (Semifield.toCommSemiring.{u_3} K (Field.toSemifield.{u_3} K field));
    (v : AbsoluteValue.{u_3, 0} K Real semiring Real.semiring Real.partialOrder)
    let ring := DivisionRing.toRing.{u_3} K (Field.toDivisionRing.{u_3} K field);
    let normed := AbsoluteValue.toNormedRing.{u_3} K ring v; :
    NormedField.{u_3} K :=
  NormedField.mk.{u_3} K (NormedRing.toNorm.{u_3} K normed) field
    (NormedRing.toMetricSpace.{u_3} K normed) (NormedRing.dist_eq.{u_3} K normed)
    (AbsoluteValue.map_mul.{u_3, 0} K Real semiring Real.semiring Real.partialOrder v)
end_def

attribute [instance_reducible] toNormedField

end AbsoluteValue
