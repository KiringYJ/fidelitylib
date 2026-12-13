/-
Copyright (c) 2018 Patrick Massot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Massot, Johannes Hölzl
-/
module

public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import Mathlib.Analysis.Normed.Ring.Basic
public meta import Mathlib.Lean.Elab.PriorityIndependent.Nonzero
meta import Mathlib.Lean.Elab.PriorityIndependent.Attributes

/-!
# Normed division rings

The distance is induced by the norm and the norm is multiplicative. In a discrete normed
division ring every nonzero element has norm one, so its closed unit ball is the whole ring.
See `Mathlib.Analysis.Normed.Field.Basic` for commutative fields and induced norms.
-/

@[expose] public section

-- Guard against import creep.
assert_not_exists AddChar comap_norm_atTop DilationEquiv Finset.sup_mul_le_mul_sup_of_nonneg
  IsOfFinOrder Isometry.norm_map_of_map_one NNReal.isOpen_Ico_zero Rat.norm_cast_real
  RestrictScalars

universe u_3

/-- A normed division ring is a division ring endowed with a seminorm which satisfies the equality
`‖x y‖ = ‖x‖ ‖y‖`. -/
class NormedDivisionRing (α : Type u_3) extends Norm α, DivisionRing α, MetricSpace α where
  /-- The distance is induced by the norm. -/
  dist_eq : field_type% (α) [toNorm toDivisionRing toMetricSpace] .{u_3}
    let ring := DivisionRing.toRing.{u_3} α toDivisionRing;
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
  protected norm_mul : field_type% (α) [toNorm toDivisionRing] .{u_3}
    let ring := DivisionRing.toRing.{u_3} α toDivisionRing;
    let monoid := Semiring.toMonoid.{u_3} α (Ring.toSemiring.{u_3} α ring);
    let mul := HMul.hMul.{u_3, u_3, u_3} α α α
      (instHMul.{u_3} α (Monoid.toMul.{u_3} α monoid));
    let prod := HMul.hMul.{0, 0, 0} Real Real Real (instHMul.{0} Real Real.instMul);
    let norm := Norm.norm.{u_3} α toNorm;
    ∀ a : α, ∀ b : α, Eq.{1} Real (norm (mul a b)) (prod (norm a) (norm b))
  end_field

-- see Note [lower instance priority]
attribute [instance 10] NormedDivisionRing.toDivisionRing

-- see Note [lower instance priority]
explicit_instance computable
/-- A normed division ring is a normed ring. -/
(priority := 100) NormedDivisionRing.toNormedRing.{u_1} {α : Type u_1}
    [β : NormedDivisionRing.{u_1} α]
    let norm := NormedDivisionRing.toNorm.{u_1} α β;
    let normValue := Norm.norm.{u_1} α norm;
    let ring := DivisionRing.toRing.{u_1} α (NormedDivisionRing.toDivisionRing.{u_1} α β);
    let mul := HMul.hMul.{u_1, u_1, u_1} α α α
      (instHMul.{u_1} α (Monoid.toMul.{u_1} α (Semiring.toMonoid.{u_1} α
        (Ring.toSemiring.{u_1} α ring))));
    let realMul := HMul.hMul.{0, 0, 0} Real Real Real (instHMul.{0} Real Real.instMul); :
    NormedRing.{u_1} α :=
  NormedRing.mk.{u_1} α norm ring (NormedDivisionRing.toMetricSpace.{u_1} α β)
    (NormedDivisionRing.dist_eq.{u_1} α β)
    (fun a : α => fun b : α =>
      Eq.le.{0} Real Real.instPreorder (normValue (mul a b))
        (realMul (normValue a) (normValue b)) (NormedDivisionRing.norm_mul.{u_1} α β a b))
end_theorem

-- see Note [lower instance priority]
explicit_instance
/-- The norm on a normed division ring is strictly multiplicative. -/
(priority := 100) NormedDivisionRing.toNormMulClass.{u_1} {α : Type u_1}
    [normedDivision : NormedDivisionRing.{u_1} α]
    let norm := NormedDivisionRing.toNorm.{u_1} α normedDivision;
    let division := NormedDivisionRing.toDivisionRing.{u_1} α normedDivision;
    let semiring := Ring.toSemiring.{u_1} α (DivisionRing.toRing.{u_1} α division);
    let mul := Distrib.toMul.{u_1} α (instDistribOfSemiring.{u_1} α semiring); :
    NormMulClass.{u_1} α norm mul :=
  NormMulClass.mk.{u_1} α norm mul (NormedDivisionRing.norm_mul.{u_1} α normedDivision)
end_theorem

explicit_instance (priority := 900)
NormedDivisionRing.to_normOneClass.{u_1} {α : Type u_1}
    [normedDivision : NormedDivisionRing.{u_1} α]
    let norm := NormedDivisionRing.toNorm.{u_1} α normedDivision;
    let division := NormedDivisionRing.toDivisionRing.{u_1} α normedDivision;
    let ring := DivisionRing.toRing.{u_1} α division;
    let semiring := Ring.toSemiring.{u_1} α ring;
    let one := AddMonoidWithOne.toOne.{u_1} α
      (AddGroupWithOne.toAddMonoidWithOne.{u_1} α (Ring.toAddGroupWithOne.{u_1} α ring));
    let oneValue := OfNat.ofNat.{u_1} α 1 (One.toOfNat1.{u_1} α one);
    let mulZeroOne := instMulZeroOneClassOfSemiring.{u_1} α semiring;
    let zero := MulZeroClass.toZero.{u_1} α (instMulZeroClassOfSemiring.{u_1} α semiring);
    let zeroValue := OfNat.ofNat.{u_1} α 0 (Zero.toOfNat0.{u_1} α zero);
    let nontrivial := IsDomain.toNontrivial.{u_1} α semiring
      (DivisionRing.isDomain.{u_1} α division);
    let normedAdd := NormedAddCommGroup.toNormedAddGroup.{u_1} α
      (NonUnitalNormedRing.toNormedAddCommGroup.{u_1} α
        (NormedRing.toNonUnitalNormedRing.{u_1} α
          (NormedDivisionRing.toNormedRing.{u_1} α normedDivision)));
    let normOf := Norm.norm.{u_1} α norm;
    let normOfOne := normOf oneValue;
    let realZero := OfNat.ofNat.{0} Real 0 (Zero.toOfNat0.{0} Real Real.instZero);
    let realOne := OfNat.ofNat.{0} Real 1 (One.toOfNat1.{0} Real Real.instOne);
    let normNonzero := Iff.mpr (Ne.{1} Real normOfOne realZero)
      (Ne.{(u_1 + 1)} α oneValue zeroValue)
      (norm_ne_zero_iff.{u_1} α normedAdd oneValue)
      (one_ne_zero'.{u_1} α zero one (NeZero.one.{u_1} α mulZeroOne nontrivial));
    let mulα := HMul.hMul.{u_1, u_1, u_1} α α α
      (instHMul.{u_1} α (Monoid.toMul.{u_1} α (Semiring.toMonoid.{u_1} α semiring)));
    let mulReal := HMul.hMul.{0, 0, 0} Real Real Real (instHMul.{0} Real Real.instMul);
    let realCancel := IsCancelMulZero.toIsLeftCancelMulZero.{0} Real Real.instMul Real.instZero
      (IsDomain.toIsCancelMulZero.{0} Real Real.semiring Real.instIsDomain);
    let normSquare := mulReal normOfOne normOfOne;
    let normOneTimesOne := normOf (mulα oneValue oneValue); :
    NormOneClass.{u_1} α norm one :=
  NormOneClass.mk.{u_1} α norm one
    (Iff.mp (Eq.{1} Real normSquare normOfOne) (Eq.{1} Real normOfOne realOne)
      (mul_eq_left₀.{0} Real normOfOne normOfOne
        (instMulZeroOneClassOfSemiring.{0} Real Real.semiring) realCancel normNonzero)
      (Eq.trans.{1} Real normSquare normOneTimesOne normOfOne
        (Eq.symm.{1} Real normOneTimesOne normSquare
          (NormedDivisionRing.norm_mul.{u_1} α normedDivision oneValue oneValue))
        (congrArg.{(u_1 + 1), 1} α Real (mulα oneValue oneValue) oneValue normOf
          (mul_one.{u_1} α (MulZeroOneClass.toMulOneClass.{u_1} α mulZeroOne) oneValue))))
end_theorem

/-! The evidence search `checked_nonzero` also uses that the norm of a nonzero element is nonzero,
so that the norm of an invertible element can be inverted. -/

explicit_nonzero_iff_rules norm_ne_zero_iff, nnnorm_ne_zero_iff

-- Keep the type of each mapped unit witness at the public norm and codomain monoid.
-- This lets rewrite match a caller's proof without unfolding the norm homomorphism.
explicit_theorem @[simp]
norm_div.{u_1} {α : Type u_1}
    [_ as nring : NormedDivisionRing.{u_1} α]
    (a : α) (b : α)
    let division := NormedDivisionRing.toDivisionRing.{u_1} α nring;
    let ring := DivisionRing.toRing.{u_1} α division;
    let monoid := Semiring.toMonoid.{u_1} α (Ring.toSemiring.{u_1} α ring);
    {hb : IsUnit.{u_1} α monoid b}
    let normed := NormedDivisionRing.toNormedRing.{u_1} α nring;
    let targetOps := instMulZeroOneClassOfSemiring.{0} Real Real.semiring;
    let norm := Norm.norm.{u_1} α (NormedDivisionRing.toNorm.{u_1} α nring);
    let group := DivisionRing.toGroupWithZero.{0} Real Real.instDivisionRing;
    let seminormed := NormedRing.toSeminormedRing.{u_1} α normed;
    let sourceOps :=
      instMulZeroOneClassOfSemiring.{u_1} α
        (Ring.toSemiring.{u_1} α (SeminormedRing.toRing.{u_1} α seminormed));
    let map := normHom.{u_1} α seminormed
      (NormedDivisionRing.to_normOneClass.{u_1} α nring)
      (NormedDivisionRing.toNormMulClass.{u_1} α nring);
    let hom := MonoidWithZeroHom.{u_1, 0} α Real sourceOps targetOps;
    let like := MonoidWithZeroHom.funLike.{u_1, 0} α Real sourceOps targetOps;
    let preserves :=
      MonoidWithZeroHomClass.toMonoidHomClass.{u_1, u_1, 0} hom α Real sourceOps targetOps like
        (MonoidWithZeroHom.monoidWithZeroHomClass.{u_1, 0} α Real sourceOps targetOps); :
    Eq.{1} Real (norm (Checked.div.{u_1} α monoid a b hb))
      (Checked.div.{0} Real Real.instMonoid (norm a) (norm b)
        (id.{0} (IsUnit.{0} Real Real.instMonoid (norm b))
          (IsUnit.map.{u_1, u_1, 0} hom α Real like monoid
            Real.instMonoid preserves map b hb))) :=
  map_div₀.{u_1, 0, u_1} α Real hom monoid group like preserves map a b hb
end_theorem

explicit_theorem @[simp]
nnnorm_div.{u_1} {α : Type u_1}
    [_ as nring : NormedDivisionRing.{u_1} α]
    (a : α) (b : α)
    let division := NormedDivisionRing.toDivisionRing.{u_1} α nring;
    let ring := DivisionRing.toRing.{u_1} α division;
    let monoid := Semiring.toMonoid.{u_1} α (Ring.toSemiring.{u_1} α ring);
    {hb : IsUnit.{u_1} α monoid b}
    let normed := NormedDivisionRing.toNormedRing.{u_1} α nring;
    let targetOps := instMulZeroOneClassOfSemiring.{0} NNReal NNReal.instSemiring;
    let seminormed := NormedRing.toSeminormedRing.{u_1} α normed;
    let group :=
      DivisionSemiring.toGroupWithZero.{0} NNReal
        (Semifield.toDivisionSemiring.{0} NNReal NNReal.instSemifield);
    let sourceOps :=
      instMulZeroOneClassOfSemiring.{u_1} α
        (Ring.toSemiring.{u_1} α (SeminormedRing.toRing.{u_1} α seminormed));
    let map := nnnormHom.{u_1} α seminormed
      (NormedDivisionRing.to_normOneClass.{u_1} α nring)
      (NormedDivisionRing.toNormMulClass.{u_1} α nring);
    let addGroup :=
      NonUnitalSeminormedRing.toSeminormedAddCommGroup.{u_1} α
        (NonUnitalNormedRing.toNonUnitalSeminormedRing.{u_1} α
          (NormedRing.toNonUnitalNormedRing.{u_1} α normed));
    let hom := MonoidWithZeroHom.{u_1, 0} α NNReal sourceOps targetOps;
    let like := MonoidWithZeroHom.funLike.{u_1, 0} α NNReal sourceOps targetOps;
    let nnnorm :=
      NNNorm.nnnorm.{u_1} α
        (SeminormedAddGroup.toNNNorm.{u_1} α
          (SeminormedAddCommGroup.toSeminormedAddGroup.{u_1} α addGroup));
    let preserves :=
      MonoidWithZeroHomClass.toMonoidHomClass.{u_1, u_1, 0} hom α NNReal sourceOps targetOps like
        (MonoidWithZeroHom.monoidWithZeroHomClass.{u_1, 0} α NNReal sourceOps targetOps); :
    Eq.{1} NNReal (nnnorm (Checked.div.{u_1} α monoid a b hb))
      (Checked.div.{0} NNReal (Semiring.toMonoid.{0} NNReal NNReal.instSemiring) (nnnorm a)
        (nnnorm b)
        (id.{0} (IsUnit.{0} NNReal (Semiring.toMonoid.{0} NNReal NNReal.instSemiring) (nnnorm b))
          (IsUnit.map.{u_1, u_1, 0} hom α NNReal like monoid
            (Semiring.toMonoid.{0} NNReal NNReal.instSemiring) preserves map b hb))) :=
  map_div₀.{u_1, 0, u_1} α NNReal hom monoid group like preserves map a b hb
end_theorem

explicit_theorem @[simp]
norm_inv.{u_1} {α : Type u_1}
    [_ as nring : NormedDivisionRing.{u_1} α]
    (a : α)
    let division := NormedDivisionRing.toDivisionRing.{u_1} α nring;
    let ring := DivisionRing.toRing.{u_1} α division;
    let monoid := Semiring.toMonoid.{u_1} α (Ring.toSemiring.{u_1} α ring);
    {ha : IsUnit.{u_1} α monoid a}
    let normed := NormedDivisionRing.toNormedRing.{u_1} α nring;
    let targetOps := instMulZeroOneClassOfSemiring.{0} Real Real.semiring;
    let norm := Norm.norm.{u_1} α (NormedDivisionRing.toNorm.{u_1} α nring);
    let group := DivisionRing.toGroupWithZero.{0} Real Real.instDivisionRing;
    let seminormed := NormedRing.toSeminormedRing.{u_1} α normed;
    let sourceOps :=
      instMulZeroOneClassOfSemiring.{u_1} α
        (Ring.toSemiring.{u_1} α (SeminormedRing.toRing.{u_1} α seminormed));
    let map := normHom.{u_1} α seminormed
      (NormedDivisionRing.to_normOneClass.{u_1} α nring)
      (NormedDivisionRing.toNormMulClass.{u_1} α nring);
    let hom := MonoidWithZeroHom.{u_1, 0} α Real sourceOps targetOps;
    let like := MonoidWithZeroHom.funLike.{u_1, 0} α Real sourceOps targetOps;
    let preserves :=
      MonoidWithZeroHomClass.toMonoidHomClass.{u_1, u_1, 0} hom α Real sourceOps targetOps like
        (MonoidWithZeroHom.monoidWithZeroHomClass.{u_1, 0} α Real sourceOps targetOps); :
    Eq.{1} Real (norm (Checked.inv.{u_1} α monoid a ha))
      (Checked.inv.{0} Real Real.instMonoid (norm a)
        (id.{0} (IsUnit.{0} Real Real.instMonoid (norm a))
          (IsUnit.map.{u_1, u_1, 0} hom α Real like monoid
            Real.instMonoid preserves map a ha))) :=
  map_inv₀.{u_1, 0, u_1} α Real hom monoid group like preserves map a ha
end_theorem

explicit_theorem @[simp]
nnnorm_inv.{u_1} {α : Type u_1}
    [_ as nring : NormedDivisionRing.{u_1} α]
    (a : α)
    let division := NormedDivisionRing.toDivisionRing.{u_1} α nring;
    let ring := DivisionRing.toRing.{u_1} α division;
    let monoid := Semiring.toMonoid.{u_1} α (Ring.toSemiring.{u_1} α ring);
    {ha : IsUnit.{u_1} α monoid a}
    let normed := NormedDivisionRing.toNormedRing.{u_1} α nring;
    let targetOps := instMulZeroOneClassOfSemiring.{0} NNReal NNReal.instSemiring;
    let seminormed := NormedRing.toSeminormedRing.{u_1} α normed;
    let group :=
      DivisionSemiring.toGroupWithZero.{0} NNReal
        (Semifield.toDivisionSemiring.{0} NNReal NNReal.instSemifield);
    let sourceOps :=
      instMulZeroOneClassOfSemiring.{u_1} α
        (Ring.toSemiring.{u_1} α (SeminormedRing.toRing.{u_1} α seminormed));
    let map := nnnormHom.{u_1} α seminormed
      (NormedDivisionRing.to_normOneClass.{u_1} α nring)
      (NormedDivisionRing.toNormMulClass.{u_1} α nring);
    let addGroup :=
      NonUnitalSeminormedRing.toSeminormedAddCommGroup.{u_1} α
        (NonUnitalNormedRing.toNonUnitalSeminormedRing.{u_1} α
          (NormedRing.toNonUnitalNormedRing.{u_1} α normed));
    let hom := MonoidWithZeroHom.{u_1, 0} α NNReal sourceOps targetOps;
    let like := MonoidWithZeroHom.funLike.{u_1, 0} α NNReal sourceOps targetOps;
    let nnnorm :=
      NNNorm.nnnorm.{u_1} α
        (SeminormedAddGroup.toNNNorm.{u_1} α
          (SeminormedAddCommGroup.toSeminormedAddGroup.{u_1} α addGroup));
    let preserves :=
      MonoidWithZeroHomClass.toMonoidHomClass.{u_1, u_1, 0} hom α NNReal sourceOps targetOps like
        (MonoidWithZeroHom.monoidWithZeroHomClass.{u_1, 0} α NNReal sourceOps targetOps); :
    Eq.{1} NNReal (nnnorm (Checked.inv.{u_1} α monoid a ha))
      (Checked.inv.{0} NNReal (Semiring.toMonoid.{0} NNReal NNReal.instSemiring) (nnnorm a)
        (id.{0} (IsUnit.{0} NNReal (Semiring.toMonoid.{0} NNReal NNReal.instSemiring) (nnnorm a))
          (IsUnit.map.{u_1, u_1, 0} hom α NNReal like monoid
            (Semiring.toMonoid.{0} NNReal NNReal.instSemiring) preserves map a ha))) :=
  map_inv₀.{u_1, 0, u_1} α NNReal hom monoid group like preserves map a ha
end_theorem

explicit_theorem @[simp]
enorm_inv.{u_1} {α : Type u_1} [_ as nring : NormedDivisionRing.{u_1} α]
    {a : α}
    let division := NormedDivisionRing.toDivisionRing.{u_1} α nring;
    let ring := DivisionRing.toRing.{u_1} α division;
    let semiring := Ring.toSemiring.{u_1} α ring;
    let monoid := Semiring.toMonoid.{u_1} α semiring;
    {ha : IsUnit.{u_1} α monoid a}
    let normed := NormedDivisionRing.toNormedRing.{u_1} α nring;
    let addGroup :=
      NonUnitalSeminormedRing.toSeminormedAddCommGroup.{u_1} α
        (NonUnitalNormedRing.toNonUnitalSeminormedRing.{u_1} α
          (NormedRing.toNonUnitalNormedRing.{u_1} α normed));
    let enorm := ENorm.enorm.{u_1} α
      (NNNorm.toENorm.{u_1} α
        (SeminormedAddGroup.toNNNorm.{u_1} α
          (SeminormedAddCommGroup.toSeminormedAddGroup.{u_1} α addGroup)));
    let aInv := Checked.inv.{u_1} α monoid a ha;
    let mul := Distrib.toMul.{u_1} α (instDistribOfSemiring.{u_1} α semiring);
    let product := HMul.hMul.{u_1, u_1, u_1} α α α (instHMul.{u_1} α mul) aInv a;
    let ennrealMul := HMul.hMul.{0, 0, 0} ENNReal ENNReal ENNReal
      (instHMul.{0} ENNReal
        (Distrib.toMul.{0} ENNReal (instDistribOfSemiring.{0} ENNReal
          (CommSemiring.toSemiring.{0} ENNReal ENNReal.instCommSemiring))));
    let one := MulOne.toOne.{u_1} α
      (MulOneClass.toMulOne.{u_1} α (Monoid.toMulOneClass.{u_1} α monoid));
    let oneα := OfNat.ofNat.{u_1} α 1 (One.toOfNat1.{u_1} α one);
    let oneENNReal := OfNat.ofNat.{0} ENNReal 1 (One.toOfNat1.{0} ENNReal ENNReal.instOne); :
    Eq.{1} ENNReal (enorm aInv) (Inv.inv.{0} ENNReal ENNReal.instInv (enorm a)) :=
  ENNReal.eq_inv_of_mul_eq_one_left (enorm aInv) (enorm a)
    (Eq.trans.{1} ENNReal (ennrealMul (enorm aInv) (enorm a)) (enorm product) oneENNReal
      (Eq.symm.{1} ENNReal (enorm product) (ennrealMul (enorm aInv) (enorm a))
        (enorm_mul.{u_1} α addGroup mul (NormedDivisionRing.toNormMulClass.{u_1} α nring) aInv a))
      (Eq.trans.{1} ENNReal (enorm product) (enorm oneα) oneENNReal
        (congrArg.{(u_1 + 1), 1} α ENNReal product oneα enorm (inv_mul_cancel₀.{u_1} α monoid a ha))
        (enorm_one.{u_1} α addGroup one (NormedDivisionRing.to_normOneClass.{u_1} α nring))))
end_theorem

explicit_theorem @[simp]
norm_zpow.{u_1} {α : Type u_1}
    [_ as nring : NormedDivisionRing.{u_1} α]
    (a : α) (n : Int)
    let lt := LT.lt.{0} Int Int.instLTInt;
    let zero := OfNat.ofNat.{0} Int 0 (instOfNat 0);
    let division := NormedDivisionRing.toDivisionRing.{u_1} α nring;
    let ring := DivisionRing.toRing.{u_1} α division;
    let monoid := Semiring.toMonoid.{u_1} α (Ring.toSemiring.{u_1} α ring);
    {h : lt n zero → IsUnit.{u_1} α monoid a}
    let normed := NormedDivisionRing.toNormedRing.{u_1} α nring;
    let targetOps := instMulZeroOneClassOfSemiring.{0} Real Real.semiring;
    let norm := Norm.norm.{u_1} α (NormedDivisionRing.toNorm.{u_1} α nring);
    let group := DivisionRing.toGroupWithZero.{0} Real Real.instDivisionRing;
    let seminormed := NormedRing.toSeminormedRing.{u_1} α normed;
    let sourceOps :=
      instMulZeroOneClassOfSemiring.{u_1} α
        (Ring.toSemiring.{u_1} α (SeminormedRing.toRing.{u_1} α seminormed));
    let map := normHom.{u_1} α seminormed
      (NormedDivisionRing.to_normOneClass.{u_1} α nring)
      (NormedDivisionRing.toNormMulClass.{u_1} α nring);
    let hom := MonoidWithZeroHom.{u_1, 0} α Real sourceOps targetOps;
    let like := MonoidWithZeroHom.funLike.{u_1, 0} α Real sourceOps targetOps;
    let preserves :=
      MonoidWithZeroHomClass.toMonoidHomClass.{u_1, u_1, 0} hom α Real sourceOps targetOps like
        (MonoidWithZeroHom.monoidWithZeroHomClass.{u_1, 0} α Real sourceOps targetOps); :
    Eq.{1} Real (norm (Checked.zpow.{u_1} α monoid a n h))
      (Checked.zpow.{0} Real Real.instMonoid (norm a) n
        (fun hn : lt n zero =>
          IsUnit.map.{u_1, u_1, 0} hom α Real like monoid
            Real.instMonoid
            preserves map a (h hn))) :=
  map_zpow₀.{u_1, 0, u_1} α Real hom monoid group like preserves map a n h
end_theorem

explicit_theorem @[simp]
nnnorm_zpow.{u_1} {α : Type u_1}
    [_ as nring : NormedDivisionRing.{u_1} α]
    (a : α) (n : Int)
    let lt := LT.lt.{0} Int Int.instLTInt;
    let zero := OfNat.ofNat.{0} Int 0 (instOfNat 0);
    let division := NormedDivisionRing.toDivisionRing.{u_1} α nring;
    let ring := DivisionRing.toRing.{u_1} α division;
    let monoid := Semiring.toMonoid.{u_1} α (Ring.toSemiring.{u_1} α ring);
    {h : lt n zero → IsUnit.{u_1} α monoid a}
    let normed := NormedDivisionRing.toNormedRing.{u_1} α nring;
    let targetOps := instMulZeroOneClassOfSemiring.{0} NNReal NNReal.instSemiring;
    let seminormed := NormedRing.toSeminormedRing.{u_1} α normed;
    let group :=
      DivisionSemiring.toGroupWithZero.{0} NNReal
        (Semifield.toDivisionSemiring.{0} NNReal NNReal.instSemifield);
    let sourceOps :=
      instMulZeroOneClassOfSemiring.{u_1} α
        (Ring.toSemiring.{u_1} α (SeminormedRing.toRing.{u_1} α seminormed));
    let map := nnnormHom.{u_1} α seminormed
      (NormedDivisionRing.to_normOneClass.{u_1} α nring)
      (NormedDivisionRing.toNormMulClass.{u_1} α nring);
    let addGroup :=
      NonUnitalSeminormedRing.toSeminormedAddCommGroup.{u_1} α
        (NonUnitalNormedRing.toNonUnitalSeminormedRing.{u_1} α
          (NormedRing.toNonUnitalNormedRing.{u_1} α normed));
    let hom := MonoidWithZeroHom.{u_1, 0} α NNReal sourceOps targetOps;
    let like := MonoidWithZeroHom.funLike.{u_1, 0} α NNReal sourceOps targetOps;
    let nnnorm :=
      NNNorm.nnnorm.{u_1} α
        (SeminormedAddGroup.toNNNorm.{u_1} α
          (SeminormedAddCommGroup.toSeminormedAddGroup.{u_1} α addGroup));
    let preserves :=
      MonoidWithZeroHomClass.toMonoidHomClass.{u_1, u_1, 0} hom α NNReal sourceOps targetOps like
        (MonoidWithZeroHom.monoidWithZeroHomClass.{u_1, 0} α NNReal sourceOps targetOps); :
    Eq.{1} NNReal (nnnorm (Checked.zpow.{u_1} α monoid a n h))
      (Checked.zpow.{0} NNReal (Semiring.toMonoid.{0} NNReal NNReal.instSemiring) (nnnorm a) n
        (fun hn : lt n zero =>
          IsUnit.map.{u_1, u_1, 0} hom α NNReal like monoid
            (Semiring.toMonoid.{0} NNReal NNReal.instSemiring)
            preserves map a (h hn))) :=
  map_zpow₀.{u_1, 0, u_1} α NNReal hom monoid group like preserves map a n h
end_theorem

explicit_theorem
dist_inv_inv₀.{u_1} {α : Type u_1} [_ as nring : NormedDivisionRing.{u_1} α]
    {z : α} {w : α}
    let division := NormedDivisionRing.toDivisionRing.{u_1} α nring;
    let ring := DivisionRing.toRing.{u_1} α division;
    let semiring := Ring.toSemiring.{u_1} α ring;
    let monoid := Semiring.toMonoid.{u_1} α semiring;
    {hz : IsUnit.{u_1} α monoid z} {hw : IsUnit.{u_1} α monoid w}
    let normed := NormedDivisionRing.toNormedRing.{u_1} α nring;
    let seminormed := NormedRing.toSeminormedRing.{u_1} α normed;
    let inv := Checked.inv.{u_1} α monoid;
    let zInv := inv z hz;
    let wInv := inv w hw;
    let addGroup :=
      NonUnitalSeminormedRing.toSeminormedAddCommGroup.{u_1} α
        (NonUnitalNormedRing.toNonUnitalSeminormedRing.{u_1} α
          (NormedRing.toNonUnitalNormedRing.{u_1} α normed));
    let mulα := HMul.hMul.{u_1, u_1, u_1} α α α
      (instHMul.{u_1} α (Distrib.toMul.{u_1} α (instDistribOfSemiring.{u_1} α semiring)));
    let addGroupWithOne := Ring.toAddGroupWithOne.{u_1} α ring;
    let sub := HSub.hSub.{u_1, u_1, u_1} α α α
      (instHSub.{u_1} α (SubNegMonoid.toSub.{u_1} α
        (AddGroup.toSubNegMonoid.{u_1} α (AddGroupWithOne.toAddGroup.{u_1} α addGroupWithOne))));
    let norm := Norm.norm.{u_1} α (NormedDivisionRing.toNorm.{u_1} α nring);
    let mulReal := HMul.hMul.{0, 0, 0} Real Real Real (instHMul.{0} Real Real.instMul);
    let metric := SeminormedRing.toPseudoMetricSpace.{u_1} α seminormed;
    let dist := Dist.dist.{u_1} α (PseudoMetricSpace.toDist.{u_1} α metric);
    let sourceOps := instMulZeroOneClassOfSemiring.{u_1} α
      (Ring.toSemiring.{u_1} α (SeminormedRing.toRing.{u_1} α seminormed));
    let targetOps := instMulZeroOneClassOfSemiring.{0} Real Real.semiring;
    let hom := MonoidWithZeroHom.{u_1, 0} α Real sourceOps targetOps;
    let like := MonoidWithZeroHom.funLike.{u_1, 0} α Real sourceOps targetOps;
    let preserves :=
      MonoidWithZeroHomClass.toMonoidHomClass.{u_1, u_1, 0} hom α Real sourceOps targetOps like
        (MonoidWithZeroHom.monoidWithZeroHomClass.{u_1, 0} α Real sourceOps targetOps);
    let map := normHom.{u_1} α seminormed
      (NormedDivisionRing.to_normOneClass.{u_1} α nring)
      (NormedDivisionRing.toNormMulClass.{u_1} α nring);
    let normIsUnit :=
      IsUnit.map.{u_1, u_1, 0} hom α Real like monoid Real.instMonoid
        preserves map;
    let normZ := norm z;
    let normW := norm w;
    let normZUnit := normIsUnit z hz;
    let normWUnit := normIsUnit w hw;
    let denominator := mulReal normZ normW;
    let denominatorUnit := IsUnit.mul.{0} Real Real.instMonoid normZ normW normZUnit normWUnit;
    let divReal := Checked.div.{0} Real Real.instMonoid;
    let invReal := Checked.inv.{0} Real Real.instMonoid;
    let distance := dist z w;
    let distanceInv := dist zInv wInv;
    let quotient := divReal distance denominator denominatorUnit;
    let difference := sub zInv wInv;
    let reverseDifference := sub w z;
    let inner := mulα zInv reverseDifference;
    let factored := mulα inner wInv;
    let normReverseDifference := norm reverseDifference;
    let normZInv := norm zInv;
    let normWInv := norm wInv;
    let productInvNorms := mulReal normZInv normWInv;
    let productNormInvs := mulReal (invReal normZ normZUnit) (invReal normW normWUnit);
    let combinedInverse := invReal denominator denominatorUnit;
    let trans := Eq.trans.{1} Real;
    let symm := Eq.symm.{1} Real;
    let congr := congrArg.{1, 1} Real Real;
    let congr₂ := congrArg₂.{1, 1, 1} Real Real Real
      (fun x : Real => fun y : Real => mulReal x y);
    let normMul := NormedDivisionRing.norm_mul.{u_1} α nring;
    let realCommMagma := NonUnitalNonAssocCommSemiring.toCommMagma.{0} Real
      (NonUnitalNonAssocCommRing.toNonUnitalNonAssocCommSemiring.{0} Real
        (NonUnitalCommRing.toNonUnitalNonAssocCommRing.{0} Real
          (CommRing.toNonUnitalCommRing.{0} Real Real.commRing)));
    let distanceToNorm :=
      trans distanceInv (norm difference) (norm factored)
        (dist_eq_norm.{u_1} α addGroup zInv wInv)
        (congrArg.{(u_1 + 1), 1} α Real difference factored norm
          (inv_sub_inv'.{u_1} α ring z w hz hw));
    let normOfProduct :=
      trans (norm factored) (mulReal (norm inner) normWInv)
        (mulReal (mulReal normZInv normReverseDifference) normWInv)
        (normMul inner wInv)
        (congr (norm inner) (mulReal normZInv normReverseDifference)
          (fun x : Real => mulReal x normWInv) (normMul zInv reverseDifference));
    let commuteFirst :=
      congr (mulReal normZInv normReverseDifference) (mulReal normReverseDifference normZInv)
        (fun x : Real => mulReal x normWInv)
        (mul_comm.{0} Real realCommMagma normZInv normReverseDifference);
    let replaceNorms :=
      congr₂ normReverseDifference distance productInvNorms productNormInvs
        (symm distance normReverseDifference (dist_eq_norm'.{u_1} α addGroup z w))
        (congr₂ normZInv (invReal normZ normZUnit) normWInv (invReal normW normWUnit)
          (norm_inv.{u_1} α nring z hz) (norm_inv.{u_1} α nring w hw));
    let combineInverses :=
      congr productNormInvs combinedInverse (fun x : Real => mulReal distance x)
        (symm combinedInverse productNormInvs
          (mul_inv₀.{0} Real Real.instCommMonoid normZ normW denominatorUnit)); :
    Eq.{1} Real distanceInv quotient :=
  trans distanceInv (norm factored) quotient distanceToNorm
    (trans (norm factored) (mulReal (mulReal normZInv normReverseDifference) normWInv) quotient
      normOfProduct
      (trans (mulReal (mulReal normZInv normReverseDifference) normWInv)
        (mulReal (mulReal normReverseDifference normZInv) normWInv) quotient commuteFirst
        (trans (mulReal (mulReal normReverseDifference normZInv) normWInv)
          (mulReal normReverseDifference productInvNorms) quotient
          (mul_assoc.{0} Real Real.instSemigroup normReverseDifference normZInv normWInv)
          (trans (mulReal normReverseDifference productInvNorms)
            (mulReal distance productNormInvs) quotient replaceNorms
            (trans (mulReal distance productNormInvs) (mulReal distance combinedInverse) quotient
              combineInverses
              (symm quotient (mulReal distance combinedInverse)
                (div_eq_mul_inv₀.{0} Real Real.instMonoid distance denominator
                  denominatorUnit)))))))
end_theorem

explicit_theorem
nndist_inv_inv₀.{u_1} {α : Type u_1} [_ as nring : NormedDivisionRing.{u_1} α]
    {z : α} {w : α}
    let division := NormedDivisionRing.toDivisionRing.{u_1} α nring;
    let ring := DivisionRing.toRing.{u_1} α division;
    let semiring := Ring.toSemiring.{u_1} α ring;
    let monoid := Semiring.toMonoid.{u_1} α semiring;
    {hz : IsUnit.{u_1} α monoid z} {hw : IsUnit.{u_1} α monoid w}
    let normed := NormedDivisionRing.toNormedRing.{u_1} α nring;
    let seminormed := NormedRing.toSeminormedRing.{u_1} α normed;
    let inv := Checked.inv.{u_1} α monoid;
    let zInv := inv z hz;
    let wInv := inv w hw;
    let addGroup :=
      NonUnitalSeminormedRing.toSeminormedAddCommGroup.{u_1} α
        (NonUnitalNormedRing.toNonUnitalSeminormedRing.{u_1} α
          (NormedRing.toNonUnitalNormedRing.{u_1} α normed));
    let norm := NNNorm.nnnorm.{u_1} α
      (SeminormedAddGroup.toNNNorm.{u_1} α
        (SeminormedAddCommGroup.toSeminormedAddGroup.{u_1} α addGroup));
    let mulNNReal := HMul.hMul.{0, 0, 0} NNReal NNReal NNReal
      (instHMul.{0} NNReal
        (Distrib.toMul.{0} NNReal (instDistribOfSemiring.{0} NNReal NNReal.instSemiring)));
    let metric := SeminormedRing.toPseudoMetricSpace.{u_1} α seminormed;
    let dist := Dist.dist.{u_1} α (PseudoMetricSpace.toDist.{u_1} α metric);
    let nnrealMonoid := Semiring.toMonoid.{0} NNReal NNReal.instSemiring;
    let sourceOps := instMulZeroOneClassOfSemiring.{u_1} α
      (Ring.toSemiring.{u_1} α (SeminormedRing.toRing.{u_1} α seminormed));
    let targetOps := instMulZeroOneClassOfSemiring.{0} NNReal NNReal.instSemiring;
    let hom := MonoidWithZeroHom.{u_1, 0} α NNReal sourceOps targetOps;
    let like := MonoidWithZeroHom.funLike.{u_1, 0} α NNReal sourceOps targetOps;
    let preserves :=
      MonoidWithZeroHomClass.toMonoidHomClass.{u_1, u_1, 0} hom α NNReal sourceOps targetOps like
        (MonoidWithZeroHom.monoidWithZeroHomClass.{u_1, 0} α NNReal sourceOps targetOps);
    let map := nnnormHom.{u_1} α seminormed
      (NormedDivisionRing.to_normOneClass.{u_1} α nring)
      (NormedDivisionRing.toNormMulClass.{u_1} α nring);
    let normIsUnit :=
      IsUnit.map.{u_1, u_1, 0} hom α NNReal like monoid nnrealMonoid
        preserves map;
    let nndist := NNDist.nndist.{u_1} α (PseudoMetricSpace.toNNDist.{u_1} α metric);
    let distance := nndist z w;
    let distanceInv := nndist zInv wInv;
    let denominator := mulNNReal (norm z) (norm w);
    let denominatorUnit := IsUnit.mul.{0} NNReal nnrealMonoid (norm z) (norm w)
      (normIsUnit z hz) (normIsUnit w hw);
    let quotient := Checked.div.{0} NNReal nnrealMonoid distance denominator denominatorUnit;
    let realDenominator := NNReal.toReal denominator;
    let realDenominatorUnit := GroupWithZero.isUnit_of_ne_zero.{0} Real
      (DivisionRing.toGroupWithZero.{0} Real Real.instDivisionRing) realDenominator
      (Iff.mpr
        (Ne.{1} Real realDenominator
          (OfNat.ofNat.{0} Real 0 (Zero.toOfNat0.{0} Real Real.instZero)))
        (Ne.{1} NNReal denominator (OfNat.ofNat.{0} NNReal 0
          (Zero.toOfNat0.{0} NNReal NNReal.instZero)))
        (NNReal.coe_ne_zero denominator)
        (IsUnit.ne_zero.{0} NNReal (Semiring.toMonoidWithZero.{0} NNReal NNReal.instSemiring)
          NNReal.instNontrivial denominator denominatorUnit));
    let realQuotient := Checked.div.{0} Real Real.instMonoid
      (NNReal.toReal distance) realDenominator realDenominatorUnit; :
    Eq.{1} NNReal distanceInv quotient :=
  NNReal.eq distanceInv quotient
    (Eq.trans.{1} Real (dist zInv wInv) realQuotient (NNReal.toReal quotient)
      (dist_inv_inv₀.{u_1} α nring z w hz hw)
      (Eq.symm.{1} Real (NNReal.toReal quotient) realQuotient
        (NNReal.coe_div distance denominator denominatorUnit)))
end_theorem

explicit_theorem
norm_commutator_sub_one_le.{u_1} {α : Type u_1} [_ as nring : NormedDivisionRing.{u_1} α]
    {a : α} {b : α}
    let division := NormedDivisionRing.toDivisionRing.{u_1} α nring;
    let ring := DivisionRing.toRing.{u_1} α division;
    let semiring := Ring.toSemiring.{u_1} α ring;
    let monoid := Semiring.toMonoid.{u_1} α semiring;
    {ha : IsUnit.{u_1} α monoid a} {hb : IsUnit.{u_1} α monoid b}
    let normed := NormedDivisionRing.toNormedRing.{u_1} α nring;
    let seminormed := NormedRing.toSeminormedRing.{u_1} α normed;
    let inv := Checked.inv.{u_1} α monoid;
    let aInv := inv a ha;
    let bInv := inv b hb;
    let mulα := HMul.hMul.{u_1, u_1, u_1} α α α
      (instHMul.{u_1} α (Distrib.toMul.{u_1} α (instDistribOfSemiring.{u_1} α semiring)));
    let addGroupWithOne := Ring.toAddGroupWithOne.{u_1} α ring;
    let sub := HSub.hSub.{u_1, u_1, u_1} α α α
      (instHSub.{u_1} α (SubNegMonoid.toSub.{u_1} α
        (AddGroup.toSubNegMonoid.{u_1} α (AddGroupWithOne.toAddGroup.{u_1} α addGroupWithOne))));
    let norm := Norm.norm.{u_1} α (NormedDivisionRing.toNorm.{u_1} α nring);
    let mulReal := HMul.hMul.{0, 0, 0} Real Real Real (instHMul.{0} Real Real.instMul);
    let one := OfNat.ofNat.{u_1} α 1
      (One.toOfNat1.{u_1} α
        (AddMonoidWithOne.toOne.{u_1} α
          (AddGroupWithOne.toAddMonoidWithOne.{u_1} α addGroupWithOne)));
    let two := OfNat.ofNat.{0} Real 2
      (instOfNatAtLeastTwo.{0} Real 2
        Real.instNatCast
        (Nat.instAtLeastTwoHAddOfNatOfNeZero (OfNat.ofNat.{0} Nat 1 (instOfNatNat 1))
          (Nat.instNeZeroSucc (OfNat.ofNat.{0} Nat 0 (instOfNatNat 0)))));
    let le := LE.le.{0} Real Real.instLE;
    let sourceOps := instMulZeroOneClassOfSemiring.{u_1} α
      (Ring.toSemiring.{u_1} α (SeminormedRing.toRing.{u_1} α seminormed));
    let targetOps := instMulZeroOneClassOfSemiring.{0} Real Real.semiring;
    let hom := MonoidWithZeroHom.{u_1, 0} α Real sourceOps targetOps;
    let like := MonoidWithZeroHom.funLike.{u_1, 0} α Real sourceOps targetOps;
    let preserves :=
      MonoidWithZeroHomClass.toMonoidHomClass.{u_1, u_1, 0} hom α Real sourceOps targetOps like
        (MonoidWithZeroHom.monoidWithZeroHomClass.{u_1, 0} α Real sourceOps targetOps);
    let map := normHom.{u_1} α seminormed
      (NormedDivisionRing.to_normOneClass.{u_1} α nring)
      (NormedDivisionRing.toNormMulClass.{u_1} α nring);
    let normIsUnit :=
      IsUnit.map.{u_1, u_1, 0} hom α Real like monoid Real.instMonoid
        preserves map;
    let invNorm := Checked.inv.{0} Real Real.instMonoid;
    let normAInv := norm aInv;
    let normBInv := norm bInv;
    let invNormA := invNorm (norm a) (normIsUnit a ha);
    let invNormB := invNorm (norm b) (normIsUnit b hb);
    let lhs := norm (sub (mulα (mulα (mulα a b) aInv) bInv) one);
    let bound := fun x : Real => fun y : Real =>
      le lhs (mulReal (mulReal (mulReal (mulReal two x) y) (norm (sub a one)))
        (norm (sub b one))); :
    le lhs (mulReal (mulReal (mulReal (mulReal two invNormA) invNormB) (norm (sub a one)))
      (norm (sub b one))) :=
  Eq.mp.{0} (bound normAInv normBInv) (bound invNormA invNormB)
    (congrArg₂.{1, 1, 1} Real Real Prop bound normAInv invNormA normBInv invNormB
      (norm_inv.{u_1} α nring a ha) (norm_inv.{u_1} α nring b hb))
    (norm_commutator_units_sub_one_le.{u_1} α seminormed
      (IsUnit.unit.{u_1} α monoid a ha) (IsUnit.unit.{u_1} α monoid b hb))
end_theorem

explicit_theorem
nnnorm_commutator_sub_one_le.{u_1} {α : Type u_1} [_ as nring : NormedDivisionRing.{u_1} α]
    {a : α} {b : α}
    let division := NormedDivisionRing.toDivisionRing.{u_1} α nring;
    let ring := DivisionRing.toRing.{u_1} α division;
    let semiring := Ring.toSemiring.{u_1} α ring;
    let monoid := Semiring.toMonoid.{u_1} α semiring;
    {ha : IsUnit.{u_1} α monoid a} {hb : IsUnit.{u_1} α monoid b}
    let normed := NormedDivisionRing.toNormedRing.{u_1} α nring;
    let seminormed := NormedRing.toSeminormedRing.{u_1} α normed;
    let inv := Checked.inv.{u_1} α monoid;
    let aInv := inv a ha;
    let bInv := inv b hb;
    let mulα := HMul.hMul.{u_1, u_1, u_1} α α α
      (instHMul.{u_1} α (Distrib.toMul.{u_1} α (instDistribOfSemiring.{u_1} α semiring)));
    let addGroupWithOne := Ring.toAddGroupWithOne.{u_1} α ring;
    let sub := HSub.hSub.{u_1, u_1, u_1} α α α
      (instHSub.{u_1} α (SubNegMonoid.toSub.{u_1} α
        (AddGroup.toSubNegMonoid.{u_1} α (AddGroupWithOne.toAddGroup.{u_1} α addGroupWithOne))));
    let addGroup :=
      NonUnitalSeminormedRing.toSeminormedAddCommGroup.{u_1} α
        (NonUnitalNormedRing.toNonUnitalSeminormedRing.{u_1} α
          (NormedRing.toNonUnitalNormedRing.{u_1} α normed));
    let norm := NNNorm.nnnorm.{u_1} α
      (SeminormedAddGroup.toNNNorm.{u_1} α
        (SeminormedAddCommGroup.toSeminormedAddGroup.{u_1} α addGroup));
    let mulNNReal := HMul.hMul.{0, 0, 0} NNReal NNReal NNReal
      (instHMul.{0} NNReal
        (Distrib.toMul.{0} NNReal (instDistribOfSemiring.{0} NNReal NNReal.instSemiring)));
    let one := OfNat.ofNat.{u_1} α 1
      (One.toOfNat1.{u_1} α
        (AddMonoidWithOne.toOne.{u_1} α
          (AddGroupWithOne.toAddMonoidWithOne.{u_1} α addGroupWithOne)));
    let two := OfNat.ofNat.{0} NNReal 2
      (instOfNatAtLeastTwo.{0} NNReal 2
        (AddMonoidWithOne.toNatCast.{0} NNReal
          (AddCommMonoidWithOne.toAddMonoidWithOne.{0} NNReal
            (NonAssocSemiring.toAddCommMonoidWithOne.{0} NNReal
              (Semiring.toNonAssocSemiring.{0} NNReal NNReal.instSemiring))))
        (Nat.instAtLeastTwoHAddOfNatOfNeZero (OfNat.ofNat.{0} Nat 1 (instOfNatNat 1))
          (Nat.instNeZeroSucc (OfNat.ofNat.{0} Nat 0 (instOfNatNat 0)))));
    let nnrealMonoid := Semiring.toMonoid.{0} NNReal NNReal.instSemiring;
    let le := LE.le.{0} NNReal
      (Preorder.toLE.{0} NNReal (PartialOrder.toPreorder.{0} NNReal NNReal.instPartialOrder));
    let sourceOps := instMulZeroOneClassOfSemiring.{u_1} α
      (Ring.toSemiring.{u_1} α (SeminormedRing.toRing.{u_1} α seminormed));
    let targetOps := instMulZeroOneClassOfSemiring.{0} NNReal NNReal.instSemiring;
    let hom := MonoidWithZeroHom.{u_1, 0} α NNReal sourceOps targetOps;
    let like := MonoidWithZeroHom.funLike.{u_1, 0} α NNReal sourceOps targetOps;
    let preserves :=
      MonoidWithZeroHomClass.toMonoidHomClass.{u_1, u_1, 0} hom α NNReal sourceOps targetOps like
        (MonoidWithZeroHom.monoidWithZeroHomClass.{u_1, 0} α NNReal sourceOps targetOps);
    let map := nnnormHom.{u_1} α seminormed
      (NormedDivisionRing.to_normOneClass.{u_1} α nring)
      (NormedDivisionRing.toNormMulClass.{u_1} α nring);
    let normIsUnit :=
      IsUnit.map.{u_1, u_1, 0} hom α NNReal like monoid nnrealMonoid
        preserves map;
    let invNorm := Checked.inv.{0} NNReal nnrealMonoid;
    let normAInv := norm aInv;
    let normBInv := norm bInv;
    let invNormA := invNorm (norm a) (normIsUnit a ha);
    let invNormB := invNorm (norm b) (normIsUnit b hb);
    let lhs := norm (sub (mulα (mulα (mulα a b) aInv) bInv) one);
    let bound := fun x : NNReal => fun y : NNReal =>
      le lhs (mulNNReal (mulNNReal (mulNNReal (mulNNReal two x) y) (norm (sub a one)))
        (norm (sub b one))); :
    le lhs (mulNNReal (mulNNReal (mulNNReal (mulNNReal two invNormA) invNormB) (norm (sub a one)))
      (norm (sub b one))) :=
  Eq.mp.{0} (bound normAInv normBInv) (bound invNormA invNormB)
    (congrArg₂.{1, 1, 1} NNReal NNReal Prop bound normAInv invNormA normBInv invNormB
      (nnnorm_inv.{u_1} α nring a ha) (nnnorm_inv.{u_1} α nring b hb))
    (nnnorm_commutator_units_sub_one_le.{u_1} α seminormed
      (IsUnit.unit.{u_1} α monoid a ha) (IsUnit.unit.{u_1} α monoid b hb))
end_theorem

namespace NormedDivisionRing

explicit_theorem
norm_eq_one_iff_ne_zero_of_discrete.{u_3} {𝕜 : Type u_3}
    [_ as nring : NormedDivisionRing.{u_3} 𝕜]
    let normed := NormedDivisionRing.toNormedRing.{u_3} 𝕜 nring;
    let seminormed := NormedRing.toSeminormedRing.{u_3} 𝕜 normed;
    let metric := SeminormedRing.toPseudoMetricSpace.{u_3} 𝕜 seminormed;
    let topology :=
      UniformSpace.toTopologicalSpace.{u_3} 𝕜 (PseudoMetricSpace.toUniformSpace.{u_3} 𝕜 metric);
    [_ as discrete : DiscreteTopology.{u_3} 𝕜 topology]
    {x : 𝕜}
    let division := NormedDivisionRing.toDivisionRing.{u_3} 𝕜 nring;
    let group := DivisionRing.toGroupWithZero.{u_3} 𝕜 division;
    let ring := DivisionRing.toRing.{u_3} 𝕜 division;
    let semiring := Ring.toSemiring.{u_3} 𝕜 ring;
    let monoid := Semiring.toMonoid.{u_3} 𝕜 semiring;
    let monoidWithZero := Semiring.toMonoidWithZero.{u_3} 𝕜 semiring;
    let zero := OfNat.ofNat.{u_3} 𝕜 0
      (Zero.toOfNat0.{u_3} 𝕜 (MulZeroClass.toZero.{u_3} 𝕜
        (instMulZeroClassOfSemiring.{u_3} 𝕜 semiring)));
    let addSeminormed := SeminormedAddCommGroup.toSeminormedAddGroup.{u_3} 𝕜
      (NonUnitalSeminormedRing.toSeminormedAddCommGroup.{u_3} 𝕜
        (NonUnitalNormedRing.toNonUnitalSeminormedRing.{u_3} 𝕜
          (NormedRing.toNonUnitalNormedRing.{u_3} 𝕜 normed)));
    let norm := Norm.norm.{u_3} 𝕜 (NormedDivisionRing.toNorm.{u_3} 𝕜 nring);
    let dist := Dist.dist.{u_3} 𝕜 (PseudoMetricSpace.toDist.{u_3} 𝕜 metric);
    let pow := HPow.hPow.{u_3, 0, u_3} 𝕜 Nat 𝕜
      (instHPow.{u_3, 0} 𝕜 Nat (NPow.toPow.{u_3} 𝕜 (Monoid.toNPow.{u_3} 𝕜 monoid)));
    let normMul := NormedDivisionRing.toNormMulClass.{u_3} 𝕜 nring;
    let reduced := isReduced_of_noZeroDivisors.{u_3} 𝕜 monoidWithZero
      (NormMulClass.toNoZeroDivisors.{u_3} 𝕜 normed normMul);
    let unit := IsUnit.{u_3} 𝕜 monoid;
    let inv := Checked.inv.{u_3} 𝕜 monoid;
    let eq := Eq.{(u_3 + 1)} 𝕜;
    let ne := Ne.{(u_3 + 1)} 𝕜;
    let realEq := Eq.{1} Real;
    let realLt := LT.lt.{0} Real Real.instLT;
    let realZero := OfNat.ofNat.{0} Real 0 (Zero.toOfNat0.{0} Real Real.instZero);
    let realOne := OfNat.ofNat.{0} Real 1 (One.toOfNat1.{0} Real Real.instOne);
    let realPow := HPow.hPow.{0, 0, 0} Real Nat Real
      (instHPow.{0, 0} Real Nat (NPow.toPow.{0} Real (Monoid.toNPow.{0} Real Real.instMonoid)));
    let realMulZero := instMulZeroClassOfSemiring.{0} Real Real.semiring;
    let realGroup := DivisionRing.toGroupWithZero.{0} Real Real.instDivisionRing;
    let positiveMul := PosMulReflectLE.toPosMulReflectLT.{0} Real realMulZero Real.partialOrder
      (PosMulStrictMono.toPosMulReflectLE.{0} Real (MulZeroClass.toMul.{0} Real realMulZero)
        (MulZeroClass.toZero.{0} Real realMulZero) Real.linearOrder
        (IsStrictOrderedRing.toPosMulStrictMono.{0} Real Real.semiring Real.partialOrder
          Real.instIsStrictOrderedRing));
    let addOfLE := AddGroup.existsAddOfLE.{0} Real Real.instAddGroup Real.instLE;
    let singleton := Singleton.singleton.{u_3, u_3} 𝕜 (Set.{u_3} 𝕜)
      (Set.instSingletonSet.{u_3} 𝕜) zero;
    let isolatesZero := fun ε : Real => ∀ y : 𝕜, realLt (dist y zero) ε → eq y zero;
    let radius := fun ε : Real => And (realLt realZero ε) (isolatesZero ε);
    let normIsOne := realEq (norm x) realOne; :
    Iff normIsOne (ne x zero) :=
  Iff.intro normIsOne (ne x zero)
    (fun hn : normIsOne => fun hz : eq x zero =>
      zero_ne_one.{0} Real Real.instZero Real.instOne
        (NeZero.one.{0} Real (instMulZeroOneClassOfSemiring.{0} Real Real.semiring)
          Real.instNontrivial)
        (Eq.trans.{1} Real realZero (norm x) realOne
          (Eq.symm.{1} Real (norm x) realZero
            (Eq.trans.{1} Real (norm x) (norm zero) realZero
              (congrArg.{(u_3 + 1), 1} 𝕜 Real x zero norm hz)
              (norm_zero.{u_3} 𝕜 addSeminormed))) hn))
    (fun hx : ne x zero =>
      have noSmallNorm : ∀ y : 𝕜, ne y zero → realLt (norm y) realOne → False :=
        fun y : 𝕜 => fun hy : ne y zero => fun hlt : realLt (norm y) realOne =>
          Exists.elim.{1} Real radius False
            (Iff.mp (IsOpen.{u_3} 𝕜 topology singleton) (Exists.{1} Real radius)
              (Metric.isOpen_singleton_iff.{u_3} 𝕜 metric zero)
              (isOpen_discrete.{u_3} 𝕜 topology discrete singleton))
            (fun ε : Real => fun hε : radius ε =>
              Exists.elim.{1} Nat (fun k : Nat => realLt (realPow (norm y) k) ε) False
                (exists_pow_lt_of_lt_one.{0} Real (Field.toSemifield.{0} Real Real.instField)
                  Real.linearOrder Real.instIsStrictOrderedRing Real.instArchimedean ε (norm y)
                  addOfLE (And.left (realLt realZero ε) (isolatesZero ε) hε) hlt)
                (fun k : Nat => fun hk : realLt (realPow (norm y) k) ε =>
                  pow_ne_zero.{u_3} 𝕜 monoidWithZero y reduced k hy
                    (And.right (realLt realZero ε) (isolatesZero ε) hε (pow y k)
                      (lt_of_eq_of_lt.{0} Real (dist (pow y k) zero) (realPow (norm y) k)
                        ε Real.instLT
                        (Eq.trans.{1} Real (dist (pow y k) zero) (norm (pow y k))
                          (realPow (norm y) k) (dist_zero_right.{u_3} 𝕜 addSeminormed (pow y k))
                          (norm_pow.{u_3} 𝕜 seminormed
                            (NormedDivisionRing.to_normOneClass.{u_3} 𝕜 nring) normMul y k)) hk))));
      le_antisymm.{0} Real Real.partialOrder (norm x) realOne
        (le_of_not_gt.{0} Real Real.linearOrder (norm x) realOne
          (fun hgt : realLt realOne (norm x) =>
            have hxUnit : unit x := Iff.mpr (unit x) (ne x zero)
              (isUnit_iff_ne_zero.{u_3} 𝕜 group x) hx;
            have hnUnit : IsUnit.{0} Real Real.instMonoid (norm x) :=
              Iff.mpr (IsUnit.{0} Real Real.instMonoid (norm x)) (Ne.{1} Real (norm x) realZero)
                (isUnit_iff_ne_zero.{0} Real realGroup (norm x))
                (ne_of_gt.{0} Real Real.instPreorder (norm x) realZero
                  (lt_trans.{0} Real Real.instPreorder realZero realOne (norm x)
                    Real.zero_lt_one hgt));
            noSmallNorm (inv x hxUnit)
              (inv_ne_zero.{u_3} 𝕜 monoidWithZero x
                (IsDomain.toNontrivial.{u_3} 𝕜 semiring (DivisionRing.isDomain.{u_3} 𝕜 division))
                hxUnit)
              (lt_of_eq_of_lt.{0} Real (norm (inv x hxUnit)) (Checked.inv.{0} Real Real.instMonoid
                (norm x) hnUnit) realOne Real.instLT (norm_inv.{u_3} 𝕜 nring x hxUnit)
                (inv_lt_one_of_one_lt₀.{0} Real realGroup Real.partialOrder positiveMul (norm x)
                  Real.instZeroLEOneClass hgt))))
        (le_of_not_gt.{0} Real Real.linearOrder realOne (norm x) (noSmallNorm x hx)))
end_theorem

explicit_theorem @[simp]
norm_le_one_of_discrete.{u_3} {𝕜 : Type u_3}
    [_ as nring : NormedDivisionRing.{u_3} 𝕜]
    let normed := NormedDivisionRing.toNormedRing.{u_3} 𝕜 nring;
    let metric :=
      SeminormedRing.toPseudoMetricSpace.{u_3} 𝕜 (NormedRing.toSeminormedRing.{u_3} 𝕜 normed);
    let topology :=
      UniformSpace.toTopologicalSpace.{u_3} 𝕜 (PseudoMetricSpace.toUniformSpace.{u_3} 𝕜 metric);
    [_ as discrete : DiscreteTopology.{u_3} 𝕜 topology]
    (x : 𝕜)
    let norm := Norm.norm.{u_3} 𝕜 (NormedDivisionRing.toNorm.{u_3} 𝕜 nring);
    let addSeminormed := SeminormedAddCommGroup.toSeminormedAddGroup.{u_3} 𝕜
      (NonUnitalSeminormedRing.toSeminormedAddCommGroup.{u_3} 𝕜
        (NonUnitalNormedRing.toNonUnitalSeminormedRing.{u_3} 𝕜
          (NormedRing.toNonUnitalNormedRing.{u_3} 𝕜 normed)));
    let semiring := Ring.toSemiring.{u_3} 𝕜
      (DivisionRing.toRing.{u_3} 𝕜 (NormedDivisionRing.toDivisionRing.{u_3} 𝕜 nring));
    let zero := OfNat.ofNat.{u_3} 𝕜 0
      (Zero.toOfNat0.{u_3} 𝕜 (MulZeroClass.toZero.{u_3} 𝕜
        (instMulZeroClassOfSemiring.{u_3} 𝕜 semiring)));
    let eqZero := Eq.{(u_3 + 1)} 𝕜 x zero;
    let neZero := Ne.{(u_3 + 1)} 𝕜 x zero;
    let realZero := OfNat.ofNat.{0} Real 0 (Zero.toOfNat0.{0} Real Real.instZero);
    let realOne := OfNat.ofNat.{0} Real 1 (One.toOfNat1.{0} Real Real.instOne);
    let normLeOne := LE.le.{0} Real Real.instLE (norm x) realOne; :
    normLeOne :=
  Or.elim eqZero neZero normLeOne (eq_or_ne.{(u_3 + 1)} 𝕜 x zero)
    (fun hz : eqZero =>
      le_of_eq_of_le.{0} Real (norm x) realZero realOne Real.instLE
        (Eq.trans.{1} Real (norm x) (norm zero) realZero
          (congrArg.{(u_3 + 1), 1} 𝕜 Real x zero norm hz) (norm_zero.{u_3} 𝕜 addSeminormed))
        (zero_le_one.{0} Real Real.instZero Real.instOne Real.instLE Real.instZeroLEOneClass))
    (fun hn : neZero =>
      le_of_eq.{0} Real Real.instPreorder (norm x) realOne
        (Iff.mpr (Eq.{1} Real (norm x) realOne) neZero
          (NormedDivisionRing.norm_eq_one_iff_ne_zero_of_discrete.{u_3} 𝕜 nring discrete x) hn))
end_theorem

explicit_theorem
unitClosedBall_eq_univ_of_discrete.{u_3} {𝕜 : Type u_3}
    [_ as nring : NormedDivisionRing.{u_3} 𝕜]
    let normed := NormedDivisionRing.toNormedRing.{u_3} 𝕜 nring;
    let metric :=
      SeminormedRing.toPseudoMetricSpace.{u_3} 𝕜 (NormedRing.toSeminormedRing.{u_3} 𝕜 normed);
    let topology :=
      UniformSpace.toTopologicalSpace.{u_3} 𝕜 (PseudoMetricSpace.toUniformSpace.{u_3} 𝕜 metric);
    [_ as discrete : DiscreteTopology.{u_3} 𝕜 topology]
    let semiring := Ring.toSemiring.{u_3} 𝕜
      (DivisionRing.toRing.{u_3} 𝕜 (NormedDivisionRing.toDivisionRing.{u_3} 𝕜 nring));
    let zero := OfNat.ofNat.{u_3} 𝕜 0
      (Zero.toOfNat0.{u_3} 𝕜 (MulZeroClass.toZero.{u_3} 𝕜
        (instMulZeroClassOfSemiring.{u_3} 𝕜 semiring)));
    let addSeminormed := SeminormedAddCommGroup.toSeminormedAddGroup.{u_3} 𝕜
      (NonUnitalSeminormedRing.toSeminormedAddCommGroup.{u_3} 𝕜
        (NonUnitalNormedRing.toNonUnitalSeminormedRing.{u_3} 𝕜
          (NormedRing.toNonUnitalNormedRing.{u_3} 𝕜 normed)));
    let realOne := OfNat.ofNat.{0} Real 1 (One.toOfNat1.{0} Real Real.instOne);
    let closedBall := Metric.closedBall.{u_3} 𝕜 metric zero realOne;
    let mem := Membership.mem.{u_3, u_3} 𝕜 (Set.{u_3} 𝕜) (Set.instMembership.{u_3} 𝕜);
    let eqUniv := Eq.{(u_3 + 1)} (Set.{u_3} 𝕜) closedBall (Set.univ.{u_3} 𝕜);
    let norm := Norm.norm.{u_3} 𝕜 (NormedDivisionRing.toNorm.{u_3} 𝕜 nring);
    let le := LE.le.{0} Real Real.instLE; :
    eqUniv :=
  Iff.mpr eqUniv (∀ x : 𝕜, mem closedBall x) (Set.eq_univ_iff_forall.{u_3} 𝕜 closedBall)
    (fun x : 𝕜 =>
      Iff.mpr (mem closedBall x) (le (norm x) realOne)
        (mem_closedBall_zero_iff.{u_3} 𝕜 addSeminormed x realOne)
        (NormedDivisionRing.norm_le_one_of_discrete.{u_3} 𝕜 nring discrete x))
end_theorem

end NormedDivisionRing
