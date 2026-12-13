/-
Copyright (c) 2018 Patrick Massot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Massot, Johannes Hölzl
-/
module

public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import Mathlib.Analysis.Normed.Ring.Basic
meta import Mathlib.Lean.Elab.PriorityIndependent.ExplicitTheorems

/-!
# Normed division rings and fields

In this file we define normed fields, and (more generally) normed division rings. We also prove
some theorems about these definitions.

Some useful results that relate the topology of the normed field to the discrete topology include:
* `norm_eq_one_iff_ne_zero_of_discrete`

Methods for constructing a normed field instance from a given real absolute value on a field are
given in:
* AbsoluteValue.toNormedField
-/

@[expose] public section

-- Guard against import creep.
assert_not_exists AddChar comap_norm_atTop DilationEquiv Finset.sup_mul_le_mul_sup_of_nonneg
  IsOfFinOrder Isometry.norm_map_of_map_one NNReal.isOpen_Ico_zero Rat.norm_cast_real
  RestrictScalars

variable {α β : Type*}

open Filter
open scoped Topology NNReal ENNReal

/-- A normed division ring is a division ring endowed with a seminorm which satisfies the equality
`‖x y‖ = ‖x‖ ‖y‖`. -/
class NormedDivisionRing (α : Type*) extends Norm α, DivisionRing α, MetricSpace α where
  /-- The distance is induced by the norm. -/
  dist_eq : ∀ x y, dist x y = norm (-x + y)
  /-- The norm is multiplicative. -/
  protected norm_mul : ∀ a b, norm (a * b) = norm a * norm b

-- see Note [lower instance priority]
attribute [instance 10] NormedDivisionRing.toDivisionRing

-- see Note [lower instance priority]
/-- A normed division ring is a normed ring. -/
instance (priority := 100) NormedDivisionRing.toNormedRing [β : NormedDivisionRing α] :
    NormedRing α :=
  { β with norm_mul_le a b := (NormedDivisionRing.norm_mul a b).le }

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

section NormedDivisionRing

variable [NormedDivisionRing α] {a b : α}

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

macro_rules | `(tactic| checked_nonzero) => `(tactic|
    solve
    | assumption
    | ((with_reducible apply norm_ne_zero_iff.mpr); checked_nonzero)
    | ((with_reducible apply nnnorm_ne_zero_iff.mpr); checked_nonzero))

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

@[simp]
lemma enorm_inv {a : α} {ha : IsUnit a} : ‖a⁻¹‖ₑ = ‖a‖ₑ⁻¹ :=
  ENNReal.eq_inv_of_mul_eq_one_left <| by rw [← enorm_mul, inv_mul_cancel₀, enorm_one]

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

theorem dist_inv_inv₀ {z w : α} {hz : IsUnit z} {hw : IsUnit w} :
    dist z⁻¹ w⁻¹ = dist z w / (‖z‖ * ‖w‖) := by
  rw [dist_eq_norm, inv_sub_inv', norm_mul, norm_mul, norm_inv, norm_inv, mul_comm ‖z‖⁻¹,
    mul_assoc, dist_eq_norm', div_eq_mul_inv₀, mul_inv₀]

theorem nndist_inv_inv₀ {z w : α} {hz : IsUnit z} {hw : IsUnit w} :
    nndist z⁻¹ w⁻¹ = nndist z w / (‖z‖₊ * ‖w‖₊) :=
  NNReal.eq <| by
    simp only [NNReal.coe_div, NNReal.coe_mul, coe_nnnorm, coe_nndist, dist_inv_inv₀]

lemma norm_commutator_sub_one_le {ha : IsUnit a} {hb : IsUnit b} :
    ‖a * b * a⁻¹ * b⁻¹ - 1‖ ≤ 2 * ‖a‖⁻¹ * ‖b‖⁻¹ * ‖a - 1‖ * ‖b - 1‖ := by
  rw [← norm_inv a (ha := ha), ← norm_inv b (ha := hb)]
  exact norm_commutator_units_sub_one_le ha.unit hb.unit

lemma nnnorm_commutator_sub_one_le {ha : IsUnit a} {hb : IsUnit b} :
    ‖a * b * a⁻¹ * b⁻¹ - 1‖₊ ≤ 2 * ‖a‖₊⁻¹ * ‖b‖₊⁻¹ * ‖a - 1‖₊ * ‖b - 1‖₊ := by
  rw [← nnnorm_inv a (ha := ha), ← nnnorm_inv b (ha := hb)]
  exact nnnorm_commutator_units_sub_one_le ha.unit hb.unit

namespace NormedDivisionRing

section Discrete

variable {𝕜 : Type*} [NormedDivisionRing 𝕜] [DiscreteTopology 𝕜]

lemma norm_eq_one_iff_ne_zero_of_discrete {x : 𝕜} : ‖x‖ = 1 ↔ x ≠ 0 := by
  constructor <;> intro hx
  · contrapose! hx
    simp [hx]
  · have : IsOpen {(0 : 𝕜)} := isOpen_discrete {0}
    simp_rw [Metric.isOpen_singleton_iff, dist_eq_norm, sub_zero] at this
    obtain ⟨ε, εpos, h'⟩ := this
    wlog! h : ‖x‖ < 1 generalizing 𝕜 with H
    · rcases h.eq_or_lt with h | h
      · rw [h]
      have hi : ‖x⁻¹‖ < 1 := by
        rw [norm_inv]
        exact inv_lt_one_of_one_lt₀ h
      have hi1 : ‖x⁻¹‖ = 1 := H inv_ne_zero h' hi
      rwa [norm_inv, inv_eq_one₀] at hi1
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ‖x‖ ^ k < ε := exists_pow_lt_of_lt_one εpos h
    rw [← norm_pow] at hk
    specialize h' _ hk
    simp [hx] at h'

@[simp]
lemma norm_le_one_of_discrete
    (x : 𝕜) : ‖x‖ ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · simp [norm_eq_one_iff_ne_zero_of_discrete.mpr hx]

lemma unitClosedBall_eq_univ_of_discrete : (Metric.closedBall 0 1 : Set 𝕜) = Set.univ := by
  ext
  simp

end Discrete

end NormedDivisionRing

end NormedDivisionRing

/-- A normed field is a field with a norm satisfying ‖x y‖ = ‖x‖ ‖y‖. -/
class NormedField (α : Type*) extends Norm α, Field α, MetricSpace α where
  /-- The distance is induced by the norm. -/
  dist_eq : ∀ x y, dist x y = norm (-x + y)
  /-- The norm is multiplicative. -/
  protected norm_mul : ∀ a b, norm (a * b) = norm a * norm b

-- see Note [lower instance priority]
attribute [instance 10] NormedField.toField

/-- A nontrivially normed field is a normed field in which there is an element of norm different
from `0` and `1`. This makes it possible to bring any element arbitrarily close to `0` by
multiplication by the powers of any element, and thus to relate algebra and topology. -/
class NontriviallyNormedField (α : Type*) extends NormedField α where
  /-- The norm attains a value exceeding 1. -/
  non_trivial : ∃ x : α, 1 < ‖x‖

/-- A densely normed field is a normed field for which the image of the norm is dense in `ℝ≥0`,
which means it is also nontrivially normed. However, not all nontrivially normed fields are densely
normed; in particular, the `Padic`s exhibit this fact. -/
class DenselyNormedField (α : Type*) extends NormedField α where
  /-- The range of the norm is dense in the collection of nonnegative real numbers. -/
  lt_norm_lt : ∀ x y : ℝ, 0 ≤ x → x < y → ∃ a : α, x < ‖a‖ ∧ ‖a‖ < y

section NormedField

/-- A densely normed field is always a nontrivially normed field.
See note [lower instance priority]. -/
instance (priority := 100) DenselyNormedField.toNontriviallyNormedField [DenselyNormedField α] :
    NontriviallyNormedField α where
  non_trivial :=
    let ⟨a, h, _⟩ := DenselyNormedField.lt_norm_lt 1 2 zero_le_one one_lt_two
    ⟨a, h⟩

variable [NormedField α]

-- see Note [lower instance priority]
instance (priority := 100) NormedField.toNormedDivisionRing : NormedDivisionRing α :=
  { ‹NormedField α› with }

-- see Note [lower instance priority]
instance (priority := 100) NormedField.toNormedCommRing : NormedCommRing α :=
  { ‹NormedField α› with norm_mul_le a b := (norm_mul a b).le }

end NormedField

namespace NormedField

section Nontrivially

variable (α) [NontriviallyNormedField α]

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

theorem exists_lt_norm (r : ℝ) : ∃ x : α, r < ‖x‖ :=
  let ⟨w, hw⟩ := exists_one_lt_norm α
  let ⟨n, hn⟩ := pow_unbounded_of_one_lt r hw
  ⟨w ^ n, by rwa [norm_pow]⟩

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

theorem exists_lt_enorm {r : ℝ≥0∞} (hr : r ≠ ∞) : ∃ x : α, r < ‖x‖ₑ := by
  lift r to ℝ≥0 using hr
  exact mod_cast exists_lt_nnnorm α r

theorem exists_norm_lt {r : ℝ} (hr : 0 < r) : ∃ x : α, 0 < ‖x‖ ∧ ‖x‖ < r := by
  obtain ⟨w, hw⟩ := exists_lt_norm α r⁻¹
  have hw₀ : 0 < ‖w‖ := (inv_pos_of_pos hr).trans hw
  have hw' : w ≠ 0 := norm_pos_iff.mp hw₀
  refine ⟨w⁻¹, ?_, ?_⟩ <;> rw [norm_inv]
  exacts [inv_pos_of_pos hw₀, (inv_lt_comm₀ hr hw₀).mp hw]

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

/-- TODO: merge with `_root_.exists_enorm_lt`. -/
theorem exists_enorm_lt {r : ℝ≥0∞} (hr : 0 < r) : ∃ x : α, 0 < ‖x‖ₑ ∧ ‖x‖ₑ < r :=
  match r with
  | ∞ => exists_one_lt_enorm α |>.imp fun _ hx => ⟨zero_le_one.trans_lt hx, ENNReal.coe_lt_top⟩
  | (r : ℝ≥0) => exists_nnnorm_lt α (ENNReal.coe_pos.mp hr) |>.imp fun _ =>
    And.imp ENNReal.coe_pos.mpr ENNReal.coe_lt_coe.mpr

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

variable {α}

@[instance]
theorem nhdsNE_neBot (x : α) : NeBot (𝓝[≠] x) := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  rintro ε ε0
  rcases exists_norm_lt α ε0 with ⟨b, hb0, hbε⟩
  refine ⟨x + b, mt (Set.mem_singleton_iff.trans add_eq_left).1 <| norm_pos_iff.1 hb0, ?_⟩
  rwa [dist_comm, dist_eq_norm, add_sub_cancel_left]

@[instance]
theorem nhdsWithin_isUnit_neBot : NeBot (𝓝[{ x : α | IsUnit x }] 0) := by
  simpa only [isUnit_iff_ne_zero] using! nhdsNE_neBot (0 : α)

end Nontrivially

section Densely

variable (α) [DenselyNormedField α]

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

theorem exists_lt_nnnorm_lt {r₁ r₂ : ℝ≥0} (h : r₁ < r₂) : ∃ x : α, r₁ < ‖x‖₊ ∧ ‖x‖₊ < r₂ :=
  mod_cast exists_lt_norm_lt α r₁.prop h

instance denselyOrdered_range_norm : DenselyOrdered (Set.range (norm : α → ℝ)) where
  dense := by
    rintro ⟨-, x, rfl⟩ ⟨-, y, rfl⟩ hxy
    let ⟨z, h⟩ := exists_lt_norm_lt α (norm_nonneg _) hxy
    exact ⟨⟨‖z‖, z, rfl⟩, h⟩

instance denselyOrdered_range_nnnorm : DenselyOrdered (Set.range (nnnorm : α → ℝ≥0)) where
  dense := by
    rintro ⟨-, x, rfl⟩ ⟨-, y, rfl⟩ hxy
    let ⟨z, h⟩ := exists_lt_nnnorm_lt α hxy
    exact ⟨⟨‖z‖₊, z, rfl⟩, h⟩

end Densely

end NormedField

/-- A normed field is nontrivially normed
provided that the norm of some nonzero element is not one. -/
@[instance_reducible]
def NontriviallyNormedField.ofNormNeOne {𝕜 : Type*} [h' : NormedField 𝕜]
    (h : ∃ x : 𝕜, x ≠ 0 ∧ ‖x‖ ≠ 1) : NontriviallyNormedField 𝕜 where
  toNormedField := h'
  non_trivial := by
    rcases h with ⟨x, hx, hx1⟩
    rcases hx1.lt_or_gt with hlt | hlt
    · use x⁻¹
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.2 hx)).2 hlt
    · exact ⟨x, hlt⟩

instance Real.normedField : NormedField ℝ :=
  { Real.normedAddCommGroup, Real.instField with
    norm_mul := abs_mul }

instance Real.denselyNormedField : DenselyNormedField ℝ where
  lt_norm_lt _ _ h₀ hr :=
    let ⟨x, h⟩ := exists_between hr
    ⟨x, by rwa [Real.norm_eq_abs, abs_of_nonneg (h₀.trans h.1.le)]⟩

namespace Real

theorem toNNReal_mul_nnnorm {x : ℝ} (y : ℝ) (hx : 0 ≤ x) : x.toNNReal * ‖y‖₊ = ‖x * y‖₊ := by
  ext
  simp only [NNReal.coe_mul, nnnorm_mul, coe_nnnorm, Real.toNNReal_of_nonneg, norm_of_nonneg, hx,
    NNReal.coe_mk]

theorem nnnorm_mul_toNNReal (x : ℝ) {y : ℝ} (hy : 0 ≤ y) : ‖x‖₊ * y.toNNReal = ‖x * y‖₊ := by
  rw [mul_comm, mul_comm x, toNNReal_mul_nnnorm x hy]

end Real

/-! ### Induced normed structures -/

section Induced

variable {F : Type*} (R S : Type*) [FunLike F R S]

/-- An injective non-unital ring homomorphism from a `DivisionRing` to a `NormedRing` induces a
`NormedDivisionRing` structure on the domain.

See note [reducible non-instances] -/
abbrev NormedDivisionRing.induced [DivisionRing R] [NormedDivisionRing S]
    [NonUnitalRingHomClass F R S] (f : F) (hf : Function.Injective f) : NormedDivisionRing R :=
  fast_instance% { NormedAddCommGroup.induced R S f hf, ‹DivisionRing R› with
    norm_mul x y := show ‖f _‖ = _ from (map_mul f x y).symm ▸ norm_mul (f x) (f y) }

/-- An injective non-unital ring homomorphism from a `Field` to a `NormedRing` induces a
`NormedField` structure on the domain.

See note [reducible non-instances] -/
abbrev NormedField.induced [Field R] [NormedField S] [NonUnitalRingHomClass F R S] (f : F)
    (hf : Function.Injective f) : NormedField R :=
  fast_instance% { NormedDivisionRing.induced R S f hf with
    toField := ‹Field R› }

end Induced

namespace SubfieldClass

variable {S F : Type*} [SetLike S F]

/--
If `s` is a subfield of a normed field `F`, then `s` is equipped with an induced normed
field structure.
-/
instance toNormedField [NormedField F] [SubfieldClass S F] (s : S) : NormedField s :=
  fast_instance% NormedField.induced s F (SubringClass.subtype s) Subtype.val_injective

end SubfieldClass

namespace AbsoluteValue

/-- A real absolute value on a field determines a `NormedField` structure. -/
@[instance_reducible]
noncomputable def toNormedField {K : Type*} [Field K] (v : AbsoluteValue K ℝ) : NormedField K where
  toField := inferInstanceAs (Field K)
  __ := v.toNormedRing
  norm_mul := v.map_mul

end AbsoluteValue
