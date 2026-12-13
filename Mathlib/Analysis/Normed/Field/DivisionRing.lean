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
