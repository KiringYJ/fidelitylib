/-
Copyright (c) 2015 Nathaniel Thomas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nathaniel Thomas, Jeremy Avigad, Johannes Hölzl, Mario Carneiro
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Algebra.GroupWithZero.Action.Units
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Algebra.Ring.Invertible
meta import Mathlib.Lean.Elab.PriorityIndependent.ExplicitTheorems

/-!
# Further basic results about modules

The first group of lemmas describes scalar actions by units and compatibility of inverse
scalars with additive maps. The last two groups describe the support and restriction of
pointwise scalar products.
-/

public section

assert_not_exists Nonneg.inv Multiset

explicit_theorem
/-- Negating a unit negates the image of its action. -/
@[simp]
Units.neg_smul.{u, v} {R : Type u} {M : Type v} [ringR : Ring.{u} R]
    [groupM : AddCommGroup.{v} M]
    let semiringR := Ring.toSemiring.{u} R ringR;
    let monoidR := Semiring.toMonoid.{u} R semiringR;
    let addM := AddCommGroup.toAddCommMonoid.{v} M groupM;
    let monM := SubNegMonoid.toAddMonoid.{v} M
      (AddGroup.toSubNegMonoid.{v} M (AddCommGroup.toAddGroup.{v} M groupM));
    let withZeroM := AddMonoid.toAddZeroClass.{v} M monM;
    let addZeroM := AddZeroClass.toAddZero.{v} M withZeroM;
    let zeroM := AddZero.toZero.{v} M addZeroM;
    [moduleR : Module.{u, v} R M semiringR addM]
    let actionR := Module.toDistribMulAction.{u, v} R M semiringR addM moduleR;
    let distribR := DistribMulAction.toDistribSMul.{u, v} R M monoidR monM actionR;
    let smulR := SMulZeroClass.toSMul.{u, v} R M zeroM
      (DistribSMul.toSMulZeroClass.{u, v} R M withZeroM distribR);
    let units := Units.{u} R monoidR;
    let negUnits := Neg.neg.{u} units (Units.instNeg.{u} R monoidR
      (NonUnitalNonAssocRing.toHasDistribNeg.{u} R
        (NonAssocRing.toNonUnitalNonAssocRing.{u} R (Ring.toNonAssocRing.{u} R ringR))));
    let scale := HSMul.hSMul.{u, v, v} units M M (instHSMul.{u, v} units M
      (Units.instSMul.{u, v} R M monoidR smulR));
    let neg := Neg.neg.{v} M (NegZeroClass.toNeg.{v} M
      (SubNegZeroMonoid.toNegZeroClass.{v} M (SubtractionMonoid.toSubNegZeroMonoid.{v} M
        (SubtractionCommMonoid.toSubtractionMonoid.{v} M
          (AddCommGroup.toDivisionAddCommMonoid.{v} M groupM)))));
    (u : units) (x : M) : Eq.{(v + 1)} M (scale (negUnits u) x) (neg (scale u x)) :=
  neg_smul.{u, v} R M ringR groupM moduleR (Units.val.{u} R monoidR u) x
end_theorem

explicit_theorem
/-- Two copies of the action of the inverse of two add up to the original vector. -/
@[simp]
invOf_two_smul_add_invOf_two_smul.{u, v} {M : Type u} (R : Type v)
    [semiringR : Semiring.{v} R] [addM : AddCommMonoid.{u} M]
    [moduleR : Module.{v, u} R M semiringR addM]
    let monoidR := Semiring.toMonoid.{v} R semiringR;
    let ops := Semiring.toNonAssocSemiring.{v} R semiringR;
    let withOne := AddCommMonoidWithOne.toAddMonoidWithOne.{v} R
      (NonAssocSemiring.toAddCommMonoidWithOne.{v} R ops);
    let mul := Distrib.toMul.{v} R (instDistribOfSemiring.{v} R semiringR);
    let one := AddMonoidWithOne.toOne.{v} R withOne;
    let two := OfNat.ofNat.{v} R 2 (instOfNatAtLeastTwo.{v} R 2
      (AddMonoidWithOne.toNatCast.{v} R withOne)
      (Nat.instAtLeastTwoHAddOfNatOfNeZero (OfNat.ofNat.{0} Nat 1 (instOfNatNat 1))
        (Nat.instNeZeroSucc (OfNat.ofNat.{0} Nat 0 (instOfNatNat 0)))));
    [invTwo : Invertible.{v} R mul one two]
    let half := Invertible.invOf.{v} R mul one two invTwo;
    let monM := AddCommMonoid.toAddMonoid.{u} M addM;
    let withZeroM := AddMonoid.toAddZeroClass.{u} M monM;
    let addZeroM := AddZeroClass.toAddZero.{u} M withZeroM;
    let zeroM := AddZero.toZero.{u} M addZeroM;
    let actionR := Module.toDistribMulAction.{v, u} R M semiringR addM moduleR;
    let distribR := DistribMulAction.toDistribSMul.{v, u} R M monoidR monM actionR;
    let smulR := SMulZeroClass.toSMul.{v, u} R M zeroM
      (DistribSMul.toSMulZeroClass.{v, u} R M withZeroM distribR);
    let scaleR := HSMul.hSMul.{v, u, u} R M M (instHSMul.{v, u} R M smulR);
    let plus := HAdd.hAdd.{u, u, u} M M M (instHAdd.{u} M (AddCommMagma.toAdd.{u} M
      (AddCommSemigroup.toAddCommMagma.{u} M (AddCommMonoid.toAddCommSemigroup.{u} M addM))));
    (x : M) : Eq.{(u + 1)} M (plus (scaleR half x) (scaleR half x)) x :=
  Convex.combo_self.{v, u} R M semiringR addM moduleR half half
    (invOf_two_add_invOf_two.{v} R ops invTwo) x
end_theorem

explicit_theorem
/-- For an additive map `f`, we have `f ((n : R)⁻¹ • x) = (n : S)⁻¹ • f x`
when the natural number `n` casts to a unit in both semirings. -/
map_inv_natCast_smul.{u, v, w, p, q} {M : Type u} {M₂ : Type v}
    [addM : AddCommMonoid.{u} M] [addM₂ : AddCommMonoid.{v} M₂]
    let monM := AddCommMonoid.toAddMonoid.{u} M addM;
    let withZeroM := AddMonoid.toAddZeroClass.{u} M monM;
    let addZeroM := AddZeroClass.toAddZero.{u} M withZeroM;
    let zeroM := AddZero.toZero.{u} M addZeroM;
    let monM₂ := AddCommMonoid.toAddMonoid.{v} M₂ addM₂;
    let withZeroM₂ := AddMonoid.toAddZeroClass.{v} M₂ monM₂;
    let addZeroM₂ := AddZeroClass.toAddZero.{v} M₂ withZeroM₂;
    let zeroM₂ := AddZero.toZero.{v} M₂ addZeroM₂;
    {F : Type w} [funLike : FunLike.{(w + 1), (u + 1), (v + 1)} F M M₂]
    [additive : AddMonoidHomClass.{w, u, v} F M M₂ addZeroM addZeroM₂ funLike] (f : F)
    let apply := DFunLike.coe.{(w + 1), (u + 1), (v + 1)} F M (fun _x : M => M₂) funLike f;
    (R : Type p) (S : Type q)
    [semiringR : Semiring.{p} R] [semiringS : Semiring.{q} S]
    let monoidR := Semiring.toMonoid.{p} R semiringR;
    let monoidS := Semiring.toMonoid.{q} S semiringS;
    [moduleR : Module.{p, u} R M semiringR addM]
    [moduleS : Module.{q, v} S M₂ semiringS addM₂]
    let actionR := Module.toDistribMulAction.{p, u} R M semiringR addM moduleR;
    let distribR := DistribMulAction.toDistribSMul.{p, u} R M monoidR monM actionR;
    let smulR := SMulZeroClass.toSMul.{p, u} R M zeroM
      (DistribSMul.toSMulZeroClass.{p, u} R M withZeroM distribR);
    let scaleR := HSMul.hSMul.{p, u, u} R M M (instHSMul.{p, u} R M smulR);
    let actionS := Module.toDistribMulAction.{q, v} S M₂ semiringS addM₂ moduleS;
    let distribS := DistribMulAction.toDistribSMul.{q, v} S M₂ monoidS monM₂ actionS;
    let smulS := SMulZeroClass.toSMul.{q, v} S M₂ zeroM₂
      (DistribSMul.toSMulZeroClass.{q, v} S M₂ withZeroM₂ distribS);
    let scaleS := HSMul.hSMul.{q, v, v} S M₂ M₂ (instHSMul.{q, v} S M₂ smulS);
    (n : Nat)
    let castR := Nat.cast.{p} R (AddMonoidWithOne.toNatCast.{p} R
      (AddCommMonoidWithOne.toAddMonoidWithOne.{p} R
        (NonAssocSemiring.toAddCommMonoidWithOne.{p} R
          (Semiring.toNonAssocSemiring.{p} R semiringR)))) n;
    let castS := Nat.cast.{q} S (AddMonoidWithOne.toNatCast.{q} S
      (AddCommMonoidWithOne.toAddMonoidWithOne.{q} S
        (NonAssocSemiring.toAddCommMonoidWithOne.{q} S
          (Semiring.toNonAssocSemiring.{q} S semiringS)))) n;
    {hR : IsUnit.{p} R monoidR castR} {hS : IsUnit.{q} S monoidS castS} (x : M)
    let unitsR := Units.{p} R monoidR;
    let groupR := Units.instGroup.{p} R monoidR;
    let unitActionR := Units.instMulAction.{p, u} R M monoidR
      (DistribMulAction.toMulAction.{p, u} R M monoidR monM actionR);
    let unitR := IsUnit.unit.{p} R monoidR castR hR;
    let invR := Checked.inv.{p} R monoidR castR hR;
    let unitsS := Units.{q} S monoidS;
    let groupS := Units.instGroup.{q} S monoidS;
    let unitActionS := Units.instMulAction.{q, v} S M₂ monoidS
      (DistribMulAction.toMulAction.{q, v} S M₂ monoidS monM₂ actionS);
    let unitS := IsUnit.unit.{q} S monoidS castS hS;
    let invS := Checked.inv.{q} S monoidS castS hS;
    let invScaledX := scaleR invR x;
    let lhs := apply invScaledX;
    let rhs := scaleS invS (apply x);
    let eq := Eq.{(v + 1)} M₂;
    let symm := Eq.symm.{(v + 1)} M₂;
    let trans := Eq.trans.{(v + 1)} M₂; :
    eq lhs rhs :=
  MulAction.injective.{q, v} unitsS M₂ groupS unitActionS unitS lhs rhs
    (trans (scaleS castS lhs) (apply x) (scaleS castS rhs)
      (trans (scaleS castS lhs) (apply (scaleR castR invScaledX)) (apply x)
        (symm (apply (scaleR castR invScaledX)) (scaleS castS lhs)
          (map_natCast_smul.{u, v, w, p, q} M M₂ addM addM₂ F funLike additive f
            R S semiringR semiringS moduleR moduleS n invScaledX))
        (congrArg.{(u + 1), (v + 1)} M M₂ (scaleR castR invScaledX) x apply
          (smul_inv_smul.{p, u} unitsR M groupR unitActionR unitR x)))
      (symm (scaleS castS rhs) (apply x)
        (smul_inv_smul.{q, v} unitsS M₂ groupS unitActionS unitS (apply x))))
end_theorem

explicit_theorem
/-- For an additive map `f`, we have `f ((z : R)⁻¹ • x) = (z : S)⁻¹ • f x`
when the integer `z` casts to a unit in both rings. -/
map_inv_intCast_smul.{u, v, w, p, q} {M : Type u} {M₂ : Type v}
    [groupM : AddCommGroup.{u} M] [groupM₂ : AddCommGroup.{v} M₂]
    let addM := AddCommGroup.toAddCommMonoid.{u} M groupM;
    let monM := SubNegMonoid.toAddMonoid.{u} M
      (AddGroup.toSubNegMonoid.{u} M (AddCommGroup.toAddGroup.{u} M groupM));
    let withZeroM := AddMonoid.toAddZeroClass.{u} M monM;
    let addZeroM := AddZeroClass.toAddZero.{u} M withZeroM;
    let zeroM := AddZero.toZero.{u} M addZeroM;
    let addM₂ := AddCommGroup.toAddCommMonoid.{v} M₂ groupM₂;
    let monM₂ := SubNegMonoid.toAddMonoid.{v} M₂
      (AddGroup.toSubNegMonoid.{v} M₂ (AddCommGroup.toAddGroup.{v} M₂ groupM₂));
    let withZeroM₂ := AddMonoid.toAddZeroClass.{v} M₂ monM₂;
    let addZeroM₂ := AddZeroClass.toAddZero.{v} M₂ withZeroM₂;
    let zeroM₂ := AddZero.toZero.{v} M₂ addZeroM₂;
    {F : Type w} [funLike : FunLike.{(w + 1), (u + 1), (v + 1)} F M M₂]
    [additive : AddMonoidHomClass.{w, u, v} F M M₂ addZeroM addZeroM₂ funLike] (f : F)
    let apply := DFunLike.coe.{(w + 1), (u + 1), (v + 1)} F M (fun _x : M => M₂) funLike f;
    (R : Type p) (S : Type q)
    [ringR : Ring.{p} R] [ringS : Ring.{q} S]
    let semiringR := Ring.toSemiring.{p} R ringR;
    let semiringS := Ring.toSemiring.{q} S ringS;
    let monoidR := Semiring.toMonoid.{p} R semiringR;
    let monoidS := Semiring.toMonoid.{q} S semiringS;
    [moduleR : Module.{p, u} R M semiringR addM]
    [moduleS : Module.{q, v} S M₂ semiringS addM₂]
    let actionR := Module.toDistribMulAction.{p, u} R M semiringR addM moduleR;
    let distribR := DistribMulAction.toDistribSMul.{p, u} R M monoidR monM actionR;
    let smulR := SMulZeroClass.toSMul.{p, u} R M zeroM
      (DistribSMul.toSMulZeroClass.{p, u} R M withZeroM distribR);
    let scaleR := HSMul.hSMul.{p, u, u} R M M (instHSMul.{p, u} R M smulR);
    let actionS := Module.toDistribMulAction.{q, v} S M₂ semiringS addM₂ moduleS;
    let distribS := DistribMulAction.toDistribSMul.{q, v} S M₂ monoidS monM₂ actionS;
    let smulS := SMulZeroClass.toSMul.{q, v} S M₂ zeroM₂
      (DistribSMul.toSMulZeroClass.{q, v} S M₂ withZeroM₂ distribS);
    let scaleS := HSMul.hSMul.{q, v, v} S M₂ M₂ (instHSMul.{q, v} S M₂ smulS);
    (z : Int)
    let castR := Int.cast.{p} R
      (AddGroupWithOne.toIntCast.{p} R (Ring.toAddGroupWithOne.{p} R ringR)) z;
    let castS := Int.cast.{q} S
      (AddGroupWithOne.toIntCast.{q} S (Ring.toAddGroupWithOne.{q} S ringS)) z;
    {hR : IsUnit.{p} R monoidR castR} {hS : IsUnit.{q} S monoidS castS} (x : M)
    let unitsR := Units.{p} R monoidR;
    let groupR := Units.instGroup.{p} R monoidR;
    let unitActionR := Units.instMulAction.{p, u} R M monoidR
      (DistribMulAction.toMulAction.{p, u} R M monoidR monM actionR);
    let unitR := IsUnit.unit.{p} R monoidR castR hR;
    let invR := Checked.inv.{p} R monoidR castR hR;
    let unitsS := Units.{q} S monoidS;
    let groupS := Units.instGroup.{q} S monoidS;
    let unitActionS := Units.instMulAction.{q, v} S M₂ monoidS
      (DistribMulAction.toMulAction.{q, v} S M₂ monoidS monM₂ actionS);
    let unitS := IsUnit.unit.{q} S monoidS castS hS;
    let invS := Checked.inv.{q} S monoidS castS hS;
    let invScaledX := scaleR invR x;
    let lhs := apply invScaledX;
    let rhs := scaleS invS (apply x);
    let eq := Eq.{(v + 1)} M₂;
    let symm := Eq.symm.{(v + 1)} M₂;
    let trans := Eq.trans.{(v + 1)} M₂; :
    eq lhs rhs :=
  MulAction.injective.{q, v} unitsS M₂ groupS unitActionS unitS lhs rhs
    (trans (scaleS castS lhs) (apply x) (scaleS castS rhs)
      (trans (scaleS castS lhs) (apply (scaleR castR invScaledX)) (apply x)
        (symm (apply (scaleR castR invScaledX)) (scaleS castS lhs)
          (map_intCast_smul.{u, v, w, p, q} M M₂ groupM groupM₂ F funLike additive f
            R S ringR ringS moduleR moduleS z invScaledX))
        (congrArg.{(u + 1), (v + 1)} M M₂ (scaleR castR invScaledX) x apply
          (smul_inv_smul.{p, u} unitsR M groupR unitActionR unitR x)))
      (symm (scaleS castS rhs) (apply x)
        (smul_inv_smul.{q, v} unitsS M₂ groupS unitActionS unitS (apply x))))
end_theorem

explicit_theorem
/-- Scalar multiplications agree on inverses of natural numbers that are units in both semirings. -/
inv_natCast_smul_eq.{u, v, w} {E : Type u} (R : Type v) (S : Type w)
    [addE : AddCommMonoid.{u} E]
    let monE := AddCommMonoid.toAddMonoid.{u} E addE;
    let withZeroE := AddMonoid.toAddZeroClass.{u} E monE;
    let addZeroE := AddZeroClass.toAddZero.{u} E withZeroE;
    let zeroE := AddZero.toZero.{u} E addZeroE;
    [semiringR : Semiring.{v} R] [semiringS : Semiring.{w} S]
    let monoidR := Semiring.toMonoid.{v} R semiringR;
    let monoidS := Semiring.toMonoid.{w} S semiringS;
    [moduleR : Module.{v, u} R E semiringR addE]
    [moduleS : Module.{w, u} S E semiringS addE]
    let actionR := Module.toDistribMulAction.{v, u} R E semiringR addE moduleR;
    let distribR := DistribMulAction.toDistribSMul.{v, u} R E monoidR monE actionR;
    let smulR := SMulZeroClass.toSMul.{v, u} R E zeroE
      (DistribSMul.toSMulZeroClass.{v, u} R E withZeroE distribR);
    let scaleR := HSMul.hSMul.{v, u, u} R E E (instHSMul.{v, u} R E smulR);
    let actionS := Module.toDistribMulAction.{w, u} S E semiringS addE moduleS;
    let distribS := DistribMulAction.toDistribSMul.{w, u} S E monoidS monE actionS;
    let smulS := SMulZeroClass.toSMul.{w, u} S E zeroE
      (DistribSMul.toSMulZeroClass.{w, u} S E withZeroE distribS);
    let scaleS := HSMul.hSMul.{w, u, u} S E E (instHSMul.{w, u} S E smulS);
    (n : Nat)
    let castR := Nat.cast.{v} R (AddMonoidWithOne.toNatCast.{v} R
      (AddCommMonoidWithOne.toAddMonoidWithOne.{v} R
        (NonAssocSemiring.toAddCommMonoidWithOne.{v} R
          (Semiring.toNonAssocSemiring.{v} R semiringR)))) n;
    let castS := Nat.cast.{w} S (AddMonoidWithOne.toNatCast.{w} S
      (AddCommMonoidWithOne.toAddMonoidWithOne.{w} S
        (NonAssocSemiring.toAddCommMonoidWithOne.{w} S
          (Semiring.toNonAssocSemiring.{w} S semiringS)))) n;
    {hR : IsUnit.{v} R monoidR castR} {hS : IsUnit.{w} S monoidS castS} (x : E)
    let invR := Checked.inv.{v} R monoidR castR hR;
    let invS := Checked.inv.{w} S monoidS castS hS; :
    Eq.{(u + 1)} E (scaleR invR x) (scaleS invS x) :=
  map_inv_natCast_smul.{u, u, u, v, w} E E addE addE
    (AddMonoidHom.{u, u} E E addZeroE addZeroE)
    (AddMonoidHom.instFunLike.{u, u} E E addZeroE addZeroE)
    (AddMonoidHom.instAddMonoidHomClass.{u, u} E E addZeroE addZeroE)
    (AddMonoidHom.id.{u} E addZeroE) R S semiringR semiringS moduleR moduleS n hR hS x
end_theorem

explicit_theorem
/-- Scalar multiplications agree on inverses of integers that are units in both rings. -/
inv_intCast_smul_eq.{u, v, w} {E : Type u} (R : Type v) (S : Type w)
    [groupE : AddCommGroup.{u} E]
    let addE := AddCommGroup.toAddCommMonoid.{u} E groupE;
    let monE := SubNegMonoid.toAddMonoid.{u} E
      (AddGroup.toSubNegMonoid.{u} E (AddCommGroup.toAddGroup.{u} E groupE));
    let withZeroE := AddMonoid.toAddZeroClass.{u} E monE;
    let addZeroE := AddZeroClass.toAddZero.{u} E withZeroE;
    let zeroE := AddZero.toZero.{u} E addZeroE;
    [ringR : Ring.{v} R] [ringS : Ring.{w} S]
    let semiringR := Ring.toSemiring.{v} R ringR;
    let semiringS := Ring.toSemiring.{w} S ringS;
    let monoidR := Semiring.toMonoid.{v} R semiringR;
    let monoidS := Semiring.toMonoid.{w} S semiringS;
    [moduleR : Module.{v, u} R E semiringR addE]
    [moduleS : Module.{w, u} S E semiringS addE]
    let actionR := Module.toDistribMulAction.{v, u} R E semiringR addE moduleR;
    let distribR := DistribMulAction.toDistribSMul.{v, u} R E monoidR monE actionR;
    let smulR := SMulZeroClass.toSMul.{v, u} R E zeroE
      (DistribSMul.toSMulZeroClass.{v, u} R E withZeroE distribR);
    let scaleR := HSMul.hSMul.{v, u, u} R E E (instHSMul.{v, u} R E smulR);
    let actionS := Module.toDistribMulAction.{w, u} S E semiringS addE moduleS;
    let distribS := DistribMulAction.toDistribSMul.{w, u} S E monoidS monE actionS;
    let smulS := SMulZeroClass.toSMul.{w, u} S E zeroE
      (DistribSMul.toSMulZeroClass.{w, u} S E withZeroE distribS);
    let scaleS := HSMul.hSMul.{w, u, u} S E E (instHSMul.{w, u} S E smulS);
    (n : Int)
    let castR := Int.cast.{v} R
      (AddGroupWithOne.toIntCast.{v} R (Ring.toAddGroupWithOne.{v} R ringR)) n;
    let castS := Int.cast.{w} S
      (AddGroupWithOne.toIntCast.{w} S (Ring.toAddGroupWithOne.{w} S ringS)) n;
    {hR : IsUnit.{v} R monoidR castR} {hS : IsUnit.{w} S monoidS castS} (x : E)
    let invR := Checked.inv.{v} R monoidR castR hR;
    let invS := Checked.inv.{w} S monoidS castS hS; :
    Eq.{(u + 1)} E (scaleR invR x) (scaleS invS x) :=
  map_inv_intCast_smul.{u, u, u, v, w} E E groupE groupE
    (AddMonoidHom.{u, u} E E addZeroE addZeroE)
    (AddMonoidHom.instFunLike.{u, u} E E addZeroE addZeroE)
    (AddMonoidHom.instAddMonoidHomClass.{u, u} E E addZeroE addZeroE)
    (AddMonoidHom.id.{u} E addZeroE) R S ringR ringS moduleR moduleS n hR hS x
end_theorem

explicit_theorem
/-- A distributive action commutes with the inverse action of an invertible natural scalar. -/
inv_natCast_smul_comm.{u, v, w} {α : Type u} {E : Type v} (R : Type w)
    [addE : AddCommMonoid.{v} E]
    let monE := AddCommMonoid.toAddMonoid.{v} E addE;
    let withZeroE := AddMonoid.toAddZeroClass.{v} E monE;
    let addZeroE := AddZeroClass.toAddZero.{v} E withZeroE;
    let zeroE := AddZero.toZero.{v} E addZeroE;
    [semiringR : Semiring.{w} R]
    let monoidR := Semiring.toMonoid.{w} R semiringR;
    [moduleR : Module.{w, v} R E semiringR addE]
    [distrib : DistribSMul.{u, v} α E withZeroE]
    let actionR := Module.toDistribMulAction.{w, v} R E semiringR addE moduleR;
    let distribR := DistribMulAction.toDistribSMul.{w, v} R E monoidR monE actionR;
    let smulR := SMulZeroClass.toSMul.{w, v} R E zeroE
      (DistribSMul.toSMulZeroClass.{w, v} R E withZeroE distribR);
    let scaleR := HSMul.hSMul.{w, v, v} R E E (instHSMul.{w, v} R E smulR);
    let scale := HSMul.hSMul.{u, v, v} α E E (instHSMul.{u, v} α E
      (SMulZeroClass.toSMul.{u, v} α E zeroE
        (DistribSMul.toSMulZeroClass.{u, v} α E withZeroE distrib)));
    (n : Nat)
    let castR := Nat.cast.{w} R (AddMonoidWithOne.toNatCast.{w} R
      (AddCommMonoidWithOne.toAddMonoidWithOne.{w} R
        (NonAssocSemiring.toAddCommMonoidWithOne.{w} R
          (Semiring.toNonAssocSemiring.{w} R semiringR)))) n;
    {hn : IsUnit.{w} R monoidR castR} (s : α) (x : E)
    let inv := Checked.inv.{w} R monoidR castR hn;
    let left := scaleR inv (scale s x);
    let right := scale s (scaleR inv x); :
    Eq.{(v + 1)} E left right :=
  Eq.symm.{(v + 1)} E right left
    (map_inv_natCast_smul.{v, v, v, w, w} E E addE addE
      (AddMonoidHom.{v, v} E E addZeroE addZeroE)
      (AddMonoidHom.instFunLike.{v, v} E E addZeroE addZeroE)
      (AddMonoidHom.instAddMonoidHomClass.{v, v} E E addZeroE addZeroE)
      (DistribSMul.toAddMonoidHom.{u, v} α E withZeroE distrib s)
      R R semiringR semiringR moduleR moduleR n hn hn x)
end_theorem

explicit_theorem
/-- A distributive action commutes with the inverse action of an invertible integer scalar. -/
inv_intCast_smul_comm.{u, v, w} {α : Type u} {E : Type v} (R : Type w)
    [groupE : AddCommGroup.{v} E]
    let addE := AddCommGroup.toAddCommMonoid.{v} E groupE;
    let monE := SubNegMonoid.toAddMonoid.{v} E
      (AddGroup.toSubNegMonoid.{v} E (AddCommGroup.toAddGroup.{v} E groupE));
    let withZeroE := AddMonoid.toAddZeroClass.{v} E monE;
    let addZeroE := AddZeroClass.toAddZero.{v} E withZeroE;
    let zeroE := AddZero.toZero.{v} E addZeroE;
    [ringR : Ring.{w} R]
    let semiringR := Ring.toSemiring.{w} R ringR;
    let monoidR := Semiring.toMonoid.{w} R semiringR;
    [moduleR : Module.{w, v} R E semiringR addE]
    [distrib : DistribSMul.{u, v} α E withZeroE]
    let actionR := Module.toDistribMulAction.{w, v} R E semiringR addE moduleR;
    let distribR := DistribMulAction.toDistribSMul.{w, v} R E monoidR monE actionR;
    let smulR := SMulZeroClass.toSMul.{w, v} R E zeroE
      (DistribSMul.toSMulZeroClass.{w, v} R E withZeroE distribR);
    let scaleR := HSMul.hSMul.{w, v, v} R E E (instHSMul.{w, v} R E smulR);
    let scale := HSMul.hSMul.{u, v, v} α E E (instHSMul.{u, v} α E
      (SMulZeroClass.toSMul.{u, v} α E zeroE
        (DistribSMul.toSMulZeroClass.{u, v} α E withZeroE distrib)));
    (n : Int)
    let castR := Int.cast.{w} R
      (AddGroupWithOne.toIntCast.{w} R (Ring.toAddGroupWithOne.{w} R ringR)) n;
    {hn : IsUnit.{w} R monoidR castR} (s : α) (x : E)
    let inv := Checked.inv.{w} R monoidR castR hn;
    let left := scaleR inv (scale s x);
    let right := scale s (scaleR inv x); :
    Eq.{(v + 1)} E left right :=
  Eq.symm.{(v + 1)} E right left
    (map_inv_intCast_smul.{v, v, v, w, w} E E groupE groupE
      (AddMonoidHom.{v, v} E E addZeroE addZeroE)
      (AddMonoidHom.instFunLike.{v, v} E E addZeroE addZeroE)
      (AddMonoidHom.instAddMonoidHomClass.{v, v} E E addZeroE addZeroE)
      (DistribSMul.toAddMonoidHom.{u, v} α E withZeroE distrib s)
      R R ringR ringR moduleR moduleR n hn hn x)
end_theorem

namespace Function

explicit_theorem
/-- The support of a pointwise action lies in the scalar function's support since `0 • g i = 0`. -/
support_smul_subset_left.{u, v, w} {α : Type u} {R : Type v} {M : Type w}
    [zeroR : Zero.{v} R] [zeroM : Zero.{w} M]
    [action : SMulWithZero.{v, w} R M zeroR zeroM]
    let smul := SMulZeroClass.toSMul.{v, w} R M zeroM
      (SMulWithZero.toSMulZeroClass.{v, w} R M zeroR zeroM action);
    let scalars := ∀ _i : α, R;
    let vectors := ∀ _i : α, M;
    let pointwise := Pi.smul'.{u, v, w} α (fun _i : α => R) (fun _i : α => M)
      (fun _i : α => smul);
    let scale := HSMul.hSMul.{(max u v), (max u w), (max u w)} scalars vectors vectors
      (instHSMul.{(max u v), (max u w)} scalars vectors pointwise);
    let value := HSMul.hSMul.{v, w, w} R M M (instHSMul.{v, w} R M smul);
    let zero := OfNat.ofNat.{w} M 0 (Zero.toOfNat0.{w} M zeroM);
    let scalarZero := OfNat.ofNat.{v} R 0 (Zero.toOfNat0.{v} R zeroR);
    (f : scalars) (g : vectors) :
    LE.le.{u} (Set.{u} α) (Set.instLE.{u} α)
      (Function.support.{u, w} α M zeroM (scale f g)) (Function.support.{u, v} α R zeroR f) :=
  fun i : α => fun h : Ne.{(w + 1)} M (value (f i) (g i)) zero =>
    fun hf : Eq.{(v + 1)} R (f i) scalarZero =>
      h (Eq.trans.{(w + 1)} M (value (f i) (g i)) (value scalarZero (g i)) zero
        (congrArg.{(v + 1), (w + 1)} R M (f i) scalarZero (fun r : R => value r (g i)) hf)
        (zero_smul.{v, w} R M zeroR zeroM action (g i)))
end_theorem

-- See also `support_const_smul_subset` for a constant scalar.
explicit_theorem
/-- The support of a pointwise action lies in the vector function's support since `f i • 0 = 0`. -/
support_smul_subset_right.{u, v, w} {α : Type u} {R : Type v} {M : Type w}
    [zeroM : Zero.{w} M] [action : SMulZeroClass.{v, w} R M zeroM]
    let smul := SMulZeroClass.toSMul.{v, w} R M zeroM action;
    let scalars := ∀ _i : α, R;
    let vectors := ∀ _i : α, M;
    let pointwise := Pi.smul'.{u, v, w} α (fun _i : α => R) (fun _i : α => M)
      (fun _i : α => smul);
    let scale := HSMul.hSMul.{(max u v), (max u w), (max u w)} scalars vectors vectors
      (instHSMul.{(max u v), (max u w)} scalars vectors pointwise);
    let value := HSMul.hSMul.{v, w, w} R M M (instHSMul.{v, w} R M smul);
    let zero := OfNat.ofNat.{w} M 0 (Zero.toOfNat0.{w} M zeroM);
    (f : scalars) (g : vectors) :
    LE.le.{u} (Set.{u} α) (Set.instLE.{u} α)
      (Function.support.{u, w} α M zeroM (scale f g)) (Function.support.{u, w} α M zeroM g) :=
  fun i : α => fun h : Ne.{(w + 1)} M (value (f i) (g i)) zero =>
    fun hg : Eq.{(w + 1)} M (g i) zero =>
      h (Eq.trans.{(w + 1)} M (value (f i) (g i)) (value (f i) zero) zero
        (congrArg.{(w + 1), (w + 1)} M M (g i) zero (value (f i)) hg)
        (smul_zero.{v, w} R M zeroM action (f i)))
end_theorem

explicit_theorem
/-- A nonzero constant scalar preserves support in a torsion-free module over a semiring
satisfying `IsDomain`. -/
support_const_smul_of_ne_zero.{u, v, w} {α : Type u} {R : Type v} {M : Type w}
    [semiringR : Semiring.{v} R] [domainR : IsDomain.{v} R semiringR]
    [addM : AddCommMonoid.{w} M] [moduleR : Module.{v, w} R M semiringR addM]
    [torsionFree : Module.IsTorsionFree.{v, w} R M semiringR addM moduleR]
    let cancel := IsDomain.toIsCancelMulZero.{v} R semiringR domainR;
    let zeroR := MulZeroClass.toZero.{v} R (instMulZeroClassOfSemiring.{v} R semiringR);
    let monoidR := Semiring.toMonoid.{v} R semiringR;
    let monM := AddCommMonoid.toAddMonoid.{w} M addM;
    let withZeroM := AddMonoid.toAddZeroClass.{w} M monM;
    let addZeroM := AddZeroClass.toAddZero.{w} M withZeroM;
    let zeroM := AddZero.toZero.{w} M addZeroM;
    let actionR := Module.toDistribMulAction.{v, w} R M semiringR addM moduleR;
    let distribR := DistribMulAction.toDistribSMul.{v, w} R M monoidR monM actionR;
    let smulR := SMulZeroClass.toSMul.{v, w} R M zeroM
      (DistribSMul.toSMulZeroClass.{v, w} R M withZeroM distribR);
    let vectors := ∀ _i : α, M;
    let scale := HSMul.hSMul.{v, (max u w), (max u w)} R vectors vectors
      (instHSMul.{v, (max u w)} R vectors (Function.hasSMul.{u, v, w} α R M smulR));
    (c : R) (g : vectors)
    (hc : Ne.{(v + 1)} R c (OfNat.ofNat.{v} R 0 (Zero.toOfNat0.{v} R zeroR)))
    let left := Function.support.{u, w} α M zeroM (scale c g);
    let right := Function.support.{u, w} α M zeroM g; :
    Eq.{(u + 1)} (Set.{u} α) left right :=
  Set.ext.{u} α left right (fun i : α =>
    smul_ne_zero_iff_right.{v, w} R M semiringR addM moduleR c (g i) torsionFree cancel hc)
end_theorem

explicit_theorem
/-- In a torsion-free module over a semiring satisfying `IsDomain`, the support of a
pointwise action is the intersection of the two supports. -/
support_smul.{u, v, w} {α : Type u} {R : Type v} {M : Type w}
    [semiringR : Semiring.{v} R] [domainR : IsDomain.{v} R semiringR]
    [addM : AddCommMonoid.{w} M] [moduleR : Module.{v, w} R M semiringR addM]
    [torsionFree : Module.IsTorsionFree.{v, w} R M semiringR addM moduleR]
    let cancel := IsDomain.toIsCancelMulZero.{v} R semiringR domainR;
    let zeroR := MulZeroClass.toZero.{v} R (instMulZeroClassOfSemiring.{v} R semiringR);
    let monoidR := Semiring.toMonoid.{v} R semiringR;
    let monM := AddCommMonoid.toAddMonoid.{w} M addM;
    let withZeroM := AddMonoid.toAddZeroClass.{w} M monM;
    let addZeroM := AddZeroClass.toAddZero.{w} M withZeroM;
    let zeroM := AddZero.toZero.{w} M addZeroM;
    let actionR := Module.toDistribMulAction.{v, w} R M semiringR addM moduleR;
    let distribR := DistribMulAction.toDistribSMul.{v, w} R M monoidR monM actionR;
    let smulR := SMulZeroClass.toSMul.{v, w} R M zeroM
      (DistribSMul.toSMulZeroClass.{v, w} R M withZeroM distribR);
    let scalars := ∀ _i : α, R;
    let vectors := ∀ _i : α, M;
    let pointwise := Pi.smul'.{u, v, w} α (fun _i : α => R) (fun _i : α => M)
      (fun _i : α => smulR);
    let scale := HSMul.hSMul.{(max u v), (max u w), (max u w)} scalars vectors vectors
      (instHSMul.{(max u v), (max u w)} scalars vectors pointwise);
    (f : scalars) (g : vectors)
    let left := Function.support.{u, w} α M zeroM (scale f g);
    let right := Inter.inter.{u} (Set.{u} α) (Set.instInter.{u} α)
      (Function.support.{u, v} α R zeroR f) (Function.support.{u, w} α M zeroM g); :
    Eq.{(u + 1)} (Set.{u} α) left right :=
  Set.ext.{u} α left right (fun i : α =>
    smul_ne_zero_iff.{v, w} R M semiringR addM moduleR (f i) (g i) torsionFree cancel)
end_theorem

explicit_theorem
/-- The support of a constant scalar multiple is contained in the original support. -/
support_const_smul_subset.{u, v, w} {α : Type u} {R : Type v} {M : Type w}
    [zeroM : Zero.{w} M] [action : SMulZeroClass.{v, w} R M zeroM]
    let smul := SMulZeroClass.toSMul.{v, w} R M zeroM action;
    let vectors := ∀ _i : α, M;
    let scale := HSMul.hSMul.{v, (max u w), (max u w)} R vectors vectors
      (instHSMul.{v, (max u w)} R vectors (Function.hasSMul.{u, v, w} α R M smul));
    (a : R) (f : vectors) :
    LE.le.{u} (Set.{u} α) (Set.instLE.{u} α)
      (Function.support.{u, w} α M zeroM (scale a f)) (Function.support.{u, w} α M zeroM f) :=
  Function.support_smul_subset_right.{u, v, w} α R M zeroM action (fun _i : α => a) f
end_theorem

end Function

namespace Set

explicit_theorem
/-- Restricting the pointwise action to a set amounts to restricting the vector function. -/
indicator_smul_apply.{u, v, w} {α : Type u} {R : Type v} {M : Type w}
    [zeroM : Zero.{w} M] [action : SMulZeroClass.{v, w} R M zeroM]
    let smul := SMulZeroClass.toSMul.{v, w} R M zeroM action;
    let scale := HSMul.hSMul.{v, w, w} R M M (instHSMul.{v, w} R M smul);
    (s : Set.{u} α) (r : ∀ _i : α, R) (f : ∀ _i : α, M) (a : α)
    let product := fun i : α => scale (r i) (f i);
    let mem := Membership.mem.{u, u} α (Set.{u} α) (Set.instMembership.{u} α) s a;
    let zero := OfNat.ofNat.{w} M 0 (Zero.toOfNat0.{w} M zeroM);
    let lhs := Set.indicator.{u, w} α M zeroM s product a;
    let act := scale (r a);
    let restricted := Set.indicator.{u, w} α M zeroM s f a;
    let eq := Eq.{(w + 1)} M;
    let symm := Eq.symm.{(w + 1)} M;
    let trans := Eq.trans.{(w + 1)} M; :
    eq lhs (scale (r a) restricted) :=
  Or.elim mem (Not mem) (eq lhs (act restricted)) (Classical.em mem)
    (fun inside : mem =>
      trans lhs (product a) (act restricted)
        (Set.indicator_of_mem.{u, w} α M zeroM s a inside product)
        (symm (act restricted) (product a)
          (congrArg.{(w + 1), (w + 1)} M M restricted (f a) act
            (Set.indicator_of_mem.{u, w} α M zeroM s a inside f))))
    (fun outside : Not mem =>
      trans lhs zero (act restricted)
        (Set.indicator_of_notMem.{u, w} α M zeroM s a outside product)
        (symm (act restricted) zero
          (trans (act restricted) (act zero) zero
            (congrArg.{(w + 1), (w + 1)} M M restricted zero act
              (Set.indicator_of_notMem.{u, w} α M zeroM s a outside f))
            (smul_zero.{v, w} R M zeroM action (r a)))))
end_theorem

explicit_theorem
/-- The indicator commutes with pointwise scalar multiplication on vectors. -/
indicator_smul.{u, v, w} {α : Type u} {R : Type v} {M : Type w}
    [zeroM : Zero.{w} M] [action : SMulZeroClass.{v, w} R M zeroM]
    let smul := SMulZeroClass.toSMul.{v, w} R M zeroM action;
    let scale := HSMul.hSMul.{v, w, w} R M M (instHSMul.{v, w} R M smul);
    (s : Set.{u} α) (r : ∀ _i : α, R) (f : ∀ _i : α, M)
    let product := fun i : α => scale (r i) (f i);
    let lhs := Set.indicator.{u, w} α M zeroM s product;
    let rhs := fun i : α => scale (r i) (Set.indicator.{u, w} α M zeroM s f i); :
    Eq.{(max (u + 1) (w + 1))} (∀ _i : α, M) lhs rhs :=
  funext.{(u + 1), (w + 1)} α (fun _i : α => M) lhs rhs
    (Set.indicator_smul_apply.{u, v, w} α R M zeroM action s r f)
end_theorem

explicit_theorem
/-- Taking the indicator commutes with a fixed scalar at each point. -/
indicator_const_smul_apply.{u, v, w} {α : Type u} {R : Type v} {M : Type w}
    [zeroM : Zero.{w} M] [action : SMulZeroClass.{v, w} R M zeroM]
    let smul := SMulZeroClass.toSMul.{v, w} R M zeroM action;
    let scale := HSMul.hSMul.{v, w, w} R M M (instHSMul.{v, w} R M smul);
    (s : Set.{u} α) (r : R) (f : ∀ _i : α, M) (a : α)
    let product := fun i : α => scale r (f i); :
    Eq.{(w + 1)} M (Set.indicator.{u, w} α M zeroM s product a)
      (scale r (Set.indicator.{u, w} α M zeroM s f a)) :=
  Set.indicator_smul_apply.{u, v, w} α R M zeroM action s (fun _i : α => r) f a
end_theorem

explicit_theorem
/-- Taking the indicator commutes with a fixed scalar. -/
indicator_const_smul.{u, v, w} {α : Type u} {R : Type v} {M : Type w}
    [zeroM : Zero.{w} M] [action : SMulZeroClass.{v, w} R M zeroM]
    let smul := SMulZeroClass.toSMul.{v, w} R M zeroM action;
    let scale := HSMul.hSMul.{v, w, w} R M M (instHSMul.{v, w} R M smul);
    (s : Set.{u} α) (r : R) (f : ∀ _i : α, M)
    let product := fun i : α => scale r (f i);
    let lhs := Set.indicator.{u, w} α M zeroM s product;
    let rhs := fun i : α => scale r (Set.indicator.{u, w} α M zeroM s f i); :
    Eq.{(max (u + 1) (w + 1))} (∀ _i : α, M) lhs rhs :=
  funext.{(u + 1), (w + 1)} α (fun _i : α => M) lhs rhs
    (Set.indicator_const_smul_apply.{u, v, w} α R M zeroM action s r f)
end_theorem

explicit_theorem
/-- Restricting the pointwise action to a set amounts to restricting the scalar function. -/
indicator_smul_apply_left.{u, v, w} {α : Type u} {R : Type v} {M : Type w}
    [zeroR : Zero.{v} R] [zeroM : Zero.{w} M]
    [action : SMulWithZero.{v, w} R M zeroR zeroM]
    let smul := SMulZeroClass.toSMul.{v, w} R M zeroM
      (SMulWithZero.toSMulZeroClass.{v, w} R M zeroR zeroM action);
    let scale := HSMul.hSMul.{v, w, w} R M M (instHSMul.{v, w} R M smul);
    (s : Set.{u} α) (r : ∀ _i : α, R) (f : ∀ _i : α, M) (a : α)
    let product := fun i : α => scale (r i) (f i);
    let mem := Membership.mem.{u, u} α (Set.{u} α) (Set.instMembership.{u} α) s a;
    let zero := OfNat.ofNat.{w} M 0 (Zero.toOfNat0.{w} M zeroM);
    let lhs := Set.indicator.{u, w} α M zeroM s product a;
    let scalarZero := OfNat.ofNat.{v} R 0 (Zero.toOfNat0.{v} R zeroR);
    let act := fun c : R => scale c (f a);
    let restricted := Set.indicator.{u, v} α R zeroR s r a;
    let eq := Eq.{(w + 1)} M;
    let symm := Eq.symm.{(w + 1)} M;
    let trans := Eq.trans.{(w + 1)} M; :
    eq lhs (scale restricted (f a)) :=
  Or.elim mem (Not mem) (eq lhs (act restricted)) (Classical.em mem)
    (fun inside : mem =>
      trans lhs (product a) (act restricted)
        (Set.indicator_of_mem.{u, w} α M zeroM s a inside product)
        (symm (act restricted) (product a)
          (congrArg.{(v + 1), (w + 1)} R M restricted (r a) act
            (Set.indicator_of_mem.{u, v} α R zeroR s a inside r))))
    (fun outside : Not mem =>
      trans lhs zero (act restricted)
        (Set.indicator_of_notMem.{u, w} α M zeroM s a outside product)
        (symm (act restricted) zero
          (trans (act restricted) (act scalarZero) zero
            (congrArg.{(v + 1), (w + 1)} R M restricted scalarZero act
              (Set.indicator_of_notMem.{u, v} α R zeroR s a outside r))
            (zero_smul.{v, w} R M zeroR zeroM action (f a)))))
end_theorem

explicit_theorem
/-- The indicator of a pointwise action may be taken on the scalar function. -/
indicator_smul_left.{u, v, w} {α : Type u} {R : Type v} {M : Type w}
    [zeroR : Zero.{v} R] [zeroM : Zero.{w} M]
    [action : SMulWithZero.{v, w} R M zeroR zeroM]
    let smul := SMulZeroClass.toSMul.{v, w} R M zeroM
      (SMulWithZero.toSMulZeroClass.{v, w} R M zeroR zeroM action);
    let scale := HSMul.hSMul.{v, w, w} R M M (instHSMul.{v, w} R M smul);
    (s : Set.{u} α) (r : ∀ _i : α, R) (f : ∀ _i : α, M)
    let product := fun i : α => scale (r i) (f i);
    let lhs := Set.indicator.{u, w} α M zeroM s product;
    let rhs := fun i : α => scale (Set.indicator.{u, v} α R zeroR s r i) (f i); :
    Eq.{(max (u + 1) (w + 1))} (∀ _i : α, M) lhs rhs :=
  funext.{(u + 1), (w + 1)} α (fun _i : α => M) lhs rhs
    (Set.indicator_smul_apply_left.{u, v, w} α R M zeroR zeroM action s r f)
end_theorem

explicit_theorem
/-- At each point the scalar indicator acts on the fixed vector. -/
indicator_smul_const_apply.{u, v, w} {α : Type u} {R : Type v} {M : Type w}
    [zeroR : Zero.{v} R] [zeroM : Zero.{w} M]
    [action : SMulWithZero.{v, w} R M zeroR zeroM]
    let smul := SMulZeroClass.toSMul.{v, w} R M zeroM
      (SMulWithZero.toSMulZeroClass.{v, w} R M zeroR zeroM action);
    let scale := HSMul.hSMul.{v, w, w} R M M (instHSMul.{v, w} R M smul);
    (s : Set.{u} α) (r : ∀ _i : α, R) (m : M) (a : α)
    let product := fun i : α => scale (r i) m; :
    Eq.{(w + 1)} M (Set.indicator.{u, w} α M zeroM s product a)
      (scale (Set.indicator.{u, v} α R zeroR s r a) m) :=
  Set.indicator_smul_apply_left.{u, v, w} α R M zeroR zeroM action s r (fun _i : α => m) a
end_theorem

explicit_theorem
/-- Taking the indicator commutes with the action on a fixed vector. -/
indicator_smul_const.{u, v, w} {α : Type u} {R : Type v} {M : Type w}
    [zeroR : Zero.{v} R] [zeroM : Zero.{w} M]
    [action : SMulWithZero.{v, w} R M zeroR zeroM]
    let smul := SMulZeroClass.toSMul.{v, w} R M zeroM
      (SMulWithZero.toSMulZeroClass.{v, w} R M zeroR zeroM action);
    let scale := HSMul.hSMul.{v, w, w} R M M (instHSMul.{v, w} R M smul);
    (s : Set.{u} α) (r : ∀ _i : α, R) (m : M)
    let product := fun i : α => scale (r i) m;
    let lhs := Set.indicator.{u, w} α M zeroM s product;
    let rhs := fun i : α => scale (Set.indicator.{u, v} α R zeroR s r i) m; :
    Eq.{(max (u + 1) (w + 1))} (∀ _i : α, M) lhs rhs :=
  funext.{(u + 1), (w + 1)} α (fun _i : α => M) lhs rhs
    (Set.indicator_smul_const_apply.{u, v, w} α R M zeroR zeroM action s r m)
end_theorem

explicit_theorem
/-- Scaling the indicator of one gives the indicator of the constant scalar. -/
smul_indicator_one_apply.{u, v} {α : Type u} {R : Type v} [ops : MulZeroOneClass.{v} R]
    (s : Set.{u} α) (r : R) (a : α)
    let mulZero := MulZeroOneClass.toMulZeroClass.{v} R ops;
    let mulOne := MulZeroOneClass.toMulOneClass.{v} R ops;
    let zeroR := MulZeroClass.toZero.{v} R mulZero;
    let oneR := MulOne.toOne.{v} R (MulOneClass.toMulOne.{v} R mulOne);
    let scale := HSMul.hSMul.{v, v, v} R R R (instHSMul.{v, v} R R
      (instSMulOfMul.{v} R (MulZeroClass.toMul.{v} R mulZero)));
    let action := SMulWithZero.toSMulZeroClass.{v, v} R R zeroR zeroR
      (MulZeroClass.toSMulWithZero.{v} R mulZero);
    let functions := ∀ _i : α, R;
    let ones := OfNat.ofNat.{(max u v)} functions 1 (One.toOfNat1.{(max u v)} functions
      (Pi.instOne.{u, v} α (fun _i : α => R) (fun _i : α => oneR)));
    let restrict := Set.indicator.{u, v} α R zeroR s;
    let scaled := fun i : α => scale r (ones i);
    let constant := fun _i : α => r; :
    Eq.{(v + 1)} R (scale r (restrict ones a)) (restrict constant a) :=
  Eq.trans.{(v + 1)} R (scale r (restrict ones a)) (restrict scaled a) (restrict constant a)
    (Eq.symm.{(v + 1)} R (restrict scaled a) (scale r (restrict ones a))
      (Set.indicator_const_smul_apply.{u, v, v} α R R zeroR action s r ones a))
    (congrArg.{(max (u + 1) (v + 1)), (v + 1)} functions R scaled constant
      (fun f : functions => restrict f a)
      (funext.{(u + 1), (v + 1)} α (fun _i : α => R) scaled constant
        (fun _i : α => mul_one.{v} R mulOne r)))
end_theorem

end Set
