/-
Copyright (c) 2018 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau, Yury Kudryashov
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Data.Rat.Cast.CharZero
meta import Mathlib.Lean.Elab.PriorityIndependent.ExplicitTheorems

/-!
# Further basic results about `Algebra`'s over `ℚ`.

This file could usefully be split further.
-/

public section

assert_not_exists Subgroup

namespace RingHom

explicit_theorem
/-- A ring homomorphism commutes with the chosen rational algebra maps. -/
@[simp]
map_rat_algebraMap.{u, v} {R : Type u} {S : Type v}
    [sR : Semiring.{u} R] [sS : Semiring.{v} S]
    [aR : Algebra.{0, u} Rat R Rat.commSemiring sR]
    [aS : Algebra.{0, v} Rat S Rat.commSemiring sS]
    let ratOps := Semiring.toNonAssocSemiring.{0} Rat
      (CommSemiring.toSemiring.{0} Rat Rat.commSemiring);
    let opsR := Semiring.toNonAssocSemiring.{u} R sR;
    let opsS := Semiring.toNonAssocSemiring.{v} S sS;
    let homR := RingHom.{0, u} Rat R ratOps opsR;
    let homS := RingHom.{0, v} Rat S ratOps opsS;
    let homRS := RingHom.{u, v} R S opsR opsS;
    let applyR := DFunLike.coe.{(u + 1), 1, (u + 1)} homR Rat (fun _x : Rat => R)
      (RingHom.instFunLike.{0, u} Rat R ratOps opsR);
    let applyS := DFunLike.coe.{(v + 1), 1, (v + 1)} homS Rat (fun _x : Rat => S)
      (RingHom.instFunLike.{0, v} Rat S ratOps opsS);
    let applyRS := DFunLike.coe.{(max (u + 1) (v + 1)), (u + 1), (v + 1)}
      homRS R (fun _x : R => S) (RingHom.instFunLike.{u, v} R S opsR opsS);
    let mapR := Algebra.algebraMap.{0, u} Rat R Rat.commSemiring sR aR;
    let mapS := Algebra.algebraMap.{0, v} Rat S Rat.commSemiring sS aS;
    (f : homRS)
    let composite := RingHom.comp.{0, u, v} Rat R S ratOps opsR opsS f mapR;
    (r : Rat) : Eq.{(v + 1)} S (applyRS f (applyR mapR r)) (applyS mapS r) :=
  RingHom.congr_fun.{0, v} Rat S ratOps opsS composite mapS
    (Subsingleton.elim.{(v + 1)} homS (Rat.subsingleton_ringHom.{v} S sS) composite mapS) r
end_theorem

end RingHom

namespace NNRat

explicit_instance noncomputable
/-- The nonnegative rational algebra structure supplied by the division semiring. -/
_root_.DivisionSemiring.toNNRatAlgebra.{u} {R : Type u} [d : DivisionSemiring.{u} R]
    let semiring := DivisionSemiring.toSemiring.{u} R d;
    let ops := Semiring.toNonAssocSemiring.{u} R semiring;
    [c : CharZero.{u} R (AddCommMonoidWithOne.toAddMonoidWithOne.{u} R
        (NonAssocSemiring.toAddCommMonoidWithOne.{u} R ops))] :
    Algebra.{0, u} NNRat R instCommSemiringNNRat semiring :=
  Algebra.mk.{0, u} NNRat R instCommSemiringNNRat semiring
    (DivisionSemiring.toNNQSMul.{u} R d c) (NNRat.castHom.{u} R d c)
    (NNRat.cast_commute.{u} R d c) (NNRat.smul_def.{u} R d c)
end_theorem

explicit_instance
/-- Ring homomorphisms between characteristic-zero division semirings preserve
nonnegative rational scalars. -/
_root_.RingHomClass.toLinearMapClassNNRat.{u, v, w} {F : Type u} {R : Type v} {S : Type w}
    [dR : DivisionSemiring.{v} R]
    let sR := DivisionSemiring.toSemiring.{v} R dR;
    let opsR := Semiring.toNonAssocSemiring.{v} R sR;
    [cR : CharZero.{v} R (AddCommMonoidWithOne.toAddMonoidWithOne.{v} R
        (NonAssocSemiring.toAddCommMonoidWithOne.{v} R opsR))]
    [dS : DivisionSemiring.{w} S]
    let sS := DivisionSemiring.toSemiring.{w} S dS;
    let opsS := Semiring.toNonAssocSemiring.{w} S sS;
    [cS : CharZero.{w} S (AddCommMonoidWithOne.toAddMonoidWithOne.{w} S
        (NonAssocSemiring.toAddCommMonoidWithOne.{w} S opsS))]
    [fl : FunLike.{(u + 1), (v + 1), (w + 1)} F R S]
    [hom : RingHomClass.{u, v, w} F R S opsR opsS fl]
    let scalars := CommSemiring.toSemiring.{0} NNRat instCommSemiringNNRat;
    let identity := RingHom.id.{0} NNRat (Semiring.toNonAssocSemiring.{0} NNRat scalars);
    let addR := Semiring.toAddCommMonoid.{v} R sR;
    let zeroR := AddZeroClass.toAddZero.{v} R
      (AddMonoid.toAddZeroClass.{v} R (AddCommMonoid.toAddMonoid.{v} R addR));
    let oneR := MulOneClass.toMulOne.{v} R
      (MulZeroOneClass.toMulOneClass.{v} R (NonAssocSemiring.toMulZeroOneClass.{v} R opsR));
    let mulR := MulOne.toMul.{v} R oneR;
    let aR := DivisionSemiring.toNNRatAlgebra.{v} R dR cR;
    let moduleR := Algebra.toModule.{0, v} NNRat R instCommSemiringNNRat sR aR;
    let smulR := Algebra.toSMul.{0, v} NNRat R instCommSemiringNNRat sR aR;
    let scaleR := SMul.smul.{0, v} NNRat R smulR;
    let castR := NNRat.cast.{v} R (DivisionSemiring.toNNRatCast.{v} R dR cR);
    let addS := Semiring.toAddCommMonoid.{w} S sS;
    let zeroS := AddZeroClass.toAddZero.{w} S
      (AddMonoid.toAddZeroClass.{w} S (AddCommMonoid.toAddMonoid.{w} S addS));
    let oneS := MulOneClass.toMulOne.{w} S
      (MulZeroOneClass.toMulOneClass.{w} S (NonAssocSemiring.toMulZeroOneClass.{w} S opsS));
    let mulS := MulOne.toMul.{w} S oneS;
    let aS := DivisionSemiring.toNNRatAlgebra.{w} S dS cS;
    let moduleS := Algebra.toModule.{0, w} NNRat S instCommSemiringNNRat sS aS;
    let smulS := Algebra.toSMul.{0, w} NNRat S instCommSemiringNNRat sS aS;
    let scaleS := SMul.smul.{0, w} NNRat S smulS;
    let castS := NNRat.cast.{w} S (DivisionSemiring.toNNRatCast.{w} S dS cS);
    let additive := AddMonoidHomClass.toAddHomClass.{u, v, w} F R S zeroR zeroS fl
      (RingHomClass.toAddMonoidHomClass.{u, v, w} F R S opsR opsS fl hom);
    let multiplicative := MonoidHomClass.toMulHomClass.{u, v, w} F R S oneR oneS fl
      (RingHomClass.toMonoidHomClass.{u, v, w} F R S opsR opsS fl hom);
    let evaluate := DFunLike.coe.{(u + 1), (v + 1), (w + 1)} F R (fun _x : R => S) fl;
    let productR := Mul.mul.{v} R mulR;
    let productS := Mul.mul.{w} S mulS;
    let mulMap := map_mul.{v, w, u} R S F mulR mulS fl multiplicative;
    let castMap := map_nnratCast.{v, u, w} R F S dR cR dS cS fl hom;
    let sourceLaw := NNRat.smul_def.{v} R dR cR;
    let targetLaw := NNRat.smul_def.{w} S dS cS;
    let trans := fun a : S => fun b : S => fun c : S => Eq.trans.{(w + 1)} S a b c;
    let symm := fun a : S => fun b : S => Eq.symm.{(w + 1)} S a b;
    let sourceProduct := fun q : NNRat => fun x : R => productR (castR q) x;
    let mappedProduct := fun f : F => fun q : NNRat => fun x : R =>
      productS (evaluate f (castR q)) (evaluate f x);
    let targetProduct := fun f : F => fun q : NNRat => fun x : R =>
      productS (castS q) (evaluate f x); :
    LinearMapClass.{u, 0, v, w} F NNRat R S scalars addR addS moduleR moduleS fl :=
  SemilinearMapClass.mk.{u, 0, 0, v, w} F NNRat NNRat scalars scalars identity
    R S addR addS moduleR moduleS fl additive
    (MulActionSemiHomClass.mk.{u, 0, 0, v, w} F NNRat NNRat (id.{1} NNRat) R S smulR smulS fl
      (fun f : F => fun q : NNRat => fun x : R =>
        trans (evaluate f (scaleR q x)) (evaluate f (sourceProduct q x)) (scaleS q (evaluate f x))
          (congrArg.{(v + 1), (w + 1)} R S (scaleR q x) (sourceProduct q x)
            (evaluate f) (sourceLaw q x))
          (trans (evaluate f (sourceProduct q x)) (mappedProduct f q x) (scaleS q (evaluate f x))
            (mulMap f (castR q) x)
            (trans (mappedProduct f q x) (targetProduct f q x) (scaleS q (evaluate f x))
              (congrArg.{(w + 1), (w + 1)} S S (evaluate f (castR q)) (castS q)
                (fun y : S => productS y (evaluate f x)) (castMap f q))
              (symm (scaleS q (evaluate f x)) (targetProduct f q x)
                (targetLaw q (evaluate f x)))))))
end_theorem

explicit_instance
/-- Nonnegative rational scalars commute with actions that commute with multiplication. -/
instSMulCommClass.{u, v} {R : Type u} {S : Type v}
    [d : DivisionSemiring.{v} S]
    let sS := DivisionSemiring.toSemiring.{v} S d;
    let opsS := Semiring.toNonAssocSemiring.{v} S sS;
    [c : CharZero.{v} S
      (AddCommMonoidWithOne.toAddMonoidWithOne.{v} S
        (NonAssocSemiring.toAddCommMonoidWithOne.{v} S opsS))]
    [action : SMul.{u, v} R S]
    let mulS := Distrib.toMul.{v} S (instDistribOfSemiring.{v} S sS);
    let multiply := instSMulOfMul.{v} S mulS;
    let rational := Algebra.toSMul.{0, v} NNRat S instCommSemiringNNRat sS
      (DivisionSemiring.toNNRatAlgebra.{v} S d c);
    [comm : SMulCommClass.{u, v, v} R S S action multiply]
    let act := SMul.smul.{u, v} R S action;
    let scale := SMul.smul.{0, v} NNRat S rational;
    let mul := Mul.mul.{v} S mulS;
    let cast := NNRat.cast.{v} S (DivisionSemiring.toNNRatCast.{v} S d c);
    let castMul := NNRat.smul_def.{v} S d c;
    let interchange := mul_smul_comm.{u, v} R S mulS action comm;
    let trans := fun a : S => fun b : S => fun c : S => Eq.trans.{(v + 1)} S a b c;
    let symm := fun a : S => fun b : S => Eq.symm.{(v + 1)} S a b; :
    SMulCommClass.{0, u, v} NNRat R S rational action :=
  SMulCommClass.mk.{0, u, v} NNRat R S rational action
    (fun q : NNRat => fun r : R => fun x : S =>
      trans (scale q (act r x)) (mul (cast q) (act r x)) (act r (scale q x))
        (castMul q (act r x))
        (trans (mul (cast q) (act r x)) (act r (mul (cast q) x)) (act r (scale q x))
          (interchange r (cast q) x)
          (congrArg.{(v + 1), (v + 1)} S S (mul (cast q) x) (scale q x) (act r)
            (symm (scale q x) (mul (cast q) x) (castMul q x)))))
end_theorem

explicit_instance
/-- An action commuting with multiplication on `S` commutes with its nonnegative rational action. -/
instSMulCommClass'.{u, v} {R : Type u} {S : Type v}
    [d : DivisionSemiring.{v} S]
    let sS := DivisionSemiring.toSemiring.{v} S d;
    let opsS := Semiring.toNonAssocSemiring.{v} S sS;
    [c : CharZero.{v} S
      (AddCommMonoidWithOne.toAddMonoidWithOne.{v} S
        (NonAssocSemiring.toAddCommMonoidWithOne.{v} S opsS))]
    [action : SMul.{u, v} R S]
    let multiply := instSMulOfMul.{v} S (Distrib.toMul.{v} S (instDistribOfSemiring.{v} S sS));
    let rational := Algebra.toSMul.{0, v} NNRat S instCommSemiringNNRat sS
      (DivisionSemiring.toNNRatAlgebra.{v} S d c);
    [comm : SMulCommClass.{v, u, v} S R S multiply action] :
    SMulCommClass.{u, 0, v} R NNRat S action rational :=
  SMulCommClass.symm.{0, u, v} NNRat R S rational action
    (NNRat.instSMulCommClass.{u, v} R S d c action
      (SMulCommClass.symm.{v, u, v} S R S multiply action comm))
end_theorem

end NNRat

namespace Rat

explicit_instance noncomputable
/-- The rational algebra structure supplied by the division ring. -/
_root_.DivisionRing.toRatAlgebra.{u} {R : Type u} [d : DivisionRing.{u} R]
    let ring := DivisionRing.toRing.{u} R d;
    [c : CharZero.{u} R
      (AddGroupWithOne.toAddMonoidWithOne.{u} R (Ring.toAddGroupWithOne.{u} R ring))]
    let semiring := Ring.toSemiring.{u} R ring; :
    Algebra.{0, u} Rat R Rat.commSemiring semiring :=
  Algebra.mk.{0, u} Rat R Rat.commSemiring semiring
    (DivisionRing.toQSMul.{u} R d c) (Rat.castHom.{u} R d c)
    (Rat.cast_commute.{u} R d c) (Rat.smul_def.{u} R d c)
end_theorem

explicit_instance
/-- Ring homomorphisms between characteristic-zero division rings preserve rational scalars. -/
_root_.RingHomClass.toLinearMapClassRat.{u, v, w} {F : Type u} {R : Type v} {S : Type w}
    [dR : DivisionRing.{v} R]
    let ringR := DivisionRing.toRing.{v} R dR;
    [cR : CharZero.{v} R
      (AddGroupWithOne.toAddMonoidWithOne.{v} R (Ring.toAddGroupWithOne.{v} R ringR))]
    let sR := Ring.toSemiring.{v} R ringR;
    let opsR := Semiring.toNonAssocSemiring.{v} R sR;
    [dS : DivisionRing.{w} S]
    let ringS := DivisionRing.toRing.{w} S dS;
    [cS : CharZero.{w} S
      (AddGroupWithOne.toAddMonoidWithOne.{w} S (Ring.toAddGroupWithOne.{w} S ringS))]
    let sS := Ring.toSemiring.{w} S ringS;
    let opsS := Semiring.toNonAssocSemiring.{w} S sS;
    [fl : FunLike.{(u + 1), (v + 1), (w + 1)} F R S]
    [hom : RingHomClass.{u, v, w} F R S opsR opsS fl]
    let scalars := Rat.semiring;
    let identity := RingHom.id.{0} Rat (Semiring.toNonAssocSemiring.{0} Rat scalars);
    let addR := Semiring.toAddCommMonoid.{v} R sR;
    let zeroR := AddZeroClass.toAddZero.{v} R
      (AddMonoid.toAddZeroClass.{v} R (AddCommMonoid.toAddMonoid.{v} R addR));
    let oneR := MulOneClass.toMulOne.{v} R
      (MulZeroOneClass.toMulOneClass.{v} R (NonAssocSemiring.toMulZeroOneClass.{v} R opsR));
    let mulR := MulOne.toMul.{v} R oneR;
    let aR := DivisionRing.toRatAlgebra.{v} R dR cR;
    let moduleR := Algebra.toModule.{0, v} Rat R Rat.commSemiring sR aR;
    let smulR := Algebra.toSMul.{0, v} Rat R Rat.commSemiring sR aR;
    let scaleR := SMul.smul.{0, v} Rat R smulR;
    let castR := Rat.cast.{v} R (DivisionRing.toRatCast.{v} R dR cR);
    let addS := Semiring.toAddCommMonoid.{w} S sS;
    let zeroS := AddZeroClass.toAddZero.{w} S
      (AddMonoid.toAddZeroClass.{w} S (AddCommMonoid.toAddMonoid.{w} S addS));
    let oneS := MulOneClass.toMulOne.{w} S
      (MulZeroOneClass.toMulOneClass.{w} S (NonAssocSemiring.toMulZeroOneClass.{w} S opsS));
    let mulS := MulOne.toMul.{w} S oneS;
    let aS := DivisionRing.toRatAlgebra.{w} S dS cS;
    let moduleS := Algebra.toModule.{0, w} Rat S Rat.commSemiring sS aS;
    let smulS := Algebra.toSMul.{0, w} Rat S Rat.commSemiring sS aS;
    let scaleS := SMul.smul.{0, w} Rat S smulS;
    let castS := Rat.cast.{w} S (DivisionRing.toRatCast.{w} S dS cS);
    let additive := AddMonoidHomClass.toAddHomClass.{u, v, w} F R S zeroR zeroS fl
      (RingHomClass.toAddMonoidHomClass.{u, v, w} F R S opsR opsS fl hom);
    let multiplicative := MonoidHomClass.toMulHomClass.{u, v, w} F R S oneR oneS fl
      (RingHomClass.toMonoidHomClass.{u, v, w} F R S opsR opsS fl hom);
    let evaluate := DFunLike.coe.{(u + 1), (v + 1), (w + 1)} F R (fun _x : R => S) fl;
    let productR := Mul.mul.{v} R mulR;
    let productS := Mul.mul.{w} S mulS;
    let mulMap := map_mul.{v, w, u} R S F mulR mulS fl multiplicative;
    let castMap := map_ratCast.{v, u, w} R F S dR cR dS cS fl hom;
    let sourceLaw := Rat.smul_def.{v} R dR cR;
    let targetLaw := Rat.smul_def.{w} S dS cS;
    let trans := fun a : S => fun b : S => fun c : S => Eq.trans.{(w + 1)} S a b c;
    let symm := fun a : S => fun b : S => Eq.symm.{(w + 1)} S a b;
    let sourceProduct := fun q : Rat => fun x : R => productR (castR q) x;
    let mappedProduct := fun f : F => fun q : Rat => fun x : R =>
      productS (evaluate f (castR q)) (evaluate f x);
    let targetProduct := fun f : F => fun q : Rat => fun x : R =>
      productS (castS q) (evaluate f x); :
    LinearMapClass.{u, 0, v, w} F Rat R S scalars addR addS moduleR moduleS fl :=
  SemilinearMapClass.mk.{u, 0, 0, v, w} F Rat Rat scalars scalars identity
    R S addR addS moduleR moduleS fl additive
    (MulActionSemiHomClass.mk.{u, 0, 0, v, w} F Rat Rat (id.{1} Rat) R S smulR smulS fl
      (fun f : F => fun q : Rat => fun x : R =>
        trans (evaluate f (scaleR q x)) (evaluate f (sourceProduct q x)) (scaleS q (evaluate f x))
          (congrArg.{(v + 1), (w + 1)} R S (scaleR q x) (sourceProduct q x)
            (evaluate f) (sourceLaw q x))
          (trans (evaluate f (sourceProduct q x)) (mappedProduct f q x) (scaleS q (evaluate f x))
            (mulMap f (castR q) x)
            (trans (mappedProduct f q x) (targetProduct f q x) (scaleS q (evaluate f x))
              (congrArg.{(w + 1), (w + 1)} S S (evaluate f (castR q)) (castS q)
                (fun y : S => productS y (evaluate f x)) (castMap f q))
              (symm (scaleS q (evaluate f x)) (targetProduct f q x)
                (targetLaw q (evaluate f x)))))))
end_theorem

explicit_instance
/-- A ring equivalence between division rings of characteristic zero preserves rational scalars. -/
_root_.RingEquivClass.toLinearEquivClassRat.{w, u, v} {F : Type w} {R : Type u} {S : Type v}
    [dR : DivisionRing.{u} R]
    let rR := DivisionRing.toRing.{u} R dR;
    [cR : CharZero.{u} R
      (AddGroupWithOne.toAddMonoidWithOne.{u} R (Ring.toAddGroupWithOne.{u} R rR))]
    [dS : DivisionRing.{v} S]
    let rS := DivisionRing.toRing.{v} S dS;
    [cS : CharZero.{v} S
      (AddGroupWithOne.toAddMonoidWithOne.{v} S (Ring.toAddGroupWithOne.{v} S rS))]
    let sR := Ring.toSemiring.{u} R rR;
    let sS := Ring.toSemiring.{v} S rS;
    let distR := instDistribOfSemiring.{u} R sR;
    let distS := instDistribOfSemiring.{v} S sS;
    let mulR := Distrib.toMul.{u} R distR;
    let addR := Distrib.toAdd.{u} R distR;
    let mulS := Distrib.toMul.{v} S distS;
    let addS := Distrib.toAdd.{v} S distS;
    [equiv : EquivLike.{(w + 1), (u + 1), (v + 1)} F R S]
    [ringEquiv : RingEquivClass.{w, u, v} F R S mulR addR mulS addS equiv]
    let sumsR := Semiring.toAddCommMonoid.{u} R sR;
    let sumsS := Semiring.toAddCommMonoid.{v} S sS;
    let modR := Algebra.toModule.{0, u} Rat R Rat.commSemiring sR
      (DivisionRing.toRatAlgebra.{u} R dR cR);
    let modS := Algebra.toModule.{0, v} Rat S Rat.commSemiring sS
      (DivisionRing.toRatAlgebra.{v} S dS cS);
    let idRat := RingHom.id.{0} Rat (Semiring.toNonAssocSemiring.{0} Rat Rat.semiring);
    let inverse := RingHomInvPair.ids.{0} Rat Rat.semiring;
    let funLike := EquivLike.toFunLike.{(w + 1), (u + 1), (v + 1)} F R S equiv;
    let ringHom := RingEquivClass.toRingHomClass.{w, u, v} F R S equiv
      (Semiring.toNonAssocSemiring.{u} R sR) (Semiring.toNonAssocSemiring.{v} S sS) ringEquiv;
    let addEquiv := RingEquivClass.toAddEquivClass.{w, u, v} F R S equiv
      mulR addR mulS addS ringEquiv;
    let linear := RingHomClass.toLinearMapClassRat.{w, u, v} F R S dR cR dS cS funLike ringHom; :
    LinearEquivClass.{w, 0, u, v} F Rat R S Rat.semiring sumsR sumsS modR modS equiv :=
  SemilinearEquivClass.mk.{w, 0, 0, u, v} F Rat Rat Rat.semiring Rat.semiring idRat idRat
    inverse inverse R S sumsR sumsS modR modS equiv addEquiv
    (LinearMapClass.map_smul.{0, u, v, w} Rat R S Rat.semiring
      sumsR sumsS modR modS F funLike linear)
end_theorem

explicit_instance
/-- Rational scalars commute with actions that commute with multiplication. -/
instSMulCommClass.{u, v} {R : Type u} {S : Type v}
    [d : DivisionRing.{v} S]
    let ring := DivisionRing.toRing.{v} S d;
    [c : CharZero.{v} S
      (AddGroupWithOne.toAddMonoidWithOne.{v} S (Ring.toAddGroupWithOne.{v} S ring))]
    [action : SMul.{u, v} R S]
    let sS := Ring.toSemiring.{v} S ring;
    let mulS := Distrib.toMul.{v} S (instDistribOfSemiring.{v} S sS);
    let multiply := instSMulOfMul.{v} S mulS;
    let rational := Algebra.toSMul.{0, v} Rat S Rat.commSemiring sS
      (DivisionRing.toRatAlgebra.{v} S d c);
    [comm : SMulCommClass.{u, v, v} R S S action multiply]
    let act := SMul.smul.{u, v} R S action;
    let scale := SMul.smul.{0, v} Rat S rational;
    let mul := Mul.mul.{v} S mulS;
    let cast := Rat.cast.{v} S (DivisionRing.toRatCast.{v} S d c);
    let castMul := Rat.smul_def.{v} S d c;
    let interchange := mul_smul_comm.{u, v} R S mulS action comm;
    let trans := fun a : S => fun b : S => fun c : S => Eq.trans.{(v + 1)} S a b c;
    let symm := fun a : S => fun b : S => Eq.symm.{(v + 1)} S a b; :
    SMulCommClass.{0, u, v} Rat R S rational action :=
  SMulCommClass.mk.{0, u, v} Rat R S rational action
    (fun q : Rat => fun r : R => fun x : S =>
      trans (scale q (act r x)) (mul (cast q) (act r x)) (act r (scale q x))
        (castMul q (act r x))
        (trans (mul (cast q) (act r x)) (act r (mul (cast q) x)) (act r (scale q x))
          (interchange r (cast q) x)
          (congrArg.{(v + 1), (v + 1)} S S (mul (cast q) x) (scale q x) (act r)
            (symm (scale q x) (mul (cast q) x) (castMul q x)))))
end_theorem

explicit_instance
/-- An action commuting with multiplication on `S` commutes with its rational action. -/
instSMulCommClass'.{u, v} {R : Type u} {S : Type v}
    [d : DivisionRing.{v} S]
    let ring := DivisionRing.toRing.{v} S d;
    [c : CharZero.{v} S
      (AddGroupWithOne.toAddMonoidWithOne.{v} S (Ring.toAddGroupWithOne.{v} S ring))]
    [action : SMul.{u, v} R S]
    let sS := Ring.toSemiring.{v} S ring;
    let multiply := instSMulOfMul.{v} S (Distrib.toMul.{v} S (instDistribOfSemiring.{v} S sS));
    let rational := Algebra.toSMul.{0, v} Rat S Rat.commSemiring sS
      (DivisionRing.toRatAlgebra.{v} S d c);
    [comm : SMulCommClass.{v, u, v} S R S multiply action] :
    SMulCommClass.{u, 0, v} R Rat S action rational :=
  SMulCommClass.symm.{0, u, v} Rat R S rational action
    (Rat.instSMulCommClass.{u, v} R S d c action
      (SMulCommClass.symm.{v, u, v} S R S multiply action comm))
end_theorem

explicit_instance
/-- A semiring has at most one rational algebra structure. -/
algebra_rat_subsingleton.{u} {R : Type u} [sR : Semiring.{u} R]
    let algebras := Algebra.{0, u} Rat R Rat.commSemiring sR;
    let ratOps := Semiring.toNonAssocSemiring.{0} Rat
      (CommSemiring.toSemiring.{0} Rat Rat.commSemiring);
    let opsR := Semiring.toNonAssocSemiring.{u} R sR;
    let hom := RingHom.{0, u} Rat R ratOps opsR;
    let map := fun a : algebras => Algebra.algebraMap.{0, u} Rat R Rat.commSemiring sR a;
    let uniqueHom := Subsingleton.elim.{(u + 1)} hom (Rat.subsingleton_ringHom.{u} R sR); :
    Subsingleton.{(u + 1)} algebras :=
  Subsingleton.intro.{(u + 1)} algebras (fun a : algebras => fun b : algebras =>
    Algebra.algebra_ext.{0, u} Rat Rat.commSemiring R sR a b
      (RingHom.congr_fun.{0, u} Rat R ratOps opsR (map a) (map b) (uniqueHom (map a) (map b))))
end_theorem

end Rat
