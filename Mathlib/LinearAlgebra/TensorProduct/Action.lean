/-
Copyright (c) 2018 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau, Mario Carneiro
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Construction
meta import Mathlib.Lean.Elab.PriorityIndependent.ExplicitTheorems

/-!
# Scalar actions on tensor products

The action of a second monoid on the left factor descends to the tensor product when it
commutes with the base scalars. The class `TensorProduct.CompatibleSMul` describes when
an action can be moved between factors.
-/

@[expose] public section

namespace TensorProduct

universe u_1 u_2 u_5 u_6

/-- A typeclass for `SMul` structures which can be moved across a tensor product.

This typeclass is generated automatically from an `IsScalarTower` instance, but exists so that
we can also add an instance for `AddCommGroup.toIntModule`, allowing `z •` to be moved even if
`R` does not support negation.

Note that `Module R' (M ⊗[R] N)` is available even without this typeclass on `R'`; it's only
needed if `TensorProduct.smul_tmul`, `TensorProduct.smul_tmul'`, or `TensorProduct.tmul_smul` is
used.
-/
class CompatibleSMul (R : Type u_1) (R' : Type u_2)
    [CommSemiring R] [Monoid R'] (M : Type u_5) (N : Type u_6)
    [AddCommMonoid M] [AddCommMonoid N]
    [field_type% (R R' sR mR M N aM aN) [] .{u_2, u_5}
      DistribMulAction.{u_2, u_5} R' M mR (AddCommMonoid.toAddMonoid.{u_5} M aM)
    end_field]
    [field_type% (R R' sR mR M N aM aN dM) [] .{u_1, u_5}
      Module.{u_1, u_5} R M (CommSemiring.toSemiring.{u_1} R sR) aM
    end_field]
    [field_type% (R R' sR mR M N aM aN dM mM) [] .{u_1, u_6}
      Module.{u_1, u_6} R N (CommSemiring.toSemiring.{u_1} R sR) aN
    end_field]
    [field_type% (R R' sR mR M N aM aN dM mM mN) [] .{u_2, u_6}
      DistribMulAction.{u_2, u_6} R' N mR (AddCommMonoid.toAddMonoid.{u_6} N aN)
    end_field] : Prop where
  smul_tmul : field_type% (R R' sR mR M N aM aN dM mM mN dN) [] .{u_1, u_2, u_5, u_6}
    let tensor := TensorProduct.{u_1, u_5, u_6} R sR M N aM aN mM mN;
    let tmul := TensorProduct.tmul.{u_1, u_5, u_6} R sR M N aM aN mM mN;
    let monoidM := AddCommMonoid.toAddMonoid.{u_5} M aM;
    let monoidN := AddCommMonoid.toAddMonoid.{u_6} N aN;
    let zeroM := AddMonoid.toAddZeroClass.{u_5} M monoidM;
    let zeroN := AddMonoid.toAddZeroClass.{u_6} N monoidN;
    let actionM := SMulZeroClass.toSMul.{u_2, u_5} R' M
      (AddZero.toZero.{u_5} M (AddZeroClass.toAddZero.{u_5} M zeroM))
      (DistribSMul.toSMulZeroClass.{u_2, u_5} R' M zeroM
        (DistribMulAction.toDistribSMul.{u_2, u_5} R' M mR monoidM dM));
    let actionN := SMulZeroClass.toSMul.{u_2, u_6} R' N
      (AddZero.toZero.{u_6} N (AddZeroClass.toAddZero.{u_6} N zeroN))
      (DistribSMul.toSMulZeroClass.{u_2, u_6} R' N zeroN
        (DistribMulAction.toDistribSMul.{u_2, u_6} R' N mR monoidN dN));
    let smulM := HSMul.hSMul.{u_2, u_5, u_5} R' M M (instHSMul.{u_2, u_5} R' M actionM);
    let smulN := HSMul.hSMul.{u_2, u_6, u_6} R' N N (instHSMul.{u_2, u_6} R' N actionN);
    ∀ r : R', ∀ m : M, ∀ n : N,
      Eq.{(max (u_5 + 1) (u_6 + 1))} tensor (tmul (smulM r m) n) (tmul m (smulN r n))
  end_field

explicit_instance
/-- Note that this provides the default `CompatibleSMul R R M N` instance through
`IsScalarTower.left`. -/
(priority := 100) CompatibleSMul.isScalarTower.{u_1, u_2, u_5, u_6} {R : Type u_1}
    {R' : Type u_2}
    [_ as commSemiring : CommSemiring.{u_1} R]
    [_ as scalarMonoid : Monoid.{u_2} R']
    {M : Type u_5} {N : Type u_6}
    [_ as addM : AddCommMonoid.{u_5} M]
    [_ as addN : AddCommMonoid.{u_6} N]
    let addMonoid := AddCommMonoid.toAddMonoid.{u_5} M addM;
    [_ as distribM : DistribMulAction.{u_2, u_5} R' M scalarMonoid addMonoid]
    let semiring := CommSemiring.toSemiring.{u_1} R commSemiring;
    [_ as moduleRM : Module.{u_1, u_5} R M semiring addM]
    [_ as moduleRN : Module.{u_1, u_6} R N semiring addN]
    [_ as smulScalars : SMul.{u_2, u_1} R' R]
    let monoid := Semiring.toMonoid.{u_1} R semiring;
    let addZero := AddMonoid.toAddZeroClass.{u_5} M addMonoid;
    let distributes := Module.toDistribMulAction.{u_1, u_5} R M semiring addM moduleRM;
    let addZeroOps := AddZeroClass.toAddZero.{u_5} M addZero;
    let distribSMul :=
      DistribMulAction.toDistribSMul.{u_2, u_5} R' M scalarMonoid addMonoid distribM;
    let zeroInst := AddZero.toZero.{u_5} M addZeroOps;
    let distribSMulZero := DistribSMul.toSMulZeroClass.{u_2, u_5} R' M addZero distribSMul;
    let distribSMul' := DistribMulAction.toDistribSMul.{u_1, u_5} R M monoid addMonoid distributes;
    let distribSMulZero' := DistribSMul.toSMulZeroClass.{u_1, u_5} R M addZero distribSMul';
    let action := SMulZeroClass.toSMul.{u_2, u_5} R' M zeroInst distribSMulZero;
    let action' := SMulZeroClass.toSMul.{u_1, u_5} R M zeroInst distribSMulZero';
    let tower := IsScalarTower.{u_2, u_1, u_5} R' R M smulScalars action' action;
    [_ as towerM : tower]
    let addMonoid' := AddCommMonoid.toAddMonoid.{u_6} N addN;
    [_ as distribN : DistribMulAction.{u_2, u_6} R' N scalarMonoid addMonoid']
    let addZero' := AddMonoid.toAddZeroClass.{u_6} N addMonoid';
    let distributes' := Module.toDistribMulAction.{u_1, u_6} R N semiring addN moduleRN;
    let addZeroOps' := AddZeroClass.toAddZero.{u_6} N addZero';
    let distribSMul'' :=
      DistribMulAction.toDistribSMul.{u_2, u_6} R' N scalarMonoid addMonoid' distribN;
    let zeroInst' := AddZero.toZero.{u_6} N addZeroOps';
    let distribSMulZero'' := DistribSMul.toSMulZeroClass.{u_2, u_6} R' N addZero' distribSMul'';
    let distribSMul''' :=
      DistribMulAction.toDistribSMul.{u_1, u_6} R N monoid addMonoid' distributes';
    let distribSMulZero''' := DistribSMul.toSMulZeroClass.{u_1, u_6} R N addZero' distribSMul''';
    let action'' := SMulZeroClass.toSMul.{u_2, u_6} R' N zeroInst' distribSMulZero'';
    let action''' := SMulZeroClass.toSMul.{u_1, u_6} R N zeroInst' distribSMulZero''';
    let tower' := IsScalarTower.{u_2, u_1, u_6} R' R N smulScalars action''' action'';
    [_ as towerN : tower']
    let tensor := TensorProduct.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let tmul := TensorProduct.tmul.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let trans := Eq.trans.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let smulR := HSMul.hSMul.{u_2, u_1, u_1} R' R R (instHSMul.{u_2, u_1} R' R smulScalars);
    let smulM := HSMul.hSMul.{u_2, u_5, u_5} R' M M (instHSMul.{u_2, u_5} R' M action);
    let smulN := HSMul.hSMul.{u_2, u_6, u_6} R' N N (instHSMul.{u_2, u_6} R' N action'');
    let baseSMulM := HSMul.hSMul.{u_1, u_5, u_5} R M M (instHSMul.{u_1, u_5} R M action');
    let baseSMulN := HSMul.hSMul.{u_1, u_6, u_6} R N N (instHSMul.{u_1, u_6} R N action''');
    let one := OfNat.ofNat.{u_1} R 1
      (One.toOfNat1.{u_1} R (MulOne.toOne.{u_1} R
        (MulOneClass.toMulOne.{u_1} R (Monoid.toMulOneClass.{u_1} R monoid))));
    let inducedScalar := fun r : R' => smulR r one;
    let mulActionM := DistribMulAction.toMulAction.{u_1, u_5} R M monoid addMonoid distributes;
    let mulActionN := DistribMulAction.toMulAction.{u_1, u_6} R N monoid addMonoid' distributes';
    let throughM := fun r : R' => fun m : M =>
      Eq.trans.{(u_5 + 1)} M (baseSMulM (inducedScalar r) m) (smulM r (baseSMulM one m)) (smulM r m)
        (smul_assoc.{u_5, u_2, u_1} M R' R smulScalars action' action towerM r one m)
        (congrArg.{(u_5 + 1), (u_5 + 1)} M M (baseSMulM one m) m (smulM r)
          (one_smul.{u_1, u_5} R M monoid mulActionM m));
    let throughN := fun r : R' => fun n : N =>
      Eq.trans.{(u_6 + 1)} N (baseSMulN (inducedScalar r) n) (smulN r (baseSMulN one n)) (smulN r n)
        (smul_assoc.{u_6, u_2, u_1} N R' R smulScalars action''' action'' towerN r one n)
        (congrArg.{(u_6 + 1), (u_6 + 1)} N N (baseSMulN one n) n (smulN r)
          (one_smul.{u_1, u_6} R N monoid mulActionN n));
    let factors := Prod.{u_5, u_6} M N;
    let free := FreeAddMonoid.{(max u_5 u_6)} factors;
    let freeMonoid := AddRightCancelMonoid.toAddMonoid.{(max u_5 u_6)} free
      (AddCancelMonoid.toAddRightCancelMonoid.{(max u_5 u_6)} free
        (FreeAddMonoid.instAddCancelMonoid.{(max u_5 u_6)} factors));
    let freeAdd := AddSemigroup.toAdd.{(max u_5 u_6)} free
      (AddMonoid.toAddSemigroup.{(max u_5 u_6)} free freeMonoid);
    let relation :=
      TensorProduct.Eqv.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let congruence := addConGen.{(max u_5 u_6)} free freeAdd relation;
    let quotientSetoid := AddCon.toSetoid.{(max u_5 u_6)} free freeAdd congruence;
    let generator := fun m : M => fun n : N =>
      FreeAddMonoid.of.{(max u_5 u_6)} factors (Prod.mk.{u_5, u_6} M N m n);
    let balance := fun s : R => fun m : M => fun n : N =>
      Quotient.sound'.{(max (u_5 + 1) (u_6 + 1))} free quotientSetoid
        (generator (baseSMulM s m) n) (generator m (baseSMulN s n))
        (AddConGen.Rel.of.{(max u_5 u_6)} free freeAdd relation
          (generator (baseSMulM s m) n) (generator m (baseSMulN s n))
          (TensorProduct.Eqv.of_smul.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN
            s m n)); :
    TensorProduct.CompatibleSMul.{u_1, u_2, u_5, u_6} R R' commSemiring scalarMonoid M N addM addN
      distribM moduleRM moduleRN distribN :=
  TensorProduct.CompatibleSMul.mk.{u_1, u_2, u_5, u_6} R R' commSemiring scalarMonoid M N addM addN
    distribM moduleRM moduleRN distribN
    (fun r : R' => fun m : M => fun n : N =>
      trans (tmul (smulM r m) n) (tmul (baseSMulM (inducedScalar r) m) n) (tmul m (smulN r n))
        (congrArg.{(u_5 + 1), (max (u_5 + 1) (u_6 + 1))} M tensor
          (smulM r m) (baseSMulM (inducedScalar r) m) (fun x : M => tmul x n)
          (Eq.symm.{(u_5 + 1)} M (baseSMulM (inducedScalar r) m) (smulM r m) (throughM r m)))
        (trans (tmul (baseSMulM (inducedScalar r) m) n) (tmul m (baseSMulN (inducedScalar r) n))
          (tmul m (smulN r n)) (balance (inducedScalar r) m n)
          (congrArg.{(u_6 + 1), (max (u_5 + 1) (u_6 + 1))} N tensor
            (baseSMulN (inducedScalar r) n) (smulN r n) (tmul m) (throughN r n))))
end_theorem

explicit_theorem
/-- `smul` can be moved from one side of the product to the other . -/
smul_tmul.{u_1, u_2, u_5, u_6} {R : Type u_1}
    {R' : Type u_2}
    [_ as commSemiring : CommSemiring.{u_1} R]
    [_ as scalarMonoid : Monoid.{u_2} R']
    {M : Type u_5} {N : Type u_6}
    [_ as addM : AddCommMonoid.{u_5} M]
    [_ as addN : AddCommMonoid.{u_6} N]
    let addMonoid := AddCommMonoid.toAddMonoid.{u_5} M addM;
    [_ as distribM : DistribMulAction.{u_2, u_5} R' M scalarMonoid addMonoid]
    let semiring := CommSemiring.toSemiring.{u_1} R commSemiring;
    [_ as moduleRM : Module.{u_1, u_5} R M semiring addM]
    [_ as moduleRN : Module.{u_1, u_6} R N semiring addN]
    let addMonoid' := AddCommMonoid.toAddMonoid.{u_6} N addN;
    [_ as distribN : DistribMulAction.{u_2, u_6} R' N scalarMonoid addMonoid']
    [_ as compatible :
      TensorProduct.CompatibleSMul.{u_1, u_2, u_5, u_6} R R' commSemiring scalarMonoid M N addM addN
        distribM moduleRM moduleRN distribN]
    (r : R')
    (m : M)
    (n : N)
    let addZero := AddMonoid.toAddZeroClass.{u_5} M addMonoid;
    let addZero' := AddMonoid.toAddZeroClass.{u_6} N addMonoid';
    let tmul := TensorProduct.tmul.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let addZeroOps := AddZeroClass.toAddZero.{u_5} M addZero;
    let addZeroOps' := AddZeroClass.toAddZero.{u_6} N addZero';
    let eq :=
      Eq.{(max (u_5 + 1) (u_6 + 1))}
        (TensorProduct.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN);
    let distribSMul :=
      DistribMulAction.toDistribSMul.{u_2, u_5} R' M scalarMonoid addMonoid distribM;
    let distribSMul' :=
      DistribMulAction.toDistribSMul.{u_2, u_6} R' N scalarMonoid addMonoid' distribN;
    let zeroInst := AddZero.toZero.{u_5} M addZeroOps;
    let zeroInst' := AddZero.toZero.{u_6} N addZeroOps';
    let moveScalar :=
      TensorProduct.CompatibleSMul.smul_tmul.{u_1, u_2, u_5, u_6} R R' commSemiring scalarMonoid M N
        addM addN distribM moduleRM moduleRN distribN compatible;
    let distribSMulZero := DistribSMul.toSMulZeroClass.{u_2, u_5} R' M addZero distribSMul;
    let distribSMulZero' := DistribSMul.toSMulZeroClass.{u_2, u_6} R' N addZero' distribSMul';
    let action := SMulZeroClass.toSMul.{u_2, u_5} R' M zeroInst distribSMulZero;
    let action' := SMulZeroClass.toSMul.{u_2, u_6} R' N zeroInst' distribSMulZero';
    let smul := HSMul.hSMul.{u_2, u_5, u_5} R' M M (instHSMul.{u_2, u_5} R' M action);
    let smul' := HSMul.hSMul.{u_2, u_6, u_6} R' N N (instHSMul.{u_2, u_6} R' N action');
    let act := smul r;
    let act' := smul' r;
    let predicate := eq (tmul (act m) n) (tmul m (act' n)); :
    predicate :=
  moveScalar r m n
end_theorem

explicit_def computable
/-- Auxiliary function to defining scalar multiplication on tensor product. -/
@[expose] SMul.aux.{u_1, u_5, u_6, u_9} {R : Type u_1}
    [_ as base : CommSemiring.{u_1} R]
    {M : Type u_5}
    {N : Type u_6}
    [_ as leftAdd : AddCommMonoid.{u_5} M]
    [_ as rightAdd : AddCommMonoid.{u_6} N]
    let semiring := CommSemiring.toSemiring.{u_1} R base;
    [_ as leftModule : Module.{u_1, u_5} R M semiring leftAdd]
    [_ as rightModule : Module.{u_1, u_6} R N semiring rightAdd]
    {R' : Type u_9}
    [_ as action : SMul.{u_9, u_5} R' M]
    (r : R')
    let pair := Prod.{u_5, u_6} M N;
    let free := FreeAddMonoid.{(max u_6 u_5)} pair;
    let tensor := TensorProduct.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule;
    let addCancel := FreeAddMonoid.instAddCancelMonoid.{(max u_5 u_6)} pair;
    let tmul := TensorProduct.tmul.{u_1, u_5, u_6} R base M N leftAdd rightAdd
      leftModule rightModule;
    let eqv := TensorProduct.Eqv.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule;
    let addRightCancelMonoid :=
      AddCancelMonoid.toAddRightCancelMonoid.{(max u_5 u_6)} free addCancel;
    let tensorAddZero :=
      AddZeroClass.toAddZero.{(max u_5 u_6)} tensor
        (instAddZeroClassTensorProduct.{u_5, u_6, u_1} R base M N leftAdd rightAdd leftModule
          rightModule);
    let addMonoid := AddRightCancelMonoid.toAddMonoid.{(max u_5 u_6)} free addRightCancelMonoid;
    let addZeroClass := AddMonoid.toAddZeroClass.{(max u_5 u_6)} free addMonoid;
    let addSemigroup := AddMonoid.toAddSemigroup.{(max u_5 u_6)} free addMonoid;
    let addInst := AddSemigroup.toAdd.{(max u_5 u_6)} free addSemigroup;
    let freeAddZero := AddZeroClass.toAddZero.{(max u_5 u_6)} free addZeroClass;
    let congruence := addConGen.{(max u_5 u_6)} free addInst eqv;
    let resultHom := AddMonoidHom.{(max u_6 u_5),
      (max u_6 u_5)} free tensor freeAddZero tensorAddZero;
    let quotientAddMonoid := AddCon.addMonoid.{(max u_5 u_6)} free addMonoid congruence;
    let addZeroClass'' := AddMonoid.toAddZeroClass.{(max u_5 u_6)} tensor quotientAddMonoid;
    let quotientZero := AddZeroClass.toAddZero.{(max u_5 u_6)} tensor addZeroClass'';
    let quotientHom := AddMonoidHom.{(max u_5 u_6),
      (max u_5 u_6)} free tensor freeAddZero quotientZero;
    let equiv := Equiv.{((max u_5 u_6) + 1), ((max u_5 u_6) + 1)} (pair → tensor) quotientHom;
    let applyEquiv :=
      DFunLike.coe.{((max u_5 u_6) + 1), ((max u_5 u_6) + 1), ((max u_5 u_6) + 1)} equiv
        (pair → tensor) (fun _x : pair → tensor => quotientHom)
        (EquivLike.toFunLike.{((max u_5 u_6) + 1), ((max u_5 u_6) + 1), ((max u_5 u_6) + 1)} equiv
          (pair → tensor) quotientHom
          (Equiv.instEquivLike.{((max u_5 u_6) + 1), ((max u_5 u_6) + 1)}
            (pair → tensor) quotientHom)); :
    resultHom :=
  applyEquiv (FreeAddMonoid.lift.{(max u_5 u_6), (max u_5 u_6)} pair tensor quotientAddMonoid)
    (fun p : pair =>
      tmul
        (HSMul.hSMul.{u_9, u_5, u_5} R' M M (instHSMul.{u_9, u_5} R' M action) r
          (Prod.fst.{u_5, u_6} M N p)) (Prod.snd.{u_5, u_6} M N p))
end_def

explicit_theorem
SMul.aux_of.{u_1, u_5, u_6, u_9} {R : Type u_1}
    [_ as commSemiring : CommSemiring.{u_1} R]
    {M : Type u_5} {N : Type u_6}
    [_ as addM : AddCommMonoid.{u_5} M]
    [_ as addN : AddCommMonoid.{u_6} N]
    let semiring := CommSemiring.toSemiring.{u_1} R commSemiring;
    [_ as moduleRM : Module.{u_1, u_5} R M semiring addM]
    [_ as moduleRN : Module.{u_1, u_6} R N semiring addN]
    {R' : Type u_9}
    [_ as smulM : SMul.{u_9, u_5} R' M]
    (r : R')
    (m : M)
    (n : N)
    let factors := Prod.{u_5, u_6} M N;
    let free := FreeAddMonoid.{(max u_6 u_5)} factors;
    let freeCancel := FreeAddMonoid.instAddCancelMonoid.{(max u_5 u_6)} factors;
    let tensor := TensorProduct.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let tensorAddZero :=
      instAddZeroClassTensorProduct.{u_5, u_6, u_1} R commSemiring M N addM addN moduleRM moduleRN;
    let eq := Eq.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let cancelRight := AddCancelMonoid.toAddRightCancelMonoid.{(max u_5 u_6)} free freeCancel;
    let addZeroOps := AddZeroClass.toAddZero.{(max u_5 u_6)} tensor tensorAddZero;
    let freeMonoid := AddRightCancelMonoid.toAddMonoid.{(max u_5 u_6)} free cancelRight;
    let addZero := AddMonoid.toAddZeroClass.{(max u_5 u_6)} free freeMonoid;
    let addZeroOps' := AddZeroClass.toAddZero.{(max u_5 u_6)} free addZero;
    let hom := AddMonoidHom.{(max u_6 u_5), (max u_6 u_5)} free tensor addZeroOps' addZeroOps;
    let like :=
      AddMonoidHom.instFunLike.{(max u_6 u_5), (max u_6 u_5)} free tensor addZeroOps' addZeroOps;
    let applyHom :=
      DFunLike.coe.{(max (u_6 + 1) (u_5 + 1)), (max (u_6 + 1) (u_5 + 1)), (max (u_6 + 1) (u_5 + 1))}
        hom free (fun _x : free => tensor) like
        (TensorProduct.SMul.aux.{u_1, u_5, u_6, u_9} R commSemiring M N addM addN moduleRM moduleRN
          R' smulM r); :
    eq (applyHom (FreeAddMonoid.of.{(max u_6 u_5)} factors (Prod.mk.{u_5, u_6} M N m n)))
        (TensorProduct.tmul.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN
          (HSMul.hSMul.{u_9, u_5, u_5} R' M M (instHSMul.{u_9, u_5} R' M smulM) r m) n) :=
  rfl.{(max (u_5 + 1) (u_6 + 1))} tensor
    (applyHom (FreeAddMonoid.of.{(max u_6 u_5)} factors (Prod.mk.{u_5, u_6} M N m n)))
end_theorem

-- Keep the native `id` wrapper so the integer action matches the group laws during simplification.
explicit_instance computable
/-- Given two modules over a commutative semiring `R`, if one of the factors carries a
(distributive) action of a second type of scalars `R'`, which commutes with the action of `R`, then
the tensor product (over `R`) carries an action of `R'`.

This instance defines this `R'` action in the case that it is the left module which has the `R'`
action. Two natural ways in which this situation arises are:
* Extension of scalars
* A tensor product of a group representation with a module not carrying an action

Note that in the special case that `R = R'`, since `R` is commutative, we just get the usual scalar
action on a tensor product of two modules. This special case is important enough that, for
performance reasons, we define it explicitly below. -/
leftHasSMul.{u_1, u_2, u_5, u_6} {R : Type u_1}
    {R' : Type u_2}
    [_ as base : CommSemiring.{u_1} R]
    [_ as scalarMonoid : Monoid.{u_2} R']
    {M : Type u_5}
    {N : Type u_6}
    [_ as leftAdd : AddCommMonoid.{u_5} M]
    [_ as rightAdd : AddCommMonoid.{u_6} N]
    let addMonoid := AddCommMonoid.toAddMonoid.{u_5} M leftAdd;
    [_ as leftAction : DistribMulAction.{u_2, u_5} R' M scalarMonoid addMonoid]
    let semiring := CommSemiring.toSemiring.{u_1} R base;
    [_ as leftModule : Module.{u_1, u_5} R M semiring leftAdd]
    [_ as rightModule : Module.{u_1, u_6} R N semiring rightAdd]
    let monoid := Semiring.toMonoid.{u_1} R semiring;
    let addZeroClass := AddMonoid.toAddZeroClass.{u_5} M addMonoid;
    let distribAction := Module.toDistribMulAction.{u_1, u_5} R M semiring leftAdd leftModule;
    let distribSMul := DistribMulAction.toDistribSMul.{u_2, u_5} R' M scalarMonoid addMonoid
      leftAction;
    let addZero := AddZeroClass.toAddZero.{u_5} M addZeroClass;
    let zeroInst := AddZero.toZero.{u_5} M addZero;
    let smulZeroClass := DistribSMul.toSMulZeroClass.{u_2, u_5} R' M addZeroClass distribSMul;
    let distribSMul' :=
      DistribMulAction.toDistribSMul.{u_1, u_5} R M monoid addMonoid distribAction;
    let smulZeroClass' := DistribSMul.toSMulZeroClass.{u_1, u_5} R M addZeroClass distribSMul';
    let smulInst := SMulZeroClass.toSMul.{u_2, u_5} R' M zeroInst smulZeroClass;
    let smulInst' := SMulZeroClass.toSMul.{u_1, u_5} R M zeroInst smulZeroClass';
    [_ as commute : SMulCommClass.{u_1, u_2, u_5} R R' M smulInst' smulInst]
    let pair := Prod.{u_5, u_6} M N;
    let symmLeft := Eq.symm.{(u_5 + 1)} M;
    let makePair := Prod.mk.{u_5, u_6} M N;
    let addMonoid' := AddCommMonoid.toAddMonoid.{u_6} N rightAdd;
    let addCommSemigroup := AddCommMonoid.toAddCommSemigroup.{u_5} M leftAdd;
    let addCommSemigroup' := AddCommMonoid.toAddCommSemigroup.{u_6} N rightAdd;
    let free := FreeAddMonoid.{(max u_6 u_5)} pair;
    let word := FreeAddMonoid.of.{(max u_5 u_6)} pair;
    let addCancel := FreeAddMonoid.instAddCancelMonoid.{(max u_5 u_6)} pair;
    let tensor := TensorProduct.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule;
    let addZeroClass' := AddMonoid.toAddZeroClass.{u_6} N addMonoid';
    let eqv := TensorProduct.Eqv.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule;
    let tmul := TensorProduct.tmul.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule
      rightModule;
    let addCommMagma := AddCommSemigroup.toAddCommMagma.{u_5} M addCommSemigroup;
    let addCommMagma' := AddCommSemigroup.toAddCommMagma.{u_6} N addCommSemigroup';
    let tensorAddZeroClass :=
      instAddZeroClassTensorProduct.{u_5, u_6, u_1} R base M N leftAdd rightAdd leftModule
        rightModule;
    let tensorAddCommSemigroup :=
      TensorProduct.addCommSemigroup.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule
        rightModule;
    let distribAction' := Module.toDistribMulAction.{u_1, u_6} R N semiring rightAdd rightModule;
    let eq := Eq.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let addZero' := AddZeroClass.toAddZero.{u_6} N addZeroClass';
    let symm := Eq.symm.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let trans := Eq.trans.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let addInst := AddCommMagma.toAdd.{u_5} M addCommMagma;
    let addInst' := AddCommMagma.toAdd.{u_6} N addCommMagma';
    let addInst'' := AddZero.toAdd.{u_5} M addZero;
    let zeroInst' := AddZero.toZero.{u_6} N addZero';
    let addLeft := HAdd.hAdd.{u_5, u_5, u_5} M M M (instHAdd.{u_5} M addInst);
    let addRight := HAdd.hAdd.{u_6, u_6, u_6} N N N (instHAdd.{u_6} N addInst');
    let leftZero := OfNat.ofNat.{u_5} M 0 (Zero.toOfNat0.{u_5} M zeroInst);
    let addRightCancelMonoid :=
      AddCancelMonoid.toAddRightCancelMonoid.{(max u_5 u_6)} free addCancel;
    let rightZero := OfNat.ofNat.{u_6} N 0 (Zero.toOfNat0.{u_6} N zeroInst');
    let addZero'' := AddZeroClass.toAddZero.{(max u_5 u_6)} tensor tensorAddZeroClass;
    let addCommMagma'' :=
      AddCommSemigroup.toAddCommMagma.{(max u_5 u_6)} tensor tensorAddCommSemigroup;
    let action := DistribMulAction.toMulAction.{u_1, u_5} R M monoid addMonoid distribAction;
    let action' := DistribMulAction.toMulAction.{u_1, u_6} R N monoid addMonoid' distribAction';
    let distribSMul'' :=
      DistribMulAction.toDistribSMul.{u_1, u_6} R N monoid addMonoid' distribAction';
    let addMonoid'' := AddRightCancelMonoid.toAddMonoid.{(max u_5 u_6)} free addRightCancelMonoid;
    let tensorZero :=
      OfNat.ofNat.{(max u_5 u_6)} tensor 0
        (Zero.toOfNat0.{(max u_5 u_6)} tensor
          (instZeroTensorProduct.{u_5, u_6, u_1} R base M N leftAdd rightAdd leftModule
            rightModule));
    let addInst''' := AddZero.toAdd.{(max u_5 u_6)} tensor addZero'';
    let zeroInst'' := AddZero.toZero.{(max u_5 u_6)} tensor addZero'';
    let addInst'''' := AddCommMagma.toAdd.{(max u_5 u_6)} tensor addCommMagma'';
    let smulZeroClass'' := DistribSMul.toSMulZeroClass.{u_1, u_6} R N addZeroClass' distribSMul'';
    let addZeroClass'' := AddMonoid.toAddZeroClass.{(max u_5 u_6)} free addMonoid'';
    let addSemigroup := AddMonoid.toAddSemigroup.{(max u_5 u_6)} free addMonoid'';
    let scalarAction := HSMul.hSMul.{u_2, u_5, u_5} R' M M (instHSMul.{u_2, u_5} R' M smulInst);
    let addInst''''' := AddSemigroup.toAdd.{(max u_5 u_6)} free addSemigroup;
    let addZero''' := AddZeroClass.toAddZero.{(max u_5 u_6)} free addZeroClass'';
    let addTensor :=
      HAdd.hAdd.{(max u_5 u_6), (max u_5 u_6), (max u_5 u_6)} tensor tensor tensor
        (instHAdd.{(max u_5 u_6)} tensor
          (instAddTensorProduct.{u_5, u_6, u_1} R base M N leftAdd rightAdd leftModule
            rightModule));
    let aux :=
      TensorProduct.SMul.aux.{u_1, u_5, u_6, u_2} R base M N leftAdd rightAdd leftModule
        rightModule R'
        smulInst;
    let congruences := AddCon.{(max u_5 u_6)} free addInst''''';
    let smulInst'' := SMulZeroClass.toSMul.{u_1, u_6} R N zeroInst' smulZeroClass'';
    let congruenceLE := AddCon.instLE.{(max u_5 u_6)} free addInst''''';
    let addInst'''''' := AddZero.toAdd.{(max u_5 u_6)} free addZero''';
    let zeroInst''' := AddZero.toZero.{(max u_5 u_6)} free addZero''';
    let relationLike := AddCon.instFunLikeForallProp.{(max u_5 u_6)} free addInst''''';
    let baseLeft := HSMul.hSMul.{u_1, u_5, u_5} R M M (instHSMul.{u_1, u_5} R M smulInst');
    let baseRight := HSMul.hSMul.{u_1, u_6, u_6} R N N (instHSMul.{u_1, u_6} R N smulInst'');
    let congruence := addConGen.{(max u_5 u_6)} free addInst''''' eqv;
    let lift :=
      AddCon.lift.{(max u_5 u_6), (max u_5 u_6)} free tensor addZeroClass'' tensorAddZeroClass;
    let freeZero :=
      OfNat.ofNat.{(max u_5 u_6)} free 0 (Zero.toOfNat0.{(max u_5 u_6)} free zeroInst''');
    let addFree :=
      HAdd.hAdd.{(max u_5 u_6), (max u_5 u_6), (max u_5 u_6)} free free free
        (instHAdd.{(max u_5 u_6)} free addInst''''');
    let hom := AddMonoidHom.{(max u_6 u_5), (max u_6 u_5)} free tensor addZero''' addZero'';
    let mapAdd :=
      AddMonoidHom.map_add.{(max u_5 u_6), (max u_5 u_6)} free tensor addZero''' addZero'';
    let mapZero :=
      AddMonoidHom.map_zero.{(max u_5 u_6), (max u_5 u_6)} free tensor addZero''' addZero'';
    let homLike :=
      AddMonoidHom.instFunLike.{(max u_5 u_6), (max u_5 u_6)} free tensor addZero''' addZero'';
    let homClass :=
      AddMonoidHom.instAddMonoidHomClass.{(max u_5 u_6), (max u_5 u_6)} free tensor addZero'''
        addZero'';
    let quotientAddZero := AddCon.addZeroClass.{(max u_5 u_6)} free addZeroClass'' congruence;
    let quotient := AddCon.Quotient.{(max u_5 u_6)} free addInst'''''' congruence;
    let rel :=
      DFunLike.coe.{((max u_5 u_6) + 1), ((max u_5 u_6) + 1), ((max u_5 u_6) + 1)} congruences free
        (fun _x : free => free → Prop) relationLike;
    let applyHom :=
      DFunLike.coe.{(max (u_5 + 1) (u_6 + 1)), (max (u_5 + 1) (u_6 + 1)), (max (u_5 + 1) (u_6 + 1))}
        hom free (fun _x : free => tensor) homLike;
    let addZero'''' := AddZeroClass.toAddZero.{(max u_5 u_6)} quotient quotientAddZero;
    let addHomClass :=
      AddMonoidHomClass.toAddHomClass.{(max u_5 u_6), (max u_5 u_6), (max u_5 u_6)} hom free tensor
        addZero''' addZero'' homLike homClass;
    let hom'' := AddMonoidHom.{(max u_5 u_6), (max u_5 u_6)} quotient tensor addZero'''' addZero'';
    let homLike' :=
      AddMonoidHom.instFunLike.{(max u_5 u_6), (max u_5 u_6)} quotient tensor addZero'''' addZero'';
    let kernel :=
      AddCon.ker.{(max u_5 u_6), (max u_5 u_6), (max u_5 u_6)} free tensor hom addInst''''''
        addInst''' homLike addHomClass;
    let applyLift :=
      DFunLike.coe.{(max (u_5 + 1) (u_6 + 1)), (max (u_5 + 1) (u_6 + 1)), (max (u_5 + 1) (u_6 + 1))}
        hom'' quotient (fun _x : quotient => tensor) homLike';
    let make := SMul.mk.{u_2, (max u_5 u_6)} R' tensor;
    let actionType := SMul.{u_2, (max u_6 u_5)} R' tensor; :
    actionType :=
  id.{(max (max (u_2 + 1) (u_5 + 1)) (u_6 + 1))} actionType (make
    (fun r : R' =>
      applyLift
        (lift congruence (aux r)
          (Iff.mpr (LE.le.{(max u_5 u_6)} congruences congruenceLE congruence (kernel (aux r)))
            (LE.le.{(max u_5 u_6)} (free → free → Prop)
              (Pi.hasLe.{(max u_5 u_6), (max u_5 u_6)} free (fun _x : free => free → Prop)
                (fun _x : free =>
                  Pi.hasLe.{(max u_5 u_6), 0} free (fun _x' : free => Prop)
                    (fun _x' : free => Prop.le))) eqv (rel (kernel (aux r))))
            (AddCon.addConGen_le.{(max u_5 u_6)} free addInst''''' eqv (kernel (aux r)))
            (fun x : free =>
              fun y : free =>
                fun h : eqv x y =>
                  TensorProduct.Eqv.rec.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule
                    rightModule
                    (fun x' : free =>
                      fun y' : free =>
                        fun _x : eqv x' y' => eq (applyHom (aux r) x') (applyHom (aux r) y'))
                    (fun n : N =>
                      trans (tmul (scalarAction r leftZero) n) tensorZero (applyHom
                        (aux r) freeZero)
                        (trans (tmul (scalarAction r leftZero) n) (tmul leftZero n) tensorZero
                          (congrArg.{(u_5 + 1), (max (u_6 + 1) (u_5 + 1))} M tensor
                            (scalarAction r leftZero)
                            leftZero (fun m : M => tmul m n)
                            (smul_zero.{u_2, u_5} R' M zeroInst smulZeroClass r))
                          (TensorProduct.zero_tmul.{u_1, u_5, u_6} R base M N leftAdd rightAdd
                            leftModule rightModule n))
                        (symm (applyHom (aux r) freeZero) tensorZero (mapZero (aux r))))
                    (fun m : M =>
                      trans (tmul (scalarAction r m) rightZero) tensorZero (applyHom
                        (aux r) freeZero)
                        (TensorProduct.tmul_zero.{u_1, u_5, u_6} R base M N leftAdd rightAdd
                          leftModule
                          rightModule (scalarAction r m))
                        (symm (applyHom (aux r) freeZero) tensorZero (mapZero (aux r))))
                    (fun m₁ : M =>
                      fun m₂ : M =>
                        fun n : N =>
                          trans
                            (applyHom (aux r)
                              (addFree (word (makePair m₁ n)) (word (makePair m₂ n))))
                            (addTensor (applyHom (aux r) (word (makePair m₁ n)))
                              (applyHom (aux r) (word (makePair m₂ n))))
                            (applyHom (aux r) (word (makePair (addLeft m₁ m₂) n)))
                            (mapAdd (aux r) (word (makePair m₁ n)) (word (makePair m₂ n)))
                            (trans (addTensor (tmul (scalarAction r m₁) n) (tmul
                              (scalarAction r m₂) n))
                              (tmul (addLeft (scalarAction r m₁) (scalarAction r m₂)) n) (tmul
                                (scalarAction r (addLeft m₁ m₂)) n)
                              (symm (tmul (addLeft (scalarAction r m₁) (scalarAction r m₂)) n)
                                (addTensor (tmul (scalarAction r m₁) n) (tmul
                                  (scalarAction r m₂) n))
                                (TensorProduct.add_tmul.{u_1, u_5, u_6} R base M N leftAdd rightAdd
                                  leftModule rightModule (scalarAction r m₁) (scalarAction r m₂) n))
                              (congrArg.{(u_5 + 1), (max (u_6 + 1) (u_5 + 1))} M tensor
                                (addLeft (scalarAction r m₁) (scalarAction r m₂))
                                  (scalarAction r (addLeft m₁ m₂))
                                (fun m : M => tmul m n)
                                (symmLeft (scalarAction r (addLeft m₁ m₂)) (addLeft
                                  (scalarAction r m₁) (scalarAction r m₂))
                                  (smul_add.{u_2, u_5} R' M addZeroClass distribSMul r m₁ m₂)))))
                    (fun m : M =>
                      fun n₁ : N =>
                        fun n₂ : N =>
                          trans
                            (applyHom (aux r)
                              (addFree (word (makePair m n₁)) (word (makePair m n₂))))
                            (addTensor (applyHom (aux r) (word (makePair m n₁)))
                              (applyHom (aux r) (word (makePair m n₂))))
                            (applyHom (aux r) (word (makePair m (addRight n₁ n₂))))
                            (mapAdd (aux r) (word (makePair m n₁)) (word (makePair m n₂)))
                            (symm (tmul (scalarAction r m) (addRight n₁ n₂))
                              (addTensor (tmul (scalarAction r m) n₁) (tmul (scalarAction r m) n₂))
                              (TensorProduct.tmul_add.{u_1, u_5, u_6} R base M N leftAdd rightAdd
                                leftModule rightModule (scalarAction r m) n₁ n₂)))
                    (fun s : R =>
                      fun m : M =>
                        fun n : N =>
                          trans (tmul (scalarAction r (baseLeft s m)) n) (tmul (baseLeft s
                            (scalarAction r m)) n)
                            (tmul (scalarAction r m) (baseRight s n))
                            (congrArg.{(u_5 + 1), (max (u_6 + 1) (u_5 + 1))} M tensor
                              (scalarAction r (baseLeft s m)) (baseLeft s (scalarAction r m))
                                (fun m' : M => tmul m' n)
                              (symmLeft (baseLeft s (scalarAction r m)) (scalarAction r
                                (baseLeft s m))
                                (SMulCommClass.smul_comm.{u_1, u_2, u_5} R R' M smulInst' smulInst
                                  commute s r m)))
                            (TensorProduct.smul_tmul.{u_1, u_1, u_5, u_6} R R base monoid M N
                              leftAdd
                              rightAdd distribAction leftModule rightModule distribAction'
                              (TensorProduct.CompatibleSMul.isScalarTower.{u_1, u_1, u_5, u_6} R R
                                base monoid M N leftAdd rightAdd distribAction leftModule
                                  rightModule
                                (instSMulOfMul.{u_1} R
                                  (Distrib.toMul.{u_1} R (instDistribOfSemiring.{u_1} R semiring)))
                                (IsScalarTower.left.{u_1, u_5} R M monoid action) distribAction'
                                (IsScalarTower.left.{u_1, u_6} R N monoid action')) s
                                  (scalarAction r m) n))
                    (fun x' : free =>
                      fun y' : free =>
                        trans (applyHom (aux r) (addFree x' y'))
                          (addTensor (applyHom (aux r) x') (applyHom (aux r) y'))
                          (applyHom (aux r) (addFree y' x')) (mapAdd (aux r) x' y')
                          (trans (addTensor (applyHom (aux r) x') (applyHom (aux r) y'))
                            (addTensor (applyHom (aux r) y') (applyHom (aux r) x'))
                            (applyHom (aux r) (addFree y' x'))
                            (add_comm.{(max u_5 u_6)} tensor addCommMagma'' (applyHom (aux r) x')
                              (applyHom (aux r) y'))
                            (symm (applyHom (aux r) (addFree y' x'))
                              (addTensor (applyHom (aux r) y') (applyHom (aux r) x'))
                              (mapAdd (aux r) y' x')))) x y h)))))
end_theorem

explicit_instance computable
instSMul.{u_1, u_5, u_6}
    {R : Type u_1}
    [_ as commSemiring : CommSemiring.{u_1} R]
    {M : Type u_5}
    {N : Type u_6}
    [_ as addM : AddCommMonoid.{u_5} M]
    [_ as addN : AddCommMonoid.{u_6} N]
    let semiring := CommSemiring.toSemiring.{u_1} R commSemiring;
    [_ as moduleRM : Module.{u_1, u_5} R M semiring addM]
    [_ as moduleRN : Module.{u_1, u_6} R N semiring addN]
    let distrib := Module.toDistribMulAction.{u_1, u_5} R M semiring addM moduleRM;
    let mulAction :=
      DistribMulAction.toMulAction.{u_1, u_5} R M
        (CommMonoid.toMonoid.{u_1} R (CommSemiring.toCommMonoid.{u_1} R commSemiring))
        (AddCommMonoid.toAddMonoid.{u_5} M addM) distrib;
    let tensorAction :=
      TensorProduct.leftHasSMul.{u_1, u_1, u_5, u_6} R R commSemiring
        (Semiring.toMonoid.{u_1} R semiring) M N addM addN distrib moduleRM moduleRN
        (smulCommClass_self.{u_1, u_5} R M (CommSemiring.toCommMonoid.{u_1} R commSemiring)
          mulAction); :
    SMul.{u_1, (max u_6 u_5)} R
      (TensorProduct.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN) :=
  tensorAction
end_theorem

explicit_theorem protected
smul_zero.{u_1, u_2, u_5, u_6} {R : Type u_1}
    {R' : Type u_2}
    [_ as commSemiring : CommSemiring.{u_1} R]
    [_ as scalarMonoid : Monoid.{u_2} R']
    {M : Type u_5} {N : Type u_6}
    [_ as addM : AddCommMonoid.{u_5} M]
    [_ as addN : AddCommMonoid.{u_6} N]
    let addMonoid := AddCommMonoid.toAddMonoid.{u_5} M addM;
    [_ as distribM : DistribMulAction.{u_2, u_5} R' M scalarMonoid addMonoid]
    let semiring := CommSemiring.toSemiring.{u_1} R commSemiring;
    [_ as moduleRM : Module.{u_1, u_5} R M semiring addM]
    [_ as moduleRN : Module.{u_1, u_6} R N semiring addN]
    let addZero := AddMonoid.toAddZeroClass.{u_5} M addMonoid;
    let distributes := Module.toDistribMulAction.{u_1, u_5} R M semiring addM moduleRM;
    let addZeroOps := AddZeroClass.toAddZero.{u_5} M addZero;
    let distribSMul :=
      DistribMulAction.toDistribSMul.{u_2, u_5} R' M scalarMonoid addMonoid distribM;
    let zeroInst := AddZero.toZero.{u_5} M addZeroOps;
    let distribSMulZero := DistribSMul.toSMulZeroClass.{u_2, u_5} R' M addZero distribSMul;
    let distribSMul' :=
      DistribMulAction.toDistribSMul.{u_1, u_5} R M (Semiring.toMonoid.{u_1} R semiring) addMonoid
        distributes;
    let distribSMulZero' := DistribSMul.toSMulZeroClass.{u_1, u_5} R M addZero distribSMul';
    let action := SMulZeroClass.toSMul.{u_2, u_5} R' M zeroInst distribSMulZero;
    let action' := SMulZeroClass.toSMul.{u_1, u_5} R M zeroInst distribSMulZero';
    [_ as commutes : SMulCommClass.{u_1, u_2, u_5} R R' M action' action]
    (r : R')
    let tensor := TensorProduct.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let tensorZero :=
      instZeroTensorProduct.{u_5, u_6, u_1} R commSemiring M N addM addN moduleRM moduleRN;
    let eq := Eq.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let tensorAction :=
      TensorProduct.leftHasSMul.{u_1, u_2, u_5, u_6} R R' commSemiring scalarMonoid M N addM addN
        distribM moduleRM moduleRN commutes;
    let zeroTensor :=
      OfNat.ofNat.{(max u_5 u_6)} tensor 0 (Zero.toOfNat0.{(max u_5 u_6)} tensor tensorZero);
    let smul :=
      HSMul.hSMul.{u_2, (max u_5 u_6), (max u_5 u_6)} R' tensor tensor
        (instHSMul.{u_2, (max u_5 u_6)} R' tensor tensorAction);
    let act := smul r; :
    eq (act zeroTensor) zeroTensor :=
  Eq.refl.{(max (u_5 + 1) (u_6 + 1))} tensor zeroTensor
end_theorem

explicit_theorem protected
smul_add.{u_1, u_2, u_5, u_6} {R : Type u_1}
    {R' : Type u_2}
    [_ as commSemiring : CommSemiring.{u_1} R]
    [_ as scalarMonoid : Monoid.{u_2} R']
    {M : Type u_5} {N : Type u_6}
    [_ as addM : AddCommMonoid.{u_5} M]
    [_ as addN : AddCommMonoid.{u_6} N]
    let addMonoid := AddCommMonoid.toAddMonoid.{u_5} M addM;
    [_ as distribM : DistribMulAction.{u_2, u_5} R' M scalarMonoid addMonoid]
    let semiring := CommSemiring.toSemiring.{u_1} R commSemiring;
    [_ as moduleRM : Module.{u_1, u_5} R M semiring addM]
    [_ as moduleRN : Module.{u_1, u_6} R N semiring addN]
    let addZero := AddMonoid.toAddZeroClass.{u_5} M addMonoid;
    let distributes := Module.toDistribMulAction.{u_1, u_5} R M semiring addM moduleRM;
    let addZeroOps := AddZeroClass.toAddZero.{u_5} M addZero;
    let distribSMul :=
      DistribMulAction.toDistribSMul.{u_2, u_5} R' M scalarMonoid addMonoid distribM;
    let zeroInst := AddZero.toZero.{u_5} M addZeroOps;
    let distribSMulZero := DistribSMul.toSMulZeroClass.{u_2, u_5} R' M addZero distribSMul;
    let distribSMul' :=
      DistribMulAction.toDistribSMul.{u_1, u_5} R M (Semiring.toMonoid.{u_1} R semiring) addMonoid
        distributes;
    let distribSMulZero' := DistribSMul.toSMulZeroClass.{u_1, u_5} R M addZero distribSMul';
    let action := SMulZeroClass.toSMul.{u_2, u_5} R' M zeroInst distribSMulZero;
    let action' := SMulZeroClass.toSMul.{u_1, u_5} R M zeroInst distribSMulZero';
    [_ as commutes : SMulCommClass.{u_1, u_2, u_5} R R' M action' action]
    (r : R')
    let tensor := TensorProduct.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    (x : tensor) (y : tensor)
    let factors := Prod.{u_5, u_6} M N;
    let free := FreeAddMonoid.{(max u_6 u_5)} factors;
    let freeCancel := FreeAddMonoid.instAddCancelMonoid.{(max u_5 u_6)} factors;
    let relation :=
      TensorProduct.Eqv.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let tensorAdd :=
      instAddTensorProduct.{u_5, u_6, u_1} R commSemiring M N addM addN moduleRM moduleRN;
    let eq := Eq.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let tensorAction :=
      TensorProduct.leftHasSMul.{u_1, u_2, u_5, u_6} R R' commSemiring scalarMonoid M N addM addN
        distribM moduleRM moduleRN commutes;
    let cancelRight := AddCancelMonoid.toAddRightCancelMonoid.{(max u_5 u_6)} free freeCancel;
    let addZeroOps' :=
      AddZeroClass.toAddZero.{(max u_5 u_6)} tensor
        (instAddZeroClassTensorProduct.{u_5, u_6, u_1} R commSemiring M N addM addN moduleRM
          moduleRN);
    let freeMonoid := AddRightCancelMonoid.toAddMonoid.{(max u_5 u_6)} free cancelRight;
    let addZero' := AddMonoid.toAddZeroClass.{(max u_5 u_6)} free freeMonoid;
    let smul :=
      HSMul.hSMul.{u_2, (max u_5 u_6), (max u_5 u_6)} R' tensor tensor
        (instHSMul.{u_2, (max u_5 u_6)} R' tensor tensorAction);
    let act := smul r;
    let addOfSemigroup :=
      AddSemigroup.toAdd.{(max u_5 u_6)} free
        (AddMonoid.toAddSemigroup.{(max u_5 u_6)} free freeMonoid);
    let addZeroOps'' := AddZeroClass.toAddZero.{(max u_5 u_6)} free addZero';
    let add :=
      HAdd.hAdd.{(max u_5 u_6), (max u_5 u_6), (max u_5 u_6)} tensor tensor tensor
        (instHAdd.{(max u_5 u_6)} tensor tensorAdd);
    let congruence := addConGen.{(max u_5 u_6)} free addOfSemigroup relation;
    let quotient := AddCon.Quotient.{(max u_5 u_6)} free addOfSemigroup congruence;
    let add' :=
      HAdd.hAdd.{(max u_5 u_6), (max u_5 u_6), (max u_5 u_6)} quotient quotient tensor
        (instHAdd.{(max u_5 u_6)} quotient
          (AddCon.hasAdd.{(max u_5 u_6)} free addOfSemigroup congruence)); :
    eq (act (add x y)) (add (act x) (act y)) :=
  AddCon.induction_on₂.{(max u_5 u_6), (max u_5 u_6)} free free addOfSemigroup addOfSemigroup
    congruence congruence
    (fun p : quotient => fun q : quotient => eq (act (add' p q)) (add (act p) (act q))) x y
    (fun a : free =>
      fun b : free =>
        AddMonoidHom.map_add.{(max u_6 u_5), (max u_6 u_5)} free tensor addZeroOps'' addZeroOps'
          (TensorProduct.SMul.aux.{u_1, u_5, u_6, u_2} R commSemiring M N addM addN moduleRM
            moduleRN R' action r) a b)
end_theorem

explicit_theorem protected
zero_smul.{u_1, u_3, u_5, u_6} {R : Type u_1}
    {R'' : Type u_3}
    [_ as commSemiring : CommSemiring.{u_1} R]
    [_ as scalarSemiring : Semiring.{u_3} R'']
    {M : Type u_5} {N : Type u_6}
    [_ as addM : AddCommMonoid.{u_5} M]
    [_ as addN : AddCommMonoid.{u_6} N]
    [_ as moduleSM : Module.{u_3, u_5} R'' M scalarSemiring addM]
    let semiring := CommSemiring.toSemiring.{u_1} R commSemiring;
    [_ as moduleRM : Module.{u_1, u_5} R M semiring addM]
    [_ as moduleRN : Module.{u_1, u_6} R N semiring addN]
    let addMonoid := AddCommMonoid.toAddMonoid.{u_5} M addM;
    let monoid := Semiring.toMonoid.{u_3} R'' scalarSemiring;
    let distributes := Module.toDistribMulAction.{u_3, u_5} R'' M scalarSemiring addM moduleSM;
    let addZero := AddMonoid.toAddZeroClass.{u_5} M addMonoid;
    let distributes' := Module.toDistribMulAction.{u_1, u_5} R M semiring addM moduleRM;
    let addZeroOps := AddZeroClass.toAddZero.{u_5} M addZero;
    let zeroInst := AddZero.toZero.{u_5} M addZeroOps;
    let distribSMul := DistribMulAction.toDistribSMul.{u_3, u_5} R'' M monoid addMonoid distributes;
    let distribSMul' :=
      DistribMulAction.toDistribSMul.{u_1, u_5} R M (Semiring.toMonoid.{u_1} R semiring) addMonoid
        distributes';
    let distribSMulZero := DistribSMul.toSMulZeroClass.{u_3, u_5} R'' M addZero distribSMul;
    let distribSMulZero' := DistribSMul.toSMulZeroClass.{u_1, u_5} R M addZero distribSMul';
    let action := SMulZeroClass.toSMul.{u_3, u_5} R'' M zeroInst distribSMulZero;
    let action' := SMulZeroClass.toSMul.{u_1, u_5} R M zeroInst distribSMulZero';
    [_ as commutes : SMulCommClass.{u_1, u_3, u_5} R R'' M action' action]
    let tensor := TensorProduct.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    (x : tensor)
    let tmul := TensorProduct.tmul.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let tensorAdd :=
      instAddTensorProduct.{u_5, u_6, u_1} R commSemiring M N addM addN moduleRM moduleRN;
    let tensorZero :=
      instZeroTensorProduct.{u_5, u_6, u_1} R commSemiring M N addM addN moduleRM moduleRN;
    let eq := Eq.{((max u_6 u_5) + 1)} tensor;
    let eq' := Eq.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let trans := Eq.trans.{((max u_5 u_6) + 1)} tensor;
    let trans' := Eq.trans.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let congr := congrArg.{(u_5 + 1), (max (u_6 + 1) (u_5 + 1))} M tensor;
    let zeroScalar :=
      OfNat.ofNat.{u_3} R'' 0
        (Zero.toOfNat0.{u_3} R''
          (MulZeroClass.toZero.{u_3} R'' (instMulZeroClassOfSemiring.{u_3} R'' scalarSemiring)));
    let zeroM := OfNat.ofNat.{u_5} M 0 (Zero.toOfNat0.{u_5} M zeroInst);
    let smulAdd :=
      TensorProduct.smul_add.{u_1, u_3, u_5, u_6} R R'' commSemiring monoid M N addM addN
        distributes moduleRM moduleRN commutes;
    let tensorAction :=
      TensorProduct.leftHasSMul.{u_1, u_3, u_5, u_6} R R'' commSemiring monoid M N addM addN
        distributes moduleRM moduleRN commutes;
    let zeroTensor :=
      OfNat.ofNat.{(max u_5 u_6)} tensor 0 (Zero.toOfNat0.{(max u_5 u_6)} tensor tensorZero);
    let zeroTensor' :=
      OfNat.ofNat.{(max u_6 u_5)} tensor 0 (Zero.toOfNat0.{(max u_6 u_5)} tensor tensorZero);
    let congr₂ :=
      congrArg₂.{((max u_5 u_6) + 1), ((max u_5 u_6) + 1), ((max u_5 u_6) + 1)}
        tensor tensor tensor;
    let add :=
      HAdd.hAdd.{(max u_5 u_6), (max u_5 u_6), (max u_5 u_6)} tensor tensor tensor
        (instHAdd.{(max u_5 u_6)} tensor tensorAdd);
    let smul :=
      HSMul.hSMul.{u_3, (max u_5 u_6), (max u_5 u_6)} R'' tensor tensor
        (instHSMul.{u_3, (max u_5 u_6)} R'' tensor tensorAction);
    let smul' :=
      HSMul.hSMul.{u_3, (max u_6 u_5), (max u_6 u_5)} R'' tensor tensor
        (instHSMul.{u_3, (max u_5 u_6)} R'' tensor tensorAction);
    let act := smul zeroScalar;
    let act' := smul' zeroScalar;
    let action'' :=
      SMulZeroClass.toSMul.{u_3, u_5} R'' M zeroInst
        (SMulWithZero.toSMulZeroClass.{u_3, u_5} R'' M
          (MulZeroClass.toZero.{u_3} R'' (instMulZeroClassOfSemiring.{u_3} R'' scalarSemiring))
          zeroInst
          (MulActionWithZero.toSMulWithZero.{u_3, u_5} R'' M
            (Semiring.toMonoidWithZero.{u_3} R'' scalarSemiring) zeroInst
            (Module.toMulActionWithZero.{u_3, u_5} R'' M scalarSemiring addM moduleSM)));
    let smul'' := HSMul.hSMul.{u_3, u_5, u_5} R'' M M (instHSMul.{u_3, u_5} R'' M action'');
    let act'' := smul'' zeroScalar; :
    eq' (act x) zeroTensor :=
  TensorProduct.inductionOn.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN
    (fun x' : tensor => eq (act' x') zeroTensor') x
    (fun m : M =>
      fun n : N =>
        trans' (tmul (act'' m) n) (tmul zeroM n) zeroTensor'
          (congr (act'' m) zeroM (fun a : M => tmul a n)
            (zero_smul.{u_3, u_5} R'' M
              (MulZeroClass.toZero.{u_3} R'' (instMulZeroClassOfSemiring.{u_3} R'' scalarSemiring))
              zeroInst
              (MulActionWithZero.toSMulWithZero.{u_3, u_5} R'' M
                (Semiring.toMonoidWithZero.{u_3} R'' scalarSemiring) zeroInst
                (Module.toMulActionWithZero.{u_3, u_5} R'' M scalarSemiring addM moduleSM)) m))
          (TensorProduct.zero_tmul.{u_1, u_5, u_6} R commSemiring M N addM addN
            moduleRM moduleRN n))
    (fun x' : tensor =>
      fun y : tensor =>
        fun ihx : eq (act' x') zeroTensor' =>
          fun ihy : eq (act' y) zeroTensor' =>
            trans' (act (add x' y)) (add (act x') (act y)) zeroTensor' (smulAdd zeroScalar x' y)
              (trans (add (act' x') (act' y)) (add zeroTensor' zeroTensor') zeroTensor'
                (congr₂ (fun x1 : tensor => fun x2 : tensor => add x1 x2) (act' x') zeroTensor'
                  (act' y) zeroTensor' ihx ihy)
                (add_zero.{(max u_5 u_6)} tensor
                  (instAddZeroClassTensorProduct.{u_5, u_6, u_1} R commSemiring M N addM addN
                    moduleRM moduleRN) zeroTensor)))
end_theorem

explicit_theorem protected
one_smul.{u_1, u_2, u_5, u_6} {R : Type u_1}
    {R' : Type u_2}
    [_ as commSemiring : CommSemiring.{u_1} R]
    [_ as scalarMonoid : Monoid.{u_2} R']
    {M : Type u_5} {N : Type u_6}
    [_ as addM : AddCommMonoid.{u_5} M]
    [_ as addN : AddCommMonoid.{u_6} N]
    let addMonoid := AddCommMonoid.toAddMonoid.{u_5} M addM;
    [_ as distribM : DistribMulAction.{u_2, u_5} R' M scalarMonoid addMonoid]
    let semiring := CommSemiring.toSemiring.{u_1} R commSemiring;
    [_ as moduleRM : Module.{u_1, u_5} R M semiring addM]
    [_ as moduleRN : Module.{u_1, u_6} R N semiring addN]
    let addZero := AddMonoid.toAddZeroClass.{u_5} M addMonoid;
    let distributes := Module.toDistribMulAction.{u_1, u_5} R M semiring addM moduleRM;
    let addZeroOps := AddZeroClass.toAddZero.{u_5} M addZero;
    let distribSMul :=
      DistribMulAction.toDistribSMul.{u_2, u_5} R' M scalarMonoid addMonoid distribM;
    let zeroInst := AddZero.toZero.{u_5} M addZeroOps;
    let distribSMulZero := DistribSMul.toSMulZeroClass.{u_2, u_5} R' M addZero distribSMul;
    let distribSMul' :=
      DistribMulAction.toDistribSMul.{u_1, u_5} R M (Semiring.toMonoid.{u_1} R semiring) addMonoid
        distributes;
    let distribSMulZero' := DistribSMul.toSMulZeroClass.{u_1, u_5} R M addZero distribSMul';
    let action := SMulZeroClass.toSMul.{u_2, u_5} R' M zeroInst distribSMulZero;
    let action' := SMulZeroClass.toSMul.{u_1, u_5} R M zeroInst distribSMulZero';
    [_ as commutes : SMulCommClass.{u_1, u_2, u_5} R R' M action' action]
    let tensor := TensorProduct.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    (x : tensor)
    let tensorAdd :=
      instAddTensorProduct.{u_5, u_6, u_1} R commSemiring M N addM addN moduleRM moduleRN;
    let eq := Eq.{((max u_6 u_5) + 1)} tensor;
    let mulAction := DistribMulAction.toMulAction.{u_2, u_5} R' M scalarMonoid addMonoid distribM;
    let eq' := Eq.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let trans := Eq.trans.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let smulAdd :=
      TensorProduct.smul_add.{u_1, u_2, u_5, u_6} R R' commSemiring scalarMonoid M N addM addN
        distribM moduleRM moduleRN commutes;
    let tensorAction :=
      TensorProduct.leftHasSMul.{u_1, u_2, u_5, u_6} R R' commSemiring scalarMonoid M N addM addN
        distribM moduleRM moduleRN commutes;
    let congr := congrArg.{(u_5 + 1), (max (u_6 + 1) (u_5 + 1))} M tensor;
    let oneScalar :=
      OfNat.ofNat.{u_2} R' 1
        (One.toOfNat1.{u_2} R'
          (MulOne.toOne.{u_2} R'
            (MulOneClass.toMulOne.{u_2} R' (Monoid.toMulOneClass.{u_2} R' scalarMonoid))));
    let congr₂ :=
      congrArg₂.{((max u_5 u_6) + 1), ((max u_5 u_6) + 1), ((max u_5 u_6) + 1)}
        tensor tensor tensor;
    let smul :=
      HSMul.hSMul.{u_2, (max u_5 u_6), (max u_5 u_6)} R' tensor tensor
        (instHSMul.{u_2, (max u_5 u_6)} R' tensor tensorAction);
    let smul' :=
      HSMul.hSMul.{u_2, (max u_6 u_5), (max u_6 u_5)} R' tensor tensor
        (instHSMul.{u_2, (max u_5 u_6)} R' tensor tensorAction);
    let smul'' := HSMul.hSMul.{u_2, u_5, u_5} R' M M (instHSMul.{u_2, u_5} R' M action);
    let add :=
      HAdd.hAdd.{(max u_5 u_6), (max u_5 u_6), (max u_5 u_6)} tensor tensor tensor
        (instHAdd.{(max u_5 u_6)} tensor tensorAdd);
    let act := smul oneScalar;
    let act' := smul' oneScalar;
    let act'' := smul'' oneScalar; :
    eq' (act x) x :=
  TensorProduct.inductionOn.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN
    (fun x' : tensor => eq (act' x') x') x
    (fun m : M =>
      fun n : N =>
        congr (act'' m) m
          (fun a : M =>
            TensorProduct.tmul.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN a n)
          (one_smul.{u_2, u_5} R' M scalarMonoid mulAction m))
    (fun x' : tensor =>
      fun y : tensor =>
        fun ihx : eq (act' x') x' =>
          fun ihy : eq (act' y) y =>
            trans (act (add x' y)) (add (act x') (act y)) (add x' y) (smulAdd oneScalar x' y)
              (congr₂ (fun x1 : tensor => fun x2 : tensor => add x1 x2) (act x') x' (act y) y ihx
                ihy))
end_theorem

explicit_theorem protected
add_smul.{u_1, u_3, u_5, u_6} {R : Type u_1}
    {R'' : Type u_3}
    [_ as commSemiring : CommSemiring.{u_1} R]
    [_ as scalarSemiring : Semiring.{u_3} R'']
    {M : Type u_5} {N : Type u_6}
    [_ as addM : AddCommMonoid.{u_5} M]
    [_ as addN : AddCommMonoid.{u_6} N]
    [_ as moduleSM : Module.{u_3, u_5} R'' M scalarSemiring addM]
    let semiring := CommSemiring.toSemiring.{u_1} R commSemiring;
    [_ as moduleRM : Module.{u_1, u_5} R M semiring addM]
    [_ as moduleRN : Module.{u_1, u_6} R N semiring addN]
    let addMonoid := AddCommMonoid.toAddMonoid.{u_5} M addM;
    let monoid := Semiring.toMonoid.{u_3} R'' scalarSemiring;
    let distributes := Module.toDistribMulAction.{u_3, u_5} R'' M scalarSemiring addM moduleSM;
    let addZero := AddMonoid.toAddZeroClass.{u_5} M addMonoid;
    let distributes' := Module.toDistribMulAction.{u_1, u_5} R M semiring addM moduleRM;
    let addZeroOps := AddZeroClass.toAddZero.{u_5} M addZero;
    let zeroInst := AddZero.toZero.{u_5} M addZeroOps;
    let distribSMul := DistribMulAction.toDistribSMul.{u_3, u_5} R'' M monoid addMonoid distributes;
    let distribSMul' :=
      DistribMulAction.toDistribSMul.{u_1, u_5} R M (Semiring.toMonoid.{u_1} R semiring) addMonoid
        distributes';
    let distribSMulZero := DistribSMul.toSMulZeroClass.{u_3, u_5} R'' M addZero distribSMul;
    let distribSMulZero' := DistribSMul.toSMulZeroClass.{u_1, u_5} R M addZero distribSMul';
    let action := SMulZeroClass.toSMul.{u_3, u_5} R'' M zeroInst distribSMulZero;
    let action' := SMulZeroClass.toSMul.{u_1, u_5} R M zeroInst distribSMulZero';
    [_ as commutes : SMulCommClass.{u_1, u_3, u_5} R R'' M action' action]
    (r : R'') (s : R'')
    let tensor := TensorProduct.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    (x : tensor)
    let addCommSemigroup := AddCommMonoid.toAddCommSemigroup.{u_5} M addM;
    let addScalars := Distrib.toAdd.{u_3} R'' (instDistribOfSemiring.{u_3} R'' scalarSemiring);
    let tmul := TensorProduct.tmul.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let tensorAdd :=
      instAddTensorProduct.{u_5, u_6, u_1} R commSemiring M N addM addN moduleRM moduleRN;
    let addCommMagma := AddCommSemigroup.toAddCommMagma.{u_5} M addCommSemigroup;
    let eq := Eq.{((max u_5 u_6) + 1)} tensor;
    let symm := Eq.symm.{((max u_5 u_6) + 1)} tensor;
    let eq' := Eq.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let trans := Eq.trans.{((max u_5 u_6) + 1)} tensor;
    let trans' := Eq.trans.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let add := AddCommMagma.toAdd.{u_5} M addCommMagma;
    let congr := congrArg.{(u_5 + 1), (max (u_6 + 1) (u_5 + 1))} M tensor;
    let add' := HAdd.hAdd.{u_3, u_3, u_3} R'' R'' R'' (instHAdd.{u_3} R'' addScalars);
    let add'' := HAdd.hAdd.{u_5, u_5, u_5} M M M (instHAdd.{u_5} M add);
    let smulAdd :=
      TensorProduct.smul_add.{u_1, u_3, u_5, u_6} R R'' commSemiring monoid M N addM addN
        distributes moduleRM moduleRN commutes;
    let addCommMagma' :=
      AddCommSemigroup.toAddCommMagma.{(max u_5 u_6)} tensor
        (TensorProduct.addCommSemigroup.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM
          moduleRN);
    let tensorAction :=
      TensorProduct.leftHasSMul.{u_1, u_3, u_5, u_6} R R'' commSemiring monoid M N addM addN
        distributes moduleRM moduleRN commutes;
    let congr₂ :=
      congrArg₂.{((max u_5 u_6) + 1), ((max u_5 u_6) + 1), ((max u_5 u_6) + 1)}
        tensor tensor tensor;
    let add''' := AddCommMagma.toAdd.{(max u_5 u_6)} tensor addCommMagma';
    let add'''' :=
      HAdd.hAdd.{(max u_5 u_6), (max u_5 u_6), (max u_5 u_6)} tensor tensor tensor
        (instHAdd.{(max u_5 u_6)} tensor tensorAdd);
    let smul :=
      HSMul.hSMul.{u_3, (max u_5 u_6), (max u_5 u_6)} R'' tensor tensor
        (instHSMul.{u_3, (max u_5 u_6)} R'' tensor tensorAction);
    let smul' :=
      HSMul.hSMul.{u_3, (max u_6 u_5), (max u_5 u_6)} R'' tensor tensor
        (instHSMul.{u_3, (max u_5 u_6)} R'' tensor tensorAction);
    let act := smul r;
    let act' := smul s;
    let act'' := smul' r;
    let act''' := smul' s;
    let smul'' := HSMul.hSMul.{u_3, u_5, u_5} R'' M M (instHSMul.{u_3, u_5} R'' M action);
    let act'''' := smul'' r;
    let act''''' := smul'' s;
    let act'''''' := smul (add' r s);
    let act''''''' := smul' (add' r s);
    let act'''''''' := smul'' (add' r s);
    let add''''' :=
      HAdd.hAdd.{(max u_5 u_6), (max u_5 u_6), (max u_5 u_6)} tensor tensor tensor
        (instHAdd.{(max u_5 u_6)} tensor add'''); :
    eq' (act'''''' x) (add'''' (act x) (act' x)) :=
  TensorProduct.inductionOn.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN
    (fun x' : tensor => eq (act''''''' x') (add'''' (act'' x') (act''' x'))) x
    (fun m : M =>
      fun n : N =>
        trans' (tmul (act'''''''' m) n) (tmul (add'' (act'''' m) (act''''' m)) n)
          (add'''' (act'' (tmul m n)) (act''' (tmul m n)))
          (congr (act'''''''' m) (add'' (act'''' m) (act''''' m)) (fun a : M => tmul a n)
            (add_smul.{u_3, u_5} R'' M scalarSemiring addM moduleSM r s m))
          (TensorProduct.add_tmul.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN
            (act'''' m) (act''''' m) n))
    (fun x' : tensor =>
      fun y : tensor =>
        fun ihx : eq (act''''''' x') (add'''' (act'' x') (act''' x')) =>
          fun ihy : eq (act''''''' y) (add'''' (act'' y) (act''' y)) =>
            trans' (act'''''' (add'''' x' y)) (add'''' (act'''''' x') (act'''''' y))
              (add'''' (act'' (add'''' x' y)) (act''' (add'''' x' y))) (smulAdd (add' r s) x' y)
              (trans (add'''' (act''''''' x') (act''''''' y))
                (add'''' (add'''' (act'' x') (act''' x')) (add'''' (act'' y) (act''' y)))
                (add'''' (act'' (add'''' x' y)) (act''' (add'''' x' y)))
                (congr₂ (fun x1 : tensor => fun x2 : tensor => add'''' x1 x2) (act''''''' x')
                  (add'''' (act'' x') (act''' x')) (act''''''' y) (add'''' (act'' y) (act''' y)) ihx
                  ihy)
                (trans' (add''''' (add''''' (act x') (act' x')) (add''''' (act y) (act' y)))
                  (add''''' (add''''' (act x') (act y)) (add''''' (act' x') (act' y)))
                  (add'''' (act'' (add'''' x' y)) (act''' (add'''' x' y)))
                  (add_add_add_comm.{(max u_5 u_6)} tensor
                    (TensorProduct.addCommSemigroup.{u_1, u_5, u_6} R commSemiring M N addM addN
                      moduleRM moduleRN) (act x') (act' x') (act y) (act' y))
                  (symm (add'''' (act (add'''' x' y)) (act' (add'''' x' y)))
                    (add'''' (add'''' (act x') (act y)) (add'''' (act' x') (act' y)))
                    (congr₂ (fun x1 : tensor => fun x2 : tensor => add'''' x1 x2)
                      (act (add'''' x' y)) (add'''' (act x') (act y)) (act' (add'''' x' y))
                      (add'''' (act' x') (act' y)) (smulAdd r x' y) (smulAdd s x' y))))))
end_theorem

end TensorProduct
