/-
Copyright (c) 2018 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau, Mario Carneiro
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Action
meta import Mathlib.Lean.Elab.PriorityIndependent.ExplicitTheorems

/-!
# The module structure on a tensor product

This file gives the additive monoid structure with the specified natural scalar action,
the distributive actions and the module structures on a tensor product.
-/

@[expose] public section

namespace TensorProduct

explicit_instance computable
addMonoid.{u_1, u_5, u_6}
    {R : Type u_1}
    [_ as commSemiring : CommSemiring.{u_1} R]
    {M : Type u_5}
    {N : Type u_6}
    [_ as addM : AddCommMonoid.{u_5} M]
    [_ as addN : AddCommMonoid.{u_6} N]
    let semiring := CommSemiring.toSemiring.{u_1} R commSemiring;
    [_ as moduleRM : Module.{u_1, u_5} R M semiring addM]
    [_ as moduleRN : Module.{u_1, u_6} R N semiring addN]
    let addMonoid := AddCommMonoid.toAddMonoid.{u_5} M addM;
    let monoid := Semiring.toMonoid.{0} Nat Nat.instSemiring;
    let monoid' := Semiring.toMonoid.{u_1} R semiring;
    let tensor := TensorProduct.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let tensorAdd :=
      instAddTensorProduct.{u_5, u_6, u_1} R commSemiring M N addM addN moduleRM moduleRN;
    let tensorAddZero :=
      instAddZeroClassTensorProduct.{u_5, u_6, u_1} R commSemiring M N addM addN moduleRM moduleRN;
    let distrib := Module.toDistribMulAction.{u_1, u_5} R M semiring addM moduleRM;
    let distrib' :=
      Module.toDistribMulAction.{0, u_5} Nat M Nat.instSemiring addM
        (AddCommMonoid.toNatModule.{u_5} M addM);
    let trans := Eq.trans.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let add :=
      HAdd.hAdd.{0, 0, 0} Nat Nat Nat
        (instHAdd.{0} Nat (Distrib.toAdd.{0} Nat (instDistribOfSemiring.{0} Nat Nat.instSemiring)));
    let congr := congrArg.{(max (u_5 + 1) (u_6 + 1)), (max (u_5 + 1) (u_6 + 1))} tensor tensor;
    let distribSMul := DistribMulAction.toDistribSMul.{u_1, u_5} R M monoid' addMonoid distrib;
    let add' :=
      HAdd.hAdd.{(max u_5 u_6), (max u_5 u_6), (max u_5 u_6)} tensor tensor tensor
        (instHAdd.{(max u_5 u_6)} tensor tensorAdd);
    let tensorAction :=
      TensorProduct.leftHasSMul.{u_1, 0, u_5, u_6} R Nat commSemiring Nat.instMonoid M N addM addN
        distrib' moduleRM moduleRN
        (AddMonoid.nat_smulCommClass'.{u_1, u_5} R M addMonoid distribSMul);
    let tensorAction' :=
      TensorProduct.leftHasSMul.{u_1, 0, u_5, u_6} R Nat commSemiring monoid M N addM addN distrib'
        moduleRM moduleRN (AddMonoid.nat_smulCommClass'.{u_1, u_5} R M addMonoid distribSMul);
    let smul :=
      HSMul.hSMul.{0, (max u_5 u_6), (max u_5 u_6)} Nat tensor tensor
        (instHSMul.{0, (max u_5 u_6)} Nat tensor tensorAction');
    let act := smul (OfNat.ofNat.{0} Nat 1 (instOfNatNat 1));
    let smul' :=
      HSMul.hSMul.{0, (max u_5 u_6), (max u_5 u_6)} Nat tensor tensor
        (instHSMul.{0, (max u_5 u_6)} Nat tensor
          (NSMul.toSMul.{(max u_5 u_6)} tensor (NSMul.ofSMul.{(max u_5 u_6)} tensor
            tensorAction))); :
    AddMonoid.{(max u_6 u_5)} tensor :=
  AddMonoid.mk.{(max u_5 u_6)} tensor
    (instZeroTensorProduct.{u_5, u_6, u_1} R commSemiring M N addM addN moduleRM moduleRN) tensorAdd
    (AddSemigroup.add_assoc.{(max u_5 u_6)} tensor
      (instAddSemigroupTensorProduct.{u_5, u_6, u_1} R commSemiring M N addM addN moduleRM
        moduleRN))
    (AddZeroClass.zero_add.{(max u_5 u_6)} tensor tensorAddZero)
    (AddZeroClass.add_zero.{(max u_5 u_6)} tensor tensorAddZero)
    (NSMul.ofSMul.{(max u_5 u_6)} tensor tensorAction)
    (fun x : tensor =>
      TensorProduct.zero_smul.{u_1, 0, u_5, u_6} R Nat commSemiring Nat.instSemiring M N addM addN
        (AddCommMonoid.toNatModule.{u_5} M addM) moduleRM moduleRN
        (AddMonoid.nat_smulCommClass'.{u_1, u_5} R M addMonoid distribSMul) x)
    (fun n : Nat =>
      fun x : tensor =>
        trans (smul (add n (OfNat.ofNat.{0} Nat 1 (instOfNatNat 1))) x) (add' (smul n x) (act x))
          (add' (smul' n x) x)
          (TensorProduct.add_smul.{u_1, 0, u_5, u_6} R Nat commSemiring Nat.instSemiring M N addM
            addN (AddCommMonoid.toNatModule.{u_5} M addM) moduleRM moduleRN
            (AddMonoid.nat_smulCommClass'.{u_1, u_5} R M addMonoid distribSMul) n
            (OfNat.ofNat.{0} Nat 1 (instOfNatNat 1)) x)
          (congr (act x) x (fun z : tensor => add' (smul' n x) z)
            (TensorProduct.one_smul.{u_1, 0, u_5, u_6} R Nat commSemiring Nat.instMonoid M N addM
              addN distrib' moduleRM moduleRN
              (AddMonoid.nat_smulCommClass'.{u_1, u_5} R M addMonoid distribSMul) x)))
end_theorem

explicit_instance computable
addCommMonoid.{u_1, u_5, u_6}
    {R : Type u_1}
    [_ as commSemiring : CommSemiring.{u_1} R]
    {M : Type u_5}
    {N : Type u_6}
    [_ as addM : AddCommMonoid.{u_5} M]
    [_ as addN : AddCommMonoid.{u_6} N]
    let semiring := CommSemiring.toSemiring.{u_1} R commSemiring;
    [_ as moduleRM : Module.{u_1, u_5} R M semiring addM]
    [_ as moduleRN : Module.{u_1, u_6} R N semiring addN]
    let tensor := TensorProduct.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN; :
    AddCommMonoid.{(max u_6 u_5)} tensor :=
  AddCommMonoid.mk.{(max u_5 u_6)} tensor
    (TensorProduct.addMonoid.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN)
    (AddCommSemigroup.add_comm.{(max u_6 u_5)} tensor
      (TensorProduct.addCommSemigroup.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM
        moduleRN))
end_theorem

explicit_theorem
_root_.IsAddUnit.tmul_left.{u_1, u_5, u_6} (R : Type u_1)
    [_ as commSemiring : CommSemiring.{u_1} R]
    {M : Type u_5} {N : Type u_6}
    [_ as addM : AddCommMonoid.{u_5} M]
    [_ as addN : AddCommMonoid.{u_6} N]
    let semiring := CommSemiring.toSemiring.{u_1} R commSemiring;
    [_ as moduleRM : Module.{u_1, u_5} R M semiring addM]
    [_ as moduleRN : Module.{u_1, u_6} R N semiring addN]
    {n : N}
    let addMonoid := AddCommMonoid.toAddMonoid.{u_6} N addN;
    (hn : IsAddUnit.{u_6} N addMonoid n)
    (m : M)
    let addZero := AddMonoid.toAddZeroClass.{u_6} N addMonoid;
    let tensor := TensorProduct.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let tmul := TensorProduct.tmul.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let tensorMonoid :=
      TensorProduct.addMonoid.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let tensorAddZero :=
      instAddZeroClassTensorProduct.{u_5, u_6, u_1} R commSemiring M N addM addN moduleRM moduleRN;
    let addZeroOps := AddZeroClass.toAddZero.{u_6} N addZero;
    let zeroInst := AddZero.toZero.{u_6} N addZeroOps;
    let addZeroOps' := AddZeroClass.toAddZero.{(max u_5 u_6)} tensor tensorAddZero;
    let zeroInst' := AddZero.toZero.{(max u_5 u_6)} tensor addZeroOps';
    let hom := AddMonoidHom.{u_6, (max u_6 u_5)} N tensor addZeroOps addZeroOps';
    let like := AddMonoidHom.instFunLike.{u_6, (max u_5 u_6)} N tensor addZeroOps addZeroOps';
    let homClass :=
      AddMonoidHom.instAddMonoidHomClass.{u_6, (max u_5 u_6)} N tensor addZeroOps addZeroOps'; :
    IsAddUnit.{(max u_6 u_5)} tensor tensorMonoid (tmul m n) :=
  have f : hom :=
    AddMonoidHom.mk.{u_6, (max u_5 u_6)} N tensor addZeroOps addZeroOps'
      (ZeroHom.mk.{u_6, (max u_5 u_6)} N tensor zeroInst zeroInst' (fun n' : N => tmul m n')
        (TensorProduct.tmul_zero.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN m))
      (TensorProduct.tmul_add.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN m);
    IsAddUnit.map.{(max u_5 u_6), u_6, (max u_5 u_6)} hom N tensor like addMonoid tensorMonoid
      homClass f n hn
end_theorem

explicit_theorem
_root_.IsAddUnit.tmul_right.{u_1, u_5, u_6} (R : Type u_1)
    [_ as commSemiring : CommSemiring.{u_1} R]
    {M : Type u_5} {N : Type u_6}
    [_ as addM : AddCommMonoid.{u_5} M]
    [_ as addN : AddCommMonoid.{u_6} N]
    let semiring := CommSemiring.toSemiring.{u_1} R commSemiring;
    [_ as moduleRM : Module.{u_1, u_5} R M semiring addM]
    [_ as moduleRN : Module.{u_1, u_6} R N semiring addN]
    {m : M}
    let addMonoid := AddCommMonoid.toAddMonoid.{u_5} M addM;
    (hm : IsAddUnit.{u_5} M addMonoid m)
    (n : N)
    let addZero := AddMonoid.toAddZeroClass.{u_5} M addMonoid;
    let tensor := TensorProduct.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let tmul := TensorProduct.tmul.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let tensorMonoid :=
      TensorProduct.addMonoid.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let tensorAddZero :=
      instAddZeroClassTensorProduct.{u_5, u_6, u_1} R commSemiring M N addM addN moduleRM moduleRN;
    let addZeroOps := AddZeroClass.toAddZero.{u_5} M addZero;
    let zeroInst := AddZero.toZero.{u_5} M addZeroOps;
    let addZeroOps' := AddZeroClass.toAddZero.{(max u_5 u_6)} tensor tensorAddZero;
    let zeroInst' := AddZero.toZero.{(max u_5 u_6)} tensor addZeroOps';
    let hom := AddMonoidHom.{u_5, (max u_6 u_5)} M tensor addZeroOps addZeroOps';
    let like := AddMonoidHom.instFunLike.{u_5, (max u_5 u_6)} M tensor addZeroOps addZeroOps';
    let homClass :=
      AddMonoidHom.instAddMonoidHomClass.{u_5, (max u_5 u_6)} M tensor addZeroOps addZeroOps'; :
    IsAddUnit.{(max u_6 u_5)} tensor tensorMonoid (tmul m n) :=
  have f : hom :=
    AddMonoidHom.mk.{u_5, (max u_5 u_6)} M tensor addZeroOps addZeroOps'
      (ZeroHom.mk.{u_5, (max u_5 u_6)} M tensor zeroInst zeroInst' (fun m' : M => tmul m' n)
        (TensorProduct.zero_tmul.{u_1, u_5, u_6} R commSemiring M N addM addN
            moduleRM moduleRN n))
      (fun a : M =>
        fun b : M =>
          TensorProduct.add_tmul.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN a b
            n);
    IsAddUnit.map.{(max u_5 u_6), u_5, (max u_5 u_6)} hom M tensor like addMonoid tensorMonoid
      homClass f m hm
end_theorem

explicit_instance computable
leftDistribMulAction.{u_1, u_2, u_5, u_6}
    {R : Type u_1}
    {R' : Type u_2}
    [_ as commSemiring : CommSemiring.{u_1} R]
    [_ as scalarMonoid : Monoid.{u_2} R']
    {M : Type u_5}
    {N : Type u_6}
    [_ as addM : AddCommMonoid.{u_5} M]
    [_ as addN : AddCommMonoid.{u_6} N]
    let addMonoid := AddCommMonoid.toAddMonoid.{u_5} M addM;
    [_ as distribM : DistribMulAction.{u_2, u_5} R' M scalarMonoid addMonoid]
    let semiring := CommSemiring.toSemiring.{u_1} R commSemiring;
    [_ as moduleRM : Module.{u_1, u_5} R M semiring addM]
    [_ as moduleRN : Module.{u_1, u_6} R N semiring addN]
    let addZero := AddMonoid.toAddZeroClass.{u_5} M addMonoid;
    let distrib := Module.toDistribMulAction.{u_1, u_5} R M semiring addM moduleRM;
    let addZeroOps := AddZeroClass.toAddZero.{u_5} M addZero;
    let distribSMul :=
      DistribMulAction.toDistribSMul.{u_2, u_5} R' M scalarMonoid addMonoid distribM;
    let zeroInst := AddZero.toZero.{u_5} M addZeroOps;
    let smulZero := DistribSMul.toSMulZeroClass.{u_2, u_5} R' M addZero distribSMul;
    let distribSMul' :=
      DistribMulAction.toDistribSMul.{u_1, u_5} R M (Semiring.toMonoid.{u_1} R semiring) addMonoid
        distrib;
    let smulZero' := DistribSMul.toSMulZeroClass.{u_1, u_5} R M addZero distribSMul';
    let action := SMulZeroClass.toSMul.{u_2, u_5} R' M zeroInst smulZero;
    let action' := SMulZeroClass.toSMul.{u_1, u_5} R M zeroInst smulZero';
    [_ as commutes : SMulCommClass.{u_1, u_2, u_5} R R' M action' action]
    let mulOne := Monoid.toMulOneClass.{u_2} R' scalarMonoid;
    let tensor := TensorProduct.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let tensorAdd :=
      instAddTensorProduct.{u_5, u_6, u_1} R commSemiring M N addM addN moduleRM moduleRN;
    let tensorAddMonoid :=
      TensorProduct.addMonoid.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let eq := Eq.{((max u_5 u_6) + 1)} tensor;
    let mulAction := DistribMulAction.toMulAction.{u_2, u_5} R' M scalarMonoid addMonoid distribM;
    let trans := Eq.trans.{((max u_5 u_6) + 1)} tensor;
    let symm := Eq.symm.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let trans' := Eq.trans.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let actAdd :=
      TensorProduct.smul_add.{u_1, u_2, u_5, u_6} R R' commSemiring scalarMonoid M N addM addN
        distribM moduleRM moduleRN commutes;
    let tensorAction :=
      TensorProduct.leftHasSMul.{u_1, u_2, u_5, u_6} R R' commSemiring scalarMonoid M N addM addN
        distribM moduleRM moduleRN commutes;
    let congr := congrArg.{(u_5 + 1), (max (u_6 + 1) (u_5 + 1))} M tensor;
    let mul :=
      HMul.hMul.{u_2, u_2, u_2} R' R' R'
        (instHMul.{u_2} R' (MulOne.toMul.{u_2} R' (MulOneClass.toMulOne.{u_2} R' mulOne)));
    let semigroupAction := MulAction.toSemigroupAction.{u_2, u_5} R' M scalarMonoid mulAction;
    let congr' := congrArg.{((max u_5 u_6) + 1), ((max u_5 u_6) + 1)} tensor tensor;
    let congrPair :=
      congrArg₂.{((max u_5 u_6) + 1), ((max u_5 u_6) + 1), ((max u_5 u_6) + 1)} tensor tensor
        tensor;
    let smul :=
      HSMul.hSMul.{u_2, (max u_6 u_5), (max u_5 u_6)} R' tensor tensor
        (instHSMul.{u_2, (max u_5 u_6)} R' tensor tensorAction);
    let smul' :=
      HSMul.hSMul.{u_2, (max u_5 u_6), (max u_5 u_6)} R' tensor tensor
        (instHSMul.{u_2, (max u_5 u_6)} R' tensor tensorAction);
    let smul'' := HSMul.hSMul.{u_2, u_5, u_5} R' M M (instHSMul.{u_2, u_5} R' M action);
    let add :=
      HAdd.hAdd.{(max u_5 u_6), (max u_5 u_6), (max u_5 u_6)} tensor tensor tensor
        (instHAdd.{(max u_5 u_6)} tensor tensorAdd); :
    DistribMulAction.{u_2, (max u_6 u_5)} R' tensor scalarMonoid tensorAddMonoid :=
  DistribMulAction.mk.{u_2, (max u_5 u_6)} R' tensor scalarMonoid tensorAddMonoid
    (MulAction.mk.{u_2, (max u_5 u_6)} R' tensor scalarMonoid
      (SemigroupAction.mk.{u_2, (max u_5 u_6)} R' tensor (Monoid.toSemigroup.{u_2} R' scalarMonoid)
        tensorAction
        (fun r : R' =>
          fun s : R' =>
            fun x : tensor =>
              TensorProduct.inductionOn.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM
                moduleRN (fun x' : tensor => eq (smul (mul r s) x') (smul' r (smul s x'))) x
                (fun m : M =>
                  fun n : N =>
                    congr (smul'' (mul r s) m) (smul'' r (smul'' s m))
                      (fun z : M =>
                        TensorProduct.tmul.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM
                          moduleRN z n)
                      (SemigroupAction.mul_smul.{u_2, u_5} R' M
                        (Monoid.toSemigroup.{u_2} R' scalarMonoid) semigroupAction r s m))
                (fun x' : tensor =>
                  fun y : tensor =>
                    fun ihx : eq (smul (mul r s) x') (smul' r (smul s x')) =>
                      fun ihy : eq (smul (mul r s) y) (smul' r (smul s y)) =>
                        trans' (smul' (mul r s) (add x' y))
                          (add (smul' (mul r s) x') (smul' (mul r s) y))
                          (smul' r (smul s (add x' y))) (actAdd (mul r s) x' y)
                          (trans (add (smul (mul r s) x') (smul (mul r s) y))
                            (add (smul' r (smul s x')) (smul' r (smul s y)))
                            (smul' r (smul s (add x' y)))
                            (congrPair (fun x1 : tensor => fun x2 : tensor => add x1 x2)
                              (smul (mul r s) x') (smul' r (smul s x')) (smul (mul r s) y)
                              (smul' r (smul s y)) ihx ihy)
                            (symm (smul' r (smul' s (add x' y)))
                              (add (smul' r (smul' s x')) (smul' r (smul' s y)))
                              (trans (smul' r (smul' s (add x' y)))
                                (smul' r (add (smul' s x') (smul' s y)))
                                (add (smul' r (smul' s x')) (smul' r (smul' s y)))
                                (congr' (smul' s (add x' y)) (add (smul' s x') (smul' s y))
                                  (fun x'' : tensor => smul' r x'') (actAdd s x' y))
                                (actAdd r (smul' s x') (smul' s y))))))))
      (TensorProduct.one_smul.{u_1, u_2, u_5, u_6} R R' commSemiring scalarMonoid M N addM addN
        distribM moduleRM moduleRN commutes))
    (TensorProduct.smul_zero.{u_1, u_2, u_5, u_6} R R' commSemiring scalarMonoid M N addM addN
      distribM moduleRM moduleRN commutes) actAdd
end_theorem

explicit_instance computable
instDistribMulAction.{u_1, u_5, u_6}
    {R : Type u_1}
    [_ as commSemiring : CommSemiring.{u_1} R]
    {M : Type u_5}
    {N : Type u_6}
    [_ as addM : AddCommMonoid.{u_5} M]
    [_ as addN : AddCommMonoid.{u_6} N]
    let semiring := CommSemiring.toSemiring.{u_1} R commSemiring;
    [_ as moduleRM : Module.{u_1, u_5} R M semiring addM]
    [_ as moduleRN : Module.{u_1, u_6} R N semiring addN]
    let monoid := Semiring.toMonoid.{u_1} R semiring;
    let distrib := Module.toDistribMulAction.{u_1, u_5} R M semiring addM moduleRM;
    let mulAction :=
      DistribMulAction.toMulAction.{u_1, u_5} R M
        (CommMonoid.toMonoid.{u_1} R (CommSemiring.toCommMonoid.{u_1} R commSemiring))
        (AddCommMonoid.toAddMonoid.{u_5} M addM) distrib;
    let tensorDistrib :=
      TensorProduct.leftDistribMulAction.{u_1, u_1, u_5, u_6} R R commSemiring monoid M N addM addN
        distrib moduleRM moduleRN
        (smulCommClass_self.{u_1, u_5} R M (CommSemiring.toCommMonoid.{u_1} R commSemiring)
          mulAction); :
    DistribMulAction.{u_1, (max u_6 u_5)} R
      (TensorProduct.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN) monoid
      (TensorProduct.addMonoid.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN) :=
  tensorDistrib
end_theorem

explicit_theorem
smul_tmul'.{u_1, u_2, u_5, u_6} {R : Type u_1}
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
    (m : M)
    (n : N)
    let tensor := TensorProduct.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let tmul := TensorProduct.tmul.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let eq := Eq.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let tensorAction :=
      TensorProduct.leftHasSMul.{u_1, u_2, u_5, u_6} R R' commSemiring scalarMonoid M N addM addN
        distribM moduleRM moduleRN commutes;
    let smul :=
      HSMul.hSMul.{u_2, (max u_5 u_6), (max u_5 u_6)} R' tensor tensor
        (instHSMul.{u_2, (max u_5 u_6)} R' tensor tensorAction);
    let act := smul r;
    let smul' := HSMul.hSMul.{u_2, u_5, u_5} R' M M (instHSMul.{u_2, u_5} R' M action);
    let act' := smul' r; :
    eq (act (tmul m n)) (tmul (act' m) n) :=
  rfl.{(max (u_5 + 1) (u_6 + 1))} tensor (act (tmul m n))
end_theorem

explicit_theorem @[simp]
tmul_smul.{u_1, u_2, u_5, u_6} {R : Type u_1}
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
    let addMonoid' := AddCommMonoid.toAddMonoid.{u_6} N addN;
    [_ as distribN : DistribMulAction.{u_2, u_6} R' N scalarMonoid addMonoid']
    [_ as compatible :
      TensorProduct.CompatibleSMul.{u_1, u_2, u_5, u_6} R R' commSemiring scalarMonoid M N addM addN
        distribM moduleRM moduleRN distribN]
    (r : R')
    (x : M)
    (y : N)
    let addZero' := AddMonoid.toAddZeroClass.{u_6} N addMonoid';
    let tensor := TensorProduct.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let tmul := TensorProduct.tmul.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let addZeroOps' := AddZeroClass.toAddZero.{u_6} N addZero';
    let eq := Eq.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let distribSMul'' :=
      DistribMulAction.toDistribSMul.{u_2, u_6} R' N scalarMonoid addMonoid' distribN;
    let symm := Eq.symm.{(max (u_6 + 1) (u_5 + 1))} tensor;
    let tensorAction :=
      TensorProduct.leftHasSMul.{u_1, u_2, u_5, u_6} R R' commSemiring scalarMonoid M N addM addN
        distribM moduleRM moduleRN commutes;
    let zeroInst' := AddZero.toZero.{u_6} N addZeroOps';
    let moveScalar :=
      TensorProduct.smul_tmul.{u_1, u_2, u_5, u_6} R R' commSemiring scalarMonoid M N addM addN
        distribM moduleRM moduleRN distribN compatible;
    let distribSMulZero'' := DistribSMul.toSMulZeroClass.{u_2, u_6} R' N addZero' distribSMul'';
    let action'' := SMulZeroClass.toSMul.{u_2, u_6} R' N zeroInst' distribSMulZero'';
    let smul :=
      HSMul.hSMul.{u_2, (max u_5 u_6), (max u_5 u_6)} R' tensor tensor
        (instHSMul.{u_2, (max u_5 u_6)} R' tensor tensorAction);
    let act := smul r;
    let smul' := HSMul.hSMul.{u_2, u_6, u_6} R' N N (instHSMul.{u_2, u_6} R' N action'');
    let smul'' := HSMul.hSMul.{u_2, u_5, u_5} R' M M (instHSMul.{u_2, u_5} R' M action);
    let act' := smul' r;
    let act'' := smul'' r; :
    eq (tmul x (act' y)) (act (tmul x y)) :=
  symm (tmul (act'' x) y) (tmul x (act' y)) (moveScalar r x y)
end_theorem

explicit_theorem
smul_tmul_smul.{u_1, u_5, u_6} {R : Type u_1}
    [_ as commSemiring : CommSemiring.{u_1} R]
    {M : Type u_5} {N : Type u_6}
    [_ as addM : AddCommMonoid.{u_5} M]
    [_ as addN : AddCommMonoid.{u_6} N]
    let semiring := CommSemiring.toSemiring.{u_1} R commSemiring;
    [_ as moduleRM : Module.{u_1, u_5} R M semiring addM]
    [_ as moduleRN : Module.{u_1, u_6} R N semiring addN]
    (r : R)
    (s : R)
    (m : M)
    (n : N)
    let addMonoid := AddCommMonoid.toAddMonoid.{u_5} M addM;
    let addMonoid' := AddCommMonoid.toAddMonoid.{u_6} N addN;
    let monoid := Semiring.toMonoid.{u_1} R semiring;
    let addZero := AddMonoid.toAddZeroClass.{u_5} M addMonoid;
    let addZero' := AddMonoid.toAddZeroClass.{u_6} N addMonoid';
    let tensor := TensorProduct.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let tmul := TensorProduct.tmul.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let mulScalars := Distrib.toMul.{u_1} R (instDistribOfSemiring.{u_1} R semiring);
    let distributes := Module.toDistribMulAction.{u_1, u_5} R M semiring addM moduleRM;
    let distributes' := Module.toDistribMulAction.{u_1, u_6} R N semiring addN moduleRN;
    let addZeroOps := AddZeroClass.toAddZero.{u_5} M addZero;
    let addZeroOps' := AddZeroClass.toAddZero.{u_6} N addZero';
    let eq := Eq.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let trans := Eq.trans.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let congr := congrArg.{(u_6 + 1), (max (u_6 + 1) (u_5 + 1))} N tensor;
    let zeroInst := AddZero.toZero.{u_5} M addZeroOps;
    let zeroInst' := AddZero.toZero.{u_6} N addZeroOps';
    let mul := HMul.hMul.{u_1, u_1, u_1} R R R (instHMul.{u_1} R mulScalars);
    let mul' :=
      HMul.hMul.{u_1, u_1, u_1} R R R
        (instHMul.{u_1} R (Semigroup.toMul.{u_1} R (Monoid.toSemigroup.{u_1} R monoid)));
    let mulAction := DistribMulAction.toMulAction.{u_1, u_5} R M monoid addMonoid distributes;
    let mulAction' := DistribMulAction.toMulAction.{u_1, u_6} R N monoid addMonoid' distributes';
    let distribSMul := DistribMulAction.toDistribSMul.{u_1, u_5} R M monoid addMonoid distributes;
    let distribSMul' :=
      DistribMulAction.toDistribSMul.{u_1, u_6} R N monoid addMonoid' distributes';
    let mulAction'' :=
      DistribMulAction.toMulAction.{u_1, u_5} R M
        (CommMonoid.toMonoid.{u_1} R (CommSemiring.toCommMonoid.{u_1} R commSemiring)) addMonoid
        distributes;
    let semigroupAction := MulAction.toSemigroupAction.{u_1, u_6} R N monoid mulAction';
    let distribSMulZero := DistribSMul.toSMulZeroClass.{u_1, u_5} R M addZero distribSMul;
    let distribSMulZero' := DistribSMul.toSMulZeroClass.{u_1, u_6} R N addZero' distribSMul';
    let smul :=
      HSMul.hSMul.{u_1, (max u_5 u_6), (max u_5 u_6)} R tensor tensor
        (instHSMul.{u_1, (max u_5 u_6)} R tensor
          (TensorProduct.instSMul.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN));
    let action :=
      SemigroupAction.toSMul.{u_1, u_6} R N (Monoid.toSemigroup.{u_1} R monoid) semigroupAction;
    let action' := SMulZeroClass.toSMul.{u_1, u_5} R M zeroInst distribSMulZero;
    let action'' := SMulZeroClass.toSMul.{u_1, u_6} R N zeroInst' distribSMulZero';
    let act := smul (mul r s);
    let smul' := HSMul.hSMul.{u_1, u_6, u_6} R N N (instHSMul.{u_1, u_6} R N action);
    let act' := smul' r;
    let act'' := smul' s;
    let smul'' := HSMul.hSMul.{u_1, u_5, u_5} R M M (instHSMul.{u_1, u_5} R M action');
    let smul''' := HSMul.hSMul.{u_1, u_6, u_6} R N N (instHSMul.{u_1, u_6} R N action'');
    let act''' := smul'' r;
    let act'''' := smul''' s;
    let act''''' := smul''' r;
    let act'''''' := smul' (mul' r s);
    let moveScalar :=
      TensorProduct.smul_tmul.{u_1, u_1, u_5, u_6} R R commSemiring monoid M N addM addN distributes
        moduleRM moduleRN distributes'
        (TensorProduct.CompatibleSMul.isScalarTower.{u_1, u_1, u_5, u_6} R R commSemiring monoid M N
          addM addN distributes moduleRM moduleRN (instSMulOfMul.{u_1} R mulScalars)
          (IsScalarTower.left.{u_1, u_5} R M monoid mulAction) distributes'
          (IsScalarTower.left.{u_1, u_6} R N monoid mulAction')); :
    eq (tmul (act''' m) (act'''' n)) (act (tmul m n)) :=
  trans (tmul (act''' m) (act'''' n)) (tmul m (act''''' (act'''' n))) (act (tmul m n))
    (moveScalar r m (act'''' n))
    (trans (tmul m (act' (act'' n))) (tmul m (act'''''' n)) (act (tmul m n))
      (congr (act' (act'' n)) (act'''''' n) (fun n' : N => tmul m n')
        (Eq.symm.{(u_6 + 1)} N (act'''''' n) (act' (act'' n))
          (SemigroupAction.mul_smul.{u_1, u_6} R N (Monoid.toSemigroup.{u_1} R monoid)
            semigroupAction r s n)))
      (TensorProduct.tmul_smul.{u_1, u_1, u_5, u_6} R R commSemiring monoid M N addM addN
        distributes moduleRM moduleRN
        (smulCommClass_self.{u_1, u_5} R M (CommSemiring.toCommMonoid.{u_1} R commSemiring)
          mulAction'') distributes'
        (TensorProduct.CompatibleSMul.isScalarTower.{u_1, u_1, u_5, u_6} R R commSemiring monoid M N
          addM addN distributes moduleRM moduleRN (instSMulOfMul.{u_1} R mulScalars)
          (IsScalarTower.left.{u_1, u_5} R M monoid mulAction) distributes'
          (IsScalarTower.left.{u_1, u_6} R N monoid mulAction')) (mul r s) m n))
end_theorem

explicit_theorem
tmul_eq_smul_one_tmul.{u_1, u_5, u_9} {R : Type u_1}
    [_ as commSemiring : CommSemiring.{u_1} R]
    {M : Type u_5}
    [_ as addM : AddCommMonoid.{u_5} M]
    let semiring := CommSemiring.toSemiring.{u_1} R commSemiring;
    [_ as moduleSM : Module.{u_1, u_5} R M semiring addM]
    {S : Type u_9}
    [_ as scalarSemiring : Semiring.{u_9} S]
    let addCommMonoid := Semiring.toAddCommMonoid.{u_9} S scalarSemiring;
    [_ as moduleRM : Module.{u_1, u_9} R S semiring addCommMonoid]
    let distributes := Module.toDistribMulAction.{u_1, u_9} R S semiring addCommMonoid moduleRM;
    let addZero :=
      AddMonoid.toAddZeroClass.{u_9} S
        (AddMonoidWithOne.toAddMonoid.{u_9} S
          (AddCommMonoidWithOne.toAddMonoidWithOne.{u_9} S
            (NonAssocSemiring.toAddCommMonoidWithOne.{u_9} S
              (Semiring.toNonAssocSemiring.{u_9} S scalarSemiring))));
    let addZeroOps := AddZeroClass.toAddZero.{u_9} S addZero;
    let zeroInst := AddZero.toZero.{u_9} S addZeroOps;
    let distribSMul :=
      DistribMulAction.toDistribSMul.{u_1, u_9} R S (Semiring.toMonoid.{u_1} R semiring)
        (AddMonoidWithOne.toAddMonoid.{u_9} S
          (AddCommMonoidWithOne.toAddMonoidWithOne.{u_9} S
            (NonAssocSemiring.toAddCommMonoidWithOne.{u_9} S
              (Semiring.toNonAssocSemiring.{u_9} S scalarSemiring)))) distributes;
    let distribSMulZero := DistribSMul.toSMulZeroClass.{u_1, u_9} R S addZero distribSMul;
    let action := SMulZeroClass.toSMul.{u_1, u_9} R S zeroInst distribSMulZero;
    [_ as commutes :
      SMulCommClass.{u_1, u_9, u_9} R S S action
        (instSMulOfMul.{u_9} S
          (Distrib.toMul.{u_9} S (instDistribOfSemiring.{u_9} S scalarSemiring)))]
    (s : S)
    (m : M)
    let tensor :=
      TensorProduct.{u_1, u_9, u_5} R commSemiring S M addCommMonoid addM moduleRM moduleSM;
    let tmul :=
      TensorProduct.tmul.{u_1, u_9, u_5} R commSemiring S M addCommMonoid addM moduleRM moduleSM;
    let distributes' :=
      Module.toDistribMulAction.{u_9, u_9} S S scalarSemiring addCommMonoid
        (Semiring.toModule.{u_9} S scalarSemiring);
    let eq := Eq.{(max (u_5 + 1) (u_9 + 1))} tensor;
    let symm := Eq.symm.{(max (u_5 + 1) (u_9 + 1))} tensor;
    let congr := congrArg.{(u_9 + 1), (max (u_5 + 1) (u_9 + 1))} S tensor;
    let oneS :=
      OfNat.ofNat.{u_9} S 1
        (One.toOfNat1.{u_9} S
          (MulOne.toOne.{u_9} S
            (MulOneClass.toMulOne.{u_9} S
              (MulZeroOneClass.toMulOneClass.{u_9} S
                (instMulZeroOneClassOfSemiring.{u_9} S scalarSemiring)))));
    let mul :=
      HMul.hMul.{u_9, u_9, u_9} S S S
        (instHMul.{u_9} S
          (MulOne.toMul.{u_9} S
            (MulOneClass.toMulOne.{u_9} S
              (MulZeroOneClass.toMulOneClass.{u_9} S
                (instMulZeroOneClassOfSemiring.{u_9} S scalarSemiring)))));
    let oneS' :=
      OfNat.ofNat.{u_9} S 1
        (One.toOfNat1.{u_9} S
          (AddMonoidWithOne.toOne.{u_9} S
            (AddCommMonoidWithOne.toAddMonoidWithOne.{u_9} S
              (NonAssocSemiring.toAddCommMonoidWithOne.{u_9} S
                (Semiring.toNonAssocSemiring.{u_9} S scalarSemiring)))));
    let tensorAction :=
      TensorProduct.leftHasSMul.{u_1, u_9, u_9, u_5} R S commSemiring
        (Semiring.toMonoid.{u_9} S scalarSemiring) S M addCommMonoid addM distributes' moduleRM
        moduleSM commutes;
    let smul :=
      HSMul.hSMul.{u_9, (max u_5 u_9), (max u_5 u_9)} S tensor tensor
        (instHSMul.{u_9, (max u_5 u_9)} S tensor tensorAction);
    let act := smul s; :
    eq (tmul s m) (act (tmul oneS' m)) :=
  symm (tmul (mul s oneS) m) (tmul s m)
    (congr (mul s oneS) s (fun a : S => tmul a m)
      (mul_one.{u_9} S
        (MulZeroOneClass.toMulOneClass.{u_9} S
          (instMulZeroOneClassOfSemiring.{u_9} S scalarSemiring)) s))
end_theorem

explicit_instance computable
leftModule.{u_1, u_3, u_5, u_6}
    {R : Type u_1}
    {R'' : Type u_3}
    [_ as commSemiring : CommSemiring.{u_1} R]
    [_ as scalarSemiring : Semiring.{u_3} R'']
    {M : Type u_5}
    {N : Type u_6}
    [_ as addM : AddCommMonoid.{u_5} M]
    [_ as addN : AddCommMonoid.{u_6} N]
    [_ as moduleScalarM : Module.{u_3, u_5} R'' M scalarSemiring addM]
    let semiring := CommSemiring.toSemiring.{u_1} R commSemiring;
    [_ as moduleRM : Module.{u_1, u_5} R M semiring addM]
    [_ as moduleRN : Module.{u_1, u_6} R N semiring addN]
    let addMonoid := AddCommMonoid.toAddMonoid.{u_5} M addM;
    let monoid := Semiring.toMonoid.{u_3} R'' scalarSemiring;
    let addZero := AddMonoid.toAddZeroClass.{u_5} M addMonoid;
    let distrib := Module.toDistribMulAction.{u_3, u_5} R'' M scalarSemiring addM moduleScalarM;
    let distrib' := Module.toDistribMulAction.{u_1, u_5} R M semiring addM moduleRM;
    let addZeroOps := AddZeroClass.toAddZero.{u_5} M addZero;
    let zeroInst := AddZero.toZero.{u_5} M addZeroOps;
    let distribSMul := DistribMulAction.toDistribSMul.{u_3, u_5} R'' M monoid addMonoid distrib;
    let distribSMul' :=
      DistribMulAction.toDistribSMul.{u_1, u_5} R M (Semiring.toMonoid.{u_1} R semiring) addMonoid
        distrib';
    let smulZero := DistribSMul.toSMulZeroClass.{u_3, u_5} R'' M addZero distribSMul;
    let smulZero' := DistribSMul.toSMulZeroClass.{u_1, u_5} R M addZero distribSMul';
    let action := SMulZeroClass.toSMul.{u_3, u_5} R'' M zeroInst smulZero;
    let action' := SMulZeroClass.toSMul.{u_1, u_5} R M zeroInst smulZero';
    [_ as commutes : SMulCommClass.{u_1, u_3, u_5} R R'' M action' action]
    let tensor := TensorProduct.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let tensorAddCommMonoid :=
      TensorProduct.addCommMonoid.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let tensorDistrib :=
      TensorProduct.leftDistribMulAction.{u_1, u_3, u_5, u_6} R R'' commSemiring monoid M N addM
        addN distrib moduleRM moduleRN commutes; :
    Module.{u_3, (max u_6 u_5)} R'' tensor scalarSemiring tensorAddCommMonoid :=
  Module.mk.{u_3, (max u_5 u_6)} R'' tensor scalarSemiring tensorAddCommMonoid tensorDistrib
    (TensorProduct.add_smul.{u_1, u_3, u_5, u_6} R R'' commSemiring scalarSemiring M N addM addN
      moduleScalarM moduleRM moduleRN commutes)
    (TensorProduct.zero_smul.{u_1, u_3, u_5, u_6} R R'' commSemiring scalarSemiring M N addM addN
      moduleScalarM moduleRM moduleRN commutes)
end_theorem

explicit_instance computable
instModule.{u_1, u_5, u_6}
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
        (AddCommMonoid.toAddMonoid.{u_5} M addM) distrib; :
    Module.{u_1, (max u_6 u_5)} R
      (TensorProduct.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN) semiring
      (TensorProduct.addCommMonoid.{u_1, u_5, u_6}
        R commSemiring M N addM addN moduleRM moduleRN) :=
  TensorProduct.leftModule.{u_1, u_1, u_5, u_6} R R commSemiring semiring M N addM addN moduleRM
    moduleRM moduleRN
    (smulCommClass_self.{u_1, u_5} R M (CommSemiring.toCommMonoid.{u_1} R commSemiring) mulAction)
end_theorem

explicit_instance
instIsCentralScalar.{u_1, u_3, u_5, u_6}
    {R : Type u_1}
    {R'' : Type u_3}
    [_ as commSemiring : CommSemiring.{u_1} R]
    [_ as scalarSemiring : Semiring.{u_3} R'']
    {M : Type u_5}
    {N : Type u_6}
    [_ as addM : AddCommMonoid.{u_5} M]
    [_ as addN : AddCommMonoid.{u_6} N]
    [_ as moduleScalarM : Module.{u_3, u_5} R'' M scalarSemiring addM]
    let semiring := CommSemiring.toSemiring.{u_1} R commSemiring;
    [_ as moduleRM : Module.{u_1, u_5} R M semiring addM]
    [_ as moduleRN : Module.{u_1, u_6} R N semiring addN]
    let addMonoid := AddCommMonoid.toAddMonoid.{u_5} M addM;
    let monoid := Semiring.toMonoid.{u_3} R'' scalarSemiring;
    let monoid' := Semiring.toMonoid.{u_1} R semiring;
    let addZero := AddMonoid.toAddZeroClass.{u_5} M addMonoid;
    let distrib := Module.toDistribMulAction.{u_3, u_5} R'' M scalarSemiring addM moduleScalarM;
    let distrib' := Module.toDistribMulAction.{u_1, u_5} R M semiring addM moduleRM;
    let addZeroOps := AddZeroClass.toAddZero.{u_5} M addZero;
    let zeroInst := AddZero.toZero.{u_5} M addZeroOps;
    let distribSMul := DistribMulAction.toDistribSMul.{u_3, u_5} R'' M monoid addMonoid distrib;
    let distribSMul' := DistribMulAction.toDistribSMul.{u_1, u_5} R M monoid' addMonoid distrib';
    let smulZero := DistribSMul.toSMulZeroClass.{u_3, u_5} R'' M addZero distribSMul;
    let smulZero' := DistribSMul.toSMulZeroClass.{u_1, u_5} R M addZero distribSMul';
    let action := SMulZeroClass.toSMul.{u_3, u_5} R'' M zeroInst smulZero;
    let action' := SMulZeroClass.toSMul.{u_1, u_5} R M zeroInst smulZero';
    [_ as commutes : SMulCommClass.{u_1, u_3, u_5} R R'' M action' action]
    let opScalars := MulOpposite.{u_3} R'';
    [_ as moduleOppositeM :
      Module.{u_3, u_5} opScalars M (MulOpposite.instSemiring.{u_3} R'' scalarSemiring) addM]
    let distrib'' :=
      Module.toDistribMulAction.{u_3, u_5} opScalars M
        (MulOpposite.instSemiring.{u_3} R'' scalarSemiring) addM moduleOppositeM;
    let distribSMul'' :=
      DistribMulAction.toDistribSMul.{u_3, u_5} opScalars M
        (MulOpposite.instMonoid.{u_3} R'' monoid) addMonoid distrib'';
    let smulZero'' := DistribSMul.toSMulZeroClass.{u_3, u_5} opScalars M addZero distribSMul'';
    let action'' := SMulZeroClass.toSMul.{u_3, u_5} opScalars M zeroInst smulZero'';
    [_ as central : IsCentralScalar.{u_3, u_5} R'' M action action'']
    let tensor := TensorProduct.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let tensorAdd :=
      instAddTensorProduct.{u_5, u_6, u_1} R commSemiring M N addM addN moduleRM moduleRN;
    let eq := Eq.{((max u_5 u_6) + 1)} tensor;
    let trans := Eq.trans.{((max u_5 u_6) + 1)} tensor;
    let symm := Eq.symm.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let trans' := Eq.trans.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let congr := congrArg.{(u_5 + 1), (max (u_6 + 1) (u_5 + 1))} M tensor;
    let actAdd :=
      TensorProduct.smul_add.{u_1, u_3, u_5, u_6} R R'' commSemiring monoid M N addM addN distrib
        moduleRM moduleRN commutes;
    let tensorAction :=
      TensorProduct.leftHasSMul.{u_1, u_3, u_5, u_6} R R'' commSemiring monoid M N addM addN distrib
        moduleRM moduleRN commutes;
    let congrPair :=
      congrArg₂.{((max u_5 u_6) + 1), ((max u_5 u_6) + 1), ((max u_5 u_6) + 1)} tensor tensor
        tensor;
    let add :=
      HAdd.hAdd.{(max u_5 u_6), (max u_5 u_6), (max u_5 u_6)} tensor tensor tensor
        (instHAdd.{(max u_5 u_6)} tensor tensorAdd);
    let smul :=
      HSMul.hSMul.{u_3, (max u_6 u_5), (max u_5 u_6)} R'' tensor tensor
        (instHSMul.{u_3, (max u_5 u_6)} R'' tensor tensorAction);
    let smul' :=
      HSMul.hSMul.{u_3, (max u_5 u_6), (max u_5 u_6)} R'' tensor tensor
        (instHSMul.{u_3, (max u_5 u_6)} R'' tensor tensorAction);
    let smul'' := HSMul.hSMul.{u_3, u_5, u_5} R'' M M (instHSMul.{u_3, u_5} R'' M action);
    let smul''' :=
      HSMul.hSMul.{u_3, u_5, u_5} opScalars M M (instHSMul.{u_3, u_5} opScalars M action'');
    let actAdd' :=
      TensorProduct.smul_add.{u_1, u_3, u_5, u_6} R opScalars commSemiring
        (MulOpposite.instMonoid.{u_3} R'' monoid) M N addM addN distrib'' moduleRM moduleRN
        (SMulCommClass.op_right.{u_1, u_3, u_5} R R'' M action' action action'' central commutes);
    let tensorAction' :=
      TensorProduct.leftHasSMul.{u_1, u_3, u_5, u_6} R opScalars commSemiring
        (MulOpposite.instMonoid.{u_3} R'' monoid) M N addM addN distrib'' moduleRM moduleRN
        (SMulCommClass.op_right.{u_1, u_3, u_5} R R'' M action' action action'' central commutes);
    let smul'''' :=
      HSMul.hSMul.{u_3, (max u_6 u_5), (max u_5 u_6)} opScalars tensor tensor
        (instHSMul.{u_3, (max u_5 u_6)} opScalars tensor tensorAction');
    let smul''''' :=
      HSMul.hSMul.{u_3, (max u_5 u_6), (max u_5 u_6)} opScalars tensor tensor
        (instHSMul.{u_3, (max u_5 u_6)} opScalars tensor tensorAction'); :
    IsCentralScalar.{u_3, (max u_6 u_5)} R'' tensor tensorAction tensorAction' :=
  IsCentralScalar.mk.{u_3, (max u_5 u_6)} R'' tensor tensorAction tensorAction'
    (fun r : R'' =>
      fun x : tensor =>
        TensorProduct.inductionOn.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN
          (fun x' : tensor => eq (smul'''' (MulOpposite.op.{u_3} R'' r) x') (smul r x')) x
          (fun m : M =>
            fun n : N =>
              congr (smul''' (MulOpposite.op.{u_3} R'' r) m) (smul'' r m)
                (fun z : M =>
                  TensorProduct.tmul.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN
                    z n)
                (IsCentralScalar.op_smul_eq_smul.{u_3, u_5} R'' M action action'' central r m))
          (fun x' : tensor =>
            fun y : tensor =>
              fun ihx : eq (smul'''' (MulOpposite.op.{u_3} R'' r) x') (smul r x') =>
                fun ihy : eq (smul'''' (MulOpposite.op.{u_3} R'' r) y) (smul r y) =>
                  trans' (smul''''' (MulOpposite.op.{u_3} R'' r) (add x' y))
                    (add (smul''''' (MulOpposite.op.{u_3} R'' r) x')
                      (smul''''' (MulOpposite.op.{u_3} R'' r) y)) (smul r (add x' y))
                    (actAdd' (MulOpposite.op.{u_3} R'' r) x' y)
                    (trans
                      (add (smul'''' (MulOpposite.op.{u_3} R'' r) x')
                        (smul'''' (MulOpposite.op.{u_3} R'' r) y)) (add (smul r x') (smul r y))
                      (smul r (add x' y))
                      (congrPair (fun x1 : tensor => fun x2 : tensor => add x1 x2)
                        (smul'''' (MulOpposite.op.{u_3} R'' r) x') (smul r x')
                        (smul'''' (MulOpposite.op.{u_3} R'' r) y) (smul r y) ihx ihy)
                      (symm (smul' r (add x' y)) (add (smul' r x') (smul' r y)) (actAdd r x' y)))))
end_theorem

end TensorProduct
