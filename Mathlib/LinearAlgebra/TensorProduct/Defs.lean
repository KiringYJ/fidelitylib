/-
Copyright (c) 2018 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau, Mario Carneiro
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.ModuleStructure
meta import Mathlib.Lean.Elab.PriorityIndependent.ExplicitTheorems

/-!
# Tensor product of modules over commutative semirings

This file constructs the tensor product of modules over commutative semirings. Given a semiring `R`
and modules over it `M` and `N`, the standard construction of the tensor product is
`TensorProduct R M N`. It is also a module over `R`.

It comes with a canonical bilinear map
`TensorProduct.mk R M N : M →ₗ[R] N →ₗ[R] TensorProduct R M N`.

## Notation

* This file introduces the notation `M ⊗ N` and `M ⊗[R] N` for the tensor product space
  `TensorProduct R M N`.
* It introduces the notation `m ⊗ₜ n` and `m ⊗ₜ[R] n` for the tensor product of two elements,
  otherwise written as `TensorProduct.tmul R m n`.

## Tags

bilinear, tensor, tensor product
-/

@[expose] public section

namespace TensorProduct

explicit_instance
/-- `SMulCommClass R' R'₂ M` implies `SMulCommClass R' R'₂ (M ⊗[R] N)` -/
smulCommClass_left.{u_1, u_2, u_5, u_6, u_9}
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
    let monoid := Semiring.toMonoid.{u_1} R semiring;
    let addZero := AddMonoid.toAddZeroClass.{u_5} M addMonoid;
    let distrib := Module.toDistribMulAction.{u_1, u_5} R M semiring addM moduleRM;
    let addZeroOps := AddZeroClass.toAddZero.{u_5} M addZero;
    let distribSMul :=
      DistribMulAction.toDistribSMul.{u_2, u_5} R' M scalarMonoid addMonoid distribM;
    let zeroInst := AddZero.toZero.{u_5} M addZeroOps;
    let smulZero := DistribSMul.toSMulZeroClass.{u_2, u_5} R' M addZero distribSMul;
    let distribSMul' := DistribMulAction.toDistribSMul.{u_1, u_5} R M monoid addMonoid distrib;
    let smulZero' := DistribSMul.toSMulZeroClass.{u_1, u_5} R M addZero distribSMul';
    let action := SMulZeroClass.toSMul.{u_2, u_5} R' M zeroInst smulZero;
    let action' := SMulZeroClass.toSMul.{u_1, u_5} R M zeroInst smulZero';
    [_ as commutes : SMulCommClass.{u_1, u_2, u_5} R R' M action' action]
    {R'₂ : Type u_9}
    [_ as secondScalarMonoid : Monoid.{u_9} R'₂]
    [_ as secondDistribM : DistribMulAction.{u_9, u_5} R'₂ M secondScalarMonoid addMonoid]
    let distribSMul'' :=
      DistribMulAction.toDistribSMul.{u_9, u_5} R'₂ M secondScalarMonoid addMonoid secondDistribM;
    let smulZero'' := DistribSMul.toSMulZeroClass.{u_9, u_5} R'₂ M addZero distribSMul'';
    let action'' := SMulZeroClass.toSMul.{u_9, u_5} R'₂ M zeroInst smulZero'';
    [_ as secondCommutes : SMulCommClass.{u_1, u_9, u_5} R R'₂ M action' action'']
    [_ as leftCommutes : SMulCommClass.{u_2, u_9, u_5} R' R'₂ M action action'']
    let tensor := TensorProduct.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let tensorAdd :=
      instAddTensorProduct.{u_5, u_6, u_1} R commSemiring M N addM addN moduleRM moduleRN;
    let eq := Eq.{((max u_5 u_6) + 1)} tensor;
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
    let actAdd' :=
      TensorProduct.smul_add.{u_1, u_9, u_5, u_6} R R'₂ commSemiring secondScalarMonoid M N addM
        addN secondDistribM moduleRM moduleRN secondCommutes;
    let tensorAction' :=
      TensorProduct.leftHasSMul.{u_1, u_9, u_5, u_6} R R'₂ commSemiring secondScalarMonoid M N addM
        addN secondDistribM moduleRM moduleRN secondCommutes;
    let congr' := congrArg.{((max u_5 u_6) + 1), ((max u_5 u_6) + 1)} tensor tensor;
    let congrPair :=
      congrArg₂.{((max u_5 u_6) + 1), ((max u_5 u_6) + 1), ((max u_5 u_6) + 1)} tensor tensor
        tensor;
    let smul :=
      HSMul.hSMul.{u_2, (max u_5 u_6), (max u_5 u_6)} R' tensor tensor
        (instHSMul.{u_2, (max u_5 u_6)} R' tensor tensorAction);
    let smul' :=
      HSMul.hSMul.{u_2, (max u_6 u_5), (max u_5 u_6)} R' tensor tensor
        (instHSMul.{u_2, (max u_5 u_6)} R' tensor tensorAction);
    let smul'' := HSMul.hSMul.{u_2, u_5, u_5} R' M M (instHSMul.{u_2, u_5} R' M action);
    let smul''' :=
      HSMul.hSMul.{u_9, (max u_6 u_5), (max u_5 u_6)} R'₂ tensor tensor
        (instHSMul.{u_9, (max u_5 u_6)} R'₂ tensor tensorAction');
    let smul'''' :=
      HSMul.hSMul.{u_9, (max u_5 u_6), (max u_5 u_6)} R'₂ tensor tensor
        (instHSMul.{u_9, (max u_5 u_6)} R'₂ tensor tensorAction');
    let add :=
      HAdd.hAdd.{(max u_5 u_6), (max u_5 u_6), (max u_5 u_6)} tensor tensor tensor
        (instHAdd.{(max u_5 u_6)} tensor tensorAdd);
    let smul''''' := HSMul.hSMul.{u_9, u_5, u_5} R'₂ M M (instHSMul.{u_9, u_5} R'₂ M action''); :
    SMulCommClass.{u_2, u_9, (max u_6 u_5)} R' R'₂ tensor tensorAction tensorAction' :=
  SMulCommClass.mk.{u_2, u_9, (max u_5 u_6)} R' R'₂ tensor tensorAction tensorAction'
    (fun r : R' =>
      fun s : R'₂ =>
        fun x : tensor =>
          TensorProduct.inductionOn.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN
            (fun x' : tensor => eq (smul r (smul''' s x')) (smul'''' s (smul' r x'))) x
            (fun m : M =>
              fun n : N =>
                congr (smul'' r (smul''''' s m)) (smul''''' s (smul'' r m))
                  (fun z : M =>
                    TensorProduct.tmul.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM
                      moduleRN z n)
                  (SMulCommClass.smul_comm.{u_2, u_9, u_5} R' R'₂ M action action'' leftCommutes r s
                    m))
            (fun x' : tensor =>
              fun y : tensor =>
                fun ihx : eq (smul r (smul''' s x')) (smul'''' s (smul' r x')) =>
                  fun ihy : eq (smul r (smul''' s y)) (smul'''' s (smul' r y)) =>
                    trans' (smul r (smul'''' s (add x' y)))
                      (add (smul r (smul'''' s x')) (smul r (smul'''' s y)))
                      (smul'''' s (smul' r (add x' y)))
                      (trans (smul r (smul'''' s (add x' y)))
                        (smul r (add (smul'''' s x') (smul'''' s y)))
                        (add (smul r (smul'''' s x')) (smul r (smul'''' s y)))
                        (congr' (smul'''' s (add x' y)) (add (smul'''' s x') (smul'''' s y))
                          (fun x'' : tensor => smul r x'') (actAdd' s x' y))
                        (actAdd r (smul'''' s x') (smul'''' s y)))
                      (trans (add (smul r (smul''' s x')) (smul r (smul''' s y)))
                        (add (smul'''' s (smul' r x')) (smul'''' s (smul' r y)))
                        (smul'''' s (smul' r (add x' y)))
                        (congrPair (fun x1 : tensor => fun x2 : tensor => add x1 x2)
                          (smul r (smul''' s x')) (smul'''' s (smul' r x')) (smul r (smul''' s y))
                          (smul'''' s (smul' r y)) ihx ihy)
                        (symm (smul'''' s (smul r (add x' y)))
                          (add (smul'''' s (smul r x')) (smul'''' s (smul r y)))
                          (trans (smul'''' s (smul r (add x' y)))
                            (smul'''' s (add (smul r x') (smul r y)))
                            (add (smul'''' s (smul r x')) (smul'''' s (smul r y)))
                            (congr' (smul r (add x' y)) (add (smul r x') (smul r y))
                              (fun x'' : tensor => smul'''' s x'') (actAdd r x' y))
                            (actAdd' s (smul r x') (smul r y)))))))
end_theorem

explicit_instance
/-- `IsScalarTower R'₂ R' M` implies `IsScalarTower R'₂ R' (M ⊗[R] N)` -/
isScalarTower_left.{u_1, u_2, u_5, u_6, u_9}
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
    let monoid := Semiring.toMonoid.{u_1} R semiring;
    let addZero := AddMonoid.toAddZeroClass.{u_5} M addMonoid;
    let distrib := Module.toDistribMulAction.{u_1, u_5} R M semiring addM moduleRM;
    let addZeroOps := AddZeroClass.toAddZero.{u_5} M addZero;
    let distribSMul :=
      DistribMulAction.toDistribSMul.{u_2, u_5} R' M scalarMonoid addMonoid distribM;
    let zeroInst := AddZero.toZero.{u_5} M addZeroOps;
    let smulZero := DistribSMul.toSMulZeroClass.{u_2, u_5} R' M addZero distribSMul;
    let distribSMul' := DistribMulAction.toDistribSMul.{u_1, u_5} R M monoid addMonoid distrib;
    let smulZero' := DistribSMul.toSMulZeroClass.{u_1, u_5} R M addZero distribSMul';
    let action := SMulZeroClass.toSMul.{u_2, u_5} R' M zeroInst smulZero;
    let action' := SMulZeroClass.toSMul.{u_1, u_5} R M zeroInst smulZero';
    [_ as commutes : SMulCommClass.{u_1, u_2, u_5} R R' M action' action]
    {R'₂ : Type u_9}
    [_ as secondScalarMonoid : Monoid.{u_9} R'₂]
    [_ as secondDistribM : DistribMulAction.{u_9, u_5} R'₂ M secondScalarMonoid addMonoid]
    let distribSMul'' :=
      DistribMulAction.toDistribSMul.{u_9, u_5} R'₂ M secondScalarMonoid addMonoid secondDistribM;
    let smulZero'' := DistribSMul.toSMulZeroClass.{u_9, u_5} R'₂ M addZero distribSMul'';
    let action'' := SMulZeroClass.toSMul.{u_9, u_5} R'₂ M zeroInst smulZero'';
    [_ as secondCommutes : SMulCommClass.{u_1, u_9, u_5} R R'₂ M action' action'']
    [_ as scalarAction : SMul.{u_9, u_2} R'₂ R']
    [_ as tower : IsScalarTower.{u_9, u_2, u_5} R'₂ R' M scalarAction action action'']
    let tensor := TensorProduct.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let smul := HSMul.hSMul.{u_9, u_2, u_2} R'₂ R' R' (instHSMul.{u_9, u_2} R'₂ R' scalarAction);
    let tensorAdd :=
      instAddTensorProduct.{u_5, u_6, u_1} R commSemiring M N addM addN moduleRM moduleRN;
    let eq := Eq.{((max u_5 u_6) + 1)} tensor;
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
    let actAdd' :=
      TensorProduct.smul_add.{u_1, u_9, u_5, u_6} R R'₂ commSemiring secondScalarMonoid M N addM
        addN secondDistribM moduleRM moduleRN secondCommutes;
    let tensorAction' :=
      TensorProduct.leftHasSMul.{u_1, u_9, u_5, u_6} R R'₂ commSemiring secondScalarMonoid M N addM
        addN secondDistribM moduleRM moduleRN secondCommutes;
    let congr' := congrArg.{((max u_5 u_6) + 1), ((max u_5 u_6) + 1)} tensor tensor;
    let congrPair :=
      congrArg₂.{((max u_5 u_6) + 1), ((max u_5 u_6) + 1), ((max u_5 u_6) + 1)} tensor tensor
        tensor;
    let smul' :=
      HSMul.hSMul.{u_2, (max u_6 u_5), (max u_5 u_6)} R' tensor tensor
        (instHSMul.{u_2, (max u_5 u_6)} R' tensor tensorAction);
    let smul'' :=
      HSMul.hSMul.{u_2, (max u_5 u_6), (max u_5 u_6)} R' tensor tensor
        (instHSMul.{u_2, (max u_5 u_6)} R' tensor tensorAction);
    let smul''' := HSMul.hSMul.{u_2, u_5, u_5} R' M M (instHSMul.{u_2, u_5} R' M action);
    let smul'''' :=
      HSMul.hSMul.{u_9, (max u_5 u_6), (max u_5 u_6)} R'₂ tensor tensor
        (instHSMul.{u_9, (max u_5 u_6)} R'₂ tensor tensorAction');
    let add :=
      HAdd.hAdd.{(max u_5 u_6), (max u_5 u_6), (max u_5 u_6)} tensor tensor tensor
        (instHAdd.{(max u_5 u_6)} tensor tensorAdd);
    let smul''''' := HSMul.hSMul.{u_9, u_5, u_5} R'₂ M M (instHSMul.{u_9, u_5} R'₂ M action''); :
    IsScalarTower.{u_9, u_2, (max u_6 u_5)} R'₂ R' tensor scalarAction tensorAction tensorAction' :=
  IsScalarTower.mk.{u_9, u_2, (max u_5 u_6)} R'₂ R' tensor scalarAction tensorAction tensorAction'
    (fun s : R'₂ =>
      fun r : R' =>
        fun x : tensor =>
          TensorProduct.inductionOn.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN
            (fun x' : tensor => eq (smul' (smul s r) x') (smul'''' s (smul' r x'))) x
            (fun m : M =>
              fun n : N =>
                congr (smul''' (smul s r) m) (smul''''' s (smul''' r m))
                  (fun z : M =>
                    TensorProduct.tmul.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM
                      moduleRN z n)
                  (smul_assoc.{u_5, u_9, u_2} M R'₂ R' scalarAction action action'' tower s r m))
            (fun x' : tensor =>
              fun y : tensor =>
                fun ihx : eq (smul' (smul s r) x') (smul'''' s (smul' r x')) =>
                  fun ihy : eq (smul' (smul s r) y) (smul'''' s (smul' r y)) =>
                    trans' (smul'' (smul s r) (add x' y))
                      (add (smul'' (smul s r) x') (smul'' (smul s r) y))
                      (smul'''' s (smul' r (add x' y))) (actAdd (smul s r) x' y)
                      (trans (add (smul' (smul s r) x') (smul' (smul s r) y))
                        (add (smul'''' s (smul' r x')) (smul'''' s (smul' r y)))
                        (smul'''' s (smul' r (add x' y)))
                        (congrPair (fun x1 : tensor => fun x2 : tensor => add x1 x2)
                          (smul' (smul s r) x') (smul'''' s (smul' r x')) (smul' (smul s r) y)
                          (smul'''' s (smul' r y)) ihx ihy)
                        (symm (smul'''' s (smul'' r (add x' y)))
                          (add (smul'''' s (smul'' r x')) (smul'''' s (smul'' r y)))
                          (trans (smul'''' s (smul'' r (add x' y)))
                            (smul'''' s (add (smul'' r x') (smul'' r y)))
                            (add (smul'''' s (smul'' r x')) (smul'''' s (smul'' r y)))
                            (congr' (smul'' r (add x' y)) (add (smul'' r x') (smul'' r y))
                              (fun x'' : tensor => smul'''' s x'') (actAdd r x' y))
                            (actAdd' s (smul'' r x') (smul'' r y)))))))
end_theorem

explicit_instance
/-- `IsScalarTower R'₂ R' N` implies `IsScalarTower R'₂ R' (M ⊗[R] N)` -/
isScalarTower_right.{u_1, u_2, u_5, u_6, u_9}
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
    let monoid := Semiring.toMonoid.{u_1} R semiring;
    let addZero := AddMonoid.toAddZeroClass.{u_5} M addMonoid;
    let distrib := Module.toDistribMulAction.{u_1, u_5} R M semiring addM moduleRM;
    let addZeroOps := AddZeroClass.toAddZero.{u_5} M addZero;
    let distribSMul :=
      DistribMulAction.toDistribSMul.{u_2, u_5} R' M scalarMonoid addMonoid distribM;
    let zeroInst := AddZero.toZero.{u_5} M addZeroOps;
    let smulZero := DistribSMul.toSMulZeroClass.{u_2, u_5} R' M addZero distribSMul;
    let distribSMul' := DistribMulAction.toDistribSMul.{u_1, u_5} R M monoid addMonoid distrib;
    let smulZero' := DistribSMul.toSMulZeroClass.{u_1, u_5} R M addZero distribSMul';
    let action := SMulZeroClass.toSMul.{u_2, u_5} R' M zeroInst smulZero;
    let action' := SMulZeroClass.toSMul.{u_1, u_5} R M zeroInst smulZero';
    [_ as commutes : SMulCommClass.{u_1, u_2, u_5} R R' M action' action]
    {R'₂ : Type u_9}
    [_ as secondScalarMonoid : Monoid.{u_9} R'₂]
    [_ as secondDistribM : DistribMulAction.{u_9, u_5} R'₂ M secondScalarMonoid addMonoid]
    let distribSMul'' :=
      DistribMulAction.toDistribSMul.{u_9, u_5} R'₂ M secondScalarMonoid addMonoid secondDistribM;
    let smulZero'' := DistribSMul.toSMulZeroClass.{u_9, u_5} R'₂ M addZero distribSMul'';
    let action'' := SMulZeroClass.toSMul.{u_9, u_5} R'₂ M zeroInst smulZero'';
    [_ as secondCommutes : SMulCommClass.{u_1, u_9, u_5} R R'₂ M action' action'']
    [_ as scalarAction : SMul.{u_9, u_2} R'₂ R']
    let addMonoid' := AddCommMonoid.toAddMonoid.{u_6} N addN;
    [_ as secondDistribN : DistribMulAction.{u_9, u_6} R'₂ N secondScalarMonoid addMonoid']
    [_ as distribN : DistribMulAction.{u_2, u_6} R' N scalarMonoid addMonoid']
    [_ as compatible :
      TensorProduct.CompatibleSMul.{u_1, u_9, u_5, u_6} R R'₂ commSemiring secondScalarMonoid M N
        addM addN secondDistribM moduleRM moduleRN secondDistribN]
    [_ as secondCompatible :
      TensorProduct.CompatibleSMul.{u_1, u_2, u_5, u_6} R R' commSemiring scalarMonoid M N addM addN
        distribM moduleRM moduleRN distribN]
    let addZero' := AddMonoid.toAddZeroClass.{u_6} N addMonoid';
    let addZeroOps' := AddZeroClass.toAddZero.{u_6} N addZero';
    let distribSMul''' :=
      DistribMulAction.toDistribSMul.{u_2, u_6} R' N scalarMonoid addMonoid' distribN;
    let distribSMul'''' :=
      DistribMulAction.toDistribSMul.{u_9, u_6} R'₂ N secondScalarMonoid addMonoid' secondDistribN;
    let zeroInst' := AddZero.toZero.{u_6} N addZeroOps';
    let smulZero''' := DistribSMul.toSMulZeroClass.{u_2, u_6} R' N addZero' distribSMul''';
    let smulZero'''' := DistribSMul.toSMulZeroClass.{u_9, u_6} R'₂ N addZero' distribSMul'''';
    let action''' := SMulZeroClass.toSMul.{u_2, u_6} R' N zeroInst' smulZero''';
    let action'''' := SMulZeroClass.toSMul.{u_9, u_6} R'₂ N zeroInst' smulZero'''';
    [_ as tower : IsScalarTower.{u_9, u_2, u_6} R'₂ R' N scalarAction action''' action'''']
    let tensor := TensorProduct.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let smul := HSMul.hSMul.{u_9, u_2, u_2} R'₂ R' R' (instHSMul.{u_9, u_2} R'₂ R' scalarAction);
    let tmul := TensorProduct.tmul.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let tensorAdd :=
      instAddTensorProduct.{u_5, u_6, u_1} R commSemiring M N addM addN moduleRM moduleRN;
    let eq := Eq.{((max u_5 u_6) + 1)} tensor;
    let trans := Eq.trans.{((max u_5 u_6) + 1)} tensor;
    let symm := Eq.symm.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let trans' := Eq.trans.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let actAdd :=
      TensorProduct.smul_add.{u_1, u_2, u_5, u_6} R R' commSemiring scalarMonoid M N addM addN
        distribM moduleRM moduleRN commutes;
    let tensorAction :=
      TensorProduct.leftHasSMul.{u_1, u_2, u_5, u_6} R R' commSemiring scalarMonoid M N addM addN
        distribM moduleRM moduleRN commutes;
    let congr := congrArg.{(u_6 + 1), (max (u_6 + 1) (u_5 + 1))} N tensor;
    let actAdd' :=
      TensorProduct.smul_add.{u_1, u_9, u_5, u_6} R R'₂ commSemiring secondScalarMonoid M N addM
        addN secondDistribM moduleRM moduleRN secondCommutes;
    let tensorAction' :=
      TensorProduct.leftHasSMul.{u_1, u_9, u_5, u_6} R R'₂ commSemiring secondScalarMonoid M N addM
        addN secondDistribM moduleRM moduleRN secondCommutes;
    let moveScalar :=
      TensorProduct.tmul_smul.{u_1, u_2, u_5, u_6} R R' commSemiring scalarMonoid M N addM addN
        distribM moduleRM moduleRN commutes distribN secondCompatible;
    let moveScalar' :=
      TensorProduct.tmul_smul.{u_1, u_9, u_5, u_6} R R'₂ commSemiring secondScalarMonoid M N addM
        addN secondDistribM moduleRM moduleRN secondCommutes secondDistribN compatible;
    let congr' := congrArg.{((max u_5 u_6) + 1), ((max u_5 u_6) + 1)} tensor tensor;
    let congrPair :=
      congrArg₂.{((max u_5 u_6) + 1), ((max u_5 u_6) + 1), ((max u_5 u_6) + 1)} tensor tensor
        tensor;
    let smul' :=
      HSMul.hSMul.{u_2, (max u_6 u_5), (max u_5 u_6)} R' tensor tensor
        (instHSMul.{u_2, (max u_5 u_6)} R' tensor tensorAction);
    let smul'' :=
      HSMul.hSMul.{u_2, (max u_5 u_6), (max u_5 u_6)} R' tensor tensor
        (instHSMul.{u_2, (max u_5 u_6)} R' tensor tensorAction);
    let smul''' := HSMul.hSMul.{u_2, u_6, u_6} R' N N (instHSMul.{u_2, u_6} R' N action''');
    let smul'''' :=
      HSMul.hSMul.{u_9, (max u_5 u_6), (max u_5 u_6)} R'₂ tensor tensor
        (instHSMul.{u_9, (max u_5 u_6)} R'₂ tensor tensorAction');
    let add :=
      HAdd.hAdd.{(max u_5 u_6), (max u_5 u_6), (max u_5 u_6)} tensor tensor tensor
        (instHAdd.{(max u_5 u_6)} tensor tensorAdd);
    let smul''''' := HSMul.hSMul.{u_9, u_6, u_6} R'₂ N N (instHSMul.{u_9, u_6} R'₂ N action''''); :
    IsScalarTower.{u_9, u_2, (max u_6 u_5)} R'₂ R' tensor scalarAction tensorAction tensorAction' :=
  IsScalarTower.mk.{u_9, u_2, (max u_5 u_6)} R'₂ R' tensor scalarAction tensorAction tensorAction'
    (fun s : R'₂ =>
      fun r : R' =>
        fun x : tensor =>
          TensorProduct.inductionOn.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN
            (fun x' : tensor => eq (smul' (smul s r) x') (smul'''' s (smul' r x'))) x
            (fun m : M =>
              fun n : N =>
                trans' (smul'' (smul s r) (tmul m n)) (tmul m (smul''' (smul s r) n))
                  (smul'''' s (smul' r (tmul m n)))
                  (symm (tmul m (smul''' (smul s r) n)) (smul'' (smul s r) (tmul m n))
                    (moveScalar (smul s r) m n))
                  (trans' (tmul m (smul''' (smul s r) n)) (tmul m (smul''''' s (smul''' r n)))
                    (smul'''' s (smul' r (tmul m n)))
                    (congr (smul''' (smul s r) n) (smul''''' s (smul''' r n))
                      (fun z : N => tmul m z)
                      (smul_assoc.{u_6, u_9, u_2} N R'₂ R' scalarAction action''' action'''' tower s
                        r n))
                    (trans' (tmul m (smul''''' s (smul''' r n))) (smul'''' s (tmul m (smul''' r n)))
                      (smul'''' s (smul' r (tmul m n))) (moveScalar' s m (smul''' r n))
                      (congr' (tmul m (smul''' r n)) (smul' r (tmul m n))
                        (fun x' : tensor => smul'''' s x') (moveScalar r m n)))))
            (fun x' : tensor =>
              fun y : tensor =>
                fun ihx : eq (smul' (smul s r) x') (smul'''' s (smul' r x')) =>
                  fun ihy : eq (smul' (smul s r) y) (smul'''' s (smul' r y)) =>
                    trans' (smul'' (smul s r) (add x' y))
                      (add (smul'' (smul s r) x') (smul'' (smul s r) y))
                      (smul'''' s (smul' r (add x' y))) (actAdd (smul s r) x' y)
                      (trans (add (smul' (smul s r) x') (smul' (smul s r) y))
                        (add (smul'''' s (smul' r x')) (smul'''' s (smul' r y)))
                        (smul'''' s (smul' r (add x' y)))
                        (congrPair (fun x1 : tensor => fun x2 : tensor => add x1 x2)
                          (smul' (smul s r) x') (smul'''' s (smul' r x')) (smul' (smul s r) y)
                          (smul'''' s (smul' r y)) ihx ihy)
                        (symm (smul'''' s (smul'' r (add x' y)))
                          (add (smul'''' s (smul'' r x')) (smul'''' s (smul'' r y)))
                          (trans (smul'''' s (smul'' r (add x' y)))
                            (smul'''' s (add (smul'' r x') (smul'' r y)))
                            (add (smul'''' s (smul'' r x')) (smul'''' s (smul'' r y)))
                            (congr' (smul'' r (add x' y)) (add (smul'' r x') (smul'' r y))
                              (fun x'' : tensor => smul'''' s x'') (actAdd r x' y))
                            (actAdd' s (smul'' r x') (smul'' r y)))))))
end_theorem

explicit_instance
/-- A short-cut instance for the common case, where the requirements for the `compatible_smul`
instances are sufficient. -/
isScalarTower.{u_1, u_2, u_5, u_6}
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
    let monoid := Semiring.toMonoid.{u_1} R semiring;
    let addZero := AddMonoid.toAddZeroClass.{u_5} M addMonoid;
    let distrib := Module.toDistribMulAction.{u_1, u_5} R M semiring addM moduleRM;
    let addZeroOps := AddZeroClass.toAddZero.{u_5} M addZero;
    let distribSMul :=
      DistribMulAction.toDistribSMul.{u_2, u_5} R' M scalarMonoid addMonoid distribM;
    let zeroInst := AddZero.toZero.{u_5} M addZeroOps;
    let smulZero := DistribSMul.toSMulZeroClass.{u_2, u_5} R' M addZero distribSMul;
    let distribSMul' := DistribMulAction.toDistribSMul.{u_1, u_5} R M monoid addMonoid distrib;
    let smulZero' := DistribSMul.toSMulZeroClass.{u_1, u_5} R M addZero distribSMul';
    let action := SMulZeroClass.toSMul.{u_2, u_5} R' M zeroInst smulZero;
    let action' := SMulZeroClass.toSMul.{u_1, u_5} R M zeroInst smulZero';
    [_ as commutes : SMulCommClass.{u_1, u_2, u_5} R R' M action' action]
    [_ as scalarAction : SMul.{u_2, u_1} R' R]
    [_ as tower : IsScalarTower.{u_2, u_1, u_5} R' R M scalarAction action' action]
    let tensorAction :=
      TensorProduct.leftHasSMul.{u_1, u_2, u_5, u_6} R R' commSemiring scalarMonoid M N addM addN
        distribM moduleRM moduleRN commutes;
    let mulAction :=
      DistribMulAction.toMulAction.{u_1, u_5} R M
        (CommMonoid.toMonoid.{u_1} R (CommSemiring.toCommMonoid.{u_1} R commSemiring)) addMonoid
        distrib; :
    IsScalarTower.{u_2, u_1, (max u_6 u_5)} R' R
      (TensorProduct.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN) scalarAction
      (TensorProduct.instSMul.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN)
      tensorAction :=
  TensorProduct.isScalarTower_left.{u_1, u_1, u_5, u_6, u_2} R R commSemiring monoid M N addM addN
    distrib moduleRM moduleRN
    (smulCommClass_self.{u_1, u_5} R M (CommSemiring.toCommMonoid.{u_1} R commSemiring) mulAction)
    R' scalarMonoid distribM commutes scalarAction tower
end_theorem

explicit_def computable
/-- The canonical bilinear map `M → N → M ⊗[R] N`. -/
@[expose]
mk.{u_1, u_5, u_6}
    (R : Type u_1)
    [_ as commSemiring : CommSemiring.{u_1} R]
    (M : Type u_5)
    (N : Type u_6)
    [_ as addM : AddCommMonoid.{u_5} M]
    [_ as addN : AddCommMonoid.{u_6} N]
    let semiring := CommSemiring.toSemiring.{u_1} R commSemiring;
    [_ as moduleRM : Module.{u_1, u_5} R M semiring addM]
    [_ as moduleRN : Module.{u_1, u_6} R N semiring addN]
    let addMonoid := AddCommMonoid.toAddMonoid.{u_5} M addM;
    let monoid := Semiring.toMonoid.{u_1} R semiring;
    let addZero := AddMonoid.toAddZeroClass.{u_5} M addMonoid;
    let tensor := TensorProduct.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let tmul := TensorProduct.tmul.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let tensorModule :=
      TensorProduct.instModule.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let tensorAddCommMonoid :=
      TensorProduct.addCommMonoid.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let distrib := Module.toDistribMulAction.{u_1, u_5} R M semiring addM moduleRM;
    let distrib' := Module.toDistribMulAction.{u_1, u_6} R N semiring addN moduleRN;
    let idRing := RingHom.id.{u_1} R (Semiring.toNonAssocSemiring.{u_1} R semiring);
    let addZeroOps := AddZeroClass.toAddZero.{u_5} M addZero;
    let zeroInst := AddZero.toZero.{u_5} M addZeroOps;
    let mulAction := DistribMulAction.toMulAction.{u_1, u_5} R M monoid addMonoid distrib;
    let mulAction' :=
      DistribMulAction.toMulAction.{u_1, u_6} R N monoid (AddCommMonoid.toAddMonoid.{u_6} N addN)
        distrib';
    let distribSMul := DistribMulAction.toDistribSMul.{u_1, u_5} R M monoid addMonoid distrib;
    let mulAction'' :=
      DistribMulAction.toMulAction.{u_1, u_5} R M
        (CommMonoid.toMonoid.{u_1} R (CommSemiring.toCommMonoid.{u_1} R commSemiring)) addMonoid
        distrib;
    let linear :=
      LinearMap.{u_1, u_1, u_6, (max u_6 u_5)} R R semiring semiring idRing N tensor addN;
    let smulZero := DistribSMul.toSMulZeroClass.{u_1, u_5} R M addZero distribSMul;
    let linear' := linear tensorAddCommMonoid;
    let linear'' := linear' moduleRN;
    let linear''' := linear'' tensorModule;
    let action := SMulZeroClass.toSMul.{u_1, u_5} R M zeroInst smulZero;
    let smul := HSMul.hSMul.{u_1, u_5, u_5} R M M (instHSMul.{u_1, u_5} R M action);
    let linear'''' :=
      LinearMap.{u_1, u_1, u_5, (max u_6 u_5)} R R semiring semiring idRing M linear''' addM;
    let linear''''' :=
      linear''''
        (LinearMap.addCommMonoid.{u_1, u_1, u_6, (max u_5 u_6)} R R N tensor semiring semiring addN
          tensorAddCommMonoid moduleRN tensorModule idRing);
    let linear'''''' := linear''''' moduleRM;
    let moveScalar :=
      TensorProduct.tmul_smul.{u_1, u_1, u_5, u_6} R R commSemiring monoid M N addM addN distrib
        moduleRM moduleRN
        (smulCommClass_self.{u_1, u_5} R M (CommSemiring.toCommMonoid.{u_1} R commSemiring)
          mulAction'') distrib'
        (TensorProduct.CompatibleSMul.isScalarTower.{u_1, u_1, u_5, u_6} R R commSemiring monoid M N
          addM addN distrib moduleRM moduleRN
          (instSMulOfMul.{u_1} R (Distrib.toMul.{u_1} R (instDistribOfSemiring.{u_1} R semiring)))
          (IsScalarTower.left.{u_1, u_5} R M monoid mulAction) distrib'
          (IsScalarTower.left.{u_1, u_6} R N monoid mulAction'));
    let linear''''''' :=
      linear''''''
        (LinearMap.module.{u_1, u_1, u_1, u_6, (max u_5 u_6)} R R R N tensor semiring semiring addN
          tensorAddCommMonoid moduleRN tensorModule idRing semiring tensorModule
          (TensorProduct.smulCommClass_left.{u_1, u_1, u_5, u_6, u_1} R R commSemiring monoid M N
            addM addN distrib moduleRM moduleRN
            (smulCommClass_self.{u_1, u_5} R M (CommSemiring.toCommMonoid.{u_1} R commSemiring)
              mulAction'') R monoid distrib
            (smulCommClass_self.{u_1, u_5} R M (CommSemiring.toCommMonoid.{u_1} R commSemiring)
              mulAction'')
            (smulCommClass_self.{u_1, u_5} R M (CommSemiring.toCommMonoid.{u_1} R commSemiring)
              mulAction''))); :
    linear''''''' :=
  LinearMap.mk₂.{u_1, u_5, u_6, (max u_5 u_6)} R commSemiring M N tensor addM addN
    tensorAddCommMonoid moduleRM moduleRN tensorModule (fun x1 : M => fun x2 : N => tmul x1 x2)
    (TensorProduct.add_tmul.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN)
    (fun x : R =>
      fun x' : M => fun x'' : N => rfl.{(max (u_5 + 1) (u_6 + 1))} tensor (tmul (smul x x') x''))
    (TensorProduct.tmul_add.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN)
    moveScalar
end_def

explicit_theorem @[simp]
mk_apply.{u_1, u_5, u_6} {R : Type u_1}
    [_ as base : CommSemiring.{u_1} R]
    {M : Type u_5} {N : Type u_6}
    [_ as leftAdd : AddCommMonoid.{u_5} M]
    [_ as rightAdd : AddCommMonoid.{u_6} N]
    let semiring := CommSemiring.toSemiring.{u_1} R base;
    [_ as leftModule : Module.{u_1, u_5} R M semiring leftAdd]
    [_ as rightModule : Module.{u_1, u_6} R N semiring rightAdd]
    (m : M) (n : N)
    let commMonoid := CommSemiring.toCommMonoid.{u_1} R base;
    let addMonoid := AddCommMonoid.toAddMonoid.{u_5} M leftAdd;
    let monoid := Semiring.toMonoid.{u_1} R semiring;
    let monoid' := CommMonoid.toMonoid.{u_1} R commMonoid;
    let tensor := TensorProduct.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule;
    let mk₂ := TensorProduct.mk.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule;
    let nonAssocSemiring := Semiring.toNonAssocSemiring.{u_1} R semiring;
    let tensorModule :=
      TensorProduct.instModule.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule;
    let tensorAddCommMonoid :=
      TensorProduct.addCommMonoid.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule
        rightModule;
    let distribAction := Module.toDistribMulAction.{u_1, u_5} R M semiring leftAdd leftModule;
    let identity := RingHom.id.{u_1} R nonAssocSemiring;
    let eq := Eq.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let action := DistribMulAction.toMulAction.{u_1, u_5} R M monoid' addMonoid distribAction;
    let linearMap :=
      LinearMap.{u_1, u_1, u_6, (max u_6 u_5)} R R semiring semiring identity N tensor rightAdd
        tensorAddCommMonoid rightModule tensorModule;
    let linearLike :=
      LinearMap.instFunLike.{u_1, u_1, u_6, (max u_5 u_6)} R R N tensor semiring semiring rightAdd
        tensorAddCommMonoid rightModule tensorModule identity;
    let linearAddCommMonoid :=
      LinearMap.addCommMonoid.{u_1, u_1, u_6, (max u_5 u_6)} R R N tensor semiring semiring rightAdd
        tensorAddCommMonoid rightModule tensorModule identity;
    let tensorComm :=
      TensorProduct.smulCommClass_left.{u_1, u_1, u_5, u_6, u_1} R R base monoid M N leftAdd
        rightAdd
        distribAction leftModule rightModule (smulCommClass_self.{u_1, u_5} R M commMonoid action) R
        monoid distribAction (smulCommClass_self.{u_1, u_5} R M commMonoid action)
        (smulCommClass_self.{u_1, u_5} R M commMonoid action);
    let linearModule :=
      LinearMap.module.{u_1, u_1, u_1, u_6, (max u_5 u_6)} R R R N tensor semiring semiring rightAdd
        tensorAddCommMonoid rightModule tensorModule identity semiring tensorModule tensorComm;
    let linearMap' :=
      LinearMap.{u_1, u_1, u_5, (max u_6 u_5)} R R semiring semiring identity M linearMap leftAdd
        linearAddCommMonoid leftModule linearModule;
    let linearLike' :=
      LinearMap.instFunLike.{u_1, u_1, u_5, (max u_5 u_6)} R R M linearMap semiring semiring leftAdd
        linearAddCommMonoid leftModule linearModule identity;
    let apply :=
      DFunLike.coe.{(max (u_5 + 1) (u_6 + 1)), (u_5 + 1), (max (u_5 + 1) (u_6 + 1))} linearMap' M
        (fun _x : M => linearMap) linearLike' mk₂;
    let apply' :=
      DFunLike.coe.{(max (u_5 + 1) (u_6 + 1)), (u_6 + 1), (max (u_5 + 1) (u_6 + 1))} linearMap N
        (fun _x : N => tensor) linearLike (apply m); :
    eq (apply' n) (TensorProduct.tmul.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule
      rightModule m n) :=
  rfl.{(max (u_5 + 1) (u_6 + 1))} tensor (apply' n)
end_theorem

explicit_theorem
ite_tmul.{u_1, u_5, u_6} {R : Type u_1}
    [_ as base : CommSemiring.{u_1} R]
    {M : Type u_5} {N : Type u_6}
    [_ as leftAdd : AddCommMonoid.{u_5} M]
    [_ as rightAdd : AddCommMonoid.{u_6} N]
    let semiring := CommSemiring.toSemiring.{u_1} R base;
    [_ as leftModule : Module.{u_1, u_5} R M semiring leftAdd]
    [_ as rightModule : Module.{u_1, u_6} R N semiring rightAdd]
    (x₁ : M) (x₂ : N)
    (P : Prop)
    [_ as decision : Decidable P]
    let conditional := ite.{(u_5 + 1)} M P decision;
    let addMonoid := AddCommMonoid.toAddMonoid.{u_5} M leftAdd;
    let tensor := TensorProduct.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule;
    let addZeroClass := AddMonoid.toAddZeroClass.{u_5} M addMonoid;
    let tmul := TensorProduct.tmul.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule
      rightModule;
    let eq := Eq.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let addZero := AddZeroClass.toAddZero.{u_5} M addZeroClass;
    let conditional' := ite.{(max (u_6 + 1) (u_5 + 1))} tensor P decision;
    let leftZero := OfNat.ofNat.{u_5} M 0 (Zero.toOfNat0.{u_5} M (AddZero.toZero.{u_5} M addZero));
    let tensorZero :=
      OfNat.ofNat.{(max u_5 u_6)} tensor 0
        (Zero.toOfNat0.{(max u_5 u_6)} tensor
          (instZeroTensorProduct.{u_5, u_6, u_1} R base M N leftAdd rightAdd leftModule
            rightModule)); :
    eq (tmul (conditional x₁ leftZero) x₂) (conditional' (tmul x₁ x₂) tensorZero) :=
  Eq.trans.{(max (u_5 + 1) (u_6 + 1))} tensor (tmul (conditional x₁ leftZero) x₂)
    (conditional' (tmul x₁ x₂) (tmul leftZero x₂)) (conditional' (tmul x₁ x₂) tensorZero)
    (apply_ite.{(u_5 + 1), (max (u_6 + 1) (u_5 + 1))} M tensor (fun x : M => tmul x x₂) P decision
      x₁ leftZero)
    (congrArg.{(max (u_5 + 1) (u_6 + 1)), (max (u_6 + 1) (u_5 + 1))} tensor tensor (tmul leftZero
      x₂)
      tensorZero (fun t : tensor => conditional' (tmul x₁ x₂) t)
      (TensorProduct.zero_tmul.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule
        x₂))
end_theorem

explicit_theorem
tmul_ite.{u_1, u_5, u_6} {R : Type u_1}
    [_ as base : CommSemiring.{u_1} R]
    {M : Type u_5} {N : Type u_6}
    [_ as leftAdd : AddCommMonoid.{u_5} M]
    [_ as rightAdd : AddCommMonoid.{u_6} N]
    let semiring := CommSemiring.toSemiring.{u_1} R base;
    [_ as leftModule : Module.{u_1, u_5} R M semiring leftAdd]
    [_ as rightModule : Module.{u_1, u_6} R N semiring rightAdd]
    (x₁ : M) (x₂ : N)
    (P : Prop)
    [_ as decision : Decidable P]
    let conditional := ite.{(u_6 + 1)} N P decision;
    let addMonoid := AddCommMonoid.toAddMonoid.{u_6} N rightAdd;
    let tensor := TensorProduct.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule;
    let tmul := TensorProduct.tmul.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule
      rightModule;
    let addZeroClass := AddMonoid.toAddZeroClass.{u_6} N addMonoid;
    let eq := Eq.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let addZero := AddZeroClass.toAddZero.{u_6} N addZeroClass;
    let conditional' := ite.{(max (u_6 + 1) (u_5 + 1))} tensor P decision;
    let rightZero := OfNat.ofNat.{u_6} N 0 (Zero.toOfNat0.{u_6} N (AddZero.toZero.{u_6} N addZero));
    let tensorZero :=
      OfNat.ofNat.{(max u_5 u_6)} tensor 0
        (Zero.toOfNat0.{(max u_5 u_6)} tensor
          (instZeroTensorProduct.{u_5, u_6, u_1} R base M N leftAdd rightAdd leftModule
            rightModule)); :
    eq (tmul x₁ (conditional x₂ rightZero)) (conditional' (tmul x₁ x₂) tensorZero) :=
  Eq.trans.{(max (u_5 + 1) (u_6 + 1))} tensor (tmul x₁ (conditional x₂ rightZero))
    (conditional' (tmul x₁ x₂) (tmul x₁ rightZero)) (conditional' (tmul x₁ x₂) tensorZero)
    (apply_ite.{(u_6 + 1), (max (u_6 + 1) (u_5 + 1))} N tensor (fun x : N => tmul x₁ x) P decision
      x₂ rightZero)
    (congrArg.{(max (u_5 + 1) (u_6 + 1)), (max (u_6 + 1) (u_5 + 1))} tensor tensor (tmul x₁
      rightZero)
      tensorZero (fun t : tensor => conditional' (tmul x₁ x₂) t)
      (TensorProduct.tmul_zero.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule
        x₁))
end_theorem

explicit_theorem
tmul_single.{u_1, u_6, u_9, u_10} {R : Type u_1}
    [_ as base : CommSemiring.{u_1} R]
    {N : Type u_6}
    [_ as rightAdd : AddCommMonoid.{u_6} N]
    let semiring := CommSemiring.toSemiring.{u_1} R base;
    [_ as rightModule : Module.{u_1, u_6} R N semiring rightAdd]
    {ι : Type u_9} [_ as decideEq : DecidableEq.{(u_9 + 1)} ι]
    {M : ι → Type u_10}
    [_ as fiberAdd : ∀ i : ι, AddCommMonoid.{u_10} (M i)]
    [_ as fiberModule : ∀ i : ι, Module.{u_1, u_10} R (M i) semiring (fiberAdd i)]
    (i : ι) (x : N) (m : M i) (j : ι)
    let fibers := fun k : ι =>
      TensorProduct.{u_1, u_6, u_10} R base N (M k) rightAdd (fiberAdd k)
        rightModule (fiberModule k);
    let fiberZero := fun k : ι =>
      AddZero.toZero.{u_10} (M k)
        (AddZeroClass.toAddZero.{u_10} (M k)
          (AddMonoid.toAddZeroClass.{u_10} (M k)
            (AddCommMonoid.toAddMonoid.{u_10} (M k) (fiberAdd k))));
    let tensorZero := fun k : ι =>
      instZeroTensorProduct.{u_6, u_10, u_1} R base N (M k) rightAdd (fiberAdd k)
        rightModule (fiberModule k);
    let single := Pi.single.{u_9, u_10} ι M fiberZero decideEq i;
    let singleTensor := Pi.single.{u_9, (max u_10 u_6)} ι fibers tensorZero decideEq i;
    let tensorAtJ :=
      TensorProduct.{u_1, u_6, u_10} R base N (M j) rightAdd (fiberAdd j)
        rightModule (fiberModule j);
    let tmulAtI := TensorProduct.tmul.{u_1, u_6, u_10} R base N (M i) rightAdd (fiberAdd i)
      rightModule (fiberModule i) x;
    let tmulAtJ := TensorProduct.tmul.{u_1, u_6, u_10} R base N (M j) rightAdd (fiberAdd j)
      rightModule (fiberModule j) x; :
    Eq.{(max (u_10 + 1) (u_6 + 1))} tensorAtJ (tmulAtJ (single m j))
      (singleTensor (tmulAtI m) j) :=
  Pi.apply_single.{u_9, u_10, (max u_10 u_6)} ι M fibers fiberZero tensorZero decideEq
    (fun k : ι => TensorProduct.tmul.{u_1, u_6, u_10} R base N (M k) rightAdd (fiberAdd k)
      rightModule (fiberModule k) x)
    (fun k : ι => TensorProduct.tmul_zero.{u_1, u_6, u_10} R base N (M k) rightAdd (fiberAdd k)
      rightModule (fiberModule k) x)
    i m j
end_theorem

explicit_theorem
single_tmul.{u_1, u_6, u_9, u_10} {R : Type u_1}
    [_ as base : CommSemiring.{u_1} R]
    {N : Type u_6}
    [_ as rightAdd : AddCommMonoid.{u_6} N]
    let semiring := CommSemiring.toSemiring.{u_1} R base;
    [_ as rightModule : Module.{u_1, u_6} R N semiring rightAdd]
    {ι : Type u_9} [_ as decideEq : DecidableEq.{(u_9 + 1)} ι]
    {M : ι → Type u_10}
    [_ as fiberAdd : ∀ i : ι, AddCommMonoid.{u_10} (M i)]
    [_ as fiberModule : ∀ i : ι, Module.{u_1, u_10} R (M i) semiring (fiberAdd i)]
    (i : ι) (x : N) (m : M i) (j : ι)
    let fibers := fun k : ι =>
      TensorProduct.{u_1, u_10, u_6} R base (M k) N (fiberAdd k) rightAdd
        (fiberModule k) rightModule;
    let fiberZero := fun k : ι =>
      AddZero.toZero.{u_10} (M k)
        (AddZeroClass.toAddZero.{u_10} (M k)
          (AddMonoid.toAddZeroClass.{u_10} (M k)
            (AddCommMonoid.toAddMonoid.{u_10} (M k) (fiberAdd k))));
    let tensorZero := fun k : ι =>
      instZeroTensorProduct.{u_10, u_6, u_1} R base (M k) N (fiberAdd k) rightAdd
        (fiberModule k) rightModule;
    let single := Pi.single.{u_9, u_10} ι M fiberZero decideEq i;
    let singleTensor := Pi.single.{u_9, (max u_10 u_6)} ι fibers tensorZero decideEq i;
    let tensorAtJ :=
      TensorProduct.{u_1, u_10, u_6} R base (M j) N (fiberAdd j) rightAdd
        (fiberModule j) rightModule;
    let tmulAtI := TensorProduct.tmul.{u_1, u_10, u_6} R base (M i) N (fiberAdd i) rightAdd
      (fiberModule i) rightModule;
    let tmulAtJ := TensorProduct.tmul.{u_1, u_10, u_6} R base (M j) N (fiberAdd j) rightAdd
      (fiberModule j) rightModule; :
    Eq.{(max (u_10 + 1) (u_6 + 1))} tensorAtJ (tmulAtJ (single m j) x)
      (singleTensor (tmulAtI m x) j) :=
  Pi.apply_single.{u_9, u_10, (max u_6 u_10)} ι M fibers fiberZero tensorZero decideEq
    (fun k : ι => fun a : M k => TensorProduct.tmul.{u_1, u_10, u_6} R base (M k) N
      (fiberAdd k) rightAdd (fiberModule k) rightModule a x)
    (fun k : ι => TensorProduct.zero_tmul.{u_1, u_10, u_6} R base (M k) N (fiberAdd k) rightAdd
      (fiberModule k) rightModule x)
    i m j
end_theorem

explicit_theorem
sum_tmul.{u_1, u_5, u_6, u_9} {R : Type u_1}
    [_ as base : CommSemiring.{u_1} R]
    {M : Type u_5} {N : Type u_6}
    [_ as leftAdd : AddCommMonoid.{u_5} M] [_ as rightAdd : AddCommMonoid.{u_6} N]
    let semiring := CommSemiring.toSemiring.{u_1} R base;
    [_ as leftModule : Module.{u_1, u_5} R M semiring leftAdd]
    [_ as rightModule : Module.{u_1, u_6} R N semiring rightAdd]
    {α : Type u_9} (s : Finset.{u_9} α) (m : α → M) (n : N)
    let tensor := TensorProduct.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule;
    let tmul :=
      TensorProduct.tmul.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule;
    let tensorAdd :=
      TensorProduct.addCommMonoid.{u_1, u_5, u_6} R base M N leftAdd rightAdd
        leftModule rightModule;
    let leftAddZero := AddZeroClass.toAddZero.{u_5} M
      (AddMonoid.toAddZeroClass.{u_5} M (AddCommMonoid.toAddMonoid.{u_5} M leftAdd));
    let tensorAddZero := AddZeroClass.toAddZero.{(max u_5 u_6)} tensor
      (instAddZeroClassTensorProduct.{u_5, u_6, u_1} R base M N leftAdd rightAdd
        leftModule rightModule);
    let hom := AddMonoidHom.{u_5, (max u_6 u_5)} M tensor leftAddZero tensorAddZero;
    let homLike := AddMonoidHom.instFunLike.{u_5, (max u_5 u_6)} M tensor leftAddZero tensorAddZero;
    let sum := Finset.sum.{u_9, (max u_6 u_5)} α tensor tensorAdd; :
    Eq.{(max (u_5 + 1) (u_6 + 1))} tensor
      (tmul (Finset.sum.{u_9, u_5} α M leftAdd s (fun a : α => m a)) n)
      (sum s (fun a : α => tmul (m a) n)) :=
  map_sum.{u_9, u_5, (max u_5 u_6), (max u_5 u_6)} α M tensor leftAdd tensorAdd hom homLike
    (AddMonoidHom.instAddMonoidHomClass.{u_5, (max u_5 u_6)} M tensor leftAddZero tensorAddZero)
    (AddMonoidHom.mk.{u_5, (max u_5 u_6)} M tensor leftAddZero tensorAddZero
      (ZeroHom.mk.{u_5, (max u_5 u_6)} M tensor (AddZero.toZero.{u_5} M leftAddZero)
        (AddZero.toZero.{(max u_5 u_6)} tensor tensorAddZero) (fun a : M => tmul a n)
        (TensorProduct.zero_tmul.{u_1, u_5, u_6} R base M N leftAdd rightAdd
          leftModule rightModule n))
      (fun a : M => fun b : M =>
        TensorProduct.add_tmul.{u_1, u_5, u_6} R base M N leftAdd rightAdd
          leftModule rightModule a b n))
    m s
end_theorem

explicit_theorem
tmul_sum.{u_1, u_5, u_6, u_9} {R : Type u_1}
    [_ as base : CommSemiring.{u_1} R]
    {M : Type u_5} {N : Type u_6}
    [_ as leftAdd : AddCommMonoid.{u_5} M] [_ as rightAdd : AddCommMonoid.{u_6} N]
    let semiring := CommSemiring.toSemiring.{u_1} R base;
    [_ as leftModule : Module.{u_1, u_5} R M semiring leftAdd]
    [_ as rightModule : Module.{u_1, u_6} R N semiring rightAdd]
    (m : M) {α : Type u_9} (s : Finset.{u_9} α) (n : α → N)
    let tensor := TensorProduct.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule;
    let tmul :=
      TensorProduct.tmul.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule;
    let tensorAdd :=
      TensorProduct.addCommMonoid.{u_1, u_5, u_6} R base M N leftAdd rightAdd
        leftModule rightModule;
    let rightAddZero := AddZeroClass.toAddZero.{u_6} N
      (AddMonoid.toAddZeroClass.{u_6} N (AddCommMonoid.toAddMonoid.{u_6} N rightAdd));
    let tensorAddZero := AddZeroClass.toAddZero.{(max u_5 u_6)} tensor
      (instAddZeroClassTensorProduct.{u_5, u_6, u_1} R base M N leftAdd rightAdd
        leftModule rightModule);
    let hom := AddMonoidHom.{u_6, (max u_6 u_5)} N tensor rightAddZero tensorAddZero;
    let homLike :=
      AddMonoidHom.instFunLike.{u_6, (max u_5 u_6)} N tensor rightAddZero tensorAddZero;
    let sum := Finset.sum.{u_9, (max u_6 u_5)} α tensor tensorAdd; :
    Eq.{(max (u_5 + 1) (u_6 + 1))} tensor
      (tmul m (Finset.sum.{u_9, u_6} α N rightAdd s (fun a : α => n a)))
      (sum s (fun a : α => tmul m (n a))) :=
  map_sum.{u_9, u_6, (max u_5 u_6), (max u_5 u_6)} α N tensor rightAdd tensorAdd hom homLike
    (AddMonoidHom.instAddMonoidHomClass.{u_6, (max u_5 u_6)} N tensor rightAddZero tensorAddZero)
    (AddMonoidHom.mk.{u_6, (max u_5 u_6)} N tensor rightAddZero tensorAddZero
      (ZeroHom.mk.{u_6, (max u_5 u_6)} N tensor (AddZero.toZero.{u_6} N rightAddZero)
        (AddZero.toZero.{(max u_5 u_6)} tensor tensorAddZero) (tmul m)
        (TensorProduct.tmul_zero.{u_1, u_5, u_6} R base M N leftAdd rightAdd
          leftModule rightModule m))
      (TensorProduct.tmul_add.{u_1, u_5, u_6} R base M N leftAdd rightAdd
        leftModule rightModule m))
    n s
end_theorem

explicit_theorem
/-- The simple (aka pure) elements span the tensor product. -/
span_tmul_eq_top.{u_1, u_5, u_6} (R : Type u_1)
    [_ as base : CommSemiring.{u_1} R]
    (M : Type u_5) (N : Type u_6)
    [_ as leftAdd : AddCommMonoid.{u_5} M] [_ as rightAdd : AddCommMonoid.{u_6} N]
    let semiring := CommSemiring.toSemiring.{u_1} R base;
    [_ as leftModule : Module.{u_1, u_5} R M semiring leftAdd]
    [_ as rightModule : Module.{u_1, u_6} R N semiring rightAdd]
    let tensor := TensorProduct.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule;
    let tmul :=
      TensorProduct.tmul.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule;
    let tensorAdd :=
      TensorProduct.addCommMonoid.{u_1, u_5, u_6} R base M N leftAdd rightAdd
        leftModule rightModule;
    let tensorModule :=
      TensorProduct.instModule.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule;
    let submodules := Submodule.{u_1, (max u_5 u_6)} R tensor semiring tensorAdd tensorModule;
    let submoduleLike :=
      Submodule.setLike.{u_1, (max u_5 u_6)} R tensor semiring tensorAdd tensorModule;
    let top := Top.top.{(max u_5 u_6)} submodules
      (Submodule.instTop.{u_1, (max u_5 u_6)} R tensor semiring tensorAdd tensorModule);
    let eq := Eq.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let pureTensors := Set.ofPred.{(max u_5 u_6)} tensor
      (fun t : tensor => Exists.{(u_5 + 1)} M
        (fun m : M => Exists.{(u_6 + 1)} N (fun n : N => eq (tmul m n) t)));
    let span := Submodule.span.{u_1, (max u_5 u_6)} R tensor semiring tensorAdd
      tensorModule pureTensors;
    let inSpan := Membership.mem.{(max u_5 u_6), (max u_5 u_6)} tensor submodules
      (SetLike.instMembership.{(max u_5 u_6), (max u_5 u_6)} submodules tensor submoduleLike) span;
    let spanIsTop := Eq.{(max (u_5 + 1) (u_6 + 1))} submodules span top; :
    spanIsTop :=
  Iff.mpr spanIsTop (∀ t : tensor, inSpan t)
    (Submodule.eq_top_iff'.{u_1, (max u_5 u_6)} R tensor semiring tensorAdd tensorModule span)
    (fun t : tensor =>
      TensorProduct.inductionOn.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule
        inSpan t
        (fun m : M => fun n : N =>
          Submodule.subset_span.{u_1, (max u_5 u_6)} R tensor semiring tensorAdd tensorModule
            pureTensors (tmul m n)
            (Exists.intro.{(u_5 + 1)} M
              (fun a : M => Exists.{(u_6 + 1)} N (fun b : N => eq (tmul a b) (tmul m n))) m
              (Exists.intro.{(u_6 + 1)} N (fun b : N => eq (tmul m b) (tmul m n)) n
                (rfl.{(max (u_5 + 1) (u_6 + 1))} tensor (tmul m n)))))
        (fun a : tensor => fun b : tensor => fun ha : inSpan a => fun hb : inSpan b =>
          Submodule.add_mem.{u_1, (max u_5 u_6)} R tensor semiring tensorAdd tensorModule
            span a b ha hb))
end_theorem

explicit_theorem @[simp]
map₂_mk_top_top_eq_top.{u_1, u_5, u_6} (R : Type u_1)
    [_ as base : CommSemiring.{u_1} R]
    (M : Type u_5) (N : Type u_6)
    [_ as leftAdd : AddCommMonoid.{u_5} M] [_ as rightAdd : AddCommMonoid.{u_6} N]
    let semiring := CommSemiring.toSemiring.{u_1} R base;
    [_ as leftModule : Module.{u_1, u_5} R M semiring leftAdd]
    [_ as rightModule : Module.{u_1, u_6} R N semiring rightAdd]
    let tensor := TensorProduct.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule;
    let bilinear := TensorProduct.mk.{u_1, u_5, u_6} R base M N leftAdd rightAdd
      leftModule rightModule;
    let tensorAdd :=
      TensorProduct.addCommMonoid.{u_1, u_5, u_6} R base M N leftAdd rightAdd
        leftModule rightModule;
    let tensorModule :=
      TensorProduct.instModule.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule;
    let submodules := Submodule.{u_1, (max u_5 u_6)} R tensor semiring tensorAdd tensorModule;
    let submoduleLike :=
      Submodule.setLike.{u_1, (max u_5 u_6)} R tensor semiring tensorAdd tensorModule;
    let leftTop := Top.top.{u_5} (Submodule.{u_1, u_5} R M semiring leftAdd leftModule)
      (Submodule.instTop.{u_1, u_5} R M semiring leftAdd leftModule);
    let rightTop := Top.top.{u_6} (Submodule.{u_1, u_6} R N semiring rightAdd rightModule)
      (Submodule.instTop.{u_1, u_6} R N semiring rightAdd rightModule);
    let tensorTop := Top.top.{(max u_5 u_6)} submodules
      (Submodule.instTop.{u_1, (max u_5 u_6)} R tensor semiring tensorAdd tensorModule);
    let image := Submodule.map₂.{u_1, u_5, u_6, (max u_5 u_6)} R M N tensor base
      leftAdd rightAdd tensorAdd leftModule rightModule tensorModule bilinear leftTop rightTop;
    let inImage := Membership.mem.{(max u_5 u_6), (max u_5 u_6)} tensor submodules
      (SetLike.instMembership.{(max u_5 u_6), (max u_5 u_6)} submodules tensor submoduleLike) image;
    let imageIsTop := Eq.{(max (u_5 + 1) (u_6 + 1))} submodules image tensorTop; :
    imageIsTop :=
  Iff.mpr imageIsTop (∀ t : tensor, inImage t)
    (Submodule.eq_top_iff'.{u_1, (max u_5 u_6)} R tensor semiring tensorAdd tensorModule image)
    (fun t : tensor =>
      TensorProduct.inductionOn.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule
        inImage t
        (fun m : M => fun n : N =>
          Submodule.apply_mem_map₂.{u_1, u_5, u_6, (max u_5 u_6)} R M N tensor base
            leftAdd rightAdd tensorAdd leftModule rightModule tensorModule bilinear m n
            leftTop rightTop (Submodule.mem_top.{u_1, u_5} R M semiring leftAdd leftModule m)
            (Submodule.mem_top.{u_1, u_6} R N semiring rightAdd rightModule n))
        (fun a : tensor => fun b : tensor => fun ha : inImage a => fun hb : inImage b =>
          Submodule.add_mem.{u_1, (max u_5 u_6)} R tensor semiring tensorAdd tensorModule
            image a b ha hb))
end_theorem

explicit_theorem
exists_eq_tmul_of_forall.{u_1, u_5, u_6} (R : Type u_1)
    [_ as base : CommSemiring.{u_1} R]
    (M : Type u_5) (N : Type u_6)
    [_ as leftAdd : AddCommMonoid.{u_5} M] [_ as rightAdd : AddCommMonoid.{u_6} N]
    let semiring := CommSemiring.toSemiring.{u_1} R base;
    [_ as leftModule : Module.{u_1, u_5} R M semiring leftAdd]
    [_ as rightModule : Module.{u_1, u_6} R N semiring rightAdd]
    let tensor := TensorProduct.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule;
    (x : tensor)
    let tmul :=
      TensorProduct.tmul.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule;
    let eq := Eq.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let tensorAddition :=
      instHAdd.{(max u_5 u_6)} tensor
        (instAddTensorProduct.{u_5, u_6, u_1} R base M N leftAdd rightAdd leftModule rightModule);
    let add := HAdd.hAdd.{(max u_5 u_6), (max u_5 u_6), (max u_6 u_5)} tensor tensor tensor
      tensorAddition;
    (h : ∀ m₁ : M, ∀ m₂ : M, ∀ n₁ : N, ∀ n₂ : N,
      Exists.{(u_5 + 1)} M (fun m : M => Exists.{(u_6 + 1)} N
        (fun n : N => Eq.{(max (u_6 + 1) (u_5 + 1))} tensor
          (add (tmul m₁ n₁) (tmul m₂ n₂)) (tmul m n))))
    let represents := fun t : tensor => fun m : M => fun n : N => eq t (tmul m n);
    let rightWitness := fun t : tensor => fun m : M => Exists.{(u_6 + 1)} N (represents t m);
    let hasFactors := fun t : tensor => Exists.{(u_5 + 1)} M (rightWitness t);
    let addCongr :=
      congrArg₂.{(max (u_5 + 1) (u_6 + 1)), (max (u_5 + 1) (u_6 + 1)),
        (max (u_5 + 1) (u_6 + 1))} tensor tensor tensor add;
    let transport := Eq.subst.{(max (u_5 + 1) (u_6 + 1))} tensor hasFactors; :
    Exists.{(u_5 + 1)} M (fun m : M => Exists.{(u_6 + 1)} N (fun n : N => eq x (tmul m n))) :=
  TensorProduct.inductionOn.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule
    hasFactors x
    (fun m : M => fun n : N =>
      Exists.intro.{(u_5 + 1)} M (rightWitness (tmul m n)) m
        (Exists.intro.{(u_6 + 1)} N (represents (tmul m n) m) n
          (rfl.{(max (u_5 + 1) (u_6 + 1))} tensor (tmul m n))))
    (fun a : tensor => fun b : tensor => fun ha : hasFactors a => fun hb : hasFactors b =>
      Exists.elim.{(u_5 + 1)} M (rightWitness a) (hasFactors (add a b)) ha
        (fun m₁ : M => fun hm₁ : rightWitness a m₁ =>
          Exists.elim.{(u_6 + 1)} N (represents a m₁) (hasFactors (add a b)) hm₁
            (fun n₁ : N => fun hn₁ : represents a m₁ n₁ =>
              Exists.elim.{(u_5 + 1)} M (rightWitness b) (hasFactors (add a b)) hb
                (fun m₂ : M => fun hm₂ : rightWitness b m₂ =>
                  Exists.elim.{(u_6 + 1)} N (represents b m₂) (hasFactors (add a b)) hm₂
                    (fun n₂ : N => fun hn₂ : represents b m₂ n₂ =>
                      transport (add (tmul m₁ n₁) (tmul m₂ n₂)) (add a b)
                        (Eq.symm.{(max (u_5 + 1) (u_6 + 1))} tensor (add a b)
                          (add (tmul m₁ n₁) (tmul m₂ n₂))
                          (addCongr a (tmul m₁ n₁) b (tmul m₂ n₂) hn₁ hn₂))
                        (h m₁ m₂ n₁ n₂))))))
end_theorem

end TensorProduct
