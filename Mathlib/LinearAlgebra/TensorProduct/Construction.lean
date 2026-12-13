/-
Copyright (c) 2018 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau, Mario Carneiro
-/
module

public import Mathlib.Algebra.Module.Submodule.Bilinear
public import Mathlib.GroupTheory.Congruence.Hom
public import Mathlib.Tactic.NormNum.Basic
meta import Mathlib.Lean.Elab.PriorityIndependent.ExplicitTheorems

/-!
# Construction of the tensor product

The tensor product is the additive congruence quotient of the free additive monoid on
pairs. This file defines pure tensors, their notation and the induction principle.
-/

@[expose] public section

namespace TensorProduct

universe u_1 u_5 u_6

/-- The relation on `FreeAddMonoid (M × N)` that generates a congruence whose quotient is
the tensor product. -/
inductive Eqv (R : Type u_1) [field_type% (R) [] .{u_1} CommSemiring.{u_1} R end_field]
    (M : Type u_5) (N : Type u_6)
    [field_type% (R sR M N) [] .{u_5} AddCommMonoid.{u_5} M end_field]
    [field_type% (R sR M N aM) [] .{u_6} AddCommMonoid.{u_6} N end_field]
    [field_type% (R sR M N aM aN) [] .{u_1, u_5}
      Module.{u_1, u_5} R M (CommSemiring.toSemiring.{u_1} R sR) aM end_field]
    [field_type% (R sR M N aM aN mM) [] .{u_1, u_6}
      Module.{u_1, u_6} R N (CommSemiring.toSemiring.{u_1} R sR) aN end_field] :
    field_type% (R sR M N aM aN mM mN) [] .{u_1, u_5, u_6}
      let free := FreeAddMonoid.{(max u_6 u_5)} (Prod.{u_5, u_6} M N);
      free → free → Prop end_field where
  | of_zero_left : field_type% (R sR M N aM aN mM mN Eqv) [] .{u_1, u_5, u_6}
      let product := Prod.{u_5, u_6} M N;
      let free := FreeAddMonoid.{(max u_6 u_5)} product;
      let pair := Prod.mk.{u_5, u_6} M N;
      let of := FreeAddMonoid.of.{(max u_5 u_6)} product;
      let cancel := FreeAddMonoid.instAddCancelMonoid.{(max u_5 u_6)} product;
      let rightCancel := AddCancelMonoid.toAddRightCancelMonoid.{(max u_5 u_6)} free cancel;
      let monoid := AddRightCancelMonoid.toAddMonoid.{(max u_5 u_6)} free rightCancel;
      let addZeroClass := AddMonoid.toAddZeroClass.{(max u_5 u_6)} free monoid;
      let addZero := AddZeroClass.toAddZero.{(max u_5 u_6)} free addZeroClass;
      let zero := AddZero.toZero.{(max u_5 u_6)} free addZero;
      let ofNat := Zero.toOfNat0.{(max u_5 u_6)} free zero;
      let zeroFree := OfNat.ofNat.{(max u_5 u_6)} free 0 ofNat;
      let monoidM := AddCommMonoid.toAddMonoid.{u_5} M aM;
      let addZeroClassM := AddMonoid.toAddZeroClass.{u_5} M monoidM;
      let addZeroM := AddZeroClass.toAddZero.{u_5} M addZeroClassM;
      let isZeroM := AddZero.toZero.{u_5} M addZeroM;
      let ofNatM := Zero.toOfNat0.{u_5} M isZeroM;
      let zeroM := OfNat.ofNat.{u_5} M 0 ofNatM;
      let rel := Eqv R sR M N aM aN mM mN;
      ∀ n : N, rel (of (pair zeroM n)) zeroFree end_field
  | of_zero_right : field_type% (R sR M N aM aN mM mN Eqv) [] .{u_1, u_5, u_6}
      let product := Prod.{u_5, u_6} M N;
      let free := FreeAddMonoid.{(max u_6 u_5)} product;
      let pair := Prod.mk.{u_5, u_6} M N;
      let of := FreeAddMonoid.of.{(max u_5 u_6)} product;
      let cancel := FreeAddMonoid.instAddCancelMonoid.{(max u_5 u_6)} product;
      let rightCancel := AddCancelMonoid.toAddRightCancelMonoid.{(max u_5 u_6)} free cancel;
      let monoid := AddRightCancelMonoid.toAddMonoid.{(max u_5 u_6)} free rightCancel;
      let addZeroClass := AddMonoid.toAddZeroClass.{(max u_5 u_6)} free monoid;
      let addZero := AddZeroClass.toAddZero.{(max u_5 u_6)} free addZeroClass;
      let zero := AddZero.toZero.{(max u_5 u_6)} free addZero;
      let ofNat := Zero.toOfNat0.{(max u_5 u_6)} free zero;
      let zeroFree := OfNat.ofNat.{(max u_5 u_6)} free 0 ofNat;
      let monoidN := AddCommMonoid.toAddMonoid.{u_6} N aN;
      let addZeroClassN := AddMonoid.toAddZeroClass.{u_6} N monoidN;
      let addZeroN := AddZeroClass.toAddZero.{u_6} N addZeroClassN;
      let isZeroN := AddZero.toZero.{u_6} N addZeroN;
      let ofNatN := Zero.toOfNat0.{u_6} N isZeroN;
      let zeroN := OfNat.ofNat.{u_6} N 0 ofNatN;
      let rel := Eqv R sR M N aM aN mM mN;
      ∀ m : M, rel (of (pair m zeroN)) zeroFree end_field
  | of_add_left : field_type% (R sR M N aM aN mM mN Eqv) [] .{u_1, u_5, u_6}
      let product := Prod.{u_5, u_6} M N;
      let free := FreeAddMonoid.{(max u_6 u_5)} product;
      let pair := Prod.mk.{u_5, u_6} M N;
      let of := FreeAddMonoid.of.{(max u_5 u_6)} product;
      let cancel := FreeAddMonoid.instAddCancelMonoid.{(max u_5 u_6)} product;
      let rightCancel := AddCancelMonoid.toAddRightCancelMonoid.{(max u_5 u_6)} free cancel;
      let monoid := AddRightCancelMonoid.toAddMonoid.{(max u_5 u_6)} free rightCancel;
      let semigroup := AddMonoid.toAddSemigroup.{(max u_5 u_6)} free monoid;
      let add := AddSemigroup.toAdd.{(max u_5 u_6)} free semigroup;
      let hAdd := instHAdd.{(max u_5 u_6)} free add;
      let addFree := HAdd.hAdd.{(max u_5 u_6), (max u_5 u_6), (max u_5 u_6)} free free free hAdd;
      let commSemigroupM := AddCommMonoid.toAddCommSemigroup.{u_5} M aM;
      let commMagmaM := AddCommSemigroup.toAddCommMagma.{u_5} M commSemigroupM;
      let addM := AddCommMagma.toAdd.{u_5} M commMagmaM;
      let hAddM := instHAdd.{u_5} M addM;
      let addOnM := HAdd.hAdd.{u_5, u_5, u_5} M M M hAddM;
      let rel := Eqv R sR M N aM aN mM mN;
      ∀ m₁ : M, ∀ m₂ : M, ∀ n : N,
        rel (addFree (of (pair m₁ n)) (of (pair m₂ n))) (of (pair (addOnM m₁ m₂) n)) end_field
  | of_add_right : field_type% (R sR M N aM aN mM mN Eqv) [] .{u_1, u_5, u_6}
      let product := Prod.{u_5, u_6} M N;
      let free := FreeAddMonoid.{(max u_6 u_5)} product;
      let pair := Prod.mk.{u_5, u_6} M N;
      let of := FreeAddMonoid.of.{(max u_5 u_6)} product;
      let cancel := FreeAddMonoid.instAddCancelMonoid.{(max u_5 u_6)} product;
      let rightCancel := AddCancelMonoid.toAddRightCancelMonoid.{(max u_5 u_6)} free cancel;
      let monoid := AddRightCancelMonoid.toAddMonoid.{(max u_5 u_6)} free rightCancel;
      let semigroup := AddMonoid.toAddSemigroup.{(max u_5 u_6)} free monoid;
      let add := AddSemigroup.toAdd.{(max u_5 u_6)} free semigroup;
      let hAdd := instHAdd.{(max u_5 u_6)} free add;
      let addFree := HAdd.hAdd.{(max u_5 u_6), (max u_5 u_6), (max u_5 u_6)} free free free hAdd;
      let commSemigroupN := AddCommMonoid.toAddCommSemigroup.{u_6} N aN;
      let commMagmaN := AddCommSemigroup.toAddCommMagma.{u_6} N commSemigroupN;
      let addN := AddCommMagma.toAdd.{u_6} N commMagmaN;
      let hAddN := instHAdd.{u_6} N addN;
      let addOnN := HAdd.hAdd.{u_6, u_6, u_6} N N N hAddN;
      let rel := Eqv R sR M N aM aN mM mN;
      ∀ m : M, ∀ n₁ : N, ∀ n₂ : N,
        rel (addFree (of (pair m n₁)) (of (pair m n₂))) (of (pair m (addOnN n₁ n₂))) end_field
  | of_smul : field_type% (R sR M N aM aN mM mN Eqv) [] .{u_1, u_5, u_6}
      let product := Prod.{u_5, u_6} M N;
      let free := FreeAddMonoid.{(max u_6 u_5)} product;
      let pair := Prod.mk.{u_5, u_6} M N;
      let of := FreeAddMonoid.of.{(max u_5 u_6)} product;
      let semiring := CommSemiring.toSemiring.{u_1} R sR;
      let monoidR := Semiring.toMonoid.{u_1} R semiring;
      let monoidM := AddCommMonoid.toAddMonoid.{u_5} M aM;
      let addZeroClassM := AddMonoid.toAddZeroClass.{u_5} M monoidM;
      let addZeroM := AddZeroClass.toAddZero.{u_5} M addZeroClassM;
      let isZeroM := AddZero.toZero.{u_5} M addZeroM;
      let distribMulActionM := Module.toDistribMulAction.{u_1, u_5} R M semiring aM mM;
      let distribSMulM :=
        DistribMulAction.toDistribSMul.{u_1, u_5} R M monoidR monoidM distribMulActionM;
      let smulZeroM := DistribSMul.toSMulZeroClass.{u_1, u_5} R M addZeroClassM distribSMulM;
      let smulM := SMulZeroClass.toSMul.{u_1, u_5} R M isZeroM smulZeroM;
      let hSMulM := instHSMul.{u_1, u_5} R M smulM;
      let scaleM := HSMul.hSMul.{u_1, u_5, u_5} R M M hSMulM;
      let monoidN := AddCommMonoid.toAddMonoid.{u_6} N aN;
      let addZeroClassN := AddMonoid.toAddZeroClass.{u_6} N monoidN;
      let addZeroN := AddZeroClass.toAddZero.{u_6} N addZeroClassN;
      let isZeroN := AddZero.toZero.{u_6} N addZeroN;
      let distribMulActionN := Module.toDistribMulAction.{u_1, u_6} R N semiring aN mN;
      let distribSMulN :=
        DistribMulAction.toDistribSMul.{u_1, u_6} R N monoidR monoidN distribMulActionN;
      let smulZeroN := DistribSMul.toSMulZeroClass.{u_1, u_6} R N addZeroClassN distribSMulN;
      let smulN := SMulZeroClass.toSMul.{u_1, u_6} R N isZeroN smulZeroN;
      let hSMulN := instHSMul.{u_1, u_6} R N smulN;
      let scaleN := HSMul.hSMul.{u_1, u_6, u_6} R N N hSMulN;
      let rel := Eqv R sR M N aM aN mM mN;
      ∀ r : R, ∀ m : M, ∀ n : N, rel (of (pair (scaleM r m) n)) (of (pair m (scaleN r n))) end_field
  | add_comm : field_type% (R sR M N aM aN mM mN Eqv) [] .{u_1, u_5, u_6}
      let product := Prod.{u_5, u_6} M N;
      let free := FreeAddMonoid.{(max u_6 u_5)} product;
      let cancel := FreeAddMonoid.instAddCancelMonoid.{(max u_5 u_6)} product;
      let rightCancel := AddCancelMonoid.toAddRightCancelMonoid.{(max u_5 u_6)} free cancel;
      let monoid := AddRightCancelMonoid.toAddMonoid.{(max u_5 u_6)} free rightCancel;
      let semigroup := AddMonoid.toAddSemigroup.{(max u_5 u_6)} free monoid;
      let add := AddSemigroup.toAdd.{(max u_5 u_6)} free semigroup;
      let hAdd := instHAdd.{(max u_5 u_6)} free add;
      let addFree := HAdd.hAdd.{(max u_5 u_6), (max u_5 u_6), (max u_5 u_6)} free free free hAdd;
      let rel := Eqv R sR M N aM aN mM mN;
      ∀ x : free, ∀ y : free, rel (addFree x y) (addFree y x) end_field

end TensorProduct

explicit_def computable
/-- The tensor product of two modules `M` and `N` over the same commutative semiring `R`.
The localized notations are `M ⊗ N` and `M ⊗[R] N`, accessed by `open scoped TensorProduct`. -/
@[expose] TensorProduct.{u_1, u_5, u_6}
    (R : Type u_1) [_ as scalar : CommSemiring.{u_1} R]
    (M : Type u_5) (N : Type u_6)
    [_ as addM : AddCommMonoid.{u_5} M] [_ as addN : AddCommMonoid.{u_6} N]
    let semiring := CommSemiring.toSemiring.{u_1} R scalar;
    [_ as moduleM : Module.{u_1, u_5} R M semiring addM]
    [_ as moduleN : Module.{u_1, u_6} R N semiring addN]
    let pairs := Prod.{u_5, u_6} M N;
    let free := FreeAddMonoid.{(max u_6 u_5)} pairs;
    let cancel := FreeAddMonoid.instAddCancelMonoid.{(max u_5 u_6)} pairs;
    let monoid := AddRightCancelMonoid.toAddMonoid.{(max u_5 u_6)} free
      (AddCancelMonoid.toAddRightCancelMonoid.{(max u_5 u_6)} free cancel);
    let semigroup := AddMonoid.toAddSemigroup.{(max u_5 u_6)} free monoid;
    let freeAdd := AddSemigroup.toAdd.{(max u_5 u_6)} free semigroup;
    let relation :=
      TensorProduct.Eqv.{u_1, u_5, u_6} R scalar M N addM addN moduleM moduleN;
    let con := addConGen.{(max u_5 u_6)} free freeAdd relation; :
    Type (max u_5 u_6) :=
  AddCon.Quotient.{(max u_5 u_6)} free freeAdd con
end_def

explicit_instance computable instZeroTensorProduct.{u_1, u_2, u_3}
    (R : Type u_3) [_ as scalar : CommSemiring.{u_3} R]
    (M : Type u_1) (N : Type u_2)
    [_ as addM : AddCommMonoid.{u_1} M] [_ as addN : AddCommMonoid.{u_2} N]
    let semiring := CommSemiring.toSemiring.{u_3} R scalar;
    [_ as moduleM : Module.{u_3, u_1} R M semiring addM]
    [_ as moduleN : Module.{u_3, u_2} R N semiring addN]
    let pairs := Prod.{u_1, u_2} M N;
    let free := FreeAddMonoid.{(max u_2 u_1)} pairs;
    let cancel := FreeAddMonoid.instAddCancelMonoid.{(max u_1 u_2)} pairs;
    let monoid := AddRightCancelMonoid.toAddMonoid.{(max u_1 u_2)} free
      (AddCancelMonoid.toAddRightCancelMonoid.{(max u_1 u_2)} free cancel);
    let semigroup := AddMonoid.toAddSemigroup.{(max u_1 u_2)} free monoid;
    let freeAdd := AddSemigroup.toAdd.{(max u_1 u_2)} free semigroup;
    let relation :=
      TensorProduct.Eqv.{u_3, u_1, u_2} R scalar M N addM addN moduleM moduleN;
    let con := addConGen.{(max u_1 u_2)} free freeAdd relation;
    let freeZeroClass := AddMonoid.toAddZeroClass.{(max u_1 u_2)} free monoid;
    let tensor := TensorProduct.{u_3, u_1, u_2} R scalar M N addM addN moduleM moduleN; :
    Zero.{(max u_1 u_2)} tensor :=
  Zero.mk.{(max u_1 u_2)} tensor
    (Zero.zero.{(max u_1 u_2)} tensor (AddCon.zero.{(max u_1 u_2)} free freeAdd
      (AddZero.toZero.{(max u_1 u_2)} free
        (AddZeroClass.toAddZero.{(max u_1 u_2)} free freeZeroClass)) con))
end_theorem

explicit_instance computable instAddTensorProduct.{u_1, u_2, u_3}
    (R : Type u_3) [_ as scalar : CommSemiring.{u_3} R]
    (M : Type u_1) (N : Type u_2)
    [_ as addM : AddCommMonoid.{u_1} M] [_ as addN : AddCommMonoid.{u_2} N]
    let semiring := CommSemiring.toSemiring.{u_3} R scalar;
    [_ as moduleM : Module.{u_3, u_1} R M semiring addM]
    [_ as moduleN : Module.{u_3, u_2} R N semiring addN]
    let pairs := Prod.{u_1, u_2} M N;
    let free := FreeAddMonoid.{(max u_2 u_1)} pairs;
    let cancel := FreeAddMonoid.instAddCancelMonoid.{(max u_1 u_2)} pairs;
    let monoid := AddRightCancelMonoid.toAddMonoid.{(max u_1 u_2)} free
      (AddCancelMonoid.toAddRightCancelMonoid.{(max u_1 u_2)} free cancel);
    let semigroup := AddMonoid.toAddSemigroup.{(max u_1 u_2)} free monoid;
    let freeAdd := AddSemigroup.toAdd.{(max u_1 u_2)} free semigroup;
    let relation :=
      TensorProduct.Eqv.{u_3, u_1, u_2} R scalar M N addM addN moduleM moduleN;
    let con := addConGen.{(max u_1 u_2)} free freeAdd relation;
    let tensor := TensorProduct.{u_3, u_1, u_2} R scalar M N addM addN moduleM moduleN; :
    Add.{(max u_1 u_2)} tensor :=
  Add.mk.{(max u_1 u_2)} tensor
    (Add.add.{(max u_1 u_2)} tensor (AddCon.hasAdd.{(max u_1 u_2)} free freeAdd con))
end_theorem

explicit_instance computable instAddZeroClassTensorProduct.{u_1, u_2, u_3}
    (R : Type u_3) [_ as scalar : CommSemiring.{u_3} R]
    (M : Type u_1) (N : Type u_2)
    [_ as addM : AddCommMonoid.{u_1} M] [_ as addN : AddCommMonoid.{u_2} N]
    let semiring := CommSemiring.toSemiring.{u_3} R scalar;
    [_ as moduleM : Module.{u_3, u_1} R M semiring addM]
    [_ as moduleN : Module.{u_3, u_2} R N semiring addN]
    let pairs := Prod.{u_1, u_2} M N;
    let free := FreeAddMonoid.{(max u_2 u_1)} pairs;
    let cancel := FreeAddMonoid.instAddCancelMonoid.{(max u_1 u_2)} pairs;
    let monoid := AddRightCancelMonoid.toAddMonoid.{(max u_1 u_2)} free
      (AddCancelMonoid.toAddRightCancelMonoid.{(max u_1 u_2)} free cancel);
    let semigroup := AddMonoid.toAddSemigroup.{(max u_1 u_2)} free monoid;
    let freeAdd := AddSemigroup.toAdd.{(max u_1 u_2)} free semigroup;
    let relation :=
      TensorProduct.Eqv.{u_3, u_1, u_2} R scalar M N addM addN moduleM moduleN;
    let con := addConGen.{(max u_1 u_2)} free freeAdd relation;
    let freeZeroClass := AddMonoid.toAddZeroClass.{(max u_1 u_2)} free monoid;
    let tensor := TensorProduct.{u_3, u_1, u_2} R scalar M N addM addN moduleM moduleN; :
    AddZeroClass.{(max u_1 u_2)} tensor :=
  AddZeroClass.mk.{(max u_1 u_2)} tensor
    (instZeroTensorProduct.{u_1, u_2, u_3} R scalar M N addM addN moduleM moduleN)
    (instAddTensorProduct.{u_1, u_2, u_3} R scalar M N addM addN moduleM moduleN)
    (zero_add.{(max u_1 u_2)} tensor
      (AddCon.addZeroClass.{(max u_1 u_2)} free freeZeroClass con))
    (add_zero.{(max u_1 u_2)} tensor
      (AddCon.addZeroClass.{(max u_1 u_2)} free freeZeroClass con))
end_theorem

explicit_instance computable instAddSemigroupTensorProduct.{u_1, u_2, u_3}
    (R : Type u_3) [_ as scalar : CommSemiring.{u_3} R]
    (M : Type u_1) (N : Type u_2)
    [_ as addM : AddCommMonoid.{u_1} M] [_ as addN : AddCommMonoid.{u_2} N]
    let semiring := CommSemiring.toSemiring.{u_3} R scalar;
    [_ as moduleM : Module.{u_3, u_1} R M semiring addM]
    [_ as moduleN : Module.{u_3, u_2} R N semiring addN]
    let pairs := Prod.{u_1, u_2} M N;
    let free := FreeAddMonoid.{(max u_2 u_1)} pairs;
    let cancel := FreeAddMonoid.instAddCancelMonoid.{(max u_1 u_2)} pairs;
    let monoid := AddRightCancelMonoid.toAddMonoid.{(max u_1 u_2)} free
      (AddCancelMonoid.toAddRightCancelMonoid.{(max u_1 u_2)} free cancel);
    let semigroup := AddMonoid.toAddSemigroup.{(max u_1 u_2)} free monoid;
    let freeAdd := AddSemigroup.toAdd.{(max u_1 u_2)} free semigroup;
    let relation :=
      TensorProduct.Eqv.{u_3, u_1, u_2} R scalar M N addM addN moduleM moduleN;
    let con := addConGen.{(max u_1 u_2)} free freeAdd relation;
    let tensor := TensorProduct.{u_3, u_1, u_2} R scalar M N addM addN moduleM moduleN; :
    AddSemigroup.{(max u_1 u_2)} tensor :=
  AddSemigroup.mk.{(max u_1 u_2)} tensor
    (instAddTensorProduct.{u_1, u_2, u_3} R scalar M N addM addN moduleM moduleN)
    (add_assoc.{(max u_1 u_2)} tensor (AddCon.addSemigroup.{(max u_1 u_2)} free semigroup con))
end_theorem

section

set_option quotPrecheck false

@[inherit_doc TensorProduct] scoped[TensorProduct] infixl:100 " ⊗ " => TensorProduct _

end

@[inherit_doc] scoped[TensorProduct] notation:100 M:100 " ⊗[" R "] " N:101 => TensorProduct R M N

namespace TensorProduct

explicit_instance computable addCommSemigroup.{u_1, u_5, u_6}
    {R : Type u_1} [_ as scalar : CommSemiring.{u_1} R]
    (M : Type u_5) (N : Type u_6)
    [_ as addM : AddCommMonoid.{u_5} M] [_ as addN : AddCommMonoid.{u_6} N]
    let semiring := CommSemiring.toSemiring.{u_1} R scalar;
    [_ as moduleM : Module.{u_1, u_5} R M semiring addM]
    [_ as moduleN : Module.{u_1, u_6} R N semiring addN]
    let pairs := Prod.{u_5, u_6} M N;
    let free := FreeAddMonoid.{(max u_6 u_5)} pairs;
    let cancel := FreeAddMonoid.instAddCancelMonoid.{(max u_5 u_6)} pairs;
    let monoid := AddRightCancelMonoid.toAddMonoid.{(max u_5 u_6)} free
      (AddCancelMonoid.toAddRightCancelMonoid.{(max u_5 u_6)} free cancel);
    let semigroup := AddMonoid.toAddSemigroup.{(max u_5 u_6)} free monoid;
    let freeAdd := AddSemigroup.toAdd.{(max u_5 u_6)} free semigroup;
    let relation :=
      TensorProduct.Eqv.{u_1, u_5, u_6} R scalar M N addM addN moduleM moduleN;
    let con := addConGen.{(max u_5 u_6)} free freeAdd relation;
    let tensor := TensorProduct.{u_1, u_5, u_6} R scalar M N addM addN moduleM moduleN;
    let tensorSemigroup :=
      instAddSemigroupTensorProduct.{u_5, u_6, u_1} R scalar M N addM addN moduleM moduleN;
    let tensorAdd := AddSemigroup.toAdd.{(max u_5 u_6)} tensor tensorSemigroup;
    let sum := HAdd.hAdd.{(max u_5 u_6), (max u_5 u_6), (max u_5 u_6)} tensor tensor tensor
      (instHAdd.{(max u_5 u_6)} tensor tensorAdd);
    let commutes :=
      fun x : tensor => fun y : tensor => Eq.{((max u_5 u_6) + 1)} tensor (sum x y) (sum y x);
    let setoid := AddCon.toSetoid.{(max u_5 u_6)} free freeAdd con;
    let freeSum := HAdd.hAdd.{(max u_5 u_6), (max u_5 u_6), (max u_5 u_6)} free free free
      (instHAdd.{(max u_5 u_6)} free freeAdd); :
    AddCommSemigroup.{(max u_6 u_5)} tensor :=
  AddCommSemigroup.mk.{(max u_5 u_6)} tensor tensorSemigroup
    (fun x : tensor => fun y : tensor =>
      AddCon.induction_on₂.{(max u_5 u_6), (max u_5 u_6)} free free freeAdd freeAdd con con
        commutes x y
        (fun a : free => fun b : free =>
          Quotient.sound'.{((max u_5 u_6) + 1)} free setoid (freeSum a b) (freeSum b a)
            (AddConGen.Rel.of.{(max u_5 u_6)} free freeAdd relation (freeSum a b) (freeSum b a)
              (TensorProduct.Eqv.add_comm.{u_1, u_5, u_6} R scalar M N addM addN moduleM moduleN
                a b))))
end_theorem

explicit_instance computable instInhabited.{u_1, u_5, u_6}
    {R : Type u_1} [_ as scalar : CommSemiring.{u_1} R]
    (M : Type u_5) (N : Type u_6)
    [_ as addM : AddCommMonoid.{u_5} M] [_ as addN : AddCommMonoid.{u_6} N]
    let semiring := CommSemiring.toSemiring.{u_1} R scalar;
    [_ as moduleM : Module.{u_1, u_5} R M semiring addM]
    [_ as moduleN : Module.{u_1, u_6} R N semiring addN]
    let tensor := TensorProduct.{u_1, u_5, u_6} R scalar M N addM addN moduleM moduleN;
    let zero := instZeroTensorProduct.{u_5, u_6, u_1} R scalar M N addM addN moduleM moduleN; :
    Inhabited.{(max (u_6 + 1) (u_5 + 1))} tensor :=
  Inhabited.mk.{(max (u_5 + 1) (u_6 + 1))} tensor
    (OfNat.ofNat.{(max u_5 u_6)} tensor 0 (Zero.toOfNat0.{(max u_5 u_6)} tensor zero))
end_theorem

explicit_def computable
/-- The canonical function `M → N → M ⊗ N`. The localized notations are `m ⊗ₜ n` and `m ⊗ₜ[R] n`,
accessed by `open scoped TensorProduct`. -/
@[expose] tmul.{u_1, u_5, u_6}
    (R : Type u_1) [_ as scalar : CommSemiring.{u_1} R]
    {M : Type u_5} {N : Type u_6}
    [_ as addM : AddCommMonoid.{u_5} M] [_ as addN : AddCommMonoid.{u_6} N]
    let semiring := CommSemiring.toSemiring.{u_1} R scalar;
    [_ as moduleM : Module.{u_1, u_5} R M semiring addM]
    [_ as moduleN : Module.{u_1, u_6} R N semiring addN]
    (m : M) (n : N)
    let pairs := Prod.{u_5, u_6} M N;
    let free := FreeAddMonoid.{(max u_6 u_5)} pairs;
    let cancel := FreeAddMonoid.instAddCancelMonoid.{(max u_5 u_6)} pairs;
    let monoid := AddRightCancelMonoid.toAddMonoid.{(max u_5 u_6)} free
      (AddCancelMonoid.toAddRightCancelMonoid.{(max u_5 u_6)} free cancel);
    let semigroup := AddMonoid.toAddSemigroup.{(max u_5 u_6)} free monoid;
    let freeAdd := AddSemigroup.toAdd.{(max u_5 u_6)} free semigroup;
    let relation :=
      TensorProduct.Eqv.{u_1, u_5, u_6} R scalar M N addM addN moduleM moduleN;
    let con := addConGen.{(max u_5 u_6)} free freeAdd relation;
    let freeZeroClass := AddMonoid.toAddZeroClass.{(max u_5 u_6)} free monoid;
    let tensor := TensorProduct.{u_1, u_5, u_6} R scalar M N addM addN moduleM moduleN;
    let quotient := AddCon.Quotient.{(max u_5 u_6)} free
      (AddZero.toAdd.{(max u_5 u_6)} free
        (AddZeroClass.toAddZero.{(max u_5 u_6)} free freeZeroClass)) con;
    let quotientZeroClass := AddCon.addZeroClass.{(max u_5 u_6)} free freeZeroClass con;
    let freeZero := AddZeroClass.toAddZero.{(max u_5 u_6)} free freeZeroClass;
    let quotientZero := AddZeroClass.toAddZero.{(max u_5 u_6)} quotient quotientZeroClass;
    let hom := AddMonoidHom.{(max u_5 u_6), (max u_5 u_6)} free quotient freeZero quotientZero;
    let funLike := AddMonoidHom.instFunLike.{(max u_5 u_6), (max u_5 u_6)} free quotient
      freeZero quotientZero; :
    tensor :=
  DFunLike.coe.{((max u_5 u_6) + 1), ((max u_5 u_6) + 1), ((max u_5 u_6) + 1)}
    hom free (fun ignored : free => quotient) funLike
    (AddCon.mk'.{(max u_5 u_6)} free freeZeroClass con)
    (FreeAddMonoid.of.{(max u_5 u_6)} pairs (Prod.mk.{u_5, u_6} M N m n))
end_def

/-- The canonical function `M → N → M ⊗ N`. -/
infixl:100 " ⊗ₜ " => tmul _

/-- The canonical function `M → N → M ⊗ N`. -/
notation:100 x:100 " ⊗ₜ[" R "] " y:101 => tmul R x y

-- The native list matcher distinguishes the singleton case by testing the tail's
-- constructor index. Keep that test so the printer also agrees on an abstract list.
explicit_instance unsafe
/-- Produces an arbitrary representation of the form `mₒ ⊗ₜ n₀ + ...`. -/
instRepr.{u_1, u_5, u_6}
    {R : Type u_1}
    [_ as base : CommSemiring.{u_1} R]
    {M : Type u_5}
    {N : Type u_6}
    [_ as leftAdd : AddCommMonoid.{u_5} M]
    [_ as rightAdd : AddCommMonoid.{u_6} N]
    let semiring := CommSemiring.toSemiring.{u_1} R base;
    [_ as leftModule : Module.{u_1, u_5} R M semiring leftAdd]
    [_ as rightModule : Module.{u_1, u_6} R N semiring rightAdd]
    [_ as leftRepr : Repr.{u_5} M]
    [_ as rightRepr : Repr.{u_6} N]
    let tensor :=
      TensorProduct.{u_1, u_5, u_6} R base M N leftAdd rightAdd
        leftModule rightModule;
    let pair := Prod.{u_5, u_6} M N;
    let free := FreeAddMonoid.{(max u_5 u_6)} pair;
    let pairs := List.{(max u_5 u_6)} pair;
    let addCancel := FreeAddMonoid.instAddCancelMonoid.{(max u_5 u_6)} pair;
    let addRightCancel :=
      AddCancelMonoid.toAddRightCancelMonoid.{(max u_5 u_6)} free addCancel;
    let addMonoid :=
      AddRightCancelMonoid.toAddMonoid.{(max u_5 u_6)} free addRightCancel;
    let addSemigroup :=
      AddMonoid.toAddSemigroup.{(max u_5 u_6)} free addMonoid;
    let addInst := AddSemigroup.toAdd.{(max u_5 u_6)} free addSemigroup;
    let eqv :=
      TensorProduct.Eqv.{u_1, u_5, u_6} R base M N leftAdd rightAdd
        leftModule rightModule;
    let congruence := addConGen.{(max u_5 u_6)} free addInst eqv;
    let setoid := AddCon.toSetoid.{(max u_5 u_6)} free addInst congruence;
    let relation := Setoid.r.{((max u_5 u_6) + 1)} free setoid;
    let equivalence :=
      Equiv.{((max u_5 u_6) + 1), ((max u_5 u_6) + 1)} free pairs;
    let equivLike :=
      Equiv.instEquivLike.{((max u_5 u_6) + 1), ((max u_5 u_6) + 1)} free pairs;
    let funLike :=
      EquivLike.toFunLike.{((max u_5 u_6) + 1), ((max u_5 u_6) + 1), ((max u_5 u_6) + 1)}
        equivalence free pairs equivLike;
    let toList :=
      fun w : free =>
        DFunLike.coe.{((max u_5 u_6) + 1), ((max u_5 u_6) + 1), ((max u_5 u_6) + 1)}
          equivalence free (fun z : free => pairs) funLike
          (FreeAddMonoid.toList.{(max u_5 u_6)} pair) w;
    let fmt := Std.Format;
    let formats := List.{0} fmt;
    let nil := List.nil.{0} fmt;
    let cons := List.cons.{0} fmt;
    let isCons := fun xs : formats => Nat.hasNotBit 1 (List.ctorIdx.{0} fmt xs);
    let whenCons := fun xs : formats => (isCons xs) → fmt;
    let choose := fun xs : formats => (whenCons xs) → fmt;
    let present := Nat.ne_of_beq_eq_false (Nat.land 1 (Nat.shiftRight 1 1)) 1
      (Eq.refl.{1} Bool Bool.false);
    let appendInst := instHAppendOfAppend.{0} fmt Std.Format.instAppend;
    let appendFmt :=
      fun x : fmt => fun y : fmt =>
        HAppend.hAppend.{0, 0, 0} fmt fmt fmt appendInst x y;
    let stringFmt :=
      fun s : String => Std.ToFormat.format.{0} String Std.instToFormatString s;
    let formatFmt :=
      fun f : fmt => Std.ToFormat.format.{0} fmt Std.instToFormatFormat f;
    let bracket := fun f : fmt => Std.Format.bracketFill "(" f ")";
    let n65 := 65;
    let n100 := 100;
    let n101 := 101; :
    Repr.{(max u_6 u_5)} tensor :=
  Repr.mk.{(max u_5 u_6)} tensor
    (fun mn : tensor =>
      fun p : Nat =>
        have parts : formats :=
          List.map.{(max u_5 u_6), 0} pair fmt
            (fun x : pair =>
              Prod.casesOn.{1, u_5, u_6} M N (fun y : pair => fmt) x
                (fun mi : M =>
                  fun ni : N =>
                    Std.Format.group
                      (appendFmt
                        (appendFmt
                          (formatFmt (Repr.reprPrec.{u_5} M leftRepr mi n100))
                          (stringFmt " ⊗ₜ "))
                        (formatFmt (Repr.reprPrec.{u_6} N rightRepr ni n101)))
                      Std.Format.FlattenBehavior.allOrNone))
            (toList (Quot.unquot.{((max u_5 u_6) + 1)} free relation mn));
        List.casesOn.{1, 0} fmt (fun xs : formats => fmt) parts (stringFmt "0")
          (fun head : fmt => fun tail : formats =>
            List.casesOn.{1, 0} fmt choose tail
              (fun other : whenCons nil =>
                ite.{1} fmt (GT.gt.{0} Nat instLTNat p n100) (Nat.decLt n100 p)
                  (bracket head) (Std.Format.fill head))
              (fun y : fmt => fun ys : formats => fun other : whenCons (cons y ys) =>
                other present)
              (fun h : isCons tail =>
                (ite.{1} (fmt → fmt) (GT.gt.{0} Nat instLTNat p n65) (Nat.decLt n65 p)
                  bracket Std.Format.fill)
                  (Std.Format.joinSep.{0} fmt Std.instToFormatFormat (cons head tail)
                    (appendFmt (stringFmt " +") (formatFmt Std.Format.line))))))
end_theorem

explicit_theorem @[simp]
zero_tmul.{u_1, u_5, u_6} {R : Type u_1}
    [_ as base : CommSemiring.{u_1} R]
    (M : Type u_5)
    {N : Type u_6}
    [_ as leftAdd : AddCommMonoid.{u_5} M]
    [_ as rightAdd : AddCommMonoid.{u_6} N]
    let semiring := CommSemiring.toSemiring.{u_1} R base;
    [_ as leftModule : Module.{u_1, u_5} R M semiring leftAdd]
    [_ as rightModule : Module.{u_1, u_6} R N semiring rightAdd]
    (n : N)
    let pair := Prod.{u_5, u_6} M N;
    let makePair := Prod.mk.{u_5, u_6} M N;
    let addMonoid := AddCommMonoid.toAddMonoid.{u_5} M leftAdd;
    let free := FreeAddMonoid.{(max u_6 u_5)} pair;
    let word := FreeAddMonoid.of.{(max u_5 u_6)} pair;
    let tensor := TensorProduct.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule;
    let addCancel := FreeAddMonoid.instAddCancelMonoid.{(max u_5 u_6)} pair;
    let addZeroClass := AddMonoid.toAddZeroClass.{u_5} M addMonoid;
    let eqv := TensorProduct.Eqv.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule;
    let eq := Eq.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let addZero := AddZeroClass.toAddZero.{u_5} M addZeroClass;
    let leftZero := OfNat.ofNat.{u_5} M 0 (Zero.toOfNat0.{u_5} M (AddZero.toZero.{u_5} M addZero));
    let addRightCancelMonoid :=
      AddCancelMonoid.toAddRightCancelMonoid.{(max u_5 u_6)} free addCancel;
    let addMonoid' := AddRightCancelMonoid.toAddMonoid.{(max u_5 u_6)} free addRightCancelMonoid;
    let tensorZero :=
      OfNat.ofNat.{(max u_5 u_6)} tensor 0
        (Zero.toOfNat0.{(max u_5 u_6)} tensor
          (instZeroTensorProduct.{u_5, u_6, u_1} R base M N leftAdd rightAdd leftModule
            rightModule));
    let addZeroClass' := AddMonoid.toAddZeroClass.{(max u_5 u_6)} free addMonoid';
    let addSemigroup := AddMonoid.toAddSemigroup.{(max u_5 u_6)} free addMonoid';
    let addInst := AddSemigroup.toAdd.{(max u_5 u_6)} free addSemigroup;
    let addZero' := AddZeroClass.toAddZero.{(max u_5 u_6)} free addZeroClass';
    let congruence := addConGen.{(max u_5 u_6)} free addInst eqv;
    let freeZero :=
      OfNat.ofNat.{(max u_5 u_6)} free 0
        (Zero.toOfNat0.{(max u_5 u_6)} free (AddZero.toZero.{(max u_5 u_6)} free addZero'));
    let includeEqv := AddConGen.Rel.of.{(max u_5 u_6)} free addInst eqv (word (makePair leftZero
      n));
    let setoid :=
      AddCon.toSetoid.{(max u_5 u_6)} free (AddZero.toAdd.{(max u_5 u_6)} free addZero') congruence;
    let sound := Quotient.sound'.{(max (u_5 + 1) (u_6 + 1))} free setoid; :
    eq (TensorProduct.tmul.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule
      leftZero n)
      tensorZero :=
  sound (word (makePair leftZero n)) freeZero
    (includeEqv freeZero
      (TensorProduct.Eqv.of_zero_left.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule
        rightModule n))
end_theorem

explicit_theorem
add_tmul.{u_1, u_5, u_6} {R : Type u_1}
    [_ as base : CommSemiring.{u_1} R]
    {M : Type u_5} {N : Type u_6}
    [_ as leftAdd : AddCommMonoid.{u_5} M]
    [_ as rightAdd : AddCommMonoid.{u_6} N]
    let semiring := CommSemiring.toSemiring.{u_1} R base;
    [_ as leftModule : Module.{u_1, u_5} R M semiring leftAdd]
    [_ as rightModule : Module.{u_1, u_6} R N semiring rightAdd]
    (m₁ : M)
    (m₂ : M)
    (n : N)
    let pair := Prod.{u_5, u_6} M N;
    let makePair := Prod.mk.{u_5, u_6} M N;
    let free := FreeAddMonoid.{(max u_6 u_5)} pair;
    let word := FreeAddMonoid.of.{(max u_5 u_6)} pair;
    let tensor := TensorProduct.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule;
    let addCancel := FreeAddMonoid.instAddCancelMonoid.{(max u_5 u_6)} pair;
    let eqv := TensorProduct.Eqv.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule;
    let tmul := TensorProduct.tmul.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule
      rightModule;
    let eq := Eq.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let add :=
      HAdd.hAdd.{u_5, u_5, u_5} M M M
        (instHAdd.{u_5} M
          (AddCommMagma.toAdd.{u_5} M
            (AddCommSemigroup.toAddCommMagma.{u_5} M
              (AddCommMonoid.toAddCommSemigroup.{u_5} M leftAdd))));
    let addRightCancelMonoid :=
      AddCancelMonoid.toAddRightCancelMonoid.{(max u_5 u_6)} free addCancel;
    let addMonoid := AddRightCancelMonoid.toAddMonoid.{(max u_5 u_6)} free addRightCancelMonoid;
    let addSemigroup := AddMonoid.toAddSemigroup.{(max u_5 u_6)} free addMonoid;
    let add' :=
      HAdd.hAdd.{(max u_5 u_6), (max u_5 u_6), (max u_5 u_6)} tensor tensor tensor
        (instHAdd.{(max u_5 u_6)} tensor
          (instAddTensorProduct.{u_5, u_6, u_1} R base M N leftAdd rightAdd leftModule
            rightModule));
    let addInst := AddSemigroup.toAdd.{(max u_5 u_6)} free addSemigroup;
    let congruence := addConGen.{(max u_5 u_6)} free addInst eqv;
    let add'' :=
      HAdd.hAdd.{(max u_5 u_6), (max u_5 u_6), (max u_5 u_6)} free free free
        (instHAdd.{(max u_5 u_6)} free addInst);
    let setoid := AddCon.toSetoid.{(max u_5 u_6)} free addInst congruence;
    let sound := Quotient.sound'.{(max (u_5 + 1) (u_6 + 1))} free setoid;
    let includeEqv :=
      AddConGen.Rel.of.{(max u_5 u_6)} free addInst eqv
        ((fun x1 : free => fun x2 : free => add'' x1 x2) (word (makePair m₁ n))
          (word (makePair m₂ n))); :
    eq (tmul (add m₁ m₂) n) (add' (tmul m₁ n) (tmul m₂ n)) :=
  Eq.symm.{(max (u_5 + 1) (u_6 + 1))} tensor (add' (tmul m₁ n) (tmul m₂ n)) (tmul (add m₁ m₂) n)
    (sound
      ((fun x1 : free => fun x2 : free => add'' x1 x2) (word (makePair m₁ n)) (word (makePair m₂
        n)))
      (word (makePair (add m₁ m₂) n))
      (includeEqv (word (makePair (add m₁ m₂) n))
        (TensorProduct.Eqv.of_add_left.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule
          rightModule m₁
          m₂ n)))
end_theorem

explicit_theorem @[simp]
tmul_zero.{u_1, u_5, u_6} {R : Type u_1}
    [_ as base : CommSemiring.{u_1} R]
    {M : Type u_5}
    (N : Type u_6)
    [_ as leftAdd : AddCommMonoid.{u_5} M]
    [_ as rightAdd : AddCommMonoid.{u_6} N]
    let semiring := CommSemiring.toSemiring.{u_1} R base;
    [_ as leftModule : Module.{u_1, u_5} R M semiring leftAdd]
    [_ as rightModule : Module.{u_1, u_6} R N semiring rightAdd]
    (m : M)
    let pair := Prod.{u_5, u_6} M N;
    let makePair := Prod.mk.{u_5, u_6} M N;
    let addMonoid := AddCommMonoid.toAddMonoid.{u_6} N rightAdd;
    let free := FreeAddMonoid.{(max u_6 u_5)} pair;
    let word := FreeAddMonoid.of.{(max u_5 u_6)} pair;
    let tensor := TensorProduct.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule;
    let addCancel := FreeAddMonoid.instAddCancelMonoid.{(max u_5 u_6)} pair;
    let eqv := TensorProduct.Eqv.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule;
    let addZeroClass := AddMonoid.toAddZeroClass.{u_6} N addMonoid;
    let eq := Eq.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let addZero := AddZeroClass.toAddZero.{u_6} N addZeroClass;
    let rightZero := OfNat.ofNat.{u_6} N 0 (Zero.toOfNat0.{u_6} N (AddZero.toZero.{u_6} N addZero));
    let addRightCancelMonoid :=
      AddCancelMonoid.toAddRightCancelMonoid.{(max u_5 u_6)} free addCancel;
    let addMonoid' := AddRightCancelMonoid.toAddMonoid.{(max u_5 u_6)} free addRightCancelMonoid;
    let tensorZero :=
      OfNat.ofNat.{(max u_5 u_6)} tensor 0
        (Zero.toOfNat0.{(max u_5 u_6)} tensor
          (instZeroTensorProduct.{u_5, u_6, u_1} R base M N leftAdd rightAdd leftModule
            rightModule));
    let addZeroClass' := AddMonoid.toAddZeroClass.{(max u_5 u_6)} free addMonoid';
    let addSemigroup := AddMonoid.toAddSemigroup.{(max u_5 u_6)} free addMonoid';
    let addInst := AddSemigroup.toAdd.{(max u_5 u_6)} free addSemigroup;
    let addZero' := AddZeroClass.toAddZero.{(max u_5 u_6)} free addZeroClass';
    let congruence := addConGen.{(max u_5 u_6)} free addInst eqv;
    let freeZero :=
      OfNat.ofNat.{(max u_5 u_6)} free 0
        (Zero.toOfNat0.{(max u_5 u_6)} free (AddZero.toZero.{(max u_5 u_6)} free addZero'));
    let includeEqv := AddConGen.Rel.of.{(max u_5 u_6)} free addInst eqv (word (makePair m
      rightZero));
    let setoid :=
      AddCon.toSetoid.{(max u_5 u_6)} free (AddZero.toAdd.{(max u_5 u_6)} free addZero') congruence;
    let sound := Quotient.sound'.{(max (u_5 + 1) (u_6 + 1))} free setoid; :
    eq (TensorProduct.tmul.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule m
      rightZero)
      tensorZero :=
  sound (word (makePair m rightZero)) freeZero
    (includeEqv freeZero
      (TensorProduct.Eqv.of_zero_right.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule
        rightModule m))
end_theorem

explicit_theorem
tmul_add.{u_1, u_5, u_6} {R : Type u_1}
    [_ as base : CommSemiring.{u_1} R]
    {M : Type u_5} {N : Type u_6}
    [_ as leftAdd : AddCommMonoid.{u_5} M]
    [_ as rightAdd : AddCommMonoid.{u_6} N]
    let semiring := CommSemiring.toSemiring.{u_1} R base;
    [_ as leftModule : Module.{u_1, u_5} R M semiring leftAdd]
    [_ as rightModule : Module.{u_1, u_6} R N semiring rightAdd]
    (m : M)
    (n₁ : N)
    (n₂ : N)
    let pair := Prod.{u_5, u_6} M N;
    let makePair := Prod.mk.{u_5, u_6} M N;
    let free := FreeAddMonoid.{(max u_6 u_5)} pair;
    let word := FreeAddMonoid.of.{(max u_5 u_6)} pair;
    let tensor := TensorProduct.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule;
    let addCancel := FreeAddMonoid.instAddCancelMonoid.{(max u_5 u_6)} pair;
    let eqv := TensorProduct.Eqv.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule rightModule;
    let tmul := TensorProduct.tmul.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule
      rightModule;
    let eq := Eq.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let add :=
      HAdd.hAdd.{u_6, u_6, u_6} N N N
        (instHAdd.{u_6} N
          (AddCommMagma.toAdd.{u_6} N
            (AddCommSemigroup.toAddCommMagma.{u_6} N
              (AddCommMonoid.toAddCommSemigroup.{u_6} N rightAdd))));
    let addRightCancelMonoid :=
      AddCancelMonoid.toAddRightCancelMonoid.{(max u_5 u_6)} free addCancel;
    let addMonoid := AddRightCancelMonoid.toAddMonoid.{(max u_5 u_6)} free addRightCancelMonoid;
    let addSemigroup := AddMonoid.toAddSemigroup.{(max u_5 u_6)} free addMonoid;
    let add' :=
      HAdd.hAdd.{(max u_5 u_6), (max u_5 u_6), (max u_5 u_6)} tensor tensor tensor
        (instHAdd.{(max u_5 u_6)} tensor
          (instAddTensorProduct.{u_5, u_6, u_1} R base M N leftAdd rightAdd leftModule
            rightModule));
    let addInst := AddSemigroup.toAdd.{(max u_5 u_6)} free addSemigroup;
    let congruence := addConGen.{(max u_5 u_6)} free addInst eqv;
    let add'' :=
      HAdd.hAdd.{(max u_5 u_6), (max u_5 u_6), (max u_5 u_6)} free free free
        (instHAdd.{(max u_5 u_6)} free addInst);
    let setoid := AddCon.toSetoid.{(max u_5 u_6)} free addInst congruence;
    let sound := Quotient.sound'.{(max (u_5 + 1) (u_6 + 1))} free setoid;
    let includeEqv :=
      AddConGen.Rel.of.{(max u_5 u_6)} free addInst eqv
        ((fun x1 : free => fun x2 : free => add'' x1 x2) (word (makePair m n₁))
          (word (makePair m n₂))); :
    eq (tmul m (add n₁ n₂)) (add' (tmul m n₁) (tmul m n₂)) :=
  Eq.symm.{(max (u_5 + 1) (u_6 + 1))} tensor (add' (tmul m n₁) (tmul m n₂)) (tmul m (add n₁ n₂))
    (sound
      ((fun x1 : free => fun x2 : free => add'' x1 x2) (word (makePair m n₁)) (word (makePair m
        n₂)))
      (word (makePair m (add n₁ n₂)))
      (includeEqv (word (makePair m (add n₁ n₂)))
        (TensorProduct.Eqv.of_add_right.{u_1, u_5, u_6} R base M N leftAdd rightAdd leftModule
          rightModule m
          n₁ n₂)))
end_theorem

explicit_theorem protected
inductionOn.{u_1, u_5, u_6} {R : Type u_1}
    [_ as commSemiring : CommSemiring.{u_1} R]
    {M : Type u_5} {N : Type u_6}
    [_ as addM : AddCommMonoid.{u_5} M]
    [_ as addN : AddCommMonoid.{u_6} N]
    let semiring := CommSemiring.toSemiring.{u_1} R commSemiring;
    [_ as moduleRM : Module.{u_1, u_5} R M semiring addM]
    [_ as moduleRN : Module.{u_1, u_6} R N semiring addN]
    let tensor := TensorProduct.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    {motive : tensor → Prop}
    (z : tensor)
    let tmul' := TensorProduct.tmul.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    (tmul : ∀ x : M, ∀ y : N, motive (tmul' x y))
    let add' :=
      HAdd.hAdd.{(max u_5 u_6), (max u_5 u_6), (max u_5 u_6)} tensor tensor tensor
        (instHAdd.{(max u_5 u_6)} tensor
          (instAddTensorProduct.{u_5, u_6, u_1} R commSemiring M N addM addN moduleRM moduleRN));
    (add : ∀ x : tensor, ∀ y : tensor, (motive x) → (motive y) → motive (add' x y))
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
    let quotientMap := AddCon.toQuotient.{(max u_5 u_6)} free freeAdd congruence;
    let zeroM := OfNat.ofNat.{u_5} M 0
      (Zero.toOfNat0.{u_5} M (AddZero.toZero.{u_5} M
        (AddZeroClass.toAddZero.{u_5} M (AddMonoid.toAddZeroClass.{u_5} M
          (AddCommMonoid.toAddMonoid.{u_5} M addM)))));
    let zeroN := OfNat.ofNat.{u_6} N 0
      (Zero.toOfNat0.{u_6} N (AddZero.toZero.{u_6} N
        (AddZeroClass.toAddZero.{u_6} N (AddMonoid.toAddZeroClass.{u_6} N
          (AddCommMonoid.toAddMonoid.{u_6} N addN)))));
    let zeroTensor := OfNat.ofNat.{(max u_5 u_6)} tensor 0
      (Zero.toOfNat0.{(max u_5 u_6)} tensor
        (instZeroTensorProduct.{u_5, u_6, u_1} R commSemiring M N addM addN moduleRM moduleRN));
    let fst := Prod.fst.{u_5, u_6} M N;
    let snd := Prod.snd.{u_5, u_6} M N; :
    motive z :=
  AddCon.induction_on.{(max u_5 u_6)} free freeAdd congruence motive z
    (fun x : free =>
      FreeAddMonoid.recOn.{(max u_5 u_6), 0} factors (fun y : free => motive (quotientMap y)) x
        (Eq.mp.{0} (motive (tmul' zeroM zeroN)) (motive zeroTensor)
          (congrArg.{(max (u_5 + 1) (u_6 + 1)), 1} tensor Prop (tmul' zeroM zeroN) zeroTensor motive
            (TensorProduct.tmul_zero.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN
              zeroM)) (tmul zeroM zeroN))
        (fun p : factors => fun y : free => fun ih : motive (quotientMap y) =>
          add (tmul' (fst p) (snd p)) (quotientMap y) (tmul (fst p) (snd p)) ih))
end_theorem

attribute [elab_as_elim, induction_eliminator] TensorProduct.inductionOn

explicit_theorem protected
induction_on.{u_1, u_5, u_6} {R : Type u_1}
    [_ as commSemiring : CommSemiring.{u_1} R]
    {M : Type u_5} {N : Type u_6}
    [_ as addM : AddCommMonoid.{u_5} M]
    [_ as addN : AddCommMonoid.{u_6} N]
    let semiring := CommSemiring.toSemiring.{u_1} R commSemiring;
    [_ as moduleRM : Module.{u_1, u_5} R M semiring addM]
    [_ as moduleRN : Module.{u_1, u_6} R N semiring addN]
    let tensor := TensorProduct.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    {motive : tensor → Prop}
    (z : tensor)
    let zeroTensor :=
      OfNat.ofNat.{(max u_5 u_6)} tensor 0
        (Zero.toOfNat0.{(max u_5 u_6)} tensor
          (instZeroTensorProduct.{u_5, u_6, u_1} R commSemiring M N addM addN moduleRM moduleRN));
    (zero : motive zeroTensor)
    (tmul :
      ∀ x : M,
        ∀ y : N,
          motive
            (TensorProduct.tmul.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN x y))
    let add' :=
      HAdd.hAdd.{(max u_5 u_6), (max u_5 u_6), (max u_5 u_6)} tensor tensor tensor
        (instHAdd.{(max u_5 u_6)} tensor
          (instAddTensorProduct.{u_5, u_6, u_1} R commSemiring M N addM addN moduleRM moduleRN));
    (add : ∀ x : tensor, ∀ y : tensor, (motive x) → (motive y) → motive (add' x y)) :
    motive z :=
  TensorProduct.inductionOn.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN
    (fun x : tensor => motive x) z tmul add
end_theorem

attribute [deprecated "Use `TensorProduction.inductionOn` instead" (since := "2026-09-07")]
  TensorProduct.induction_on

explicit_instance computable
uniqueLeft.{u_1, u_5, u_6} {R : Type u_1}
    [_ as commSemiring : CommSemiring.{u_1} R]
    {M : Type u_5} {N : Type u_6}
    [_ as addM : AddCommMonoid.{u_5} M]
    [_ as addN : AddCommMonoid.{u_6} N]
    let semiring := CommSemiring.toSemiring.{u_1} R commSemiring;
    [_ as moduleRM : Module.{u_1, u_5} R M semiring addM]
    [_ as moduleRN : Module.{u_1, u_6} R N semiring addN]
    [_ as subsingleton : Subsingleton.{(u_5 + 1)} M]
    let addMonoid := AddCommMonoid.toAddMonoid.{u_5} M addM;
    let addZero := AddMonoid.toAddZeroClass.{u_5} M addMonoid;
    let tensor := TensorProduct.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let tmul := TensorProduct.tmul.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let tensorAdd :=
      instAddTensorProduct.{u_5, u_6, u_1} R commSemiring M N addM addN moduleRM moduleRN;
    let tensorZero :=
      instZeroTensorProduct.{u_5, u_6, u_1} R commSemiring M N addM addN moduleRM moduleRN;
    let addZeroOps := AddZeroClass.toAddZero.{u_5} M addZero;
    let eq := Eq.{(max (u_6 + 1) (u_5 + 1))} tensor;
    let trans := Eq.trans.{((max u_5 u_6) + 1)} tensor;
    let trans' := Eq.trans.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let congr := congrArg.{(u_5 + 1), (max (u_6 + 1) (u_5 + 1))} M tensor;
    let zeroInst := AddZero.toZero.{u_5} M addZeroOps;
    let zeroM := OfNat.ofNat.{u_5} M 0 (Zero.toOfNat0.{u_5} M zeroInst);
    let zeroTensor :=
      OfNat.ofNat.{(max u_5 u_6)} tensor 0 (Zero.toOfNat0.{(max u_5 u_6)} tensor tensorZero);
    let zeroTensor' :=
      OfNat.ofNat.{(max u_6 u_5)} tensor 0 (Zero.toOfNat0.{(max u_6 u_5)} tensor tensorZero);
    let congr₂ :=
      congrArg₂.{((max u_5 u_6) + 1), ((max u_5 u_6) + 1), ((max u_5 u_6) + 1)}
        tensor tensor tensor;
    let add :=
      HAdd.hAdd.{(max u_5 u_6), (max u_5 u_6), (max u_5 u_6)} tensor tensor tensor
        (instHAdd.{(max u_5 u_6)} tensor tensorAdd); :
    Unique.{(max (u_6 + 1) (u_5 + 1))} tensor :=
  Unique.mk.{(max (u_5 + 1) (u_6 + 1))} tensor
    (Inhabited.mk.{(max (u_5 + 1) (u_6 + 1))} tensor zeroTensor)
    (fun z : tensor =>
      TensorProduct.inductionOn.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN
        (fun t : tensor => eq t zeroTensor') z
        (fun m : M =>
          fun n : N =>
            trans' (tmul m n) (tmul zeroM n) zeroTensor'
              (congr m zeroM (fun m' : M => tmul m' n)
                (Subsingleton.elim.{(u_5 + 1)} M subsingleton m zeroM))
              (TensorProduct.zero_tmul.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM
                moduleRN n))
        (fun x : tensor =>
          fun y : tensor =>
            fun hx : eq x zeroTensor' =>
              fun hy : eq y zeroTensor' =>
                trans (add x y) (add zeroTensor' zeroTensor') zeroTensor'
                  (congr₂ (fun x1 : tensor => fun x2 : tensor => add x1 x2) x zeroTensor' y
                    zeroTensor'
                    hx hy)
                  (add_zero.{(max u_5 u_6)} tensor
                    (instAddZeroClassTensorProduct.{u_5, u_6, u_1} R commSemiring M N addM addN
                      moduleRM moduleRN) zeroTensor)))
end_theorem

explicit_instance computable
uniqueRight.{u_1, u_5, u_6} {R : Type u_1}
    [_ as commSemiring : CommSemiring.{u_1} R]
    {M : Type u_5} {N : Type u_6}
    [_ as addM : AddCommMonoid.{u_5} M]
    [_ as addN : AddCommMonoid.{u_6} N]
    let semiring := CommSemiring.toSemiring.{u_1} R commSemiring;
    [_ as moduleRM : Module.{u_1, u_5} R M semiring addM]
    [_ as moduleRN : Module.{u_1, u_6} R N semiring addN]
    [_ as subsingleton : Subsingleton.{(u_6 + 1)} N]
    let addMonoid := AddCommMonoid.toAddMonoid.{u_6} N addN;
    let addZero := AddMonoid.toAddZeroClass.{u_6} N addMonoid;
    let tensor := TensorProduct.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let tmul := TensorProduct.tmul.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN;
    let tensorAdd :=
      instAddTensorProduct.{u_5, u_6, u_1} R commSemiring M N addM addN moduleRM moduleRN;
    let tensorZero :=
      instZeroTensorProduct.{u_5, u_6, u_1} R commSemiring M N addM addN moduleRM moduleRN;
    let addZeroOps := AddZeroClass.toAddZero.{u_6} N addZero;
    let eq := Eq.{(max (u_6 + 1) (u_5 + 1))} tensor;
    let trans := Eq.trans.{((max u_5 u_6) + 1)} tensor;
    let trans' := Eq.trans.{(max (u_5 + 1) (u_6 + 1))} tensor;
    let congr := congrArg.{(u_6 + 1), (max (u_6 + 1) (u_5 + 1))} N tensor;
    let zeroInst := AddZero.toZero.{u_6} N addZeroOps;
    let zeroN := OfNat.ofNat.{u_6} N 0 (Zero.toOfNat0.{u_6} N zeroInst);
    let zeroTensor :=
      OfNat.ofNat.{(max u_5 u_6)} tensor 0 (Zero.toOfNat0.{(max u_5 u_6)} tensor tensorZero);
    let zeroTensor' :=
      OfNat.ofNat.{(max u_6 u_5)} tensor 0 (Zero.toOfNat0.{(max u_6 u_5)} tensor tensorZero);
    let congr₂ :=
      congrArg₂.{((max u_5 u_6) + 1), ((max u_5 u_6) + 1), ((max u_5 u_6) + 1)}
        tensor tensor tensor;
    let add :=
      HAdd.hAdd.{(max u_5 u_6), (max u_5 u_6), (max u_5 u_6)} tensor tensor tensor
        (instHAdd.{(max u_5 u_6)} tensor tensorAdd); :
    Unique.{(max (u_6 + 1) (u_5 + 1))} tensor :=
  Unique.mk.{(max (u_5 + 1) (u_6 + 1))} tensor
    (Inhabited.mk.{(max (u_5 + 1) (u_6 + 1))} tensor zeroTensor)
    (fun z : tensor =>
      TensorProduct.inductionOn.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM moduleRN
        (fun t : tensor => eq t zeroTensor') z
        (fun m : M =>
          fun n : N =>
            trans' (tmul m n) (tmul m zeroN) zeroTensor'
              (congr n zeroN (fun n' : N => tmul m n')
                (Subsingleton.elim.{(u_6 + 1)} N subsingleton n zeroN))
              (TensorProduct.tmul_zero.{u_1, u_5, u_6} R commSemiring M N addM addN moduleRM
                moduleRN m))
        (fun x : tensor =>
          fun y : tensor =>
            fun hx : eq x zeroTensor' =>
              fun hy : eq y zeroTensor' =>
                trans (add x y) (add zeroTensor' zeroTensor') zeroTensor'
                  (congr₂ (fun x1 : tensor => fun x2 : tensor => add x1 x2) x zeroTensor' y
                    zeroTensor'
                    hx hy)
                  (add_zero.{(max u_5 u_6)} tensor
                    (instAddZeroClassTensorProduct.{u_5, u_6, u_1} R commSemiring M N addM addN
                      moduleRM moduleRN) zeroTensor)))
end_theorem

end TensorProduct
