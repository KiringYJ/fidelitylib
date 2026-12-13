/-
Copyright (c) 2018 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau, Yury Kudryashov
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
meta import Mathlib.Lean.Elab.PriorityIndependent.ExplicitTheorems

/-!
# Algebras over commutative semirings

In this file we define associative unital `Algebra`s over commutative (semi)rings.

* algebra homomorphisms `AlgHom` are defined in `Mathlib/Algebra/Algebra/Hom.lean`;

* algebra equivalences `AlgEquiv` are defined in `Mathlib/Algebra/Algebra/Equiv.lean`;

* `Subalgebra`s are defined in `Mathlib/Algebra/Algebra/Subalgebra/Basic.lean`;

* The category `AlgCat R` of `R`-algebras is defined in the file
  `Mathlib/Algebra/Category/AlgCat/Basic.lean`.

See the implementation notes for remarks about non-associative and non-unital algebras.

## Main definitions:

* `Algebra R A`: the algebra typeclass.
* `algebraMap R A : R →+* A`: the canonical map from `R` to `A`, as a `RingHom`. This is the
  explicit map attached to the chosen algebra structure. It is also available as:
  * `Algebra.linearMap R A : R →ₗ[R] A`, a `LinearMap`.
  * `Algebra.ofId R A : R →ₐ[R] A`, an `AlgHom` (defined in a later file).

## Implementation notes

Given a commutative (semi)ring `R`, there are two ways to define an `R`-algebra structure on a
(possibly noncommutative) (semi)ring `A`:
* By endowing `A` with a morphism of rings `R →+* A` denoted `algebraMap R A` which lands in the
  center of `A`.
* By requiring `A` be an `R`-module such that the action associates and commutes with multiplication
  as `r • (a₁ * a₂) = (r • a₁) * a₂ = a₁ * (r • a₂)`.

We define `Algebra R A` in a way that subsumes both definitions, by extending `SMul R A` and
requiring that this scalar action `r • x` must agree with left multiplication by the image of the
structure morphism `algebraMap R A r * x`.

As a result, there are two ways to talk about an `R`-algebra `A` when `A` is a semiring:
1. ```lean
   variable [CommSemiring R] [Semiring A]
   variable [Algebra R A]
   ```
2. ```lean
   variable [CommSemiring R] [Semiring A]
   variable [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
   ```

The first approach implies the second via typeclass search; so any lemma stated with the second set
of arguments will automatically apply to the first set. Typeclass search does not know that the
second approach implies the first, but this can be shown with:
```lean
example {R A : Type*} [CommSemiring R] [Semiring A]
  [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] : Algebra R A :=
Algebra.ofModule smul_mul_assoc mul_smul_comm
```

The advantage of the first approach is that `algebraMap R A` is available, and `AlgHom R A B` and
`Subalgebra R A` can be used. For concrete `R` and `A`, `algebraMap R A` is often definitionally
convenient.

The advantage of the second approach is that `CommSemiring R`, `Semiring A`, and `Module R A` can
all be relaxed independently; for instance, this allows us to:
* Replace `Semiring A` with `NonUnitalNonAssocSemiring A` in order to describe non-unital and/or
  non-associative algebras.
* Replace `CommSemiring R` and `Module R A` with `CommGroup R'` and `DistribMulAction R' A`,
  which when `R' = Rˣ` lets us talk about the "algebra-like" action of `Rˣ` on an
  `R`-algebra `A`.

While `AlgHom R A B` cannot be used in the second approach, `NonUnitalAlgHom R A B` still can.

You should always use the first approach when working with associative unital algebras, and mimic
the second approach only when you need to weaken a condition on either `R` or `A`.

-/

@[expose] public section

assert_not_exists Field Finset Module.End

universe u v w u₁ v₁

/-- An associative unital `R`-algebra is a semiring `A` equipped with a map into its center `R → A`.

See the implementation notes in this file for discussion of the details of this definition.
-/
class Algebra (R : Type u) (A : Type v) [CommSemiring R] [Semiring A] extends SMul R A where
  /-- Embedding `R →+* A` given by `Algebra` structure. -/
  algebraMap (R) (A) : field_type% (R A sR sA) [] .{u, v}
    RingHom.{u, v} R A (Semiring.toNonAssocSemiring.{u} R (CommSemiring.toSemiring.{u} R sR))
      (Semiring.toNonAssocSemiring.{v} A sA)
  end_field
  commutes' : field_type% (R A sR sA) [algebraMap] .{u, v}
    let opsR := Semiring.toNonAssocSemiring.{u} R (CommSemiring.toSemiring.{u} R sR);
    let opsA := Semiring.toNonAssocSemiring.{v} A sA;
    let map := DFunLike.coe.{(max (u + 1) (v + 1)), (u + 1), (v + 1)}
      (RingHom.{u, v} R A opsR opsA) R (fun x : R => A)
      (RingHom.instFunLike.{u, v} R A opsR opsA) algebraMap;
    let mul := HMul.hMul.{v, v, v} A A A
      (instHMul.{v} A (Distrib.toMul.{v} A (instDistribOfSemiring.{v} A sA)));
    ∀ r : R, ∀ x : A, Eq.{(v + 1)} A (mul (map r) x) (mul x (map r))
  end_field
  smul_def' : field_type% (R A sR sA) [toSMul algebraMap] .{u, v}
    let opsR := Semiring.toNonAssocSemiring.{u} R (CommSemiring.toSemiring.{u} R sR);
    let opsA := Semiring.toNonAssocSemiring.{v} A sA;
    let map := DFunLike.coe.{(max (u + 1) (v + 1)), (u + 1), (v + 1)}
      (RingHom.{u, v} R A opsR opsA) R (fun x : R => A)
      (RingHom.instFunLike.{u, v} R A opsR opsA) algebraMap;
    let mul := HMul.hMul.{v, v, v} A A A
      (instHMul.{v} A (Distrib.toMul.{v} A (instDistribOfSemiring.{v} A sA)));
    let smul := HSMul.hSMul.{u, v, v} R A A (instHSMul.{u, v} R A toSMul);
    ∀ r : R, ∀ x : A, Eq.{(v + 1)} A (smul r x) (mul (map r) x)
  end_field

export Algebra (algebraMap)

explicit_theorem
Algebra.subsingleton.{u, v} (R : Type u) (A : Type v)
    [sR : CommSemiring.{u} R] [sA : Semiring.{v} A] [algebra : Algebra.{u, v} R A sR sA]
    [trivial : Subsingleton.{(u + 1)} R]
    let opsR := Semiring.toNonAssocSemiring.{u} R (CommSemiring.toSemiring.{u} R sR);
    let opsA := Semiring.toNonAssocSemiring.{v} A sA; :
    Subsingleton.{(v + 1)} A :=
  RingHom.codomain_trivial.{u, v} R A opsR opsA
    (Algebra.algebraMap.{u, v} R A sR sA algebra) trivial
end_theorem

explicit_abbrev
/-- Creating an algebra from a morphism to the center of a semiring.
See note [reducible non-instances].

*Warning:* In general this should not be used if `S` already has a `SMul R S`
instance, since this creates another `SMul R S` instance from the supplied `RingHom` and
this will likely create a diamond. -/
RingHom.toAlgebra'.{u_1, u_2} {R : Type u_1} {S : Type u_2}
    [_ as sR : CommSemiring.{u_1} R] [_ as sS : Semiring.{u_2} S]
    let opsR := Semiring.toNonAssocSemiring.{u_1} R (CommSemiring.toSemiring.{u_1} R sR);
    let opsS := Semiring.toNonAssocSemiring.{u_2} S sS;
    let hom := RingHom.{u_1, u_2} R S opsR opsS;
    (i : hom)
    let map := DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (u_1 + 1), (u_2 + 1)}
      hom R (fun x : R => S) (RingHom.instFunLike.{u_1, u_2} R S opsR opsS) i;
    let mul := HMul.hMul.{u_2, u_2, u_2} S S S
      (instHMul.{u_2} S (Distrib.toMul.{u_2} S (instDistribOfSemiring.{u_2} S sS)));
    (h : ∀ c : R, ∀ x : S, Eq.{(u_2 + 1)} S (mul (map c) x) (mul x (map c)))
    let action := SMul.mk.{u_1, u_2} R S (fun c : R => fun x : S => mul (map c) x); :
    Algebra.{u_1, u_2} R S sR sS :=
  Algebra.mk.{u_1, u_2} R S sR sS action i h
    (fun c : R => fun x : S => rfl.{(u_2 + 1)} S (mul (map c) x))
end_def

explicit_theorem
/-- The induced action multiplies by the image of the scalar. -/
RingHom.smul_toAlgebra'.{u_1, u_2} {R : Type u_1} {S : Type u_2}
    [_ as sR : CommSemiring.{u_1} R] [_ as sS : Semiring.{u_2} S]
    let opsR := Semiring.toNonAssocSemiring.{u_1} R (CommSemiring.toSemiring.{u_1} R sR);
    let opsS := Semiring.toNonAssocSemiring.{u_2} S sS;
    let hom := RingHom.{u_1, u_2} R S opsR opsS;
    (i : hom)
    let map := DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (u_1 + 1), (u_2 + 1)}
      hom R (fun x : R => S) (RingHom.instFunLike.{u_1, u_2} R S opsR opsS) i;
    let mul := HMul.hMul.{u_2, u_2, u_2} S S S
      (instHMul.{u_2} S (Distrib.toMul.{u_2} S (instDistribOfSemiring.{u_2} S sS)));
    (h : ∀ c : R, ∀ x : S, Eq.{(u_2 + 1)} S (mul (map c) x) (mul x (map c)))
    let induced := RingHom.toAlgebra'.{u_1, u_2} R S sR sS i h;
    let act := HSMul.hSMul.{u_1, u_2, u_2} R S S;
    (r : R) (s : S) :
    have alg : Algebra.{u_1, u_2} R S sR sS := induced;
    Eq.{(u_2 + 1)} S (act
      (instHSMul.{u_1, u_2} R S (Algebra.toSMul.{u_1, u_2} R S sR sS alg)) r s)
      (mul (map r) s) :=
  rfl.{(u_2 + 1)} S (act
    (instHSMul.{u_1, u_2} R S (Algebra.toSMul.{u_1, u_2} R S sR sS induced)) r s)
end_theorem

explicit_theorem
/-- The algebra structure induced by a semiring homomorphism with central image has that
homomorphism as its algebra map. -/
RingHom.algebraMap_toAlgebra'.{u_1, u_2} {R : Type u_1} {S : Type u_2}
    [sR : CommSemiring.{u_1} R] [sS : Semiring.{u_2} S]
    let opsR := Semiring.toNonAssocSemiring.{u_1} R (CommSemiring.toSemiring.{u_1} R sR);
    let opsS := Semiring.toNonAssocSemiring.{u_2} S sS;
    let hom := RingHom.{u_1, u_2} R S opsR opsS;
    (i : hom)
    let map := DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (u_1 + 1), (u_2 + 1)}
      hom R (fun _r : R => S) (RingHom.instFunLike.{u_1, u_2} R S opsR opsS) i;
    let mul := HMul.hMul.{u_2, u_2, u_2} S S S
      (instHMul.{u_2} S (Distrib.toMul.{u_2} S (instDistribOfSemiring.{u_2} S sS)));
    (h : ∀ c : R, ∀ x : S, Eq.{(u_2 + 1)} S (mul (map c) x) (mul x (map c)))
    let algebra := RingHom.toAlgebra'.{u_1, u_2} R S sR sS i h;
    let inducedMap := Algebra.algebraMap.{u_1, u_2} R S sR sS algebra; :
    Eq.{(max (u_1 + 1) (u_2 + 1))} hom inducedMap i :=
  rfl.{(max (u_1 + 1) (u_2 + 1))} hom inducedMap
end_theorem

explicit_abbrev
/-- Creating an algebra from a morphism to a commutative semiring.
See note [reducible non-instances].

*Warning:* In general this should not be used if `S` already has a `SMul R S`
instance, since this creates another `SMul R S` instance from the supplied `RingHom` and
this will likely create a diamond. -/
RingHom.toAlgebra.{u_1, u_2} {R : Type u_1} {S : Type u_2}
    [_ as sR : CommSemiring.{u_1} R] [_ as sS : CommSemiring.{u_2} S]
    let semiringS := CommSemiring.toSemiring.{u_2} S sS;
    let opsR := Semiring.toNonAssocSemiring.{u_1} R (CommSemiring.toSemiring.{u_1} R sR);
    let opsS := Semiring.toNonAssocSemiring.{u_2} S semiringS;
    let hom := RingHom.{u_1, u_2} R S opsR opsS;
    (i : hom)
    let map := DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (u_1 + 1), (u_2 + 1)}
      hom R (fun x : R => S) (RingHom.instFunLike.{u_1, u_2} R S opsR opsS) i;
    let monoidS := CommSemiring.toCommMonoid.{u_2} S sS;
    let semigroupS := CommMonoid.toCommSemigroup.{u_2} S monoidS;
    let comm := CommSemigroup.toCommMagma.{u_2} S semigroupS; :
    Algebra.{u_1, u_2} R S sR semiringS :=
  RingHom.toAlgebra'.{u_1, u_2} R S sR semiringS i
    (fun r : R => mul_comm.{u_2} S comm (map r))
end_def

explicit_theorem
RingHom.smul_toAlgebra.{u_1, u_2} {R : Type u_1} {S : Type u_2}
    [_ as sR : CommSemiring.{u_1} R] [_ as sS : CommSemiring.{u_2} S]
    let semiringS := CommSemiring.toSemiring.{u_2} S sS;
    let opsR := Semiring.toNonAssocSemiring.{u_1} R (CommSemiring.toSemiring.{u_1} R sR);
    let opsS := Semiring.toNonAssocSemiring.{u_2} S semiringS;
    let hom := RingHom.{u_1, u_2} R S opsR opsS;
    (i : hom)
    let map := DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (u_1 + 1), (u_2 + 1)}
      hom R (fun x : R => S) (RingHom.instFunLike.{u_1, u_2} R S opsR opsS) i;
    let mul := HMul.hMul.{u_2, u_2, u_2} S S S
      (instHMul.{u_2} S (Distrib.toMul.{u_2} S (instDistribOfSemiring.{u_2} S semiringS)));
    let induced := RingHom.toAlgebra.{u_1, u_2} R S sR sS i;
    let act := HSMul.hSMul.{u_1, u_2, u_2} R S S;
    (r : R) (s : S) :
    have alg : Algebra.{u_1, u_2} R S sR semiringS := induced;
    Eq.{(u_2 + 1)} S (act
      (instHSMul.{u_1, u_2} R S (Algebra.toSMul.{u_1, u_2} R S sR semiringS alg)) r s)
      (mul (map r) s) :=
  rfl.{(u_2 + 1)} S (act
    (instHSMul.{u_1, u_2} R S (Algebra.toSMul.{u_1, u_2} R S sR semiringS induced)) r s)
end_theorem

explicit_theorem
RingHom.algebraMap_toAlgebra.{u_1, u_2} {R : Type u_1} {S : Type u_2}
    [sR : CommSemiring.{u_1} R] [sS : CommSemiring.{u_2} S]
    let semiringS := CommSemiring.toSemiring.{u_2} S sS;
    let opsR := Semiring.toNonAssocSemiring.{u_1} R (CommSemiring.toSemiring.{u_1} R sR);
    let opsS := Semiring.toNonAssocSemiring.{u_2} S semiringS;
    let hom := RingHom.{u_1, u_2} R S opsR opsS;
    (i : hom)
    let algebra := RingHom.toAlgebra.{u_1, u_2} R S sR sS i;
    let inducedMap := Algebra.algebraMap.{u_1, u_2} R S sR semiringS algebra; :
    Eq.{(max (u_1 + 1) (u_2 + 1))} hom inducedMap i :=
  rfl.{(max (u_1 + 1) (u_2 + 1))} hom inducedMap
end_theorem

namespace Algebra

explicit_abbrev
/-- Let `R` be a commutative semiring, let `A` be a semiring with a `Module R` structure.
If `(r • 1) * x = x * (r • 1) = r • x` for all `r : R` and `x : A`, then `A` is an `Algebra`
over `R`.

See note [reducible non-instances]. -/
ofModule'.{u, w} {R : Type u} {A : Type w}
    [_ as sR : CommSemiring.{u} R] [_ as sA : Semiring.{w} A]
    let semiringR := CommSemiring.toSemiring.{u} R sR;
    let addA := Semiring.toAddCommMonoid.{w} A sA;
    [_ as m : Module.{u, w} R A semiringR addA]
    let opsR := Semiring.toNonAssocSemiring.{u} R semiringR;
    let opsA := Semiring.toNonAssocSemiring.{w} A sA;
    let addCommOneA := NonAssocSemiring.toAddCommMonoidWithOne.{w} A opsA;
    let addOneA := AddCommMonoidWithOne.toAddMonoidWithOne.{w} A addCommOneA;
    let addMonoidA := AddMonoidWithOne.toAddMonoid.{w} A addOneA;
    let addZeroClassA := AddMonoid.toAddZeroClass.{w} A addMonoidA;
    let addZeroA := AddZeroClass.toAddZero.{w} A addZeroClassA;
    let zeroA := AddZero.toZero.{w} A addZeroA;
    let monoidR := Semiring.toMonoid.{u} R semiringR;
    let semigroupR := Monoid.toSemigroup.{u} R monoidR;
    let distribAction := Module.toDistribMulAction.{u, w} R A semiringR addA m;
    let distribSmul := DistribMulAction.toDistribSMul.{u, w} R A monoidR addMonoidA distribAction;
    let smulZero := DistribSMul.toSMulZeroClass.{u, w} R A addZeroClassA distribSmul;
    let smulInst := SMulZeroClass.toSMul.{u, w} R A zeroA smulZero;
    let smul := HSMul.hSMul.{u, w, w} R A A (instHSMul.{u, w} R A smulInst);
    let oneA := OfNat.ofNat.{w} A 1
      (One.toOfNat1.{w} A (AddMonoidWithOne.toOne.{w} A addOneA));
    let mulA := HMul.hMul.{w, w, w} A A A
      (instHMul.{w} A (Distrib.toMul.{w} A (instDistribOfSemiring.{w} A sA)));
    let mulR := HMul.hMul.{u, u, u} R R R
      (instHMul.{u} R (Semigroup.toMul.{u} R semigroupR));
    let mulZeroOneR := NonAssocSemiring.toMulZeroOneClass.{u} R opsR;
    let mulZeroOneA := NonAssocSemiring.toMulZeroOneClass.{w} A opsA;
    let mulOneClassR := MulZeroOneClass.toMulOneClass.{u} R mulZeroOneR;
    let mulOneClassA := MulZeroOneClass.toMulOneClass.{w} A mulZeroOneA;
    let mulOneR := MulOneClass.toMulOne.{u} R mulOneClassR;
    let mulOneA := MulOneClass.toMulOne.{w} A mulOneClassA;
    let oneInstR := MulOne.toOne.{u} R mulOneR;
    let oneInstA := MulOne.toOne.{w} A mulOneA;
    let mulAction := DistribMulAction.toMulAction.{u, w} R A monoidR addMonoidA distribAction;
    let semigroupAction := MulAction.toSemigroupAction.{u, w} R A monoidR mulAction;
    let mapRA := fun r : R => smul r oneA;
    (h₁ : ∀ r : R, ∀ x : A, Eq.{(w + 1)} A (mulA (smul r oneA) x) (smul r x))
    (h₂ : ∀ r : R, ∀ x : A, Eq.{(w + 1)} A (mulA x (smul r oneA)) (smul r x)) :
    Algebra.{u, w} R A sR sA :=
  Algebra.mk.{u, w} R A sR sA smulInst
    (RingHom.mk.{u, w} R A opsR opsA
      (MonoidHom.mk.{u, w} R A mulOneR mulOneA
        (OneHom.mk.{u, w} R A oneInstR oneInstA mapRA
          (MulAction.one_smul.{u, w} R A monoidR mulAction oneA))
        (fun r : R => fun s : R =>
          Eq.trans.{(w + 1)} A (mapRA (mulR r s)) (smul r (mapRA s))
            (mulA (mapRA r) (mapRA s))
            (SemigroupAction.mul_smul.{u, w} R A semigroupR semigroupAction r s oneA)
            (Eq.symm.{(w + 1)} A (mulA (mapRA r) (mapRA s)) (smul r (mapRA s))
              (h₁ r (mapRA s)))))
      (Module.zero_smul.{u, w} R A semiringR addA m oneA)
      (fun r : R => fun s : R => Module.add_smul.{u, w} R A semiringR addA m r s oneA))
    (fun r : R => fun x : A =>
      Eq.trans.{(w + 1)} A (mulA (mapRA r) x) (smul r x) (mulA x (mapRA r))
        (h₁ r x)
        (Eq.symm.{(w + 1)} A (mulA x (mapRA r)) (smul r x) (h₂ r x)))
    (fun r : R => fun x : A =>
      Eq.symm.{(w + 1)} A (mulA (mapRA r) x) (smul r x) (h₁ r x))
end_def

explicit_abbrev
/-- Let `R` be a commutative semiring, let `A` be a semiring with a `Module R` structure.
If `(r • x) * y = x * (r • y) = r • (x * y)` for all `r : R` and `x y : A`, then `A`
is an `Algebra` over `R`.

See note [reducible non-instances]. -/
ofModule.{u, w} {R : Type u} {A : Type w}
    [_ as sR : CommSemiring.{u} R] [_ as sA : Semiring.{w} A]
    let semiringR := CommSemiring.toSemiring.{u} R sR;
    let addA := Semiring.toAddCommMonoid.{w} A sA;
    [_ as m : Module.{u, w} R A semiringR addA]
    let opsA := Semiring.toNonAssocSemiring.{w} A sA;
    let addCommOneA := NonAssocSemiring.toAddCommMonoidWithOne.{w} A opsA;
    let addOneA := AddCommMonoidWithOne.toAddMonoidWithOne.{w} A addCommOneA;
    let addMonoidA := AddMonoidWithOne.toAddMonoid.{w} A addOneA;
    let addZeroClassA := AddMonoid.toAddZeroClass.{w} A addMonoidA;
    let addZeroA := AddZeroClass.toAddZero.{w} A addZeroClassA;
    let zeroA := AddZero.toZero.{w} A addZeroA;
    let monoidR := Semiring.toMonoid.{u} R semiringR;
    let distribAction := Module.toDistribMulAction.{u, w} R A semiringR addA m;
    let distribSmul := DistribMulAction.toDistribSMul.{u, w} R A monoidR addMonoidA distribAction;
    let smulZero := DistribSMul.toSMulZeroClass.{u, w} R A addZeroClassA distribSmul;
    let smulInst := SMulZeroClass.toSMul.{u, w} R A zeroA smulZero;
    let smul := HSMul.hSMul.{u, w, w} R A A (instHSMul.{u, w} R A smulInst);
    let oneA := OfNat.ofNat.{w} A 1
      (One.toOfNat1.{w} A (AddMonoidWithOne.toOne.{w} A addOneA));
    let mulA := HMul.hMul.{w, w, w} A A A
      (instHMul.{w} A (Distrib.toMul.{w} A (instDistribOfSemiring.{w} A sA)));
    let mulZeroOneA := NonAssocSemiring.toMulZeroOneClass.{w} A opsA;
    let mulOneClassA := MulZeroOneClass.toMulOneClass.{w} A mulZeroOneA;
    (h₁ : ∀ r : R, ∀ x : A, ∀ y : A,
      Eq.{(w + 1)} A (mulA (smul r x) y) (smul r (mulA x y)))
    (h₂ : ∀ r : R, ∀ x : A, ∀ y : A,
      Eq.{(w + 1)} A (mulA x (smul r y)) (smul r (mulA x y))) :
    Algebra.{u, w} R A sR sA :=
  Algebra.ofModule'.{u, w} R A sR sA m
    (fun r : R => fun x : A =>
      Eq.trans.{(w + 1)} A (mulA (smul r oneA) x) (smul r (mulA oneA x)) (smul r x)
        (h₁ r oneA x)
        (congrArg.{(w + 1), (w + 1)} A A (mulA oneA x) x (smul r)
          (one_mul.{w} A mulOneClassA x)))
    (fun r : R => fun x : A =>
      Eq.trans.{(w + 1)} A (mulA x (smul r oneA)) (smul r (mulA x oneA)) (smul r x)
        (h₂ r x oneA)
        (congrArg.{(w + 1), (w + 1)} A A (mulA x oneA) x (smul r)
          (mul_one.{w} A mulOneClassA x)))
end_def

-- We'll later use this to show `Algebra ℤ M` is a subsingleton.
explicit_ext
/-- To prove two algebra structures on a fixed `[CommSemiring R] [Semiring A]` agree,
it suffices to check the `algebraMap`s agree.
-/
algebra_ext.{u_1, u_2}
    {R : Type u_1} [_ as sR : CommSemiring.{u_1} R]
    {A : Type u_2} [_ as sA : Semiring.{u_2} A]
    let alg := Algebra.{u_1, u_2} R A sR sA;
    (P : alg) (Q : alg)
    let opsR := Semiring.toNonAssocSemiring.{u_1} R (CommSemiring.toSemiring.{u_1} R sR);
    let opsA := Semiring.toNonAssocSemiring.{u_2} A sA;
    let hom := RingHom.{u_1, u_2} R A opsR opsA;
    let fnLike := RingHom.instFunLike.{u_1, u_2} R A opsR opsA;
    let applyMap := DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (u_1 + 1), (u_2 + 1)}
      hom R (fun x : R => A) fnLike;
    let pMap := Algebra.algebraMap.{u_1, u_2} R A sR sA P;
    let qMap := Algebra.algebraMap.{u_1, u_2} R A sR sA Q;
    (h : ∀ r : R, Eq.{(u_2 + 1)} A (applyMap pMap r) (applyMap qMap r))
    let smulTy := SMul.{u_1, u_2} R A;
    let pSm := Algebra.toSMul.{u_1, u_2} R A sR sA P;
    let qSm := Algebra.toSMul.{u_1, u_2} R A sR sA Q;
    let endo := ∀ x : A, A;
    let action := ∀ r : R, endo;
    let act := fun sm : smulTy => fun r : R => fun x : A =>
      HSMul.hSMul.{u_1, u_2, u_2} R A A (instHSMul.{u_1, u_2} R A sm) r x;
    let mulInst := instHMul.{u_2} A (Distrib.toMul.{u_2} A (instDistribOfSemiring.{u_2} A sA));
    let mul := HMul.hMul.{u_2, u_2, u_2} A A A mulInst;
    let imageMul := fun map : hom => fun r : R => fun x : A => mul (applyMap map r) x;
    let commutes := fun map : hom => ∀ r : R, ∀ x : A,
      Eq.{(u_2 + 1)} A (imageMul map r x) (mul x (applyMap map r));
    let agrees := fun sm : smulTy => fun map : hom => ∀ r : R, ∀ x : A,
      Eq.{(u_2 + 1)} A (act sm r x) (imageMul map r x);
    let family := fun sm : smulTy => fun map : hom =>
      ∀ h1 : commutes map, ∀ h2 : agrees sm map,
        Eq.{(max (u_1 + 1) (u_2 + 1))} alg P
          (Algebra.mk.{u_1, u_2} R A sR sA sm map h1 h2); :
    Eq.{(max (u_1 + 1) (u_2 + 1))} alg P Q :=
  (Eq.ndrec.{0, (max (u_1 + 1) (u_2 + 1))}
    smulTy pSm (fun sm : smulTy => family sm qMap)
    (Eq.ndrec.{0, (max (u_1 + 1) (u_2 + 1))}
      hom pMap (fun map : hom => family pSm map)
      (fun h1 : commutes pMap => fun h2 : agrees pSm pMap =>
        Eq.refl.{(max (u_1 + 1) (u_2 + 1))} alg P)
      qMap
      (DFunLike.ext.{(max (u_1 + 1) (u_2 + 1)), (u_1 + 1), (u_2 + 1)}
        hom R (fun x : R => A) fnLike pMap qMap h))
    qSm
    (congrArg.{(max (u_1 + 1) (u_2 + 1)), (max (u_1 + 1) (u_2 + 1))}
      action smulTy (act pSm) (act qSm)
      (SMul.mk.{u_1, u_2} R A)
      (funext.{(u_1 + 1), (u_2 + 1)}
        R (fun r : R => endo) (act pSm) (act qSm)
        (fun r : R =>
          funext.{(u_2 + 1), (u_2 + 1)}
            A (fun x : A => A) (act pSm r) (act qSm r)
            (fun x : A =>
              Eq.trans.{(u_2 + 1)} A (act pSm r x) (imageMul pMap r x) (act qSm r x)
                (Algebra.smul_def'.{u_1, u_2} R A sR sA P r x)
                (Eq.trans.{(u_2 + 1)} A
                  (imageMul pMap r x) (imageMul qMap r x) (act qSm r x)
                  (congrArg.{(u_2 + 1), (u_2 + 1)} A A
                    (applyMap pMap r) (applyMap qMap r) (fun a : A => mul a x) (h r))
                  (Eq.symm.{(u_2 + 1)} A (act qSm r x) (imageMul qMap r x)
                    (Algebra.smul_def'.{u_1, u_2} R A sR sA Q r x))))))))
    (Algebra.commutes'.{u_1, u_2} R A sR sA Q)
    (Algebra.smul_def'.{u_1, u_2} R A sR sA Q)
end_theorem

explicit_theorem
/-- Algebra structures agree exactly when their structure maps agree pointwise. -/
protected algebra_ext_iff.{u_1, u_2}
    {R : Type u_1} [_ as sR : CommSemiring.{u_1} R]
    {A : Type u_2} [_ as sA : Semiring.{u_2} A]
    let alg := Algebra.{u_1, u_2} R A sR sA;
    {P : alg} {Q : alg}
    let opsR := Semiring.toNonAssocSemiring.{u_1} R (CommSemiring.toSemiring.{u_1} R sR);
    let opsA := Semiring.toNonAssocSemiring.{u_2} A sA;
    let hom := RingHom.{u_1, u_2} R A opsR opsA;
    let fnLike := RingHom.instFunLike.{u_1, u_2} R A opsR opsA;
    let applyMap := DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (u_1 + 1), (u_2 + 1)}
      hom R (fun x : R => A) fnLike;
    let pMap := Algebra.algebraMap.{u_1, u_2} R A sR sA P;
    let qMap := Algebra.algebraMap.{u_1, u_2} R A sR sA Q;
    let pointwise := ∀ r : R, Eq.{(u_2 + 1)} A (applyMap pMap r) (applyMap qMap r); :
    Iff (Eq.{(max (u_1 + 1) (u_2 + 1))} alg P Q) pointwise :=
  Iff.intro (Eq.{(max (u_1 + 1) (u_2 + 1))} alg P Q) pointwise
    (fun h : Eq.{(max (u_1 + 1) (u_2 + 1))} alg P Q => fun r : R =>
      congrArg.{(max (u_1 + 1) (u_2 + 1)), (u_2 + 1)} alg A P Q
        (fun X : alg => applyMap (Algebra.algebraMap.{u_1, u_2} R A sR sA X) r) h)
    (fun h : pointwise => Algebra.algebra_ext.{u_1, u_2} R sR A sA P Q h)
end_theorem

explicit_theorem
/-- An auxiliary lemma used to prove theorems of the form
`RingHom.X (algebraMap R S) ↔ Algebra.X R S`. -/
_root_.toAlgebra_algebraMap.{u, v} {R : Type u} {S : Type v}
    [_ as sR : CommSemiring.{u} R] [_ as sS : CommSemiring.{v} S]
    let semiringS := CommSemiring.toSemiring.{v} S sS;
    let alg := Algebra.{u, v} R S sR semiringS;
    [_ as original : alg]
    let opsR := Semiring.toNonAssocSemiring.{u} R (CommSemiring.toSemiring.{u} R sR);
    let opsS := Semiring.toNonAssocSemiring.{v} S semiringS;
    let map := Algebra.algebraMap.{u, v} R S sR semiringS;
    let induced := RingHom.toAlgebra.{u, v} R S sR sS (map original);
    let applyMap := DFunLike.coe.{(max (u + 1) (v + 1)), (u + 1), (v + 1)}
      (RingHom.{u, v} R S opsR opsS) R (fun x : R => S)
      (RingHom.instFunLike.{u, v} R S opsR opsS) (map induced); :
    Eq.{(max (u + 1) (v + 1))} alg induced original :=
  Algebra.algebra_ext.{u, v} R sR S semiringS induced original
    (fun x : R => rfl.{(v + 1)} S (applyMap x))
end_theorem

-- see Note [lower instance priority]
explicit_instance computable (priority := 200) toModule.{u_1, u_2}
    {R : Type u_1} {A : Type u_2}
    {_ as sR : CommSemiring.{u_1} R} {_ as sA : Semiring.{u_2} A}
    [_ as algebra : Algebra.{u_1, u_2} R A sR sA]
    let sr := CommSemiring.toSemiring.{u_1} R sR;
    let opsR := Semiring.toNonAssocSemiring.{u_1} R sr;
    let opsA := Semiring.toNonAssocSemiring.{u_2} A sA;
    let monR := Semiring.toMonoid.{u_1} R sr;
    let monA := Semiring.toMonoid.{u_2} A sA;
    let sgR := Monoid.toSemigroup.{u_1} R monR;
    let sgA := Monoid.toSemigroup.{u_2} A monA;
    let moR := Monoid.toMulOneClass.{u_1} R monR;
    let moA := Monoid.toMulOneClass.{u_2} A monA;
    let mzR := instMulZeroClassOfSemiring.{u_1} R sr;
    let mzA := instMulZeroClassOfSemiring.{u_2} A sA;
    let distR := instDistribOfSemiring.{u_1} R sr;
    let distA := instDistribOfSemiring.{u_2} A sA;
    let acmA := Semiring.toAddCommMonoid.{u_2} A sA;
    let amA := AddCommMonoid.toAddMonoid.{u_2} A acmA;
    let act := Algebra.toSMul.{u_1, u_2} R A sR sA algebra;
    let smul := SMul.smul.{u_1, u_2} R A act;
    let mulR := Mul.mul.{u_1} R (Semigroup.toMul.{u_1} R sgR);
    let mulA := Mul.mul.{u_2} A (Semigroup.toMul.{u_2} A sgA);
    let addR := Add.add.{u_1} R (Distrib.toAdd.{u_1} R distR);
    let addA := Add.add.{u_2} A (Distrib.toAdd.{u_2} A distA);
    let oneR := One.one.{u_1} R (MulOne.toOne.{u_1} R (MulOneClass.toMulOne.{u_1} R moR));
    let oneA := One.one.{u_2} A (MulOne.toOne.{u_2} A (MulOneClass.toMulOne.{u_2} A moA));
    let zeroR := Zero.zero.{u_1} R (MulZeroClass.toZero.{u_1} R mzR);
    let zeroA := Zero.zero.{u_2} A (MulZeroClass.toZero.{u_2} A mzA);
    let hom := RingHom.{u_1, u_2} R A opsR opsA;
    let f := Algebra.algebraMap.{u_1, u_2} R A sR sA algebra;
    let map := DFunLike.coe.{(max (u_1 + 1) (u_2 + 1)), (u_1 + 1), (u_2 + 1)}
      hom R (fun index : R => A) (RingHom.instFunLike.{u_1, u_2} R A opsR opsA) f;
    let actionEq := Algebra.smul_def'.{u_1, u_2} R A sR sA algebra;
    let trans := Eq.trans.{(u_2 + 1)} A;
    let symm := Eq.symm.{(u_2 + 1)} A;
    let congr := congrArg.{(u_2 + 1), (u_2 + 1)} A A;
    let addCongr := congrArg₂.{(u_2 + 1), (u_2 + 1), (u_2 + 1)} A A A addA;
    let expandSum := fun r : R => fun x : A => fun s : R => fun y : A =>
      symm (addA (smul r x) (smul s y)) (addA (mulA (map r) x) (mulA (map s) y))
        (addCongr (smul r x) (mulA (map r) x) (smul s y) (mulA (map s) y)
          (actionEq r x) (actionEq s y));
    let mulSmul := fun r : R => fun s : R => fun x : A =>
      trans (smul (mulR r s) x) (mulA (map (mulR r s)) x) (smul r (smul s x))
        (actionEq (mulR r s) x)
        (trans (mulA (map (mulR r s)) x) (mulA (mulA (map r) (map s)) x) (smul r (smul s x))
          (congr (map (mulR r s)) (mulA (map r) (map s)) (fun a : A => mulA a x)
            (RingHom.map_mul.{u_1, u_2} R A opsR opsA f r s))
          (trans (mulA (mulA (map r) (map s)) x) (mulA (map r) (mulA (map s) x))
            (smul r (smul s x)) (mul_assoc.{u_2} A sgA (map r) (map s) x)
            (symm (smul r (smul s x)) (mulA (map r) (mulA (map s) x))
              (trans (smul r (smul s x)) (mulA (map r) (smul s x)) (mulA (map r) (mulA (map s) x))
                (actionEq r (smul s x))
                (congr (smul s x) (mulA (map s) x) (mulA (map r)) (actionEq s x))))));
    let oneSmul := fun x : A =>
      trans (smul oneR x) (mulA (map oneR) x) x (actionEq oneR x)
        (trans (mulA (map oneR) x) (mulA oneA x) x
          (congr (map oneR) oneA (fun a : A => mulA a x)
            (RingHom.map_one.{u_1, u_2} R A opsR opsA f))
          (one_mul.{u_2} A moA x));
    let smulZero := fun r : R =>
      trans (smul r zeroA) (mulA (map r) zeroA) zeroA (actionEq r zeroA)
        (MulZeroClass.mul_zero.{u_2} A mzA (map r));
    let smulAdd := fun r : R => fun x : A => fun y : A =>
      trans (smul r (addA x y)) (mulA (map r) (addA x y)) (addA (smul r x) (smul r y))
        (actionEq r (addA x y))
        (trans (mulA (map r) (addA x y)) (addA (mulA (map r) x) (mulA (map r) y))
          (addA (smul r x) (smul r y)) (Distrib.left_distrib.{u_2} A distA (map r) x y)
          (expandSum r x r y));
    let addSmul := fun r : R => fun s : R => fun x : A =>
      trans (smul (addR r s) x) (mulA (map (addR r s)) x) (addA (smul r x) (smul s x))
        (actionEq (addR r s) x)
        (trans (mulA (map (addR r s)) x) (mulA (addA (map r) (map s)) x)
          (addA (smul r x) (smul s x))
          (congr (map (addR r s)) (addA (map r) (map s)) (fun a : A => mulA a x)
            (RingHom.map_add.{u_1, u_2} R A opsR opsA f r s))
          (trans (mulA (addA (map r) (map s)) x) (addA (mulA (map r) x) (mulA (map s) x))
            (addA (smul r x) (smul s x)) (Distrib.right_distrib.{u_2} A distA (map r) (map s) x)
            (expandSum r x s x)));
    let zeroSmul := fun x : A =>
      trans (smul zeroR x) (mulA (map zeroR) x) zeroA (actionEq zeroR x)
        (trans (mulA (map zeroR) x) (mulA zeroA x) zeroA
          (congr (map zeroR) zeroA (fun a : A => mulA a x)
            (RingHom.map_zero.{u_1, u_2} R A opsR opsA f))
          (MulZeroClass.zero_mul.{u_2} A mzA x)); :
    Module.{u_1, u_2} R A sr acmA :=
  Module.mk.{u_1, u_2} R A sr acmA
    (DistribMulAction.mk.{u_1, u_2} R A monR amA
      (MulAction.mk.{u_1, u_2} R A monR
        (SemigroupAction.mk.{u_1, u_2} R A sgR act mulSmul) oneSmul)
      smulZero smulAdd)
    addSmul zeroSmul
end_theorem

explicit_theorem
/-- The scalar action is left multiplication by the image of the scalar in the algebra. -/
smul_def.{u, v} {R : Type u} {A : Type v}
    [sR : CommSemiring.{u} R] [sA : Semiring.{v} A] [algebra : Algebra.{u, v} R A sR sA]
    let opsR := Semiring.toNonAssocSemiring.{u} R (CommSemiring.toSemiring.{u} R sR);
    let opsA := Semiring.toNonAssocSemiring.{v} A sA;
    let hom := RingHom.{u, v} R A opsR opsA;
    let map := DFunLike.coe.{(max (u + 1) (v + 1)), (u + 1), (v + 1)}
      hom R (fun _r : R => A) (RingHom.instFunLike.{u, v} R A opsR opsA)
      (Algebra.algebraMap.{u, v} R A sR sA algebra);
    let mul := HMul.hMul.{v, v, v} A A A
      (instHMul.{v} A (Distrib.toMul.{v} A (instDistribOfSemiring.{v} A sA)));
    let smul := HSMul.hSMul.{u, v, v} R A A
      (instHSMul.{u, v} R A (Algebra.toSMul.{u, v} R A sR sA algebra));
    (r : R) (x : A) : Eq.{(v + 1)} A (smul r x) (mul (map r) x) :=
  Algebra.smul_def'.{u, v} R A sR sA algebra r x
end_theorem

explicit_theorem
/-- The algebra map sends a scalar to its action on the multiplicative identity. -/
algebraMap_eq_smul_one.{u, w} {R : Type u} {A : Type w}
    [sR : CommSemiring.{u} R] [sA : Semiring.{w} A] [algebra : Algebra.{u, w} R A sR sA]
    let opsR := Semiring.toNonAssocSemiring.{u} R (CommSemiring.toSemiring.{u} R sR);
    let opsA := Semiring.toNonAssocSemiring.{w} A sA;
    let hom := RingHom.{u, w} R A opsR opsA;
    let map := DFunLike.coe.{(max (u + 1) (w + 1)), (u + 1), (w + 1)}
      hom R (fun _r : R => A) (RingHom.instFunLike.{u, w} R A opsR opsA)
      (Algebra.algebraMap.{u, w} R A sR sA algebra);
    let smul := HSMul.hSMul.{u, w, w} R A A
      (instHSMul.{u, w} R A (Algebra.toSMul.{u, w} R A sR sA algebra));
    let one := OfNat.ofNat.{w} A 1 (One.toOfNat1.{w} A (AddMonoidWithOne.toOne.{w} A
      (AddCommMonoidWithOne.toAddMonoidWithOne.{w} A
        (NonAssocSemiring.toAddCommMonoidWithOne.{w} A opsA))));
    let mul := HMul.hMul.{w, w, w} A A A
      (instHMul.{w} A (Distrib.toMul.{w} A (instDistribOfSemiring.{w} A sA)));
    let mulOneClass := MulZeroOneClass.toMulOneClass.{w} A
      (instMulZeroOneClassOfSemiring.{w} A sA);
    let mulOne := MulOneClass.toMulOne.{w} A mulOneClass;
    let unitMul := HMul.hMul.{w, w, w} A A A
      (instHMul.{w} A (MulOne.toMul.{w} A mulOne));
    let unitOne := OfNat.ofNat.{w} A 1 (One.toOfNat1.{w} A (MulOne.toOne.{w} A mulOne));
    let eq := Eq.{(w + 1)} A;
    (r : R) : eq (map r) (smul r one) :=
  Trans.trans.{0, 0, 0, (w + 1), (w + 1), (w + 1)} A A A eq eq eq
    (instTransEq.{0, (w + 1), (w + 1)} A A eq) (map r) (mul (map r) one) (smul r one)
    (Eq.symm.{(w + 1)} A (unitMul (map r) unitOne) (map r) (mul_one.{w} A mulOneClass (map r)))
    (Eq.symm.{(w + 1)} A (smul r one) (mul (map r) one)
      (Algebra.smul_def.{u, w} R A sR sA algebra r one))
end_theorem

explicit_theorem
/-- As a function, the algebra map is the scalar action on the multiplicative identity. -/
algebraMap_eq_smul_one'.{u, w} {R : Type u} {A : Type w}
    [sR : CommSemiring.{u} R] [sA : Semiring.{w} A] [algebra : Algebra.{u, w} R A sR sA]
    let opsR := Semiring.toNonAssocSemiring.{u} R (CommSemiring.toSemiring.{u} R sR);
    let opsA := Semiring.toNonAssocSemiring.{w} A sA;
    let hom := RingHom.{u, w} R A opsR opsA;
    let codomain := fun _r : R => A;
    let map := DFunLike.coe.{(max (u + 1) (w + 1)), (u + 1), (w + 1)}
      hom R codomain (RingHom.instFunLike.{u, w} R A opsR opsA)
      (Algebra.algebraMap.{u, w} R A sR sA algebra);
    let smul := HSMul.hSMul.{u, w, w} R A A
      (instHSMul.{u, w} R A (Algebra.toSMul.{u, w} R A sR sA algebra));
    let one := OfNat.ofNat.{w} A 1 (One.toOfNat1.{w} A (AddMonoidWithOne.toOne.{w} A
      (AddCommMonoidWithOne.toAddMonoidWithOne.{w} A
        (NonAssocSemiring.toAddCommMonoidWithOne.{w} A opsA))));
    let smulOne := fun r : R => smul r one; :
    Eq.{(max (u + 1) (w + 1))} (∀ _r : R, A) map smulOne :=
  funext.{(u + 1), (w + 1)} R codomain map smulOne
    (Algebra.algebraMap_eq_smul_one.{u, w} R A sR sA algebra)
end_theorem

explicit_theorem
/-- The image of a scalar commutes with every element of the algebra. -/
commutes.{u, v} {R : Type u} {A : Type v}
    [sR : CommSemiring.{u} R] [sA : Semiring.{v} A] [algebra : Algebra.{u, v} R A sR sA]
    let opsR := Semiring.toNonAssocSemiring.{u} R (CommSemiring.toSemiring.{u} R sR);
    let opsA := Semiring.toNonAssocSemiring.{v} A sA;
    let hom := RingHom.{u, v} R A opsR opsA;
    let map := DFunLike.coe.{(max (u + 1) (v + 1)), (u + 1), (v + 1)}
      hom R (fun _r : R => A) (RingHom.instFunLike.{u, v} R A opsR opsA)
      (Algebra.algebraMap.{u, v} R A sR sA algebra);
    let mul := HMul.hMul.{v, v, v} A A A
      (instHMul.{v} A (Distrib.toMul.{v} A (instDistribOfSemiring.{v} A sA)));
    (r : R) (x : A) : Eq.{(v + 1)} A (mul (map r) x) (mul x (map r)) :=
  Algebra.commutes'.{u, v} R A sR sA algebra r x
end_theorem

explicit_theorem
commute_algebraMap_left.{u, w} {R : Type u} {A : Type w}
    [sR : CommSemiring.{u} R] [sA : Semiring.{w} A] [algebra : Algebra.{u, w} R A sR sA]
    let opsR := Semiring.toNonAssocSemiring.{u} R (CommSemiring.toSemiring.{u} R sR);
    let opsA := Semiring.toNonAssocSemiring.{w} A sA;
    let hom := RingHom.{u, w} R A opsR opsA;
    let map := DFunLike.coe.{(max (u + 1) (w + 1)), (u + 1), (w + 1)}
      hom R (fun _r : R => A) (RingHom.instFunLike.{u, w} R A opsR opsA)
      (Algebra.algebraMap.{u, w} R A sR sA algebra);
    let mulDict := Distrib.toMul.{w} A (instDistribOfSemiring.{w} A sA);
    (r : R) (x : A) : Commute.{w} A mulDict (map r) x :=
  Algebra.commutes.{u, w} R A sR sA algebra r x
end_theorem

explicit_theorem
commute_algebraMap_right.{u, w} {R : Type u} {A : Type w}
    [sR : CommSemiring.{u} R] [sA : Semiring.{w} A] [algebra : Algebra.{u, w} R A sR sA]
    let opsR := Semiring.toNonAssocSemiring.{u} R (CommSemiring.toSemiring.{u} R sR);
    let opsA := Semiring.toNonAssocSemiring.{w} A sA;
    let hom := RingHom.{u, w} R A opsR opsA;
    let map := DFunLike.coe.{(max (u + 1) (w + 1)), (u + 1), (w + 1)}
      hom R (fun _r : R => A) (RingHom.instFunLike.{u, w} R A opsR opsA)
      (Algebra.algebraMap.{u, w} R A sR sA algebra);
    let mulDict := Distrib.toMul.{w} A (instDistribOfSemiring.{w} A sA);
    let mul := HMul.hMul.{w, w, w} A A A (instHMul.{w} A mulDict);
    (r : R) (x : A) : Commute.{w} A mulDict x (map r) :=
  Eq.symm.{(w + 1)} A (mul (map r) x) (mul x (map r))
    (Algebra.commutes.{u, w} R A sR sA algebra r x)
end_theorem

explicit_theorem
/-- `mul_left_comm` for `Algebra`s when one element is from the base ring. -/
left_comm.{u, w} {R : Type u} {A : Type w}
    [sR : CommSemiring.{u} R] [sA : Semiring.{w} A] [algebra : Algebra.{u, w} R A sR sA]
    let opsR := Semiring.toNonAssocSemiring.{u} R (CommSemiring.toSemiring.{u} R sR);
    let opsA := Semiring.toNonAssocSemiring.{w} A sA;
    let hom := RingHom.{u, w} R A opsR opsA;
    let map := DFunLike.coe.{(max (u + 1) (w + 1)), (u + 1), (w + 1)}
      hom R (fun _r : R => A) (RingHom.instFunLike.{u, w} R A opsR opsA)
      (Algebra.algebraMap.{u, w} R A sR sA algebra);
    let mul := HMul.hMul.{w, w, w} A A A
      (instHMul.{w} A (Distrib.toMul.{w} A (instDistribOfSemiring.{w} A sA)));
    let semigroup := SemigroupWithZero.toSemigroup.{w} A
      (NonUnitalSemiring.toSemigroupWithZero.{w} A (Semiring.toNonUnitalSemiring.{w} A sA));
    (x : A) (r : R) (y : A) :
    Eq.{(w + 1)} A (mul x (mul (map r) y)) (mul (map r) (mul x y)) :=
  Commute.left_comm.{w} A semigroup x (map r)
    (Algebra.commute_algebraMap_right.{u, w} R A sR sA algebra r x) y
end_theorem

explicit_theorem
/-- `mul_right_comm` for `Algebra`s when one element is from the base ring. -/
right_comm.{u, w} {R : Type u} {A : Type w}
    [sR : CommSemiring.{u} R] [sA : Semiring.{w} A] [algebra : Algebra.{u, w} R A sR sA]
    let opsR := Semiring.toNonAssocSemiring.{u} R (CommSemiring.toSemiring.{u} R sR);
    let opsA := Semiring.toNonAssocSemiring.{w} A sA;
    let hom := RingHom.{u, w} R A opsR opsA;
    let map := DFunLike.coe.{(max (u + 1) (w + 1)), (u + 1), (w + 1)}
      hom R (fun _r : R => A) (RingHom.instFunLike.{u, w} R A opsR opsA)
      (Algebra.algebraMap.{u, w} R A sR sA algebra);
    let mul := HMul.hMul.{w, w, w} A A A
      (instHMul.{w} A (Distrib.toMul.{w} A (instDistribOfSemiring.{w} A sA)));
    let semigroup := SemigroupWithZero.toSemigroup.{w} A
      (NonUnitalSemiring.toSemigroupWithZero.{w} A (Semiring.toNonUnitalSemiring.{w} A sA));
    (x : A) (r : R) (y : A) :
    Eq.{(w + 1)} A (mul (mul x (map r)) y) (mul (mul x y) (map r)) :=
  Commute.right_comm.{w} A semigroup (map r) y
    (Algebra.commute_algebraMap_left.{u, w} R A sR sA algebra r y) x
end_theorem

explicit_instance
/-- This has high priority because it is almost always the right instance when it applies. -/
(priority := 10000) _root_.IsScalarTower.right.{u, w} {R : Type u} {A : Type w}
    [sR : CommSemiring.{u} R] [sA : Semiring.{w} A] [algebra : Algebra.{u, w} R A sR sA]
    let opsR := Semiring.toNonAssocSemiring.{u} R (CommSemiring.toSemiring.{u} R sR);
    let opsA := Semiring.toNonAssocSemiring.{w} A sA;
    let hom := RingHom.{u, w} R A opsR opsA;
    let map := DFunLike.coe.{(max (u + 1) (w + 1)), (u + 1), (w + 1)}
      hom R (fun _r : R => A) (RingHom.instFunLike.{u, w} R A opsR opsA)
      (Algebra.algebraMap.{u, w} R A sR sA algebra);
    let mulDict := Distrib.toMul.{w} A (instDistribOfSemiring.{w} A sA);
    let smulDict := Algebra.toSMul.{u, w} R A sR sA algebra;
    let mul := HMul.hMul.{w, w, w} A A A (instHMul.{w} A mulDict);
    let smul := HSMul.hSMul.{u, w, w} R A A (instHSMul.{u, w} R A smulDict);
    let semigroup := SemigroupWithZero.toSemigroup.{w} A
      (NonUnitalSemiring.toSemigroupWithZero.{w} A (Semiring.toNonUnitalSemiring.{w} A sA));
    let smulDef := Algebra.smul_def.{u, w} R A sR sA algebra;
    let eqTrans := Eq.trans.{(w + 1)} A;
    let selfSMul := instSMulOfMul.{w} A mulDict; :
    IsScalarTower.{u, w, w} R A A smulDict selfSMul smulDict :=
  IsScalarTower.mk.{u, w, w} R A A smulDict selfSMul smulDict
    (fun r : R => fun x : A => fun y : A =>
      eqTrans (mul (smul r x) y) (mul (mul (map r) x) y) (smul r (mul x y))
        (congrArg.{(w + 1), (w + 1)} A A (smul r x) (mul (map r) x)
          (fun z : A => mul z y) (smulDef r x))
        (eqTrans (mul (mul (map r) x) y) (mul (map r) (mul x y)) (smul r (mul x y))
          (mul_assoc.{w} A semigroup (map r) x y)
          (Eq.symm.{(w + 1)} A (smul r (mul x y)) (mul (map r) (mul x y)) (smulDef r (mul x y)))))
end_theorem

explicit_theorem @[simp]
_root_.RingHom.smulOneHom_eq_algebraMap.{u, w} {R : Type u} {A : Type w}
    [sR : CommSemiring.{u} R] [sA : Semiring.{w} A] [algebra : Algebra.{u, w} R A sR sA]
    let semiringR := CommSemiring.toSemiring.{u} R sR;
    let opsR := Semiring.toNonAssocSemiring.{u} R semiringR;
    let opsA := Semiring.toNonAssocSemiring.{w} A sA;
    let hom := RingHom.{u, w} R A opsR opsA;
    let algebraHom := Algebra.algebraMap.{u, w} R A sR sA algebra;
    let actionHom := RingHom.smulOneHom.{u, w} R A semiringR opsA
      (Algebra.toModule.{u, w} R A sR sA algebra) (IsScalarTower.right.{u, w} R A sR sA algebra);
    let map := DFunLike.coe.{(max (u + 1) (w + 1)), (u + 1), (w + 1)}
      hom R (fun _r : R => A) (RingHom.instFunLike.{u, w} R A opsR opsA) algebraHom;
    let smul := HSMul.hSMul.{u, w, w} R A A
      (instHSMul.{u, w} R A (Algebra.toSMul.{u, w} R A sR sA algebra));
    let one := OfNat.ofNat.{w} A 1 (One.toOfNat1.{w} A (AddMonoidWithOne.toOne.{w} A
      (AddCommMonoidWithOne.toAddMonoidWithOne.{w} A
        (NonAssocSemiring.toAddCommMonoidWithOne.{w} A opsA)))); :
    Eq.{(max (u + 1) (w + 1))} hom actionHom algebraHom :=
  RingHom.ext.{u, w} R A opsR opsA actionHom algebraHom (fun r : R =>
    Eq.symm.{(w + 1)} A (map r) (smul r one)
      (Algebra.algebraMap_eq_smul_one.{u, w} R A sR sA algebra r))
end_theorem

-- TODO: set up `IsScalarTower.smulCommClass` earlier so that we can actually prove this using
-- `mul_smul_comm s x y`.

explicit_theorem
/-- This is just a special case of the global `mul_smul_comm` lemma that requires less typeclass
search (and was here first). -/
@[simp] protected mul_smul_comm.{u, w} {R : Type u} {A : Type w}
    [sR : CommSemiring.{u} R] [sA : Semiring.{w} A] [algebra : Algebra.{u, w} R A sR sA]
    let opsR := Semiring.toNonAssocSemiring.{u} R (CommSemiring.toSemiring.{u} R sR);
    let opsA := Semiring.toNonAssocSemiring.{w} A sA;
    let hom := RingHom.{u, w} R A opsR opsA;
    let map := DFunLike.coe.{(max (u + 1) (w + 1)), (u + 1), (w + 1)}
      hom R (fun _r : R => A) (RingHom.instFunLike.{u, w} R A opsR opsA)
      (Algebra.algebraMap.{u, w} R A sR sA algebra);
    let mul := HMul.hMul.{w, w, w} A A A
      (instHMul.{w} A (Distrib.toMul.{w} A (instDistribOfSemiring.{w} A sA)));
    let smul := HSMul.hSMul.{u, w, w} R A A
      (instHSMul.{u, w} R A (Algebra.toSMul.{u, w} R A sR sA algebra));
    (s : R) (x : A) (y : A)
    let smulDef := Algebra.smul_def.{u, w} R A sR sA algebra s;
    let mapped := map s;
    let xy := mul x y;
    let eqTrans := Eq.trans.{(w + 1)} A; :
    Eq.{(w + 1)} A (mul x (smul s y)) (smul s xy) :=
  eqTrans (mul x (smul s y)) (mul x (mul mapped y)) (smul s xy)
    (congrArg.{(w + 1), (w + 1)} A A (smul s y) (mul mapped y) (mul x) (smulDef y))
    (eqTrans (mul x (mul mapped y)) (mul mapped xy) (smul s xy)
      (Algebra.left_comm.{u, w} R A sR sA algebra x s y)
      (Eq.symm.{(w + 1)} A (smul s xy) (mul mapped xy) (smulDef xy)))
end_theorem

explicit_theorem
/-- This is just a special case of the global `smul_mul_assoc` lemma that requires less typeclass
search (and was here first). -/
@[simp] protected smul_mul_assoc.{u, w} {R : Type u} {A : Type w}
    [sR : CommSemiring.{u} R] [sA : Semiring.{w} A] [algebra : Algebra.{u, w} R A sR sA]
    let mulDict := Distrib.toMul.{w} A (instDistribOfSemiring.{w} A sA);
    let smulDict := Algebra.toSMul.{u, w} R A sR sA algebra;
    let mul := HMul.hMul.{w, w, w} A A A (instHMul.{w} A mulDict);
    let smul := HSMul.hSMul.{u, w, w} R A A (instHSMul.{u, w} R A smulDict);
    (r : R) (x : A) (y : A) : Eq.{(w + 1)} A (mul (smul r x) y) (smul r (mul x y)) :=
  smul_mul_assoc.{u, w} R A mulDict smulDict (IsScalarTower.right.{u, w} R A sR sA algebra) r x y
end_theorem

explicit_theorem @[simp]
_root_.smul_algebraMap.{u, w, u_1} {R : Type u} {A : Type w}
    [sR : CommSemiring.{u} R] [sA : Semiring.{w} A] [algebra : Algebra.{u, w} R A sR sA]
    {α : Type u_1} [monoid : Monoid.{u_1} α]
    let monoidA := Semiring.toMonoid.{w} A sA;
    [action : MulDistribMulAction.{u_1, w} α A monoid monoidA]
    let scalarSMul := SemigroupAction.toSMul.{u_1, w} α A (Monoid.toSemigroup.{u_1} α monoid)
      (MulAction.toSemigroupAction.{u_1, w} α A monoid
        (MulDistribMulAction.toMulAction.{u_1, w} α A monoid monoidA action));
    let algebraSMul := Algebra.toSMul.{u, w} R A sR sA algebra;
    [comm : SMulCommClass.{u_1, u, w} α R A scalarSMul algebraSMul]
    let opsR := Semiring.toNonAssocSemiring.{u} R (CommSemiring.toSemiring.{u} R sR);
    let opsA := Semiring.toNonAssocSemiring.{w} A sA;
    let hom := RingHom.{u, w} R A opsR opsA;
    let map := DFunLike.coe.{(max (u + 1) (w + 1)), (u + 1), (w + 1)}
      hom R (fun _r : R => A) (RingHom.instFunLike.{u, w} R A opsR opsA)
      (Algebra.algebraMap.{u, w} R A sR sA algebra);
    let scalarAct := HSMul.hSMul.{u_1, w, w} α A A (instHSMul.{u_1, w} α A scalarSMul);
    let algebraAct := HSMul.hSMul.{u, w, w} R A A (instHSMul.{u, w} R A algebraSMul);
    let one := OfNat.ofNat.{w} A 1 (One.toOfNat1.{w} A (AddMonoidWithOne.toOne.{w} A
      (AddCommMonoidWithOne.toAddMonoidWithOne.{w} A
        (NonAssocSemiring.toAddCommMonoidWithOne.{w} A opsA))));
    (a : α) (r : R)
    let eqTrans := Eq.trans.{(w + 1)} A;
    let mapped := map r;
    let smulOne := algebraAct r one;
    let mapEqSmul := Algebra.algebraMap_eq_smul_one.{u, w} R A sR sA algebra r;
    let mapEq := congrArg.{(w + 1), (w + 1)} A A mapped smulOne (scalarAct a) mapEqSmul;
    let smulComm := SMulCommClass.smul_comm.{u_1, u, w} α R A scalarSMul algebraSMul comm a r one;
    let smulOneEq := congrArg.{(w + 1), (w + 1)} A A (scalarAct a one) one (algebraAct r)
      (MulDistribMulAction.smul_one.{u_1, w} α A monoid monoidA action a); :
    Eq.{(w + 1)} A (scalarAct a mapped) mapped :=
  eqTrans (scalarAct a mapped) (scalarAct a smulOne) mapped mapEq
    (eqTrans (scalarAct a smulOne) (algebraAct r (scalarAct a one)) mapped smulComm
      (eqTrans (algebraAct r (scalarAct a one)) smulOne mapped smulOneEq
        (Eq.symm.{(w + 1)} A mapped smulOne mapEqSmul)))
end_theorem

explicit_abbrev
/--
Compose an `Algebra` with a `RingHom`, with action `f s • m`.

This is the algebra version of `Module.compHom`.
-/
compHom.{u, v, w} {R : Type u} {S : Type v} (A : Type w)
    [_ as sR : CommSemiring.{u} R] [_ as sS : CommSemiring.{v} S]
    [_ as sA : Semiring.{w} A] [_ as algR : Algebra.{u, w} R A sR sA]
    let semiringR := CommSemiring.toSemiring.{u} R sR;
    let semiringS := CommSemiring.toSemiring.{v} S sS;
    let opsR := Semiring.toNonAssocSemiring.{u} R semiringR;
    let opsS := Semiring.toNonAssocSemiring.{v} S semiringS;
    let opsA := Semiring.toNonAssocSemiring.{w} A sA;
    let homSR := RingHom.{v, u} S R opsS opsR;
    (f : homSR)
    let addA := Semiring.toAddCommMonoid.{w} A sA;
    let moduleR := Algebra.toModule.{u, w} R A sR sA algR;
    let moduleS := Module.compHom.{u, v, w} R S A semiringR addA moduleR semiringS f;
    let monoidS := Semiring.toMonoid.{v} S semiringS;
    let semigroupS := Monoid.toSemigroup.{v} S monoidS;
    let distribAction := Module.toDistribMulAction.{v, w} S A semiringS addA moduleS;
    let mulAction := DistribMulAction.toMulAction.{v, w}
      S A monoidS (AddCommMonoid.toAddMonoid.{w} A addA) distribAction;
    let semigroupAction := MulAction.toSemigroupAction.{v, w} S A monoidS mulAction;
    let smulS := SemigroupAction.toSMul.{v, w} S A semigroupS semigroupAction;
    let mapR := Algebra.algebraMap.{u, w} R A sR sA algR;
    let mapS := RingHom.comp.{v, u, w} S R A opsS opsR opsA mapR f;
    let applyF := DFunLike.coe.{(max (u + 1) (v + 1)), (v + 1), (u + 1)}
      homSR S (fun x : S => R) (RingHom.instFunLike.{v, u} S R opsS opsR) f; :
    Algebra.{v, w} S A sS sA :=
  Algebra.mk.{v, w} S A sS sA smulS mapS
    (fun s : S => fun x : A => Algebra.commutes.{u, w} R A sR sA algR (applyF s) x)
    (fun s : S => fun x : A => Algebra.smul_def.{u, w} R A sR sA algR (applyF s) x)
end_def

explicit_theorem
compHom_smul_def.{u, v, w} {R : Type u} {S : Type v} (A : Type w)
    [_ as sR : CommSemiring.{u} R] [_ as sS : CommSemiring.{v} S]
    [_ as sA : Semiring.{w} A] [_ as algR : Algebra.{u, w} R A sR sA]
    let semiringR := CommSemiring.toSemiring.{u} R sR;
    let semiringS := CommSemiring.toSemiring.{v} S sS;
    let opsR := Semiring.toNonAssocSemiring.{u} R semiringR;
    let opsS := Semiring.toNonAssocSemiring.{v} S semiringS;
    let homSR := RingHom.{v, u} S R opsS opsR;
    (f : homSR)
    let algS := Algebra.compHom.{u, v, w} R S A sR sS sA algR f;
    let smulS := instHSMul.{v, w} S A (Algebra.toSMul.{v, w} S A sS sA algS);
    let smulR := instHSMul.{u, w} R A (Algebra.toSMul.{u, w} R A sR sA algR);
    let applyF := DFunLike.coe.{(max (u + 1) (v + 1)), (v + 1), (u + 1)}
      homSR S (fun x : S => R) (RingHom.instFunLike.{v, u} S R opsS opsR) f;
    (s : S) (x : A) :
    Eq.{(w + 1)} A (HSMul.hSMul.{v, w, w} S A A smulS s x)
      (HSMul.hSMul.{u, w, w} R A A smulR (applyF s) x) :=
  rfl.{(w + 1)} A (HSMul.hSMul.{v, w, w} S A A smulS s x)
end_theorem

explicit_theorem
compHom_algebraMap_eq.{u, v, w} {R : Type u} {S : Type v} (A : Type w)
    [_ as sR : CommSemiring.{u} R] [_ as sS : CommSemiring.{v} S]
    [_ as sA : Semiring.{w} A] [_ as algR : Algebra.{u, w} R A sR sA]
    let semiringR := CommSemiring.toSemiring.{u} R sR;
    let semiringS := CommSemiring.toSemiring.{v} S sS;
    let opsR := Semiring.toNonAssocSemiring.{u} R semiringR;
    let opsS := Semiring.toNonAssocSemiring.{v} S semiringS;
    let opsA := Semiring.toNonAssocSemiring.{w} A sA;
    (f : RingHom.{v, u} S R opsS opsR)
    let algS := Algebra.compHom.{u, v, w} R S A sR sS sA algR f;
    let mapS := Algebra.algebraMap.{v, w} S A sS sA algS;
    let mapR := Algebra.algebraMap.{u, w} R A sR sA algR;
    let homSA := RingHom.{v, w} S A opsS opsA; :
    Eq.{(max (v + 1) (w + 1))} homSA mapS
      (RingHom.comp.{v, u, w} S R A opsS opsR opsA mapR f) :=
  rfl.{(max (v + 1) (w + 1))} homSA mapS
end_theorem

explicit_theorem
compHom_algebraMap_apply.{u, v, w} {R : Type u} {S : Type v} (A : Type w)
    [_ as sR : CommSemiring.{u} R] [_ as sS : CommSemiring.{v} S]
    [_ as sA : Semiring.{w} A] [_ as algR : Algebra.{u, w} R A sR sA]
    let semiringR := CommSemiring.toSemiring.{u} R sR;
    let semiringS := CommSemiring.toSemiring.{v} S sS;
    let opsR := Semiring.toNonAssocSemiring.{u} R semiringR;
    let opsS := Semiring.toNonAssocSemiring.{v} S semiringS;
    let opsA := Semiring.toNonAssocSemiring.{w} A sA;
    let homSR := RingHom.{v, u} S R opsS opsR;
    (f : homSR)
    let algS := Algebra.compHom.{u, v, w} R S A sR sS sA algR f;
    let homSA := RingHom.{v, w} S A opsS opsA;
    let homRA := RingHom.{u, w} R A opsR opsA;
    let mapS := DFunLike.coe.{(max (v + 1) (w + 1)), (v + 1), (w + 1)}
      homSA S (fun x : S => A) (RingHom.instFunLike.{v, w} S A opsS opsA)
      (Algebra.algebraMap.{v, w} S A sS sA algS);
    let mapR := DFunLike.coe.{(max (u + 1) (w + 1)), (u + 1), (w + 1)}
      homRA R (fun x : R => A) (RingHom.instFunLike.{u, w} R A opsR opsA)
      (Algebra.algebraMap.{u, w} R A sR sA algR);
    let applyF := DFunLike.coe.{(max (u + 1) (v + 1)), (v + 1), (u + 1)}
      homSR S (fun x : S => R) (RingHom.instFunLike.{v, u} S R opsS opsR) f;
    (s : S) : Eq.{(w + 1)} A (mapS s) (mapR (applyF s)) :=
  rfl.{(w + 1)} A (mapS s)
end_theorem

explicit_def computable
/-- The canonical ring homomorphism `algebraMap R A : R →+* A` for any `R`-algebra `A`,
packaged as an `R`-linear map.
-/
@[expose] protected linearMap.{u, w} (R : Type u) (A : Type w)
    [_ as sR : CommSemiring.{u} R] [_ as sA : Semiring.{w} A]
    [_ as algebra : Algebra.{u, w} R A sR sA]
    let semiringR := CommSemiring.toSemiring.{u} R sR;
    let opsR := Semiring.toNonAssocSemiring.{u} R semiringR;
    let opsA := Semiring.toNonAssocSemiring.{w} A sA;
    let addR := Semiring.toAddCommMonoid.{u} R semiringR;
    let addA := Semiring.toAddCommMonoid.{w} A sA;
    let moduleR := Semiring.toModule.{u} R semiringR;
    let moduleA := Algebra.toModule.{u, w} R A sR sA algebra;
    let scalarId := RingHom.id.{u} R opsR;
    let hom := RingHom.{u, w} R A opsR opsA;
    let src := Algebra.algebraMap.{u, w} R A sR sA algebra;
    let codomain := fun _r : R => A;
    let map := DFunLike.coe.{(max (u + 1) (w + 1)), (u + 1), (w + 1)}
      hom R codomain (RingHom.instFunLike.{u, w} R A opsR opsA) src;
    let plusR := AddCommMagma.toAdd.{u} R
      (AddCommSemigroup.toAddCommMagma.{u} R
        (AddCommMonoid.toAddCommSemigroup.{u} R addR));
    let plusA := AddCommMagma.toAdd.{w} A
      (AddCommSemigroup.toAddCommMagma.{w} A
        (AddCommMonoid.toAddCommSemigroup.{w} A addA));
    let mulR := Mul.mul.{u} R
      (Distrib.toMul.{u} R (instDistribOfSemiring.{u} R semiringR));
    let mulA := Mul.mul.{w} A
      (Distrib.toMul.{w} A (instDistribOfSemiring.{w} A sA));
    let smulA := SMul.smul.{u, w} R A (Algebra.toSMul.{u, w} R A sR sA algebra); :
    LinearMap.{u, u, u, w}
      R R semiringR semiringR scalarId R A addR addA moduleR moduleA :=
  LinearMap.mk.{u, u, u, w}
    R R semiringR semiringR scalarId R A addR addA moduleR moduleA
    (AddHom.mk.{u, w} R A plusR plusA map
      (RingHom.map_add.{u, w} R A opsR opsA src))
    (fun x : R => fun y : R =>
      Eq.trans.{(w + 1)} A (map (mulR x y)) (mulA (map x) (map y)) (smulA x (map y))
        (RingHom.map_mul.{u, w} R A opsR opsA src x y)
        (Eq.symm.{(w + 1)} A (smulA x (map y)) (mulA (map x) (map y))
          (Algebra.smul_def.{u, w} R A sR sA algebra x (map y))))
end_def

@[inherit_doc] scoped[RingTheory.LinearMap] notation "η" => Algebra.linearMap _ _
@[inherit_doc] scoped[RingTheory.LinearMap] notation "η[" R "]" => Algebra.linearMap R _

explicit_theorem @[simp]
linearMap_apply.{u, w} (R : Type u) (A : Type w)
    [sR : CommSemiring.{u} R] [sA : Semiring.{w} A] [algebra : Algebra.{u, w} R A sR sA]
    let semiringR := CommSemiring.toSemiring.{u} R sR;
    let opsR := Semiring.toNonAssocSemiring.{u} R semiringR;
    let opsA := Semiring.toNonAssocSemiring.{w} A sA;
    let addR := Semiring.toAddCommMonoid.{u} R semiringR;
    let addA := Semiring.toAddCommMonoid.{w} A sA;
    let moduleR := Semiring.toModule.{u} R semiringR;
    let moduleA := Algebra.toModule.{u, w} R A sR sA algebra;
    let scalarId := RingHom.id.{u} R opsR;
    let linearHom := LinearMap.{u, u, u, w}
      R R semiringR semiringR scalarId R A addR addA moduleR moduleA;
    let codomain := fun _r : R => A;
    let linear := DFunLike.coe.{(max (u + 1) (w + 1)), (u + 1), (w + 1)} linearHom R codomain
      (LinearMap.instFunLike.{u, u, u, w}
        R R R A semiringR semiringR addR addA moduleR moduleA scalarId)
      (Algebra.linearMap.{u, w} R A sR sA algebra);
    let hom := RingHom.{u, w} R A opsR opsA;
    let map := DFunLike.coe.{(max (u + 1) (w + 1)), (u + 1), (w + 1)}
      hom R codomain (RingHom.instFunLike.{u, w} R A opsR opsA)
      (Algebra.algebraMap.{u, w} R A sR sA algebra);
    (r : R) : Eq.{(w + 1)} A (linear r) (map r) :=
  rfl.{(w + 1)} A (linear r)
end_theorem

explicit_theorem
coe_linearMap.{u, w} (R : Type u) (A : Type w)
    [sR : CommSemiring.{u} R] [sA : Semiring.{w} A] [algebra : Algebra.{u, w} R A sR sA]
    let semiringR := CommSemiring.toSemiring.{u} R sR;
    let opsR := Semiring.toNonAssocSemiring.{u} R semiringR;
    let opsA := Semiring.toNonAssocSemiring.{w} A sA;
    let addR := Semiring.toAddCommMonoid.{u} R semiringR;
    let addA := Semiring.toAddCommMonoid.{w} A sA;
    let moduleR := Semiring.toModule.{u} R semiringR;
    let moduleA := Algebra.toModule.{u, w} R A sR sA algebra;
    let scalarId := RingHom.id.{u} R opsR;
    let linearHom := LinearMap.{u, u, u, w}
      R R semiringR semiringR scalarId R A addR addA moduleR moduleA;
    let codomain := fun _r : R => A;
    let linear := DFunLike.coe.{(max (u + 1) (w + 1)), (u + 1), (w + 1)} linearHom R codomain
      (LinearMap.instFunLike.{u, u, u, w}
        R R R A semiringR semiringR addR addA moduleR moduleA scalarId)
      (Algebra.linearMap.{u, w} R A sR sA algebra);
    let hom := RingHom.{u, w} R A opsR opsA;
    let map := DFunLike.coe.{(max (u + 1) (w + 1)), (u + 1), (w + 1)}
      hom R codomain (RingHom.instFunLike.{u, w} R A opsR opsA)
      (Algebra.algebraMap.{u, w} R A sR sA algebra);
    let functionType := ∀ _r : R, A; :
    Eq.{(max (u + 1) (w + 1))} functionType linear map :=
  rfl.{(max (u + 1) (w + 1))} functionType linear
end_theorem

-- see Note [higher instance priority]
-- We supply `toSMul` directly because `RingHom.id` is not reducible and cannot
-- be made so without a significant performance hit.
-- see library note [reducible non-instances].
explicit_instance computable
/-- The identity map inducing an `Algebra` structure. -/
(priority := 1100) id.{u} (R : Type u) [_ as sR : CommSemiring.{u} R]
    let semiringR := CommSemiring.toSemiring.{u} R sR;
    let opsR := Semiring.toNonAssocSemiring.{u} R semiringR;
    let scalarId := RingHom.id.{u} R opsR;
    let spread := RingHom.toAlgebra.{u, u} R R sR sR scalarId;
    let smul := instSMulOfMul.{u} R
      (Distrib.toMul.{u} R (instDistribOfSemiring.{u} R semiringR)); :
    Algebra.{u, u} R R sR semiringR :=
  Algebra.mk.{u, u} R R sR semiringR smul
    (Algebra.algebraMap.{u, u} R R sR semiringR spread)
    (Algebra.commutes.{u, u} R R sR semiringR spread)
    (Algebra.smul_def.{u, u} R R sR semiringR spread)
end_theorem

explicit_theorem @[simp]
linearMap_self.{u} (R : Type u) [sR : CommSemiring.{u} R]
    let semiringR := CommSemiring.toSemiring.{u} R sR;
    let opsR := Semiring.toNonAssocSemiring.{u} R semiringR;
    let addR := Semiring.toAddCommMonoid.{u} R semiringR;
    let moduleR := Semiring.toModule.{u} R semiringR;
    let scalarId := RingHom.id.{u} R opsR;
    let algebra := Algebra.id.{u} R sR;
    let algebraModule := Algebra.toModule.{u, u} R R sR semiringR algebra;
    let linearHom := LinearMap.{u, u, u, u}
      R R semiringR semiringR scalarId R R addR addR moduleR algebraModule;
    let linear := Algebra.linearMap.{u, u} R R sR semiringR algebra;
    let linearId := LinearMap.id.{u, u} R R semiringR addR moduleR; :
    Eq.{(u + 1)} linearHom linear linearId :=
  rfl.{(u + 1)} linearHom linear
end_theorem

explicit_theorem @[simp]
algebraMap_self.{u} {R : Type u} [sR : CommSemiring.{u} R]
    let semiringR := CommSemiring.toSemiring.{u} R sR;
    let opsR := Semiring.toNonAssocSemiring.{u} R semiringR;
    let hom := RingHom.{u, u} R R opsR opsR;
    let map := Algebra.algebraMap.{u, u} R R sR semiringR (Algebra.id.{u} R sR);
    let scalarId := RingHom.id.{u} R opsR; :
    Eq.{(u + 1)} hom map scalarId :=
  rfl.{(u + 1)} hom map
end_theorem

explicit_theorem
algebraMap_self_apply.{u} {R : Type u} [sR : CommSemiring.{u} R]
    let semiringR := CommSemiring.toSemiring.{u} R sR;
    let opsR := Semiring.toNonAssocSemiring.{u} R semiringR;
    let hom := RingHom.{u, u} R R opsR opsR;
    let map := DFunLike.coe.{(u + 1), (u + 1), (u + 1)}
      hom R (fun _r : R => R) (RingHom.instFunLike.{u, u} R R opsR opsR)
      (Algebra.algebraMap.{u, u} R R sR semiringR (Algebra.id.{u} R sR));
    (x : R) : Eq.{(u + 1)} R (map x) x :=
  rfl.{(u + 1)} R (map x)
end_theorem

end Algebra

explicit_theorem
algebraMap.smul.{u_1, u_2, u_3}
    {A : Type u_1} {B : Type u_2} (a : A) (b : B) (C : Type u_3)
    [_ as smAB : SMul.{u_1, u_2} A B]
    [_ as sB : CommSemiring.{u_2} B]
    [_ as sC : Semiring.{u_3} C]
    [_ as alg : Algebra.{u_2, u_3} B C sB sC]
    [_ as smAC : SMul.{u_1, u_3} A C]
    let smBC := Algebra.toSMul.{u_2, u_3} B C sB sC alg;
    [_ as tower : IsScalarTower.{u_1, u_2, u_3} A B C smAB smBC smAC]
    let opsB := Semiring.toNonAssocSemiring.{u_2} B (CommSemiring.toSemiring.{u_2} B sB);
    let opsC := Semiring.toNonAssocSemiring.{u_3} C sC;
    let hom := RingHom.{u_2, u_3} B C opsB opsC;
    let map := DFunLike.coe.{(max (u_2 + 1) (u_3 + 1)), (u_2 + 1), (u_3 + 1)}
      hom B (fun x : B => C) (RingHom.instFunLike.{u_2, u_3} B C opsB opsC)
      (Algebra.algebraMap.{u_2, u_3} B C sB sC alg);
    let smulAB := HSMul.hSMul.{u_1, u_2, u_2} A B B (instHSMul.{u_1, u_2} A B smAB);
    let smulAC := HSMul.hSMul.{u_1, u_3, u_3} A C C (instHSMul.{u_1, u_3} A C smAC);
    let smulBC := HSMul.hSMul.{u_2, u_3, u_3} B C C (instHSMul.{u_2, u_3} B C smBC);
    let one := OfNat.ofNat.{u_3} C 1 (One.toOfNat1.{u_3} C (AddMonoidWithOne.toOne.{u_3} C
      (AddCommMonoidWithOne.toAddMonoidWithOne.{u_3} C
        (NonAssocSemiring.toAddCommMonoidWithOne.{u_3} C opsC))));
    let ab := smulAB a b; :
    Eq.{(u_3 + 1)} C (map ab) (smulAC a (map b)) :=
  Eq.trans.{(u_3 + 1)} C (map ab) (smulBC ab one) (smulAC a (map b))
    (Algebra.algebraMap_eq_smul_one.{u_2, u_3} B C sB sC alg ab)
    (Eq.trans.{(u_3 + 1)} C (smulBC ab one) (smulAC a (smulBC b one)) (smulAC a (map b))
      (IsScalarTower.smul_assoc.{u_1, u_2, u_3} A B C smAB smBC smAC tower a b one)
      (congrArg.{(u_3 + 1), (u_3 + 1)} C C (smulBC b one) (map b)
        (fun x : C => smulAC a x)
        (Eq.symm.{(u_3 + 1)} C (map b) (smulBC b one)
          (Algebra.algebraMap_eq_smul_one.{u_2, u_3} B C sB sC alg b))))
end_theorem

explicit_theorem
algebraMap.smul'.{u_1, u_2, u_3}
    {A : Type u_1} {B : Type u_2} (a : A) (b : B) (C : Type u_3)
    [_ as smAB : SMul.{u_1, u_2} A B]
    [_ as sB : CommSemiring.{u_2} B]
    [_ as sC : Semiring.{u_3} C]
    [_ as alg : Algebra.{u_2, u_3} B C sB sC]
    [_ as mA : Monoid.{u_1} A]
    let mC := Semiring.toMonoid.{u_3} C sC;
    [_ as act : MulDistribMulAction.{u_1, u_3} A C mA mC]
    let smAC := SemigroupAction.toSMul.{u_1, u_3} A C (Monoid.toSemigroup.{u_1} A mA)
      (MulAction.toSemigroupAction.{u_1, u_3} A C mA
        (MulDistribMulAction.toMulAction.{u_1, u_3} A C mA mC act));
    let smBC := Algebra.toSMul.{u_2, u_3} B C sB sC alg;
    [_ as distrib : SMulDistribClass.{u_1, u_2, u_3} A B C smAB smAC smBC]
    let opsB := Semiring.toNonAssocSemiring.{u_2} B (CommSemiring.toSemiring.{u_2} B sB);
    let opsC := Semiring.toNonAssocSemiring.{u_3} C sC;
    let hom := RingHom.{u_2, u_3} B C opsB opsC;
    let map := DFunLike.coe.{(max (u_2 + 1) (u_3 + 1)), (u_2 + 1), (u_3 + 1)}
      hom B (fun x : B => C) (RingHom.instFunLike.{u_2, u_3} B C opsB opsC)
      (Algebra.algebraMap.{u_2, u_3} B C sB sC alg);
    let smulAB := HSMul.hSMul.{u_1, u_2, u_2} A B B (instHSMul.{u_1, u_2} A B smAB);
    let smulAC := HSMul.hSMul.{u_1, u_3, u_3} A C C (instHSMul.{u_1, u_3} A C smAC);
    let smulBC := HSMul.hSMul.{u_2, u_3, u_3} B C C (instHSMul.{u_2, u_3} B C smBC);
    let one := OfNat.ofNat.{u_3} C 1 (One.toOfNat1.{u_3} C (AddMonoidWithOne.toOne.{u_3} C
      (AddCommMonoidWithOne.toAddMonoidWithOne.{u_3} C
        (NonAssocSemiring.toAddCommMonoidWithOne.{u_3} C opsC))));
    let ab := smulAB a b;
    let scaledOne := smulBC ab one;
    let scaledAction := smulBC ab (smulAC a one);
    let outerAction := smulAC a (smulBC b one); :
    Eq.{(u_3 + 1)} C (map ab) (smulAC a (map b)) :=
  Eq.trans.{(u_3 + 1)} C (map ab) scaledOne (smulAC a (map b))
    (Algebra.algebraMap_eq_smul_one.{u_2, u_3} B C sB sC alg ab)
    (Eq.trans.{(u_3 + 1)} C scaledOne scaledAction (smulAC a (map b))
      (congrArg.{(u_3 + 1), (u_3 + 1)} C C one (smulAC a one)
        (fun x : C => smulBC ab x)
        (Eq.symm.{(u_3 + 1)} C (smulAC a one) one
          (MulDistribMulAction.smul_one.{u_1, u_3} A C mA mC act a)))
      (Eq.trans.{(u_3 + 1)} C scaledAction outerAction (smulAC a (map b))
        (Eq.symm.{(u_3 + 1)} C outerAction scaledAction
          (SMulDistribClass.smul_distrib_smul.{u_1, u_2, u_3}
            A B C smAB smAC smBC distrib a b one))
        (congrArg.{(u_3 + 1), (u_3 + 1)} C C (smulBC b one) (map b)
          (fun x : C => smulAC a x)
          (Eq.symm.{(u_3 + 1)} C (map b) (smulBC b one)
            (Algebra.algebraMap_eq_smul_one.{u_2, u_3} B C sB sC alg b)))))
end_theorem

explicit_abbrev noncomputable
/-- A unital non-unital algebra is an algebra.

This constructor is primarily intended to be used within proofs since it creates bad definitional
equalities. -/
IsUnital.toAlgebra.{u_1, u_2}
    {R : Type u_1} {A : Type u_2}
    [_ as sR : CommSemiring.{u_1} R]
    [_ as sA : NonUnitalSemiring.{u_2} A]
    let semiringR := CommSemiring.toSemiring.{u_1} R sR;
    let opsA := NonUnitalSemiring.toNonUnitalNonAssocSemiring.{u_2} A sA;
    let addA := NonUnitalNonAssocSemiring.toAddCommMonoid.{u_2} A opsA;
    [_ as m : Module.{u_1, u_2} R A semiringR addA]
    let addMonoidA := AddCommMonoid.toAddMonoid.{u_2} A addA;
    let addZeroClass := AddMonoid.toAddZeroClass.{u_2} A addMonoidA;
    let addZero := AddZeroClass.toAddZero.{u_2} A addZeroClass;
    let zero := AddZero.toZero.{u_2} A addZero;
    let monoidR := Semiring.toMonoid.{u_1} R semiringR;
    let distribAction := Module.toDistribMulAction.{u_1, u_2} R A semiringR addA m;
    let distribSmul := DistribMulAction.toDistribSMul.{u_1, u_2}
      R A monoidR addMonoidA distribAction;
    let smulZero := DistribSMul.toSMulZeroClass.{u_1, u_2} R A addZeroClass distribSmul;
    let smul := SMulZeroClass.toSMul.{u_1, u_2} R A zero smulZero;
    let distrib := NonUnitalNonAssocSemiring.toDistrib.{u_2} A opsA;
    let mul := Distrib.toMul.{u_2} A distrib;
    let smAA := instSMulOfMul.{u_2} A mul;
    [_ as tower : IsScalarTower.{u_1, u_2, u_2} R A A smul smAA smul]
    [_ as comm : SMulCommClass.{u_1, u_2, u_2} R A A smul smAA]
    [_ as unit : IsUnital.{u_2} A mul] :
    Algebra.{u_1, u_2} R A sR (IsUnital.toSemiring.{u_2} A sA unit) :=
  Algebra.ofModule.{u_1, u_2} R A sR (IsUnital.toSemiring.{u_2} A sA unit) m
    (smul_mul_assoc.{u_1, u_2} R A mul smul tower)
    (mul_smul_comm.{u_1, u_2} R A mul smul comm)
end_def
