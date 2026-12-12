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
  algebraMap (R) (A) : R →+* A
  commutes' : ∀ r x, algebraMap r * x = x * algebraMap r
  smul_def' : ∀ r x, r • x = algebraMap r * x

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

/-- Creating an algebra from a morphism to the center of a semiring.
See note [reducible non-instances].

*Warning:* In general this should not be used if `S` already has a `SMul R S`
instance, since this creates another `SMul R S` instance from the supplied `RingHom` and
this will likely create a diamond. -/
abbrev RingHom.toAlgebra' {R S} [CommSemiring R] [Semiring S] (i : R →+* S)
    (h : ∀ c x, i c * x = x * i c) : Algebra R S where
  smul c x := i c * x
  commutes' := h
  smul_def' _ _ := rfl
  algebraMap := i

-- just simple lemmas for a declaration that is itself primed, no need for docstrings
set_option linter.docPrime false in
theorem RingHom.smul_toAlgebra' {R S} [CommSemiring R] [Semiring S] (i : R →+* S)
    (h : ∀ c x, i c * x = x * i c) (r : R) (s : S) :
    let _ := RingHom.toAlgebra' i h
    r • s = i r * s := rfl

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

/-- Creating an algebra from a morphism to a commutative semiring.
See note [reducible non-instances].

*Warning:* In general this should not be used if `S` already has a `SMul R S`
instance, since this creates another `SMul R S` instance from the supplied `RingHom` and
this will likely create a diamond. -/
abbrev RingHom.toAlgebra {R S} [CommSemiring R] [CommSemiring S] (i : R →+* S) : Algebra R S :=
  i.toAlgebra' fun _ => mul_comm _

theorem RingHom.smul_toAlgebra {R S} [CommSemiring R] [CommSemiring S] (i : R →+* S)
    (r : R) (s : S) :
    let _ := RingHom.toAlgebra i
    r • s = i r * s := rfl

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

variable {R : Type u} {S : Type v} {A : Type w}

/-- Let `R` be a commutative semiring, let `A` be a semiring with a `Module R` structure.
If `(r • 1) * x = x * (r • 1) = r • x` for all `r : R` and `x : A`, then `A` is an `Algebra`
over `R`.

See note [reducible non-instances]. -/
abbrev ofModule' [CommSemiring R] [Semiring A] [Module R A]
    (h₁ : ∀ (r : R) (x : A), r • (1 : A) * x = r • x)
    (h₂ : ∀ (r : R) (x : A), x * r • (1 : A) = r • x) : Algebra R A where
  algebraMap :=
  { toFun r := r • (1 : A)
    map_one' := one_smul _ _
    map_mul' r₁ r₂ := by simp only [h₁, mul_smul]
    map_zero' := zero_smul _ _
    map_add' r₁ r₂ := add_smul r₁ r₂ 1 }
  commutes' r x := by simp [h₁, h₂]
  smul_def' r x := by simp [h₁]

/-- Let `R` be a commutative semiring, let `A` be a semiring with a `Module R` structure.
If `(r • x) * y = x * (r • y) = r • (x * y)` for all `r : R` and `x y : A`, then `A`
is an `Algebra` over `R`.

See note [reducible non-instances]. -/
abbrev ofModule [CommSemiring R] [Semiring A] [Module R A]
    (h₁ : ∀ (r : R) (x y : A), r • x * y = r • (x * y))
    (h₂ : ∀ (r : R) (x y : A), x * r • y = r • (x * y)) : Algebra R A :=
  ofModule' (fun r x => by rw [h₁, one_mul]) fun r x => by rw [h₂, mul_one]

section Semiring

variable [CommSemiring R] [CommSemiring S]
variable [Semiring A] [Algebra R A]

-- We'll later use this to show `Algebra ℤ M` is a subsingleton.
/-- To prove two algebra structures on a fixed `[CommSemiring R] [Semiring A]` agree,
it suffices to check the `algebraMap`s agree.
-/
@[ext]
theorem algebra_ext {R : Type*} [CommSemiring R] {A : Type*} [Semiring A] (P Q : Algebra R A)
    (h : ∀ r : R, (haveI := P; algebraMap R A r) = haveI := Q; algebraMap R A r) :
    P = Q := by
  replace h : P.algebraMap = Q.algebraMap := DFunLike.ext _ _ h
  have h' : (haveI := P; (· • ·) : R → A → A) = (haveI := Q; (· • ·) : R → A → A) := by
    funext r a
    rw [P.smul_def', Q.smul_def', h]
  rcases P with @⟨⟨P⟩⟩
  congr

/-- An auxiliary lemma used to prove theorems of the form
`RingHom.X (algebraMap R S) ↔ Algebra.X R S`. -/
lemma _root_.toAlgebra_algebraMap [Algebra R S] :
    (algebraMap R S).toAlgebra = ‹_› :=
  algebra_ext _ _ fun _ ↦ rfl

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

section compHom

variable (A) (f : S →+* R)

/--
Compose an `Algebra` with a `RingHom`, with action `f s • m`.

This is the algebra version of `Module.compHom`.
-/
abbrev compHom : Algebra S A where
  __ := Module.compHom A f
  algebraMap := (algebraMap R A).comp f
  commutes' _ _ := Algebra.commutes _ _
  smul_def' _ _ := Algebra.smul_def _ _

theorem compHom_smul_def (s : S) (x : A) :
    letI := compHom A f
    s • x = f s • x := rfl

theorem compHom_algebraMap_eq :
    letI := compHom A f
    algebraMap S A = (algebraMap R A).comp f := rfl

theorem compHom_algebraMap_apply (s : S) :
    letI := compHom A f
    algebraMap S A s = (algebraMap R A) (f s) := rfl

end compHom


variable (R A)

/-- The canonical ring homomorphism `algebraMap R A : R →+* A` for any `R`-algebra `A`,
packaged as an `R`-linear map.
-/
protected def linearMap : R →ₗ[R] A :=
  { algebraMap R A with map_smul' := fun x y => by simp [Algebra.smul_def] }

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
/-- The identity map inducing an `Algebra` structure. -/
instance (priority := 1100) id : Algebra R R where
  -- We override `toFun` and `toSMul` because `RingHom.id` is not reducible and cannot
  -- be made so without a significant performance hit.
  -- see library note [reducible non-instances].
  toSMul := instSMulOfMul
  __ := (RingHom.id R).toAlgebra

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

variable {R A}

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

end Semiring

end Algebra

section algebraMap

variable {A B : Type*} (a : A) (b : B) (C : Type*)
  [SMul A B] [CommSemiring B] [Semiring C] [Algebra B C]

theorem algebraMap.smul [SMul A C] [IsScalarTower A B C] :
    algebraMap B C (a • b) = a • (algebraMap B C b) := by
  simp [Algebra.algebraMap_eq_smul_one]

theorem algebraMap.smul' [Monoid A] [MulDistribMulAction A C] [SMulDistribClass A B C] :
    algebraMap B C (a • b) = a • (algebraMap B C b) := by
  simp [Algebra.algebraMap_eq_smul_one, smul_distrib_smul]

end algebraMap

attribute [local instance] IsUnital.toSemiring in
/-- A unital non-unital algebra is an algebra.

This constructor is primarily intended to be used within proofs since it creates bad definitional
equalities. -/
noncomputable abbrev IsUnital.toAlgebra {R A : Type*} [CommSemiring R] [NonUnitalSemiring A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [IsUnital A] : Algebra R A :=
  .ofModule smul_mul_assoc mul_smul_comm
