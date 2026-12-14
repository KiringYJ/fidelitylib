/-
Copyright (c) 2018 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau, Yury Kudryashov
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Data.Rat.Cast.CharZero

/-!
# Further basic results about `Algebra`'s over `ℚ`.

This file could usefully be split further.
-/

public section

assert_not_exists Subgroup

variable {F R S : Type*}

namespace RingHom

/-- A ring homomorphism commutes with the chosen rational algebra maps. -/
@[simp]
theorem map_rat_algebraMap [sR : Semiring R] [sS : Semiring S] [aR : Algebra ℚ R]
    [aS : Algebra ℚ S] (f : R →+* S) (r : ℚ) : f (algebraMap ℚ R r) = algebraMap ℚ S r :=
  RingHom.congr_fun (Subsingleton.elim (f.comp (algebraMap ℚ R)) (algebraMap ℚ S)) r

end RingHom

namespace NNRat

/-- The nonnegative rational algebra structure supplied by the division semiring. -/
noncomputable instance _root_.DivisionSemiring.toNNRatAlgebra [d : DivisionSemiring R]
    [c : CharZero R] : Algebra ℚ≥0 R where
  smul_def' := smul_def
  algebraMap := castHom _
  commutes' := cast_commute

/-- Ring homomorphisms between characteristic-zero division semirings preserve
nonnegative rational scalars. -/
instance _root_.RingHomClass.toLinearMapClassNNRat [dR : DivisionSemiring R] [cR : CharZero R]
    [dS : DivisionSemiring S] [cS : CharZero S] [fl : FunLike F R S] [hom : RingHomClass F R S] :
    LinearMapClass F ℚ≥0 R S where
  map_smulₛₗ f q a := by
    simp only [smul_def, map_mul, map_nnratCast]
    rfl

variable [d : DivisionSemiring S] [c : CharZero S] [action : SMul R S]

/-- Nonnegative rational scalars commute with actions that commute with multiplication. -/
instance instSMulCommClass [comm : SMulCommClass R S S] : SMulCommClass ℚ≥0 R S where
  smul_comm q a b := by simp [smul_def, mul_smul_comm]

/-- An action commuting with multiplication on `S` commutes with its nonnegative rational action. -/
instance instSMulCommClass' [comm : SMulCommClass S R S] : SMulCommClass R ℚ≥0 S :=
  have := SMulCommClass.symm S R S
  SMulCommClass.symm ℚ≥0 R S

end NNRat

namespace Rat

/-- The rational algebra structure supplied by the division ring. -/
noncomputable instance _root_.DivisionRing.toRatAlgebra [d : DivisionRing R]
    [c : CharZero R] : Algebra ℚ R where
  smul_def' := smul_def
  algebraMap := castHom _
  commutes' := cast_commute

/-- Ring homomorphisms between characteristic-zero division rings preserve rational scalars. -/
instance _root_.RingHomClass.toLinearMapClassRat [dR : DivisionRing R] [cR : CharZero R]
    [dS : DivisionRing S] [cS : CharZero S] [fl : FunLike F R S] [hom : RingHomClass F R S] :
    LinearMapClass F ℚ R S where
  map_smulₛₗ f q a := by
    simp only [smul_def, map_mul, map_ratCast]
    rfl

/-- A ring equivalence between division rings of characteristic zero preserves rational scalars. -/
instance _root_.RingEquivClass.toLinearEquivClassRat [dR : DivisionRing R] [cR : CharZero R]
    [dS : DivisionRing S] [cS : CharZero S] [equiv : EquivLike F R S]
    [ringEquiv : RingEquivClass F R S] :
    LinearEquivClass F ℚ R S where
  map_smulₛₗ f c x := by simp [Algebra.smul_def]

variable [d : DivisionRing S] [c : CharZero S] [action : SMul R S]

/-- Rational scalars commute with actions that commute with multiplication. -/
instance instSMulCommClass [comm : SMulCommClass R S S] : SMulCommClass ℚ R S where
  smul_comm q a b := by simp [smul_def, mul_smul_comm]

/-- An action commuting with multiplication on `S` commutes with its rational action. -/
instance instSMulCommClass' [comm : SMulCommClass S R S] : SMulCommClass R ℚ S :=
  have := SMulCommClass.symm S R S
  SMulCommClass.symm ℚ R S

/-- A semiring has at most one rational algebra structure. -/
instance algebra_rat_subsingleton {R} [sR : Semiring R] : Subsingleton (Algebra ℚ R) :=
  ⟨fun x y => Algebra.algebra_ext x y <| RingHom.congr_fun <| Subsingleton.elim _ _⟩

end Rat
