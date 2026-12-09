/-
Copyright (c) 2018 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau, Yury Kudryashov
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Data.Rat.Cast.CharZero
meta import Mathlib.Lean.Elab.PriorityIndependent.ExplicitTheorems

/-!
# The rational algebra map

In a division ring of characteristic zero, the map supplied by a rational algebra structure agrees
pointwise with the canonical rational cast.
-/

public section

explicit_theorem
/-- The map of the chosen rational algebra sends a rational to its canonical cast. -/
Rat.algebraMap_eq_cast.{u} {K : Type u} [d : DivisionRing.{u} K]
    let ring := DivisionRing.toRing.{u} K d;
    [c : CharZero.{u} K
      (AddGroupWithOne.toAddMonoidWithOne.{u} K (Ring.toAddGroupWithOne.{u} K ring))]
    let semiring := Ring.toSemiring.{u} K ring;
    [a : Algebra.{0, u} Rat K Rat.commSemiring semiring]
    let source := Semiring.toNonAssocSemiring.{0} Rat
      (CommSemiring.toSemiring.{0} Rat Rat.commSemiring);
    let target := Semiring.toNonAssocSemiring.{u} K semiring;
    let hom := RingHom.{0, u} Rat K source target;
    let funLike := RingHom.instFunLike.{0, u} Rat K source target;
    let map := Algebra.algebraMap.{0, u} Rat K Rat.commSemiring semiring a;
    let cast := DivisionRing.toRatCast.{u} K d c;
    (q : Rat) : Eq.{(u + 1)} K
        (DFunLike.coe.{(u + 1), 1, (u + 1)} hom Rat (fun _x : Rat => K) funLike map q)
        (Rat.cast.{u} K cast q) :=
  map_ratCast.{0, u, u} Rat hom K Rat.instDivisionRing Rat.instCharZero d c
    funLike (RingHom.instRingHomClass.{0, u} Rat K source target) map q
end_theorem
