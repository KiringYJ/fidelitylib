/-
Copyright (c) 2026 Eric Wieser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Wieser, Yi-Jing Tseng
-/
module

public import Mathlib.RingTheory.Congruence.Basic

/-! # Generated congruences under equivalences -/

public section

open scoped Function

namespace RingCon

variable {R R' : Type*} [Add R] [Mul R] [Add R'] [Mul R']

/-- Generating a congruence commutes with transport by an additive and multiplicative
equivalence. No ring laws are required. -/
theorem comap_ringConGen_equiv
    {F} [EquivLike F R' R] [MulHomClass F R' R] [AddHomClass F R' R]
    (r : R → R → Prop) (f : F) :
    (ringConGen r).comap f = ringConGen (r on f) := by
  let e : R' ≃+* R :=
    { EquivLike.toEquiv f with map_mul' := map_mul f, map_add' := map_add f }
  refine le_antisymm ?_ (le_comap_ringConGen _ _)
  have h : ringConGen r ≤ (ringConGen (r on e)).comap e.symm := by
    refine ringConGen_le.mpr fun x y hxy => le_ringConGen (r := r on e) _ _ ?_
    change r (e (e.symm x)) (e (e.symm y))
    simpa using hxy
  intro x y hxy
  have h' : ringConGen (r on e) (e.symm (e x)) (e.symm (e y)) := h hxy
  rw [e.symm_apply_apply, e.symm_apply_apply] at h'
  exact h'

end RingCon
