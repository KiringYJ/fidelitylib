/-
Copyright (c) 2019 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison, Nicolò Cavalleri
-/
module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Sums of translates of a continuous function is a period continuous function.

-/

public section
assert_not_exists StoneCech StarModule

namespace ContinuousMap

section Periodicity

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Summing translates of a function -/

/-- A convergent sum of translates of `f` by `ℤ • p` is periodic with period `p`. -/
theorem periodic_tsum_comp_add_zsmul [AddCommGroup X] [ContinuousAdd X] [AddCommMonoid Y]
    [ContinuousAdd Y] [T2Space Y] (f : C(X, Y)) (p : X)
    (h : Summable fun n : ℤ => f.comp (ContinuousMap.addRight (n • p))) :
    Function.Periodic (⇑(∑' n : ℤ, f.comp (ContinuousMap.addRight (n • p)))) p := by
  intro x
  apply (hasSum_apply h.hasSum (x + p)).unique
  simpa only [Function.comp_def, Equiv.coe_addRight, comp_apply, coe_addRight,
    add_one_zsmul, add_comm (_ • p) p, ← add_assoc] using
    (Equiv.addRight (1 : ℤ)).hasSum_iff.mpr (hasSum_apply h.hasSum x)

end Periodicity

end ContinuousMap
