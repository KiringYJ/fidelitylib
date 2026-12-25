/-
Copyright (c) 2024 Junyan Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junyan Xu, Yi-Jing Tseng
-/
module

public import Mathlib.RingTheory.SimpleModule.Basic

/-! # Semisimplicity along semilinear maps

A surjective scalar homomorphism lets us identify the source with the range of an injection,
or the target with the quotient by the kernel of a surjection, at the level of submodules.

Over the inclusion ℤ → ℚ, the injective semilinear map ℤ → ℚ has simple target over ℚ,
while the regular ℤ-module is not semisimple. Over the inclusion ℚ → ℚ[X], the identity
on ℚ[X] is a bijective semilinear map from a vector space to the regular ℚ[X]-module,
where the ideal `(X)` has no complement. See `Counterexamples.SemisimpleModule`.
-/

public section

namespace LinearMap

variable {R S : Type*} [Ring R] [Ring S]
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  {σ : R →+* S} [RingHomSurjective σ] (l : M →ₛₗ[σ] N)

/-- Semisimplicity pulls back along an injective semilinear map over a surjection. -/
theorem isSemisimpleModule_of_injective (hl : Function.Injective l)
    [IsSemisimpleModule S N] : IsSemisimpleModule R M :=
  (l.rangeRestrict.isSemisimpleModule_iff_of_bijective
    ⟨l.injective_rangeRestrict_iff.mpr hl, l.surjective_rangeRestrict⟩).mpr inferInstance

/-- Semisimplicity descends along a surjective semilinear map over a surjection. -/
theorem isSemisimpleModule_of_surjective (hl : Function.Surjective l)
    [IsSemisimpleModule R M] : IsSemisimpleModule S N := by
  refine ((ker l).liftQ l le_rfl |>.isSemisimpleModule_iff_of_bijective ⟨?_, ?_⟩).mp inferInstance
  · exact ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  · rwa [← range_eq_top, Submodule.range_liftQ, range_eq_top]

end LinearMap
