/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.Algebra.Ring.Int.Field
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.Polynomial.Basic

/-! # Semilinear maps over nonsurjective scalar homomorphisms

The regular module of a commutative domain is semisimple only if the domain is a field.
This obstructs both directions of semisimplicity transfer when changing scalars.
-/

public section

namespace Counterexample

open Polynomial

/-- The inclusion of the integers into the rationals has simple target over ℚ. -/
theorem semisimpleModule_injective_counterexample :
    ∃ f : ℤ →ₛₗ[Int.castRingHom ℚ] ℚ, Function.Injective f ∧
      IsSemisimpleModule ℚ ℚ ∧ ¬ IsSemisimpleModule ℤ ℤ :=
  ⟨(Int.castRingHom ℚ).toSemilinearMap, Int.cast_injective, inferInstance,
    fun _ ↦ Int.not_isField (IsArtinianRing.isField_of_isDomain ℤ)⟩

/-- The identity on ℚ[X] is bijective from a vector space to a nonsemisimple regular module. -/
theorem semisimpleModule_surjective_counterexample :
    ∃ f : ℚ[X] →ₛₗ[algebraMap ℚ ℚ[X]] ℚ[X], Function.Bijective f ∧
      IsSemisimpleModule ℚ ℚ[X] ∧ ¬ IsSemisimpleModule ℚ[X] ℚ[X] :=
  ⟨{ AddMonoidHom.id ℚ[X] with map_smul' := fun r p ↦ Algebra.smul_def r p },
    Function.bijective_id, inferInstance,
    fun _ ↦ Polynomial.not_isField ℚ (IsArtinianRing.isField_of_isDomain ℚ[X])⟩

end Counterexample
