/-
Copyright (c) 2025 Junyan Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junyan Xu, Yi-Jing Tseng
-/
module

public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Nilpotent.Basic

/-! # Semiprimary rings and passage to the opposite ring -/

public section

variable {R : Type*} [Ring R]

open MulOpposite

-- The opposite quotient map has semisimple target and nilpotent kernel.
private theorem semiprimary_of_op_equiv {S : Type*} [Ring S] [IsSemiprimaryRing R]
    (e : S ≃+* Rᵐᵒᵖ) : IsSemiprimaryRing S := by
  let f := (RingHom.op (Ideal.Quotient.mk (Ring.jacobson R))).comp e.toRingHom
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective y.unop
    exact ⟨e.symm (op x), by simp [f, hx]⟩
  have hpow (n : ℕ) : ∀ x ∈ RingHom.ker f ^ n, (e x).unop ∈ Ring.jacobson R ^ n := by
    induction n with
    | zero => simp [Submodule.pow_zero]
    | succ n ih =>
      rw [Submodule.pow_succ, Ideal.IsTwoSided.pow_succ]
      intro x hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro a ha b hb
        rw [map_mul, unop_mul]
        refine Ideal.mul_mem_mul ?_ (ih a ha)
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        simpa [f] using congrArg unop (RingHom.mem_ker.mp hb)
      · intro a b ha hb
        rw [map_add, unop_add]
        exact add_mem ha hb
  obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := R)
  have hker : RingHom.ker f ^ n = 0 := by
    refine eq_bot_iff.mpr fun x hx ↦ ?_
    have h := hpow n x hx
    rw [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at h
    simpa using h
  have hJ : Ring.jacobson S = RingHom.ker f := by
    have : RingHomSurjective f := ⟨hf⟩
    apply le_antisymm
    · simpa only [IsSemisimpleRing.jacobson_eq_bot, RingHom.ker_eq_comap_bot] using
        Ring.le_comap_jacobson f
    · intro x hx
      rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
      intro y
      have hnil : IsNilpotent (y * x) := by
        refine ⟨n, ?_⟩
        have h := Ideal.pow_mem_pow ((RingHom.ker f).mul_mem_left y hx) n
        rwa [hker, Ideal.zero_eq_bot, Ideal.mem_bot] at h
      obtain ⟨z, hz⟩ := hnil.isUnit_one_add.exists_left_inv
      exact ⟨z, by rwa [Ideal.mem_bot, sub_eq_zero, mul_assoc, ← mul_add_one, add_comm]⟩
  exact ⟨((Ideal.quotEquivOfEq hJ).trans (f.quotientKerEquivOfSurjective hf)).symm.isSemisimpleRing,
    hJ.symm ▸ (show IsNilpotent (RingHom.ker f) from ⟨n, hker⟩)⟩

/-- Being semiprimary is left-right symmetric. -/
theorem isSemiprimaryRing_mulOpposite_iff : IsSemiprimaryRing Rᵐᵒᵖ ↔ IsSemiprimaryRing R :=
  ⟨fun _ ↦ semiprimary_of_op_equiv (RingEquiv.opOp R),
    fun _ ↦ semiprimary_of_op_equiv (RingEquiv.refl _)⟩

/-- The opposite of a semiprimary ring is semiprimary. -/
theorem IsSemiprimaryRing.mulOpposite [IsSemiprimaryRing R] : IsSemiprimaryRing Rᵐᵒᵖ :=
  isSemiprimaryRing_mulOpposite_iff.mpr ‹_›

/-- For a left Artinian ring the right Noetherian and right Artinian conditions coincide. -/
theorem IsArtinianRing.isNoetherianRing_iff_isArtinianRing_mulOpposite
    [IsArtinianRing R] : IsNoetherianRing Rᵐᵒᵖ ↔ IsArtinianRing Rᵐᵒᵖ := by
  have := IsSemiprimaryRing.mulOpposite (R := R)
  exact IsSemiprimaryRing.isNoetherian_iff_isArtinian
