/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.Tactic.NormNum

/-!
# Scalar witnesses for fractional ideal quotients

Test scalar multiplication on the fractional ideal presentation of `ℤ/3ℤ` and on zero quotients.
-/

open scoped nonZeroDivisors
open FractionalIdeal

/-- info: Unknown constant `FractionalIdeal.divMod` -/
#guard_msgs in
#check_failure FractionalIdeal.divMod

/-- info: Unknown constant `FractionalIdeal.quotientEquiv` -/
#guard_msgs in
#check_failure FractionalIdeal.quotientEquiv

private abbrev IntFractionalIdeal := FractionalIdeal ℤ⁰ ℚ

private noncomputable def threeIdeal : IntFractionalIdeal := spanSingleton ℤ⁰ (3 : ℚ)

private theorem mem_threeIdeal {x : ℚ} : x ∈ threeIdeal ↔ ∃ n : ℤ, (n : ℚ) * 3 = x := by
  simp [threeIdeal, mem_spanSingleton, Algebra.smul_def]

private theorem threeIdeal_le_one : threeIdeal ≤ 1 := by
  rw [threeIdeal, spanSingleton_le_iff_mem, mem_one_iff]
  exact ⟨3, by norm_num⟩

private theorem one_not_mem_threeIdeal : (1 : ℚ) ∉ threeIdeal := by
  intro h
  obtain ⟨n, hn⟩ := mem_threeIdeal.mp h
  have : n * 3 = 1 := by exact_mod_cast hn
  have hu := Int.isUnit_iff.mp (IsUnit.of_mul_eq_one_right n this)
  norm_num at hu

private theorem threeIdeal_ne_one : threeIdeal ≠ 1 :=
  fun h => one_not_mem_threeIdeal (h ▸ (one_mem_one ℤ⁰ : (1 : ℚ) ∈ (1 : IntFractionalIdeal)))

private theorem gen_mod_three (a b x : ℤ)
    (h : (a : ℚ) * 3 + (b : ℚ) * (x : ℚ) = 1) :
    threeIdeal + spanSingleton ℤ⁰ (x : ℚ) * (1 : IntFractionalIdeal) = 1 := by
  rw [mul_one, ← sup_eq_add]
  refine le_antisymm (sup_le threeIdeal_le_one ?_) ?_
  · rw [spanSingleton_le_iff_mem, mem_one_iff]
    exact ⟨x, by simp⟩
  · rw [← spanSingleton_one, spanSingleton_le_iff_mem, ← mem_coe, coe_sup]
    exact Submodule.mem_sup.mpr ⟨_, mem_threeIdeal.mpr ⟨a, rfl⟩,
      _, (mem_spanSingleton ℤ⁰).mpr ⟨b, by simp [Algebra.smul_def]⟩, h⟩

private theorem one_generates :
    threeIdeal + spanSingleton ℤ⁰ (1 : ℚ) * (1 : IntFractionalIdeal) = 1 :=
  gen_mod_three 0 1 1 (by norm_num)

private theorem two_generates :
    threeIdeal + spanSingleton ℤ⁰ (2 : ℚ) * (1 : IntFractionalIdeal) = 1 :=
  gen_mod_three 1 (-1) 2 (by norm_num)

private theorem four_generates :
    threeIdeal + spanSingleton ℤ⁰ (4 : ℚ) * (1 : IntFractionalIdeal) = 1 :=
  gen_mod_three (-1) 1 4 (by norm_num)

private abbrev IdealQuotient (I J : IntFractionalIdeal) :=
  I ⧸ J.coeToSubmodule.comap I.coeToSubmodule.subtype

private def unitRepresentative (n : ℤ) : ((1 : IntFractionalIdeal).coeToSubmodule) :=
  ⟨n, (mem_one_iff ℤ⁰).mpr ⟨n, by simp⟩⟩

private noncomputable def modThreeEquiv (x : ℚ)
    (hx : threeIdeal + spanSingleton ℤ⁰ x * (1 : IntFractionalIdeal) = 1) :
    IdealQuotient 1 threeIdeal ≃ₗ[ℤ] IdealQuotient 1 threeIdeal :=
  quotientEquivOfMul x rfl hx (by simp)

example : modThreeEquiv 1 one_generates (Submodule.Quotient.mk (unitRepresentative 1)) =
    Submodule.Quotient.mk (unitRepresentative 1) := by
  rw [modThreeEquiv, quotientEquivOfMul_apply_mk]
  congr 1
  apply Subtype.ext
  simp [unitRepresentative]

example : modThreeEquiv 2 two_generates (Submodule.Quotient.mk (unitRepresentative 1)) =
    Submodule.Quotient.mk (unitRepresentative 2) := by
  rw [modThreeEquiv, quotientEquivOfMul_apply_mk]
  congr 1
  apply Subtype.ext
  simp [unitRepresentative]

example : modThreeEquiv 1 one_generates ≠ modThreeEquiv 2 two_generates := by
  intro h
  have hd := (quotientEquivOfMul_eq_iff rfl two_generates one_generates (by simp)).mp h.symm
  rw [mul_one, spanSingleton_le_iff_mem, show (2 : ℚ) - 1 = 1 by norm_num] at hd
  exact one_not_mem_threeIdeal hd

example : modThreeEquiv 1 one_generates = modThreeEquiv 4 four_generates := by
  unfold modThreeEquiv
  refine (quotientEquivOfMul_eq_iff _ _ _ _).2 ?_
  rw [mul_one, spanSingleton_le_iff_mem, mem_threeIdeal]
  exact ⟨-1, by norm_num⟩

example : threeIdeal + spanSingleton ℤ⁰ (3 : ℚ) * (1 : IntFractionalIdeal) ≠ 1 := by
  change threeIdeal + threeIdeal * 1 ≠ 1
  simpa only [mul_one, ← sup_eq_add, sup_idem] using threeIdeal_ne_one

example : threeIdeal + spanSingleton ℤ⁰ (0 : ℚ) * (1 : IntFractionalIdeal) ≠ 1 := by
  simpa using threeIdeal_ne_one

-- The witness for the target does not make multiplication descend from the zero source quotient.
example : (1 : IntFractionalIdeal) * threeIdeal ≠ 1 * 1 := by
  simpa using threeIdeal_ne_one

/-! The explicit constructor also works outside the nonzero hypotheses of the existence theorem. -/

example : Nonempty (IdealQuotient 1 0 ≃ₗ[ℤ] IdealQuotient 1 0) :=
  ⟨quotientEquivOfMul 1 (by simp) (by simp) (by simp)⟩

example : Nonempty (IdealQuotient 0 0 ≃ₗ[ℤ] IdealQuotient 1 1) :=
  ⟨quotientEquivOfMul 0 (by simp) (by simp) (by simp)⟩

example : Nonempty (IdealQuotient 1 1 ≃ₗ[ℤ] IdealQuotient 1 1) :=
  ⟨quotientEquivOfMul 0 (by simp) (by simp) (by simp)⟩

example : Nonempty (IdealQuotient 1 1 ≃ₗ[ℤ] IdealQuotient 0 0) :=
  ⟨quotientEquivOfMul 0 (by simp) (by simp) (by simp)⟩

/--
error: unsolved goals
⊢ False
-/
#guard_msgs in
example : Nonempty (IdealQuotient 1 0 ≃ₗ[ℤ] IdealQuotient 0 0) :=
  ⟨quotientEquivOfMul 0 (by simp) (by simp) (by simp)⟩

example : ¬ Nonempty (IdealQuotient 1 0 ≃ₗ[ℤ] IdealQuotient 0 0) := by
  rintro ⟨e⟩
  have hsub : Subsingleton (IdealQuotient 0 0) :=
    Submodule.Quotient.subsingleton_iff.mpr (Submodule.comap_subtype_self _)
  have h : (Submodule.Quotient.mk (unitRepresentative 1) : IdealQuotient 1 0) = 0 :=
    e.injective (hsub.elim _ _)
  have hh := (Submodule.Quotient.mk_eq_zero _).mp h
  change (1 : ℚ) ∈ (0 : IntFractionalIdeal) at hh
  simp at hh

/-! Scalar witness equations can hold when the modulus or the multiplying ideal is zero. -/

example : (0 : IntFractionalIdeal) + spanSingleton ℤ⁰ (1 : ℚ) * 1 = 1 := by simp

example : (0 : IntFractionalIdeal) + spanSingleton ℤ⁰ (0 : ℚ) * 1 ≠ 1 := by simp

example : threeIdeal + spanSingleton ℤ⁰ (0 : ℚ) * (0 : IntFractionalIdeal) =
    threeIdeal := by simp

example : ¬ ∃ x : ℚ, threeIdeal + spanSingleton ℤ⁰ x * (0 : IntFractionalIdeal) = 1 := by
  simp [threeIdeal_ne_one]

example {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] {c : FractionalIdeal R⁰ K} (hc : c ≠ 0) :
    (∃ x : K, 0 + spanSingleton R⁰ x * 1 = c) ↔ c.coeToSubmodule.IsPrincipal := by
  rw [IsDedekindDomain.exists_add_spanSingleton_mul_eq_iff]
  simp [Ne.symm hc]
