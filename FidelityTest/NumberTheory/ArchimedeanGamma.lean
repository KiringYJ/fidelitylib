/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-! The ordinary and reciprocal archimedean factors distinguish the two parity domains. -/

open Complex DirichletCharacter

noncomputable section

private lemma regular_neg_one : (-1 : ℂ) ∈ GammaℝDomain := by
  intro n
  exact_mod_cast (show (-1 : ℤ) ≠ -(2 * (n : ℤ)) by omega)

example : Gammaℝ (-1) regular_neg_one ≠ 0 := Gammaℝ_ne_zero regular_neg_one

example : reciprocalGammaℂ (-1) = 0 := reciprocalGammaℂ_eq_zero_iff.mpr ⟨1, by simp⟩

example : (-2 : ℂ) ∉ GammaℝDomain := fun h ↦ h 1 (by simp)

example : reciprocalGammaℝ (-2) = 0 := reciprocalGammaℝ_eq_zero_iff.mpr ⟨1, by simp⟩

/--
error: Type mismatch
  Gammaℝ (-2)
has type
  (∀ (n : ℕ), -2 ≠ -(2 * ↑n)) → ℂ
but is expected to have type
  ℂ
-/
#guard_msgs in
example : ℂ := Gammaℝ (-2)

/--
error: Type mismatch
  Gammaℂ (-1)
has type
  (∀ (n : ℕ), -1 ≠ -↑n) → ℂ
but is expected to have type
  ℂ
-/
#guard_msgs in
example : ℂ := Gammaℂ (-1)

private def chi : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

private lemma chi_odd : chi.Odd := by
  rw [DirichletCharacter.Odd, chi, MulChar.ringHomComp_apply,
    show ZMod.χ₄ (-1) = -1 by decide, map_neg, map_one]

private lemma principal_even : (1 : DirichletCharacter ℂ 4).Even := by
  rw [DirichletCharacter.Even, MulChar.one_apply (by decide : IsUnit (-1 : ZMod 4))]

example : (0 : ℂ) ∉ gammaFactorDomain (1 : DirichletCharacter ℂ 4) := by
  rw [principal_even.mem_gammaFactorDomain_iff]
  exact fun h ↦ h 0 (by simp)

example : (-1 : ℂ) ∈ gammaFactorDomain (1 : DirichletCharacter ℂ 4) :=
  principal_even.mem_gammaFactorDomain_iff.mpr regular_neg_one

private lemma chi_regular_zero : (0 : ℂ) ∈ gammaFactorDomain chi :=
  chi_odd.mem_gammaFactorDomain_iff.mpr (Gammaℝ_regular_of_re_pos (by simp))

example : gammaFactor chi 0 chi_regular_zero = 1 := by
  rw [chi_odd.gammaFactor_def _ (chi_odd.mem_gammaFactorDomain_iff.mp chi_regular_zero)]
  simp

private lemma chi_pole_neg_one : (-1 : ℂ) ∉ gammaFactorDomain chi := by
  rw [chi_odd.mem_gammaFactorDomain_iff]
  exact fun h ↦ h 0 (by simp)

/--
error: Type mismatch
  gammaFactor chi (-1)
has type
  -1 ∈ chi.gammaFactorDomain → ℂ
but is expected to have type
  ℂ
-/
#guard_msgs in
example : ℂ := gammaFactor chi (-1)

-- The scalar archimedean factor has a pole here, while the L-function has a trivial zero.
example : LFunction chi (-1) (Or.inr (by norm_num)) = 0 := by
  rw [LFunction_eq_completed_mul_reciprocalGammaFactor chi (-1)
    ⟨Or.inl (by norm_num), Or.inl (by norm_num)⟩]
  rw [(reciprocalGammaFactor_eq_zero_iff chi (-1)).mpr chi_pole_neg_one, mul_zero]
