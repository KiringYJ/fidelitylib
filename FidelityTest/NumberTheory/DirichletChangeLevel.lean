/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.NumberTheory.LSeries.DirichletContinuation.Meromorphic
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-! Change of level at one for a nonprincipal character and a pole-cleared principal character. -/

open Complex DirichletCharacter

noncomputable section

private def chi : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

private theorem chi_two : chi 2 = 0 := by
  rw [chi, MulChar.ringHomComp_apply, show ZMod.χ₄ 2 = 0 by decide, map_zero]

private theorem chi_three : chi 3 = -1 := by
  rw [chi, MulChar.ringHomComp_apply, show ZMod.χ₄ 3 = -1 by decide, map_neg, map_one]

private theorem nonprincipal : chi ≠ 1 := by
  intro h
  have hu : IsUnit (3 : ZMod 4) := by decide
  have he := chi_three
  rw [h, MulChar.one_apply hu] at he
  norm_num at he

private def induced : DirichletCharacter ℂ 12 := changeLevel (by decide : 4 ∣ 12) chi

private theorem induced_ne_one : induced ≠ 1 :=
  fun h ↦ nonprincipal ((changeLevel_eq_one_iff (by decide : 4 ∣ 12)).mp h)

example : ¬ LSeriesSummable (fun n : ℕ ↦ chi n) 1 :=
  not_LSeriesSummable_at_one (by decide : 4 ≠ 0) chi

example : ¬ LSeriesSummable (fun n : ℕ ↦ induced n) 1 :=
  not_LSeriesSummable_at_one (by decide : 12 ≠ 0) induced

private theorem change (s : ℂ) :
    LFunction induced s (Or.inl induced_ne_one) =
      LFunction chi s (Or.inl nonprincipal) * (1 + (3 : ℂ) ^ (-s)) := by
  have he := eval_meromorphicLFunction_changeLevel (by decide : 4 ∣ 12) chi
    (s := s) (Or.inl nonprincipal)
  refine ((eval_meromorphicLFunction induced s (Or.inl induced_ne_one)).symm.trans he).trans ?_
  have h12 : Nat.primeFactors 12 = {2, 3} := by
    rw [show 12 = 2 ^ 2 * 3 by rfl, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_pow _ (by decide), Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
    rfl
  rw [h12, Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)]
  simp only [Nat.cast_ofNat, chi_two, chi_three, zero_mul, sub_zero, one_mul,
    neg_one_mul, sub_neg_eq_add]

example : LFunction induced 1 (Or.inl induced_ne_one) =
    4 / 3 * LFunction chi 1 (Or.inl nonprincipal) := by
  rw [change, cpow_neg_one _ (hx := (by norm_num : (3 : ℂ) ≠ 0).isUnit)]
  ring

-- On the original half-plane the derivative still agrees with that of the ordinary series.
example : deriv (LFunctionOn chi) ⟨2, Or.inl nonprincipal⟩ Subtype.val =
    -LSeries (LSeries.logMul (fun n : ℕ ↦ chi n)) 2
      (LSeriesSummable_logMul_of_lt_re (abscissaOfAbsConv_lt_re chi (by norm_num))) :=
  deriv_LFunction_eq_neg_LSeries_logMul chi (s := 2) (by norm_num)

-- The derivative of the additional factor contributes even at the regular point one.
example : deriv (LFunctionOn induced) ⟨1, Or.inl induced_ne_one⟩ Subtype.val =
    4 / 3 * deriv (LFunctionOn chi) ⟨1, Or.inl nonprincipal⟩ Subtype.val -
      log 3 / 3 * LFunction chi 1 (Or.inl nonprincipal) := by
  have hn : HasDerivAt (fun s : ℂ ↦ -s) (-1) 1 := (hasDerivAt_id' (1 : ℂ)).neg
  have hd := (hn.const_cpow (Or.inl (by norm_num : (3 : ℂ) ≠ 0))).const_add 1
  have hp := ((differentiable_LFunction nonprincipal 1).hasDerivAt.fun_mul hd).deriv
  rw [deriv_LFunctionOn_eq_deriv_of_ne_one induced_ne_one,
    deriv_LFunctionOn_eq_deriv_of_ne_one nonprincipal]
  dsimp only
  rw [funext change, hp, cpow_neg_one _ (hx := (by norm_num : (3 : ℂ) ≠ 0).isUnit)]
  ring

-- At level two only the entire numerator can be differentiated at one.
private theorem principalTwo :
    LFunctionTrivChar₁ 2 = fun s ↦ (1 - (2 : ℂ) ^ (-s)) * riemannZeta₁ s := by
  have hd : Differentiable ℂ (fun s : ℂ ↦ 1 - (2 : ℂ) ^ (-s)) :=
    (differentiable_id.neg.const_cpow (Or.inl (by norm_num : (2 : ℂ) ≠ 0))).const_sub 1
  apply (differentiable_LFunctionTrivChar₁ 2).continuous.ext_on
    (dense_compl_singleton 1) (hd.continuous.mul differentiable_riemannZeta₁.continuous)
  intro s hs
  change s ≠ 1 at hs
  have h := LFunctionTrivChar_eq_mul_riemannZeta (N := 2) hs
  unfold LFunctionTrivChar at h
  rw [Pi.mul_apply, LFunctionTrivChar₁, LFunction₁_eq_mul _ hs, h,
    Nat.prime_two.primeFactors, Finset.prod_singleton,
    Nat.cast_ofNat, riemannZeta_eq_inv_sub_mul hs]
  field_simp

example : LFunctionTrivChar₁ 2 1 = 1 / 2 := by
  rw [principalTwo]
  dsimp only
  rw [cpow_neg_one _ (hx := (by norm_num : (2 : ℂ) ≠ 0).isUnit),
    riemannZeta₁_one]
  ring

example : deriv (LFunctionTrivChar₁ 2) 1 =
    ((Real.eulerMascheroniConstant : ℂ) + log 2) / 2 := by
  have hn : HasDerivAt (fun s : ℂ ↦ -s) (-1) 1 := (hasDerivAt_id' (1 : ℂ)).neg
  have hd := (hn.const_cpow (Or.inl (by norm_num : (2 : ℂ) ≠ 0))).const_sub 1
  have hp := (hd.fun_mul (differentiable_riemannZeta₁ 1).hasDerivAt).deriv
  rw [principalTwo, hp, cpow_neg_one _ (hx := (by norm_num : (2 : ℂ) ≠ 0).isUnit),
    riemannZeta₁_one, deriv_riemannZeta₁_one]
  ring
