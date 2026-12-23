/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.NumberTheory.LSeries.HurwitzZeta.Digamma
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-! The sign at a cancelled pole and the normalized representatives of the zero class. -/

open HurwitzZeta Set Complex

noncomputable section

private abbrev half : UnitAddCircle := ↑(1 / 2 : ℝ)

private theorem half_mem : (1 / 2 : ℝ) ∈ Ioc 0 1 := by norm_num

private theorem one_mem : (1 : ℝ) ∈ Ioc 0 1 := by simp

private theorem cast_half : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by norm_num

-- Evaluation is applied only to the difference of the meromorphic sections.
private abbrev differenceAtOne (a b : UnitAddCircle) :=
  (meromorphicHurwitzZeta a - meromorphicHurwitzZeta b).eval
    ⟨⟨1, mem_univ _⟩, mem_regularLocus_meromorphicHurwitzZeta_sub_one a b⟩

example : differenceAtOne half 0 = 2 * log 2 := by
  have h := eval_meromorphicHurwitzZeta_sub_one_eq_digamma_sub half_mem one_mem
  rw [← AddCircle.coe_period (1 : ℝ)]
  simp only [ofReal_one, cast_half, digamma_one_half, digamma_one] at h
  exact h.trans (by ring)

example : differenceAtOne 0 half = -2 * log 2 := by
  have h := eval_meromorphicHurwitzZeta_sub_one_eq_digamma_sub one_mem half_mem
  rw [← AddCircle.coe_period (1 : ℝ)]
  simp only [ofReal_one, cast_half, digamma_one_half, digamma_one] at h
  exact h.trans (by ring)

private theorem difference_self (a : UnitAddCircle) : differenceAtOne a a = 0 := by
  obtain ⟨b, hb, rfl⟩ := exists_representative_Ioc a
  exact (eval_meromorphicHurwitzZeta_sub_one_eq_digamma_sub hb hb).trans (sub_self _)

example : differenceAtOne (↑(1 : ℝ)) 0 = 0 := by
  rw [AddCircle.coe_period, difference_self]

example : deriv (hurwitzZeta₁ half) 1 = (Real.eulerMascheroniConstant : ℂ) + 2 * log 2 := by
  have h := deriv_hurwitzZeta₁_one half_mem
  simp only [cast_half, digamma_one_half] at h
  exact h.trans (by ring)

example : deriv (hurwitzZeta₁ 0) 1 = deriv riemannZeta₁ 1 := by
  have h := deriv_hurwitzZeta₁_one one_mem
  simpa only [AddCircle.coe_period, ofReal_one, digamma_one, neg_neg, deriv_riemannZeta₁_one]
    using h

-- Reindex the zero class by omitting precisely the zero denominator at shift zero.
example {s w : ℂ} : HasSum (hurwitzZetaTerm 0 s) w ↔ HasSum (hurwitzZetaTerm 1 s) w :=
  hasSum_hurwitzZetaTerm_zero_iff.trans hasSum_hurwitzZetaTerm_one_iff.symm

-- The complex limit at the zero class recovers the Riemann finite part.
open Filter Topology in
example : Tendsto (fun s : {s : ℂ // s ≠ 1} ↦
    hurwitzZeta 0 s (hs := s.2) - 1 / ((s : ℂ) - 1))
    (comap Subtype.val (𝓝 1)) (𝓝 (Real.eulerMascheroniConstant : ℂ)) := by
  simpa only [AddCircle.coe_period, ofReal_one, digamma_one, neg_neg] using
    tendsto_hurwitzZeta_sub_one_div one_mem

-- One period preserves the circle class but changes the digamma value.
example : (↑(3 / 2 : ℝ) : UnitAddCircle) = half := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num]
  exact AddCircle.coe_add_period 1 _

private theorem shift_three_halves : digamma (3 / 2) (Gamma_regular_of_re_pos (by norm_num)) =
    digamma (1 / 2) (Gamma_regular_of_re_pos (by norm_num)) + 2 := by
  have h := digamma_apply_add_one (1 / 2) (Gamma_regular_of_re_pos (by norm_num))
  simp only [show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num] at h
  exact h.trans (by congr 1; field_simp)

-- The digamma series still applies outside the normalized range of Hurwitz shifts.
example : HasSum (fun n ↦ digammaSeriesTerm (1 / 2) half_mem.1 n -
    digammaSeriesTerm (3 / 2) (by norm_num) n) 2 := by
  have h := hasSum_digamma_sub half_mem.1 (by norm_num : 0 < (3 / 2 : ℝ))
  simp only [cast_half, show ((3 / 2 : ℝ) : ℂ) = 3 / 2 by norm_num, shift_three_halves,
    add_sub_cancel_left] at h
  exact h

example : ¬ (∀ n : ℕ, (0 : ℂ) ≠ -n) := fun h ↦ h 0 (by simp)

/--
error: could not synthesize default value for parameter 'hs' using tactics
---
error: Tactic `assumption` failed

⊢ ∀ (n : ℕ), 0 ≠ -↑n
-/
#guard_msgs in
example : ℂ := digamma 0
