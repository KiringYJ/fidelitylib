/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.NumberTheory.LSeries.HurwitzZeta.Half

/-! Normalized source witnesses, scalar evaluation and meromorphic Hurwitz sections. -/

open HurwitzZeta TopologicalSpace MeromorphicSection Set

noncomputable section

private abbrev H := riemannZetaSeriesDomain
private abbrev plane : Opens ℂ := ⊤
private abbrev pole : plane := ⟨1, trivial⟩
private abbrev half : UnitAddCircle := ↑(1 / 2 : ℝ)

example (a : UnitAddCircle) (z : {s : ℂ // s ≠ 1}) :
    hurwitzZetaOn a z = hurwitzZeta a z z.property := rfl

example (a : UnitAddCircle) {F : {s : ℂ // s ≠ 1} → ℂ} (h : IsHurwitzZeta a F) :
    F = hurwitzZetaOn a := h.eq_hurwitzZeta

-- Both endpoint witnesses give the embedded Riemann source on the half-plane.
private abbrev source := riemannZetaOn ∘ inclusion riemannZetaSeriesDomain_le

private theorem atZero (z : H) : HasSum (hurwitzZetaTerm 0 z.val) (source z) :=
  hasSum_hurwitzZetaTerm_zero_iff.mpr (hasSum_riemannZetaOn z)

private theorem atOne (z : H) : HasSum (hurwitzZetaTerm 1 z.val) (source z) :=
  hasSum_hurwitzZetaTerm_one_iff.mpr (hasSum_riemannZetaOn z)

example : IsMeromorphicContinuation (le_top : H ≤ plane)
    (ofAnalyticDomain source (fun x ↦ analyticOnNhd_of_hasSum_riemannZeta
      hasSum_riemannZetaOn x trivial)) (meromorphicHurwitzZeta 0) :=
  isMeromorphicContinuation_hurwitzZeta (b := 0) (by simp) (by simp) atZero

example : IsMeromorphicContinuation (le_top : H ≤ plane)
    (ofAnalyticDomain source (fun x ↦ analyticOnNhd_of_hasSum_riemannZeta
      hasSum_riemannZetaOn x trivial)) (meromorphicHurwitzZeta 0) :=
  isMeromorphicContinuation_hurwitzZeta (b := 1) (by simp) (AddCircle.coe_period (1 : ℝ)) atOne

example : germ pole (meromorphicHurwitzZeta 0) = germ pole meromorphicRiemannZeta :=
  congrArg (germ pole) meromorphicHurwitzZeta_zero

example {F : {s : ℂ // s ≠ 1} → ℂ} (h : IsHurwitzZeta 0 F) : F = riemannZetaOn :=
  (isHurwitzZeta_zero_iff.mp h).eq_riemannZeta

-- The ordinary series with shift 3/2 omits a nonzero term of the normalized series.
example (z : H) :
    ¬ HasSum (hurwitzZetaTerm (3 / 2) z.val)
      (hurwitzZetaOn half (inclusion riemannZetaSeriesDomain_le z)) := by
  intro h
  have hh := hasSum_hurwitzZetaOn (b := 1 / 2) (a := half) (by norm_num) rfl z
  have he := (hasSum_hurwitzZetaTerm_three_halves hh).unique h
  exact (Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num : (2 : ℂ) ≠ 0)))
    (sub_eq_self.mp he)

example : hurwitzZeta half 2 = 3 * riemannZeta 2 := by
  rw [hurwitzZeta_half _ (by norm_num)]
  norm_num [Complex.cpow_two]

example (a : UnitAddCircle) : (germ pole (meromorphicHurwitzZeta a)).order = ↑(-1 : ℤ) :=
  order_meromorphicHurwitzZeta_one a

example (a b : UnitAddCircle) :
    (meromorphicHurwitzZeta a - meromorphicHurwitzZeta b).eval
      ⟨pole, mem_regularLocus_meromorphicHurwitzZeta_sub_one a b⟩ =
      hurwitzZetaRegularPart a 1 - hurwitzZetaRegularPart b 1 :=
  eval_meromorphicHurwitzZeta_sub_one a b

/--
error: could not synthesize default value for parameter 'hs' using tactics
---
error: a nonzero denominator proof is required
a : UnitAddCircle
⊢ 1 ≠ 1
-/
#guard_msgs in
example (a : UnitAddCircle) : ℂ := hurwitzZeta a 1

/--
error: a nonzero denominator proof is required
s : ℂ
⊢ ↑0 + 0 ≠ 0
-/
#guard_msgs in
example (s : ℂ) : ℂ := hurwitzZetaTerm 0 s ⟨0, by checked_nonzero⟩
