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

-- Zero is outside the theta domain. No sum, even zero, satisfies the defining relation.
example (z a : ℂ) : ¬ HasSum (fun n : ℤ ↦ jacobiTheta₂_term n z 0) a := by
  intro h
  simpa using (summable_jacobiTheta₂_term_iff z 0).mp h.summable

-- The ray is part of the kernel type, even for shifts at which the positive kernel vanishes.
/--
error: Application type mismatch: The argument
  0
has type
  ℝ
but is expected to have type
  ↑(Ioi 0)
in the application
  evenKernel a 0
-/
#guard_msgs in
example (a : UnitAddCircle) : ℝ := evenKernel a (0 : ℝ)

/--
error: Application type mismatch: The argument
  -1
has type
  ℝ
but is expected to have type
  ↑(Ioi 0)
in the application
  cosKernel a (-1)
-/
#guard_msgs in
example (a : UnitAddCircle) : ℝ := cosKernel a (-1 : ℝ)

/--
error: Application type mismatch: The argument
  -1
has type
  ℝ
but is expected to have type
  ↑(Ioi 0)
in the application
  oddKernel a (-1)
-/
#guard_msgs in
example (a : UnitAddCircle) : ℝ := oddKernel a (-1 : ℝ)

/--
error: Application type mismatch: The argument
  0
has type
  ℝ
but is expected to have type
  ↑(Ioi 0)
in the application
  sinKernel a 0
-/
#guard_msgs in
example (a : UnitAddCircle) : ℝ := sinKernel a (0 : ℝ)

example (a : UnitAddCircle) (x : Ioi (0 : ℝ)) :
    (hurwitzEvenFEPair a).f x = (evenKernel a x : ℂ) ∧
    (hurwitzEvenFEPair a).g x = (cosKernel a x : ℂ) ∧
    (hurwitzOddFEPair a).f x = (oddKernel a x : ℂ) ∧
    (hurwitzOddFEPair a).g x = (sinKernel a x : ℂ) :=
  ⟨rfl, rfl, rfl, rfl⟩

example (x : Ioi (0 : ℝ)) : oddKernel 0 x = 0 ∧ sinKernel 0 x = 0 :=
  ⟨oddKernel_zero x, sinKernel_zero x⟩

-- At zero scale pairing can make every term vanish. The bilateral series still diverges.
private def paired (a t : ℝ) (n : ℕ) :=
  2 * n * Real.sin (2 * Real.pi * a * n) * Real.exp (-Real.pi * n ^ 2 * t)

example : Summable (paired 0 0) ∧ ¬ Summable (jacobiTheta₂'_term · 0 0) := by
  exact ⟨(summable_nat_sinKernel_iff 0 0).mpr (.inr ⟨0, by norm_num⟩),
    by simp [summable_jacobiTheta₂'_term_iff]⟩

example : ¬ Summable (paired (1 / 4) 0) ∧ ¬ Summable (jacobiTheta₂'_term · (1 / 4) 0) := by
  refine ⟨fun h ↦ ?_, by simp [summable_jacobiTheta₂'_term_iff]⟩
  obtain h | ⟨k, hk⟩ := (summable_nat_sinKernel_iff (1 / 4) 0).mp h
  · exact lt_irrefl _ h
  have hk₀ : (0 : ℝ) < k := by rw [← hk]; norm_num
  have hk₁ : (k : ℝ) < 1 := by rw [← hk]; norm_num
  norm_cast at hk₀ hk₁
  omega

open Filter
open scoped Topology

private abbrev regular (P : WeakFEPair ℂ) :=
  {s : ℂ // (s ≠ 0 ∨ P.f₀ = 0) ∧ (s ≠ P.k ∨ P.ε • P.g₀ = 0)}

-- The unshifted even pair has two genuine poles of opposite residue.
private abbrev evenPair := hurwitzEvenFEPair 0

example (s : regular evenPair) : s.val ≠ 0 ∧ s.val ≠ evenPair.k :=
  ⟨s.property.1.resolve_right (by simp [evenPair, hurwitzEvenFEPair]),
    s.property.2.resolve_right (by simp [evenPair, hurwitzEvenFEPair])⟩

example : Tendsto (fun s : regular evenPair ↦ s.val • evenPair.Λ s)
    (comap Subtype.val (𝓝[≠] (0 : ℂ))) (𝓝 (-1)) := by
  simpa only [show evenPair.f₀ = 1 by simp [evenPair, hurwitzEvenFEPair]] using
    evenPair.Λ_residue_zero

example : Tendsto (fun s : regular evenPair ↦ (s.val - evenPair.k) • evenPair.Λ s)
    (comap Subtype.val (𝓝[≠] (evenPair.k : ℂ))) (𝓝 1) := by
  simpa only [show evenPair.ε • evenPair.g₀ = 1 by simp [evenPair, hurwitzEvenFEPair]] using
    evenPair.Λ_residue_k

-- The strong odd pair admits both special exponents.
example (a : UnitAddCircle) :
    ∃ s t : regular (hurwitzOddFEPair a), s.val = 0 ∧ t.val = (hurwitzOddFEPair a).k := by
  have h := isStrong_hurwitzOddFEPair a
  exact ⟨⟨0, by simp only [h.hf₀, h.hg₀, smul_zero, or_true, and_self]⟩,
    ⟨(hurwitzOddFEPair a).k, by simp only [h.hf₀, h.hg₀, smul_zero, or_true, and_self]⟩, rfl, rfl⟩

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
