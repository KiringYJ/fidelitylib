/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.NumberTheory.LSeries.DirichletContinuation.Meromorphic

/-! The common source, restriction to the regular locus and the principal pole. -/

open TopologicalSpace Set MeromorphicSection DirichletCharacter

noncomputable section

-- Agreement is defined on the exact convergence domain, even at boundary points.
example {f : ℕ → ℂ} {s : ℂ} (h : LSeriesSummable f s) :
    LSeriesHasSum f s (LSeries f s h) :=
  h.LSeriesHasSum

example {f : ℕ → ℂ} {s a : ℂ} (h : LSeriesHasSum f s a) :
    LSeries f s h.LSeriesSummable = a :=
  h.LSeries_eq

-- At the pole no complex value can be the sum of the series.
example (a : ℂ) : ¬ LSeriesHasSum 1 1 a := fun h ↦
  (lt_irrefl (1 : ℝ)) (by simpa using LSeriesSummable_one_iff.mp h.LSeriesSummable)

/--
error: Type mismatch
  LSeries 1 1
has type
  LSeriesSummable 1 1 → ℂ
but is expected to have type
  ℂ
-/
#guard_msgs in
example : ℂ := LSeries 1 1

private abbrev H := riemannZetaSeriesDomain
private abbrev plane : Opens ℂ := ⊤
private abbrev pole : plane := ⟨1, trivial⟩

section

variable {N : ℕ} [NeZero N]

example (Φ : ZMod N → ℂ) (z : ZMod.LFunctionDomain Φ) (hz : 1 < z.val.re) :
    HasSum (fun n : ℕ+ ↦ Φ n / (n : ℂ) ^ z.val) (ZMod.LFunctionOn Φ z) :=
  LSeriesHasSum_iff_hasSum_pnat.mp
    ((ZMod.isLSeriesContinuationFromOne_LFunctionOn Φ).hasSum z hz)

example (Φ : ZMod N → ℂ) (f : H → ℂ)
    (hf : ∀ z : H, LSeriesHasSum (fun n : ℕ ↦ Φ n) z.val (f z)) :
    ∃! S : MeromorphicSection plane, IsMeromorphicContinuation (le_top : H ≤ plane)
      (ofAnalyticDomain f (fun x ↦
        (ZMod.isLSeriesContinuationFromOne_LFunctionOn Φ).analyticOnNhd_source hf x trivial)) S :=
  ZMod.existsUnique_meromorphicLFunction Φ hf

example (χ : DirichletCharacter ℂ N) (z : χ.LFunctionDomain) :
    χ.LFunctionOn z = ZMod.LFunctionOn χ (inclusion χ.LFunctionDomain_eq.subset z) := rfl

example (χ : DirichletCharacter ℂ N) :
    χ.meromorphicLFunction = ZMod.meromorphicLFunction χ := rfl

example (χ : DirichletCharacter ℂ N) :
    χ.LFunction₁ (s := 1) = ZMod.LFunction₁ χ 1 := rfl

example (χ : DirichletCharacter ℂ N) (S : MeromorphicSection plane)
    (h : IsMeromorphicContinuation (le_top : H ≤ plane)
      (ofAnalyticDomain (χ.LFunctionOn ∘ inclusion
        χ.isLSeriesContinuationFromOne_LFunctionOn.source_subset)
        (fun x ↦ χ.isLSeriesContinuationFromOne_LFunctionOn.analyticOnNhd_source
          χ.isLSeriesContinuationFromOne_LFunctionOn.hasSum_source x trivial)) S) :
    S = χ.meromorphicLFunction :=
  χ.eq_meromorphicLFunction χ.isLSeriesContinuationFromOne_LFunctionOn.hasSum_source h

-- At level one the zero residue class is the whole period.
example (χ : DirichletCharacter ℂ 1) :
    IsMeromorphicContinuation (le_top : H ≤ plane)
      (ofAnalyticDomain (riemannZetaOn ∘ inclusion riemannZetaSeriesDomain_le)
        (fun z ↦ analyticOnNhd_of_hasSum_riemannZeta hasSum_riemannZetaOn z trivial))
      χ.meromorphicLFunction := by
  rw [χ.meromorphicLFunction_modOne_eq]
  exact isMeromorphicContinuation_riemannZeta hasSum_riemannZetaOn

example : (germ pole (meromorphicLFunction (1 : DirichletCharacter ℂ 1))).order =
    ↑(-1 : ℤ) := order_meromorphicLFunction_one 1

example : pole ∉ (meromorphicLFunction (1 : DirichletCharacter ℂ N)).regularLocus := by
  rw [pole, mem_regularLocus_meromorphicLFunction_iff]
  simp [LFunctionDomain]

end

/--
error: could not synthesize default value for parameter 'hs' using tactics
---
error: a nonzero denominator proof is required
⊢ 1 ≠ 1
-/
#guard_msgs in
example : ℂ := LFunction (1 : DirichletCharacter ℂ 1) 1
