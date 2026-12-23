/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.NumberTheory.LSeries.RiemannZeta.Meromorphic
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-! The defining series determines both regular values and the germ at one. -/

open TopologicalSpace MeromorphicSection Set

noncomputable section

private abbrev plane : Opens ℂ := ⊤
private abbrev pole : plane := ⟨1, trivial⟩

-- The actual restriction of ζ supplies a source, with no separate analyticity assumption.
example : ∃! S : MeromorphicSection plane,
    IsMeromorphicContinuation (le_top : riemannZetaSeriesDomain ≤ plane)
      (ofAnalyticDomain (riemannZetaOn ∘ inclusion riemannZetaSeriesDomain_le)
        (fun x ↦ analyticOnNhd_of_hasSum_riemannZeta hasSum_riemannZetaOn x trivial)) S :=
  existsUnique_meromorphicRiemannZeta hasSum_riemannZetaOn

example : ¬ ∃ F, IsAnalyticContinuation (subset_univ (riemannZetaSeriesDomain : Set ℂ))
    (riemannZetaOn ∘ inclusion riemannZetaSeriesDomain_le) F :=
  not_exists_isAnalyticContinuation_riemannZeta hasSum_riemannZetaOn

example (S : MeromorphicSection plane)
    (h : IsMeromorphicContinuation (le_top : riemannZetaSeriesDomain ≤ plane)
      (ofAnalyticDomain (riemannZetaOn ∘ inclusion riemannZetaSeriesDomain_le)
        (fun x ↦ analyticOnNhd_of_hasSum_riemannZeta hasSum_riemannZetaOn x trivial)) S) :
    (germ pole S).order = ↑(-1 : ℤ) := by
  rw [h.eq_meromorphicRiemannZeta hasSum_riemannZetaOn]
  exact order_meromorphicRiemannZeta_one

example : germ pole meromorphicRiemannZeta *
    MeromorphicGerm.ofAnalytic (AnalyticGerm.coordinate 1) =
    MeromorphicGerm.ofAnalytic
      (AnalyticGerm.ofFun riemannZeta₁ (differentiable_riemannZeta₁.analyticAt 1)) := by
  have h := congrArg (germ pole) meromorphicRiemannZeta_mul_sub_one
  rw [map_mul] at h
  exact h

example : pole ∉ meromorphicRiemannZeta.regularLocus :=
  fun h ↦ (mem_regularLocus_meromorphicRiemannZeta_iff 1).mp h rfl

/--
error: Application type mismatch: The argument
  pole
has type
  ↥plane
but is expected to have type
  ↑meromorphicRiemannZeta.regularLocus
in the application
  meromorphicRiemannZeta.eval pole
-/
#guard_msgs in
example : ℂ := meromorphicRiemannZeta.eval pole

example : meromorphicRiemannZeta.eval
    ⟨⟨0, trivial⟩, (mem_regularLocus_meromorphicRiemannZeta_iff 0).mpr zero_ne_one⟩ = -1 / 2 :=
  (eval_meromorphicRiemannZeta 0 zero_ne_one).trans riemannZeta_zero

example : meromorphicRiemannZeta.eval
    ⟨⟨-2, trivial⟩, (mem_regularLocus_meromorphicRiemannZeta_iff (-2)).mpr (by norm_num)⟩ = 0 := by
  rw [eval_meromorphicRiemannZeta (-2) (by norm_num)]
  simpa only [riemannZetaOn, Nat.cast_zero, zero_add, mul_one] using
    riemannZeta_neg_two_mul_nat_add_one 0

-- Recover the Euler factors on the initial half-plane from the scalar characterization.
example {F : {s : ℂ // s ≠ 1} → ℂ} (h : IsRiemannZeta F)
    (z : {s : ℂ // s ≠ 1}) (hz : 1 < z.val.re) :
    ∃ g : Nat.Primes → ℂ, HasProd g (F z) ∧
      ∀ p : Nat.Primes, (1 - (p : ℂ) ^ (-z.val)) * g p = 1 := by
  rw [h.eq_riemannZeta]
  exact ⟨_, riemannZeta_eulerProduct_hasProd hz, fun _ ↦ mul_inv_cancel₀⟩
