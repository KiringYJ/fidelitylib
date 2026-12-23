/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.Analysis.Meromorphic.Continuation
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

/-! A regular disk determines the whole meromorphic digamma section, including its poles. -/

open Complex Metric TopologicalSpace MeromorphicSection Set

noncomputable section

private def disk : Opens ℂ := ⟨ball 1 1, isOpen_ball⟩

private theorem regular (x : disk) :
    (⟨x.val, mem_univ _⟩ : (⊤ : Opens ℂ)) ∈ meromorphicDigamma.regularLocus := by
  apply mem_regularLocus_meromorphicDigamma
  intro n h
  have hx : ‖1 - x.val‖ < 1 := mem_ball_iff_norm'.mp x.property
  have he := (re_le_norm _).trans_lt hx
  rw [h, sub_re, one_re, neg_re, natCast_re] at he
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem digamma_continues :
    IsMeromorphicContinuation (le_top : disk ≤ ⊤)
      (restrict le_top meromorphicDigamma) meromorphicDigamma := rfl

example (x : disk) : x ∈ (restrict (le_top : disk ≤ ⊤) meromorphicDigamma).regularLocus :=
  (digamma_continues.mem_regularLocus_iff x).mpr (regular x)

example (S : MeromorphicSection (⊤ : Opens ℂ))
    (h : restrict (le_top : disk ≤ ⊤) S = restrict le_top meromorphicDigamma) :
    S = meromorphicDigamma :=
  eq_of_restrict_of_preconnected (le_top : disk ≤ ⊤) isPreconnected_univ
    ⟨1, mem_ball_self zero_lt_one⟩ h
