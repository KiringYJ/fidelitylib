/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.Analysis.Complex.AnalyticContinuation
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Restriction, composition and uniqueness on a punctured plane. -/

open Set

noncomputable section

private def half (r : ℝ) := {z : ℂ | r < z.re}

private theorem half_open (r : ℝ) : IsOpen (half r) :=
  isOpen_lt continuous_const Complex.continuous_re

private def punctured : Set ℂ := {0}ᶜ

private theorem inc : half 0 ⊆ punctured := by
  intro z hz he
  change 0 < z.re at hz
  change z = 0 at he
  simp [he] at hz

private theorem connected : IsPreconnected punctured := by
  have hr : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  exact (isConnected_compl_singleton_of_one_lt_rank hr 0).isPreconnected

private def square (z : punctured) := z.val ^ 2

private theorem extendSquare :
    IsAnalyticContinuation inc (square ∘ inclusion inc) square := by
  refine ⟨half_open 0, isClosed_singleton.isOpen_compl, fun z _ ↦ ?_, fun _ ↦ rfl⟩
  exact ((analyticAt_id (𝕜 := ℂ) (z := z.val)).pow 2).comp_domain
    (g := (Subtype.val : punctured → ℂ)) (x := z)

-- Determine the value at −1 from the initial right half-plane.
example {F : punctured → ℂ} (h : IsAnalyticContinuation inc (square ∘ inclusion inc) F) :
    F ⟨-1, neg_ne_zero.mpr one_ne_zero⟩ = 1 := by
  rw [h.unique_of_preconnected extendSquare connected ⟨1, by simp [half]⟩]
  simp [square]

example (z : half 1) :
    let j : half 1 ⊆ half 0 := fun z hz ↦ (zero_lt_one : (0 : ℝ) < 1).trans (show 1 < z.re from hz)
    IsAnalyticContinuation (j.trans inc) ((square ∘ inclusion inc) ∘ inclusion j) square ∧
      square (inclusion (j.trans inc) z) = (square ∘ inclusion inc) (inclusion j z) := by
  intro j
  have h := extendSquare.analyticOnNhd_source
  have h' : IsAnalyticContinuation j ((square ∘ inclusion inc) ∘ inclusion j)
      (square ∘ inclusion inc) := ⟨half_open 1, half_open 0, h, fun _ ↦ rfl⟩
  have he := (h'.trans (IsAnalyticContinuation.refl (half_open 0) h)).trans extendSquare
  exact ⟨he, he.eqOn z⟩

-- Compare sums without defining a separate function on the half-plane.
example {F G : punctured → ℂ} (hF : AnalyticOnNhd ℂ F univ Subtype.val)
    (hG : AnalyticOnNhd ℂ G univ Subtype.val) (s : half 0 → ℕ → ℂ)
    (a : ∀ z : half 0, HasSum (s z) (F (inclusion inc z)))
    (b : ∀ z : half 0, HasSum (s z) (G (inclusion inc z))) : F = G :=
  hF.eq_of_preconnected_subtype hG inc (half_open 0) isClosed_singleton.isOpen_compl
    connected ⟨1, by simp [half]⟩ (fun z ↦ (a z).unique (b z))
