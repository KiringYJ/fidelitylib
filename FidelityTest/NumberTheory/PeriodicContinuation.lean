/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.NumberTheory.LSeries.HurwitzZeta.Half
import Mathlib.NumberTheory.LSeries.ZMod.Meromorphic

/-! Cancellation of periodic L-function poles before scalar evaluation. -/

open HurwitzZeta Complex TopologicalSpace MeromorphicSection

noncomputable section

private abbrev half : UnitAddCircle := ↑(1 / 2 : ℝ)

-- Differentiate the cleared half-shift identity, which holds even at one.
private theorem regular_sub_half :
    hurwitzZetaRegularPart 0 1 - hurwitzZetaRegularPart half 1 = -2 * log 2 := by
  have he : (fun s : ℂ ↦ (s - 1) * (hurwitzZetaRegularPart 0 s -
      hurwitzZetaRegularPart half s)) = fun s ↦ (2 - (2 : ℂ) ^ s) * hurwitzZeta₁ 0 s := by
    funext s
    by_cases hs : s = 1
    · simp [hs]
    rw [← hurwitzZeta_sub_eq_regularPart_sub hs, hurwitzZeta₁_eq_mul _ hs,
      hurwitzZeta_half _ hs, hurwitzZeta_zero _ (hs := hs)]
    ring
  have hl := ((hasDerivAt_id' (1 : ℂ)).sub_const 1).fun_mul
    (differentiable_hurwitzZetaRegularPart_sub 0 half 1).hasDerivAt
  have hr := (((hasDerivAt_id' (1 : ℂ)).const_cpow
    (Or.inl (by norm_num : (2 : ℂ) ≠ 0))).const_sub 2).fun_mul
      (differentiable_hurwitzZeta₁ 0 1).hasDerivAt
  rw [he] at hl
  simpa using hl.unique hr

private def evenCoeff (j : ZMod 2) : ℂ := if j = 0 then 1 else 0
private def negOddCoeff (j : ZMod 2) : ℂ := if j = 0 then 0 else -1

private theorem univ_two : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide

private theorem sum_zero : ∑ j, (evenCoeff + negOddCoeff) j = 0 := by
  simp [univ_two, evenCoeff, negOddCoeff]

private theorem alternating_one :
    ZMod.LFunction (evenCoeff + negOddCoeff) 1 (Or.inr sum_zero) = -log 2 := by
  have hc : ZMod.toAddCircle (1 : ZMod 2) = half := by
    rw [ZMod.toAddCircle_apply, ZMod.val_one]
    norm_num [half]
  rw [ZMod.LFunction_eq_regularPart_of_sum_zero sum_zero, ZMod.LFunctionRegularPart,
    univ_two, Finset.sum_pair zero_ne_one, map_zero, hc]
  rw [show (evenCoeff + negOddCoeff) 0 = 1 by simp [evenCoeff, negOddCoeff],
    show (evenCoeff + negOddCoeff) 1 = -1 by simp [evenCoeff, negOddCoeff],
    one_mul, neg_one_mul, ← sub_eq_add_neg, regular_sub_half, Nat.cast_ofNat,
    cpow_neg_one _ (hx := (by norm_num : (2 : ℂ) ≠ 0).isUnit)]
  field_simp

-- The initial sum witnesses determine a value outside the initial half-plane.
example {F : ZMod.LFunctionDomain (evenCoeff + negOddCoeff) → ℂ}
    (h : IsLSeriesContinuationFromOne (fun n : ℕ ↦ (evenCoeff + negOddCoeff) n)
      (ZMod.LFunctionDomain (evenCoeff + negOddCoeff)) F) :
    F ⟨1, Or.inr sum_zero⟩ = -log 2 := by
  rw [ZMod.eq_LFunctionOn _ h]
  exact alternating_one

-- The two cleared values at one are the opposite residues.
example : ZMod.LFunction₁ evenCoeff 1 = 1 / 2 ∧ ZMod.LFunction₁ negOddCoeff 1 = -1 / 2 := by
  simp [ZMod.LFunction₁_apply_one, univ_two, evenCoeff, negOddCoeff]

example : ZMod.LFunction (0 : ZMod 2 → ℂ) 1 (Or.inr (by simp)) = 0 := by
  simp [ZMod.LFunction, ZMod.LFunctionRegularPart]

/--
error: could not synthesize default value for parameter 'hs' using tactics
---
error: Tactic `assumption` failed

⊢ ∑ j, 1 = 0
-/
#guard_msgs in
example : ℂ := ZMod.LFunction (fun _ : ZMod 2 ↦ (1 : ℂ)) 1

/--
error: failed to synthesize instance of type class
  NeZero 0

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : ℂ := ZMod.LFunction (0 : ZMod 0 → ℂ) 1 (Or.inr (by simp))

open ZMod

private abbrev onePoint : (⊤ : Opens ℂ) := ⟨1, trivial⟩

example : meromorphicLFunction (0 : ZMod 2 → ℂ) = 0 := meromorphicLFunction_zero 2

example (c : ℂ) (hc : c ≠ 0) :
    onePoint ∉ (meromorphicLFunction (fun _ : ZMod 2 ↦ c)).regularLocus := by
  rw [onePoint, mem_regularLocus_meromorphicLFunction_iff]
  simp [LFunctionDomain, hc]

example : (germ onePoint (meromorphicLFunction evenCoeff)).order = ↑(-1 : ℤ) :=
  order_meromorphicLFunction_one evenCoeff (by simp [univ_two, evenCoeff])

example : (germ onePoint (meromorphicLFunction negOddCoeff)).order = ↑(-1 : ℤ) :=
  order_meromorphicLFunction_one negOddCoeff (by simp [univ_two, negOddCoeff])

-- The sum has a value at one although the individual sections have poles there.
example : ∃ h : onePoint ∈
    (meromorphicLFunction evenCoeff + meromorphicLFunction negOddCoeff).regularLocus,
    (meromorphicLFunction evenCoeff + meromorphicLFunction negOddCoeff).eval ⟨onePoint, h⟩ =
      -log 2 := by
  rw [← meromorphicLFunction_add]
  exact ⟨_, (eval_meromorphicLFunction (evenCoeff + negOddCoeff) 1
    (Or.inr sum_zero)).trans alternating_one⟩
