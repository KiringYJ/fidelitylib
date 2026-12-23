/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! Scalar tests for the characterization of ζ by its positive-integer Dirichlet series. -/

open Filter HurwitzZeta Topology

noncomputable section

local notation "D" => {s : ℂ // s ≠ 1}

example (z : D) : riemannZetaOn z = riemannZeta z z.property := rfl

example (z : D) : riemannZetaOn z = hurwitzZetaEven 0 z z.property := rfl

section

variable {F : D → ℂ}

example (h : IsRiemannZeta F) : F ⟨0, zero_ne_one⟩ = -1 / 2 := by
  rw [h.eq_riemannZeta]
  exact riemannZeta_zero

example (h : IsRiemannZeta F) : F ⟨-2, by norm_num⟩ = 0 := by
  rw [h.eq_riemannZeta]
  simpa only [riemannZetaOn, Nat.cast_zero, zero_add, mul_one] using
    riemannZeta_neg_two_mul_nat_add_one 0

example (h : IsRiemannZeta F) :
    HasSum (fun n : ℕ+ ↦ 1 / ((n : ℕ) : ℂ) ^ (2 : ℂ)) (F ⟨2, by norm_num⟩) :=
  h.hasSum ⟨2, by norm_num⟩ (by norm_num)

end

-- At zero the continued value exists but the summands are all one.
example : ¬ Summable (fun n : ℕ+ ↦ 1 / ((n : ℕ) : ℂ) ^ (0 : ℂ)) := by
  simp [summable_const_iff]

/--
error: could not synthesize default value for parameter 'hs' using tactics
---
error: a nonzero denominator proof is required
⊢ 1 ≠ 1
-/
#guard_msgs in
example : ℂ := riemannZeta 1

/--
error: a nonzero denominator proof is required
⊢ 1 ≠ 1
-/
#guard_msgs in
example : ℂ := riemannZetaOn ⟨1, by checked_nonzero⟩

-- A holomorphic perturbation can preserve both the residue and one value on the half-plane.
private def shifted (z : D) := riemannZetaOn z + (z.val - 2)

example : AnalyticOnNhd ℂ shifted Set.univ Subtype.val := by
  intro z _
  exact (analyticOn_riemannZeta z trivial).add
    ((analyticAt_id.sub (analyticAt_const (v := (2 : ℂ)))).comp_domain
      (g := (Subtype.val : D → ℂ)) (x := z))

example : shifted ⟨2, by norm_num⟩ = riemannZetaOn ⟨2, by norm_num⟩ := by
  simp [shifted]

example : Tendsto (fun z : D ↦ (z.val - 1) * shifted z)
    (comap Subtype.val (𝓝 1)) (𝓝 1) := by
  have ht : Tendsto (Subtype.val : D → ℂ) (comap Subtype.val (𝓝 1)) (𝓝 1) := tendsto_comap
  have hp := (ht.sub_const 1).mul (ht.sub_const 2)
  simpa only [shifted, riemannZetaOn, mul_add, sub_self, zero_mul, add_zero] using
    riemannZeta_residue_one.add hp

example : ¬ IsRiemannZeta shifted := by
  intro h
  let z : D := ⟨3, by norm_num⟩
  have hz : 1 < z.val.re := by norm_num [z]
  have he := (h.hasSum z hz).unique (isRiemannZeta_riemannZeta.hasSum z hz)
  norm_num [shifted, z] at he
