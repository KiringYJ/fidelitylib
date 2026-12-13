/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! Domain evidence for normalization and for rewriting norms of checked operations. -/

section

open scoped NNReal

variable {K : Type*} [NormedDivisionRing K] (a b : K)

-- Use independently supplied witnesses so the rewrite cannot depend on a particular
-- proof that a norm is invertible.
example (ha : IsUnit a) (hu : IsUnit ‖a‖₊) :
    ‖Checked.inv a ha‖₊ = Checked.inv ‖a‖₊ hu := by
  simp only [nnnorm_inv]

example (hb : IsUnit b) (hu : IsUnit ‖b‖) :
    ‖Checked.div a b hb‖ = Checked.div ‖a‖ ‖b‖ hu := by
  simp only [norm_div]

example (n : ℤ) (h : n < 0 → IsUnit a) (hu : n < 0 → IsUnit ‖a‖₊) :
    ‖Checked.zpow a n h‖₊ = Checked.zpow ‖a‖₊ n hu := by
  simp only [nnnorm_zpow]

end

example {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (hx : ‖x‖ ≠ 0) : ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : E) 1 :=
  inv_norm_smul_mem_unitClosedBall x

example {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (hx : IsUnit ‖x‖) : ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : E) 1 :=
  inv_norm_smul_mem_unitClosedBall x

/--
error: could not synthesize default value for parameter 'ha' using tactics
---
error: an invertibility proof is required
E : Type u_1
inst✝¹ : SeminormedAddCommGroup E
inst✝ : NormedSpace ℝ E
x : E
hx : x ≠ 0
⊢ IsUnit ‖x‖
-/
#guard_msgs in
noncomputable example {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) (hx : x ≠ 0) : E := ‖x‖⁻¹ • x
