/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.Analysis.Normed.Module.RCLike.Real
meta import Mathlib.Lean.Elab.PriorityIndependent.Attributes

/-! Domain evidence for normalization and for rewriting norms of checked operations. -/

-- Compare the imported handler with the original rule in a common quotation context.
-- This checks the branch order and the pre-resolved projections, including their hygiene.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let input ← `(tactic| checked_nonzero)
  let handlers := (macroAttribute.getEntries env input.raw.getKind).filter fun entry =>
    (env.getModuleIdxFor? entry.declName).any fun i =>
      env.header.moduleNames[i]! == `Mathlib.Analysis.Normed.Field.DivisionRing
  let [entry] := handlers | throwError "expected one imported nonzero rule for norms"
  let original : Macro := fun stx => match stx with
    | `(tactic| checked_nonzero) => `(tactic|
        solve
        | assumption
        | ((with_reducible apply norm_ne_zero_iff.mpr); checked_nonzero)
        | ((with_reducible apply nnnorm_ne_zero_iff.mpr); checked_nonzero))
    | _ => Macro.throwUnsupported
  let (expected, actual) ← liftMacroM do
    return (← original input.raw, ← entry.value input.raw)
  unless expected.eqWithInfo actual do throwError "changed nonzero rule for norms"

/-- error: expected distinct public equivalences for checked_nonzero -/
#guard_msgs in
explicit_nonzero_iff_rules norm_ne_zero_iff, norm_ne_zero_iff

/-- error: expected distinct public equivalences for checked_nonzero -/
#guard_msgs in
explicit_nonzero_iff_rules norm_eq_zero

section

open scoped NNReal

variable {K : Type*} [NormedDivisionRing K] (a b : K)

example (h : a ≠ 0) : ‖a‖ ≠ 0 := by checked_nonzero
example (h : a ≠ 0) : ‖a‖₊ ≠ 0 := by checked_nonzero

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
