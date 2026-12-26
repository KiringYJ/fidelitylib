/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Analysis.ODE.ExistUnique

/-! Pointwise Picard evaluation without completeness and at the initial time. -/

open MeasureTheory ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E → E} {α : ℝ → E} {t₀ t : ℝ} {x v : E}

example : picard f t₀ x α t₀ = x := picard_apply₀

example (h : HasIntervalIntegral (fun τ ↦ f τ (α τ)) v volume t₀ t) :
    picard f t₀ x α t = x + v := by
  rw [picard_apply, h.intervalIntegral_eq]

/--
error: expected a proof of IntervalIntegralExists for this function, measure and interval
-/
#guard_msgs (substring := true) in
noncomputable example (_ : IntervalIntegrable (fun τ ↦ f τ (α τ)) volume t₀ t) : E :=
  picard f t₀ x α t
