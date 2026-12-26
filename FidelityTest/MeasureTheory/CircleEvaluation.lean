/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.MeasureTheory.Integral.CircleIntegralExistence

/-! The angular integral and average check different weights in the same target. -/

open MeasureTheory Real Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : ℂ → E} {v : E} {c : ℂ} {R : ℝ}

example : (∮ z in C(c, 0), f z) = 0 := circleIntegral.integral_radius_zero f c
example : circleAverage f c 0 = f c := circleAverage_zero
example (h : HasCircleIntegral f v c R) : (∮ z in C(c, R), f z) = v := h.circleIntegral_eq
example (h : HasCircleAverage f v c R) : circleAverage f c R = v := h.circleAverage_eq
example [CompleteSpace E] (h : CircleIntegrable f c R) :
    HasCircleIntegral f (∮ z in C(c, R), f z) c R := h.hasCircleIntegral
example [CompleteSpace E] (h : CircleIntegrable f c R) :
    HasCircleAverage f (circleAverage f c R) c R := h.hasCircleAverage

/--
error: expected a proof of CircleIntegralExists for this integrand, center and radius
-/
#guard_msgs (substring := true) in
noncomputable example (_ : CircleIntegrable f c R) : E := ∮ z in C(c, R), f z

/--
error: expected a proof of CircleAverageExists for this function, center and radius
-/
#guard_msgs (substring := true) in
noncomputable example (_ : CircleIntegrable f c R) : E := circleAverage f c R

example {w : ℂ} (hR : R ≠ 0) (hw : w ∈ sphere c |R|) :
    ¬CircleIntegralOnExists (fun z : {z : ℂ | (-2 : ℤ) < 0 → z ≠ w} ↦
      Checked.zpow (z.val - w) (-2) (fun h ↦ (sub_ne_zero.mpr (z.2 h)).isUnit)) c R :=
  circleIntegral.not_circleIntegralOnExists_sub_zpow (by norm_num) hR hw
