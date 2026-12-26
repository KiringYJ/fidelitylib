/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.MeasureTheory.Integral.TorusIntegral

/-! Degenerate tori and exact target values in arbitrary complex normed spaces. -/

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {n : ℕ} {f : (Fin n → ℂ) → E} {c : Fin n → ℂ} {R : Fin n → ℝ} {v : E}

example (h : HasTorusIntegral f v c R) : (∯ z in T(c, R), f z) = v := h.torusIntegral_eq

example (hn : n ≠ 0) : (∯ z in T(c, 0), f z) = 0 := torusIntegral_radius_zero hn f c

noncomputable example : E := ∯ z in T(c, 0), f z

example {i : Fin n} (h : R i = 0) : HasTorusIntegral f 0 c R :=
  HasTorusIntegral.of_radius_eq_zero h

example {i : Fin n} (h : R i = 0) : (∯ z in T(c, R), f z) = 0 :=
  (HasTorusIntegral.of_radius_eq_zero h).torusIntegral_eq

example (g : (Fin 0 → ℂ) → E) (c : Fin 0 → ℂ) :
    (∯ z in T(c, 0), g z) = g c := torusIntegral_dim0 _ _ _

example [CompleteSpace E] (h : TorusIntegrable f c R) :
    HasTorusIntegral f (∯ z in T(c, R), f z) c R :=
  h.torusIntegralExists.hasTorusIntegral

/--
error: expected a proof of TorusIntegralExists for this integrand, center and radii
-/
#guard_msgs (substring := true) in
noncomputable example (_ : TorusIntegrable f c R) : E := ∯ z in T(c, R), f z
