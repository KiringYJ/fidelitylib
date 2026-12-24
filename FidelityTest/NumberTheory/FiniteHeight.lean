/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.NumberTheory.Height.MvPolynomial

/-!
# Finite products in height formulas

An ordinary tuple has finitely many coordinates. A finitely supported family may have
an infinite ambient index because its height uses the finite support as the index.
-/

variable {K ι : Type*} [Field K] [Height.AdmissibleAbsValues K]

example (x : ι →₀ K) :
    x.logHeight = Real.log (Height.mulHeight fun i : x.support ↦ x i) := rfl

example (p : Empty → MvPolynomial ι K) : max (Height.mulHeightBound p) 1 = 1 := by
  rw [show p = 0 from Subsingleton.elim ..]
  exact Height.max_mulHeightBound_zero_one_eq_one K ι Empty

example (x : K) : Function.HasFiniteSupport
    (fun v : Height.AdmissibleAbsValues.nonarchAbsVal ↦ Real.posLog (v.val x)) :=
  Height.hasFiniteSupport_posLog_nonarchAbsVal x

/--
error: failed to synthesize instance of type class
  Finite ℕ

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example (x : ℕ → K) : ℝ := Height.mulHeight x
