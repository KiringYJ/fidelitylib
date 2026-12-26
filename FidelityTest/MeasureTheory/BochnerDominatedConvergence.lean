/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Count

/-! Dominated convergence only requires values along the filter under study. -/

open MeasureTheory Filter
open scoped Topology

private def exceptionalTerm (n : ℕ) (_ : ℕ) : ℝ := if n = 0 then 1 else 0

-- The first function has no integral. Any initial entry in the sequence of values
-- is irrelevant to the conclusion at infinity.
example (V : ℕ → ℝ) (hV : ∀ n > 0, V n = 0) :
    ¬BochnerIntegralExists (exceptionalTerm 0) Measure.count ∧ Tendsto V atTop (𝓝 0) := by
  constructor
  · intro h
    have := (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp
      (show Integrable (fun _ : ℕ ↦ (1 : ℝ)) Measure.count from h.integrable)
    exact measure_ne_top (Measure.count : Measure ℕ) Set.univ
      (Measure.count_apply_infinite Set.infinite_univ)
  · have he : ∀ᶠ n in atTop, HasBochnerIntegral (exceptionalTerm n) (V n) Measure.count := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [hV n hn]
      exact HasBochnerIntegral.zero.congr (ae_of_all _ fun _ ↦ by simp [exceptionalTerm, hn.ne'])
    refine (hasBochnerIntegral_iff_tendsto_filter_of_dominated_convergence (f := 0) 0 he
      (integrable_zero _ _ _) ?_ ?_).mp HasBochnerIntegral.zero
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact ae_of_all _ fun _ ↦ by simp [exceptionalTerm, hn.ne']
    · filter_upwards with x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      simp [exceptionalTerm, hn.ne']

-- The reversed interval carries a minus sign in both the limit and approximants.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {F : ℕ → ℝ → E} {v : E} {V : ℕ → E}
    (hf : HasIntervalIntegral f v volume 0 1)
    (hF : ∀ n, HasIntervalIntegral (F n) (V n) volume 0 1)
    (hb : ∀ n x, ‖F n x‖ ≤ 1) (ht : ∀ x, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ -V n) atTop (𝓝 (-v)) :=
  intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
    (Eventually.of_forall fun n ↦ (hF n).symm)
    (Eventually.of_forall fun n ↦ ae_of_all _ (hb n)) intervalIntegrable_const
    (ae_of_all _ ht) hf.symm

-- For fixed endpoints the measure may have an atom at the endpoint.
example : Continuous (fun x : ℝ ↦ intervalIntegral (fun _ ↦ x) 0 1 (Measure.dirac 1)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x _ ↦ x) (μ := Measure.dirac 1) (a₀ := 0) (b₀ := 1) continuous_fst
    (fun _ ↦ hasIntervalIntegral_intervalIntegral _)
