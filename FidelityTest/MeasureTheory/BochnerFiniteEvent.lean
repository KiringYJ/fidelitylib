/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.MeasureTheory.Integral.Bochner.FiniteEvent
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.SigmaAlgebra.Instances

/-! Bochner integration on a counting space with infinite total mass. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def point (n : ℕ) : (Measure.count : Measure ℕ).FiniteEvent :=
  .ofSet {n} (.singleton n) (by simp)

example (n : ℕ) (x : E) :
    HasBochnerIntegral (({n} : Set ℕ).indicator fun _ ↦ x) x Measure.count := by
  simpa [point, measureReal_def] using (point n).hasBochnerIntegral_indicator x

example (n : ℕ) (x : E) :
    let f := (SimpleFunc.const ℕ x).piecewise {n} (.singleton n) (SimpleFunc.const ℕ 0)
    ∃ hf : Integrable f Measure.count,
      f.integral Measure.count hf = x := by
  intro f
  have h : HasBochnerIntegral f x Measure.count := by
    change HasBochnerIntegral (({n} : Set ℕ).indicator fun _ ↦ x) x Measure.count
    simpa [point, measureReal_def] using (point n).hasBochnerIntegral_indicator x
  exact ⟨h.integrable, (f.hasBochnerIntegral h.integrable).unique h⟩

example {α : Type*} [SigmaAlgebra α] {μ : Measure α} (f : SimpleFunc α E)
    (hf : Integrable f μ) :
    f.integral μ hf =
      Measure.FiniteEvent.applySimple (Measure.FiniteEvent.weightedSMul E) f hf := rfl

example (x : E) (hx : x ≠ 0) :
    ¬BochnerIntegralExists (fun _ : ℕ ↦ x) Measure.count := by
  intro h
  have := (integrable_const_iff_isFiniteMeasure hx).mp h.integrable
  exact measure_ne_top (Measure.count : Measure ℕ) Set.univ
    (Measure.count_apply_infinite Set.infinite_univ)

end

/--
error: unsolved goals
⊢ Integrable (⇑(SimpleFunc.const ℕ 1)) Measure.count
-/
#guard_msgs in
example : ℝ := by
  refine Measure.FiniteEvent.applySimple (Measure.FiniteEvent.weightedSMul ℝ
    (μ := Measure.count)) (SimpleFunc.const ℕ 1) ?_

/--
error: unsolved goals
⊢ Integrable (⇑(SimpleFunc.const ℕ 1)) Measure.count
-/
#guard_msgs in
example : ℝ := by
  refine (SimpleFunc.const ℕ (1 : ℝ)).integral Measure.count ?_
