/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Count

/-! The real Lᵖ size requires a positive exponent, a specified measure and membership. -/

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {p : ℝ≥0∞}

-- The carrier and σ-algebra agree, while the measures distinguish the two norms.
example (hp : p ≠ 0) (hpt : p ≠ ∞) :
    lpNorm (fun _ : Unit ↦ (1 : ℝ)) p (0 : Measure Unit) hp (memLp_const 1) = 0 ∧
    lpNorm (fun _ : Unit ↦ (1 : ℝ)) p (Measure.dirac ()) hp (memLp_const 1) = 1 := by
  refine ⟨lpNorm_measure_zero _ hp, ?_⟩
  rw [lpNorm_const' hp hpt]
  simp

-- On an infinite counting space the same function has finite essential supremum only.
private lemma count_top (hp : p ≠ 0) (hpt : p ≠ ∞) :
    eLpNorm (fun _ : ℕ ↦ (1 : ℝ)) p Measure.count = ∞ := by
  by_contra h
  have he := (eLpNorm_const_lt_top_iff hp hpt).mp (lt_top_iff_ne_top.mpr h)
  simp [Measure.count_apply_infinite Set.infinite_univ] at he

example (hp : p ≠ 0) (hpt : p ≠ ∞) :
    ¬ MemLp (fun _ : ℕ ↦ (1 : ℝ)) p Measure.count := by
  intro h
  exact h.2.ne (count_top hp hpt)

example :
    lpNorm (fun _ : ℕ ↦ (1 : ℝ)) ∞ Measure.count ENNReal.top_ne_zero (memLp_top_const 1) = 1 := by
  rw [lpNorm_const_exponent_top Measure.count_ne_zero'', norm_one]

section

local instance : SigmaAlgebra Bool := ⊥

private def point : Bool → ℝ := ({true} : Set Bool).indicator (fun _ ↦ 1)

example (b : Bool) : 0 < (Measure.count : Measure Bool).toOuterMeasure {b} := by
  exact pos_iff_ne_zero.mpr (Measure.count_ne_zero (Set.singleton_nonempty b))

private lemma point_not_measurable : ¬ AEStronglyMeasurable point Measure.count := by
  intro h
  obtain ⟨c, hc⟩ := stronglyMeasurable_bot_iff.mp h.stronglyMeasurable_mk
  have he : point = fun _ ↦ c := (funext (Measure.ae_count_iff.mp h.ae_eq_mk)).trans hc
  have h01 := (congrFun he false).trans (congrFun he true).symm
  simp [point] at h01

example (p : ℝ≥0∞) :
    eLpNorm point p Measure.count < ∞ ∧ ¬ MemLp point p Measure.count := by
  refine ⟨?_, fun h ↦ point_not_measurable h.1⟩
  refine (eLpNorm_mono (g := fun _ ↦ (1 : ℝ)) ?_).trans_lt (memLp_const (1 : ℝ)).2
  intro b
  cases b <;> simp [point]

end

-- Equal functions can have a difference in Lᵖ even when neither is in Lᵖ.
example (hp : p ≠ 0) (f : ℕ → ℝ) :
    lpNorm (f - f) p Measure.count hp (by rw [sub_self]; exact MemLp.zero) = 0 := by
  exact (lpNorm_eq_zero _ hp).mpr (by simp)

example {f : ℕ → ℝ} (hp : p ≠ 0) (hf : MemLp f p Measure.count) :
    ENNReal.ofReal (lpNorm f p Measure.count hp hf) = eLpNorm f p Measure.count :=
  ofReal_lpNorm hp hf

/--
error: Type mismatch
  MemLp f 1
has type
  Measure ℝ → Prop
but is expected to have type
  Prop
-/
#guard_msgs in
example (f : ℝ → ℝ) : Prop := MemLp f 1

/--
error: Type mismatch
  eLpNorm f 1
has type
  Measure ℝ → ℝ≥0∞
but is expected to have type
  ℝ≥0∞
-/
#guard_msgs in
example (f : ℝ → ℝ) : ℝ≥0∞ := eLpNorm f 1

/--
error: Type mismatch
  lpNorm f 1 μ ⋯
has type
  MemLp f 1 μ → ℝ
but is expected to have type
  ℝ
-/
#guard_msgs in
example (f : ℝ → ℝ) (μ : Measure ℝ) : ℝ := lpNorm f 1 μ one_ne_zero

/--
error: Application type mismatch: The argument
  one_ne_zero
has type
  1 ≠ 0
but is expected to have type
  0 ≠ 0
in the application
  lpNorm f 0 μ ⋯
-/
#guard_msgs in
example (f : ℝ → ℝ) (μ : Measure ℝ) (hf : MemLp f 0 μ) : ℝ := lpNorm f 0 μ one_ne_zero hf

/--
error: Application type mismatch: The argument
  μ
has type
  @Measure α m
but is expected to have type
  @Measure α n
in the application
  eLpNorm f 1 μ
-/
#guard_msgs in
example {α : Type} (m n : SigmaAlgebra α) (μ : @Measure α m) (f : α → ℝ) :
    ℝ≥0∞ := @eLpNorm α ℝ _ n f 1 μ

/--
error: Application type mismatch: The argument
  hf
has type
  MemLp f 1 μ
but is expected to have type
  MemLp f 1 ν
in the application
  lpNorm f 1 ν ⋯ hf
-/
#guard_msgs in
example {α : Type} [SigmaAlgebra α] (μ ν : Measure α)
    (f : α → ℝ) (hf : MemLp f 1 μ) : ℝ := lpNorm f 1 ν one_ne_zero hf

/--
error: Type mismatch
  lpNorm f 1
has type
  (μ : Measure ℝ) → 1 ≠ 0 → MemLp f 1 μ → ℝ
but is expected to have type
  ℝ
-/
#guard_msgs in
example (f : ℝ → ℝ) : ℝ := lpNorm f 1
