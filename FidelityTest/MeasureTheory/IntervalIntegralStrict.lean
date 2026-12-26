/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The interval integral checks existence on the actual restricted measure. -/

open MeasureTheory Set
open scoped Interval ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E} {μ : Measure ℝ} {a b c : ℝ} {v : E}

example (hf : HasIntervalIntegral f v μ a b) : (∫ x in a..b, f x ∂μ) = v :=
  hf.intervalIntegral_eq

example (hf : IntervalIntegralExists f μ a b) :
    (∫ x in b..a, f x ∂μ) = -(∫ x in a..b, f x ∂μ) :=
  intervalIntegral.integral_symm a b hf

example [CompleteSpace E] (hf : IntervalIntegrable f μ a b) :
    HasIntervalIntegral f (∫ x in a..b, f x ∂μ) μ a b :=
  hf.hasIntervalIntegral

example (hf : IntervalIntegralExists f volume a b) :
    (∫ x in a..b, f x) = ∫ x in a..b, f x ∂volume := rfl

example (hf : HasIntervalIntegral f v μ a b) (ha : a ≤ b) :
    (∫ x in a..b, f x ∂μ) = integral (μ.restrict (Ioc a b)) f
      (hf.intervalIntegralExists.bochnerIntegralExists_of_le ha) :=
  intervalIntegral.integral_of_le ha hf.intervalIntegralExists

example [CompleteSpace E] (hf : Continuous f) :
    (∫ x in a..b, f x) = intervalIntegral f a b volume
      (hf.intervalIntegrable a b).intervalIntegralExists := rfl

example (h : μ (Ι a b) ≠ ∞) :
    (∫ _ in a..b, v ∂μ) = (μ.real (Ioc a b) - μ.real (Ioc b a)) • v :=
  intervalIntegral.integral_const' v h

example (hf : IntervalIntegralExists f μ a b) (hbc : IntervalIntegralExists f μ b c) :
    (∫ x in a..c, f x ∂μ) = intervalIntegral f a c μ (hf.trans hbc) := rfl

example (hab : IntervalIntegralExists f μ a b) (hbc : IntervalIntegralExists f μ b c) :
    (∫ x in a..b, f x ∂μ) + (∫ x in b..c, f x ∂μ) =
      intervalIntegral f a c μ (hab.trans hbc) :=
  intervalIntegral.integral_add_adjacent_intervals hab hbc

example (hac : IntervalIntegralExists f μ a c) (hbc : IntervalIntegralExists f μ b c) :
    IntervalIntegralExists f μ a b := hac.left_of_trans hbc

example (hac : IntervalIntegralExists f μ a c) (hab : IntervalIntegralExists f μ a b) :
    IntervalIntegralExists f μ b c := hac.right_of_trans hab

example : (∫ x in a..a, f x ∂μ) = 0 := intervalIntegral.integral_same

example : (∫ _ in a..b, v) = (b - a) • v := intervalIntegral.integral_const v

example : (∫ _ in (0 : ℝ)..1, v ∂Measure.dirac 1) = v := by
  rw [intervalIntegral.integral_const' _ (by finiteness)]
  simp [measureReal_def]

example : (∫ _ in (0 : ℝ)..1, v ∂Measure.dirac 0) = 0 := by
  rw [intervalIntegral.integral_const' _ (by finiteness)]
  simp [measureReal_def]

/-- error: expected a proof of IntervalIntegralExists for this function, measure and interval -/
#guard_msgs (substring := true) in
noncomputable example (hf : IntervalIntegrable f μ a b) : E := intervalIntegral f a b μ

/-- error: expected a proof of IntervalIntegralExists for this function, measure and interval -/
#guard_msgs (substring := true) in
noncomputable example (hf : IntervalIntegrable f μ a b) : E := ∫ x in a..b, f x ∂μ

/-- error: expected a proof of IntervalIntegralExists for this function, measure and interval -/
#guard_msgs (substring := true) in
noncomputable example (hf : IntervalIntegralExists f μ a c) : E := ∫ x in a..b, f x ∂μ

/-- error: expected a proof of IntervalIntegralExists for this function, measure and interval -/
#guard_msgs (substring := true) in
noncomputable example (hf : IntervalIntegralExists f volume a b) : E := ∫ x in a..b, f x ∂μ

example (ha : BochnerIntegralExists f (μ.restrict (Iio a)))
    (hb : BochnerIntegralExists f (μ.restrict (Iio b))) (hab : a ≤ b) :
    BochnerIntegralExists f (μ.restrict (Ico a b)) :=
  (hb.choose_spec.Ico_of_Iio ha.choose_spec hab).bochnerIntegralExists

example (h : μ (Ι a b) = ∞) (hv : v ≠ 0) :
    ¬ IntervalIntegralExists (fun _ ↦ v) μ a b := by
  rw [intervalIntegralExists_const_iff]
  exact not_or.mpr ⟨hv, not_not.mpr h⟩

/-- info: Unknown constant `intervalIntegral.integral_undef` -/
#guard_msgs in
#check_failure intervalIntegral.integral_undef

/-- info: Unknown constant `intervalIntegral.integral_non_aestronglyMeasurable` -/
#guard_msgs in
#check_failure intervalIntegral.integral_non_aestronglyMeasurable

section FixedLebesgue

-- A local zero measure affects explicit integration against volume, not the real interval binder.
local instance zeroRealVolume : MeasureSpace ℝ := { volume := 0 }

example (hf : IntervalIntegralExists f (@MeasureTheory.volume ℝ Real.measureSpace) a b) :
    (∫ x in a..b, f x) = intervalIntegral f a b (@MeasureTheory.volume ℝ Real.measureSpace) hf := rfl

example (hf : IntervalIntegralExists f volume a b) :
    (∫ x in a..b, f x ∂volume) = intervalIntegral f a b 0 hf := rfl

/-- error: expected a proof of IntervalIntegralExists for this function, measure and interval -/
#guard_msgs (substring := true) in
noncomputable example (hf : IntervalIntegralExists f volume a b) : E := ∫ x in a..b, f x

end FixedLebesgue
