/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Measure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Existence of an interval integral in the original target

An oriented interval integral belongs to the target exactly when the Bochner integral on
the unordered half-open interval belongs to it. Reversing the endpoints changes only the
sign. Any two of the three integrals on `a..b`, `b..c` and `a..c` determine the third,
even if the target is incomplete. Existence on the whole interval alone need not imply
existence on either piece.
-/

@[expose] public section

open Set
open scoped Interval

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
  {v w : E} {μ : Measure ℝ} {a b c : ℝ}

/-- The oriented integral of `f` from `a` to `b` is `v`. The underlying measure is restricted
to the half-open interval with the smaller endpoint excluded. -/
def HasIntervalIntegral (f : ℝ → E) (v : E) (μ : Measure ℝ) (a b : ℝ) : Prop :=
  HasBochnerIntegral f (if a ≤ b then v else -v) (μ.restrict (Ι a b))

/-- Existence in the given target of the oriented integral from `a` to `b`. -/
def IntervalIntegralExists (f : ℝ → E) (μ : Measure ℝ) (a b : ℝ) : Prop :=
  ∃ v, HasIntervalIntegral f v μ a b

theorem HasIntervalIntegral.intervalIntegralExists (h : HasIntervalIntegral f v μ a b) :
    IntervalIntegralExists f μ a b :=
  ⟨v, h⟩

theorem HasIntervalIntegral.intervalIntegrable (h : HasIntervalIntegral f v μ a b) :
    IntervalIntegrable f μ a b :=
  intervalIntegrable_iff.mpr (HasBochnerIntegral.integrable h)

theorem HasIntervalIntegral.unique (h : HasIntervalIntegral f v μ a b)
    (h' : HasIntervalIntegral f w μ a b) : v = w := by
  have he := HasBochnerIntegral.unique h h'
  by_cases hab : a ≤ b <;> simpa [hab] using he

theorem hasIntervalIntegral_iff_of_le (hab : a ≤ b) :
    HasIntervalIntegral f v μ a b ↔ HasBochnerIntegral f v (μ.restrict (Ioc a b)) := by
  rw [HasIntervalIntegral, uIoc_of_le hab, ite_eq_left hab]

theorem HasIntervalIntegral.refl : HasIntervalIntegral f 0 μ a a := by
  rw [hasIntervalIntegral_iff_of_le le_rfl, Ioc_self, Measure.restrict_empty]
  exact HasBochnerIntegral.zero.congr (by simp [Filter.EventuallyEq])

@[simp]
theorem hasIntervalIntegral_self_iff : HasIntervalIntegral f v μ a a ↔ v = 0 :=
  ⟨fun h ↦ h.unique .refl, fun h ↦ h.symm ▸ HasIntervalIntegral.refl⟩

theorem hasIntervalIntegral_iff_of_ge (hba : b ≤ a) :
    HasIntervalIntegral f v μ a b ↔ HasBochnerIntegral f (-v) (μ.restrict (Ioc b a)) := by
  rcases hba.eq_or_lt with rfl | h
  · rw [← hasIntervalIntegral_iff_of_le le_rfl, hasIntervalIntegral_self_iff,
      hasIntervalIntegral_self_iff, neg_eq_zero]
  · rw [HasIntervalIntegral, uIoc_of_ge h.le, ite_eq_right h.not_ge]

theorem HasIntervalIntegral.symm (h : HasIntervalIntegral f v μ a b) :
    HasIntervalIntegral f (-v) μ b a := by
  rcases le_total a b with hab | hba
  · rw [hasIntervalIntegral_iff_of_ge hab, neg_neg]
    exact (hasIntervalIntegral_iff_of_le hab).mp h
  · exact (hasIntervalIntegral_iff_of_le hba).mpr ((hasIntervalIntegral_iff_of_ge hba).mp h)

private theorem HasIntervalIntegral.trans_of_le (h₁ : HasIntervalIntegral f v μ a b)
    (h₂ : HasIntervalIntegral f w μ b c) (hac : a ≤ c) :
    HasIntervalIntegral f (v + w) μ a c := by
  rw [hasIntervalIntegral_iff_of_le hac]
  rcases le_total a b with hab | hba
  · rw [hasIntervalIntegral_iff_of_le hab] at h₁
    rcases le_total b c with hbc | hcb
    · rw [hasIntervalIntegral_iff_of_le hbc] at h₂
      rw [← Ioc_union_Ioc_eq_Ioc hab hbc]
      exact h₁.union h₂ (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    · rw [hasIntervalIntegral_iff_of_ge hcb] at h₂
      rw [← Ioc_union_Ioc_eq_Ioc hac hcb] at h₁
      simpa only [sub_neg_eq_add] using
        h₁.left_of_union h₂ (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
  · rw [hasIntervalIntegral_iff_of_ge hba] at h₁
    rw [hasIntervalIntegral_iff_of_le (hba.trans hac), ← Ioc_union_Ioc_eq_Ioc hba hac] at h₂
    simpa only [sub_neg_eq_add, add_comm w v] using
      h₂.right_of_union h₁ (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc

/-- Addition of adjacent interval integrals in any endpoint order. -/
theorem HasIntervalIntegral.trans (h₁ : HasIntervalIntegral f v μ a b)
    (h₂ : HasIntervalIntegral f w μ b c) : HasIntervalIntegral f (v + w) μ a c := by
  rcases le_total a c with hac | hca
  · exact h₁.trans_of_le h₂ hac
  · simpa only [neg_add_rev, neg_neg] using (h₂.symm.trans_of_le h₁.symm hca).symm

theorem HasIntervalIntegral.left_of_trans (h : HasIntervalIntegral f v μ a c)
    (h₂ : HasIntervalIntegral f w μ b c) : HasIntervalIntegral f (v - w) μ a b := by
  rw [sub_eq_add_neg]
  exact h.trans h₂.symm

theorem HasIntervalIntegral.right_of_trans (h : HasIntervalIntegral f v μ a c)
    (h₁ : HasIntervalIntegral f w μ a b) : HasIntervalIntegral f (v - w) μ b c := by
  rw [sub_eq_add_neg, add_comm]
  exact h₁.symm.trans h

/-- Existence depends on the actual restricted measure, independently of orientation. -/
theorem intervalIntegralExists_iff :
    IntervalIntegralExists f μ a b ↔ BochnerIntegralExists f (μ.restrict (Ι a b)) := by
  constructor
  · rintro ⟨v, hv⟩
    exact HasBochnerIntegral.bochnerIntegralExists hv
  · rintro ⟨v, hv⟩
    by_cases hab : a ≤ b
    · exact ⟨v, by simpa only [HasIntervalIntegral, ite_eq_left hab] using hv⟩
    · exact ⟨-v, by simpa only [HasIntervalIntegral, ite_eq_right hab, neg_neg] using hv⟩

namespace IntervalIntegralExists

theorem intervalIntegrable (h : IntervalIntegralExists f μ a b) : IntervalIntegrable f μ a b :=
  h.choose_spec.intervalIntegrable

@[simp]
theorem refl : IntervalIntegralExists f μ a a :=
  HasIntervalIntegral.refl.intervalIntegralExists

theorem symm (h : IntervalIntegralExists f μ a b) : IntervalIntegralExists f μ b a :=
  h.choose_spec.symm.intervalIntegralExists

theorem trans (h₁ : IntervalIntegralExists f μ a b) (h₂ : IntervalIntegralExists f μ b c) :
    IntervalIntegralExists f μ a c :=
  (h₁.choose_spec.trans h₂.choose_spec).intervalIntegralExists

theorem left_of_trans (h : IntervalIntegralExists f μ a c) (h₂ : IntervalIntegralExists f μ b c) :
    IntervalIntegralExists f μ a b :=
  h.trans h₂.symm

theorem right_of_trans (h : IntervalIntegralExists f μ a c) (h₁ : IntervalIntegralExists f μ a b) :
    IntervalIntegralExists f μ b c :=
  h₁.symm.trans h

end IntervalIntegralExists

variable [CompleteSpace E]

/-- In a complete target every interval integrable function has its usual interval integral. -/
theorem _root_.IntervalIntegrable.hasIntervalIntegral (hf : IntervalIntegrable f μ a b) :
    HasIntervalIntegral f (∫ x in a..b, f x ∂μ) μ a b := by
  rcases le_total a b with hab | hba
  · rw [hasIntervalIntegral_iff_of_le hab, intervalIntegral.integral_of_le hab,
      MeasureTheory.integral_eq f hf.1]
    exact Integrable.hasBochnerIntegral hf.1
  · rw [hasIntervalIntegral_iff_of_ge hba, intervalIntegral.integral_of_ge hba, neg_neg,
      MeasureTheory.integral_eq f hf.2]
    exact Integrable.hasBochnerIntegral hf.2

theorem _root_.IntervalIntegrable.intervalIntegralExists (hf : IntervalIntegrable f μ a b) :
    IntervalIntegralExists f μ a b :=
  hf.hasIntervalIntegral.intervalIntegralExists

theorem HasIntervalIntegral.intervalIntegral_eq (h : HasIntervalIntegral f v μ a b) :
    (∫ x in a..b, f x ∂μ) = v :=
  h.intervalIntegrable.hasIntervalIntegral.unique h

end MeasureTheory
