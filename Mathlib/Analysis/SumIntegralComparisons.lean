/-
Copyright (c) 2022 Kevin H. Wilson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kevin H. Wilson, Alastair Irving
-/
module

public import Mathlib.Data.Nat.Monus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Data.Set.Function

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Comparing sums and integrals

## Summary

It is often the case that error terms in analysis can be computed by comparing
an infinite sum to the improper integral of an antitone function.

It contains several lemmas in this direction, for antitone or monotone functions
(or products of antitone and monotone functions), formulated for sums on `range i` or `Ico a b`.
These are used to prove a version of the integral test for antitone functions.

## Main Results

* `AntitoneOn.integral_le_sum`: The integral of an antitone function is at most the sum of its
  values at integer steps aligning with the left-hand side of the interval.
* `AntitoneOn.sum_le_integral`: The sum of an antitone function along integer steps aligning with
  the right-hand side of the interval is at most the integral of the function along that interval
* `MonotoneOn.integral_le_sum`: The integral of a monotone function is at most the sum of its
  values at integer steps aligning with the right-hand side of the interval.
* `MonotoneOn.sum_le_integral`: The sum of a monotone function along integer steps aligning with
  the left-hand side of the interval is at most the integral of the function along that interval
* `AntitoneOn.sum_le_integral_of_integrableOn`, `AntitoneOn.integral_le_sum_of_integrableOn` and
  their `MonotoneOn` counterparts: versions of the four results above assuming monotonicity only
  on a half-open interval, at the price of an integrability hypothesis. This allows the function
  to blow up at the excluded endpoint, as for `f x = (x * (1 + Real.log x ^ 2))⁻¹` on `Ioc 0 a`.
* `sum_mul_Ico_le_integral_of_monotone_antitone`: the sum of `f i * g i` on an interval is bounded
  by the integral of `f x * g (x - 1)` if `f` is monotone and `g` is antitone.
* `integral_le_sum_mul_Ico_of_antitone_monotone`: the sum of `f i * g i` on an interval is bounded
  below by the integral of `f x * g (x - 1)` if `f` is antitone and `g` is monotone.
* `AntitoneOn.summable_of_integrableOn_Ioi_zero` and `AntitoneOn.tsum_le_integral`, the
  integral test for antitone functions.
* `AntitoneOn.abs_tsum_sub_sum_range_le_integral`: an error estimate for the difference
  between a sum and its partial sums in terms of an integral.
* `AntitoneOn.integrableOn_Ioi_zero_of_summable` and `AntitoneOn.integral_le_tsum`, the converse to
  the integral test.
## Tags

analysis, comparison, asymptotics
-/

public section

open Set MeasureTheory intervalIntegral

variable {x₀ : ℝ} {a b : ℕ} {f g : ℝ → ℝ}

private theorem unit_interval_values {p : ℕ → ℝ} (hp : Monotone p) (hab : a ≤ b)
    (hg : IntervalIntegrable g volume (p a) (p b)) :
    ∃ v : ℕ → ℝ, (∀ i ∈ Ico a b, HasIntervalIntegral g (v i) volume (p i) (p (i + 1))) ∧
      HasIntervalIntegral g (∑ i ∈ Finset.Ico a b, v i) volume (p a) (p b) := by
  have h (i : ℕ) (hi : i ∈ Ico a b) :
      ∃ v, HasIntervalIntegral g v volume (p i) (p (i + 1)) := by
    have hs : uIcc (p i) (p (i + 1)) ⊆ uIcc (p a) (p b) := by
      rw [uIcc_of_le (hp i.le_succ), uIcc_of_le (hp hab)]
      exact Icc_subset_Icc (hp hi.1) (hp hi.2)
    exact (hg.mono_set hs).intervalIntegralExists
  choose! v hv using h
  exact ⟨v, hv, HasIntervalIntegral.sum_adjacent_Ico hab hv⟩

private lemma unit_lower_bound {p u : ℕ → ℝ} (hp : Monotone p)
    (hp' : ∀ k, p (k + 1) - p k = 1) (hab : a ≤ b)
    (hg : IntervalIntegrable g volume (p a) (p b))
    (h : ∀ i ∈ Ico a b, ∀ x ∈ Ioo (p i) (p (i + 1)), u i ≤ g x) :
    ∑ i ∈ Finset.Ico a b, u i ≤ ∫ x in p a..p b, g x := by
  obtain ⟨v, hv, hsum⟩ := unit_interval_values hp hab hg
  rw [hsum.intervalIntegral_eq]
  refine Finset.sum_le_sum fun i hii ↦ ?_
  have hi := Finset.mem_Ico.mp hii
  have hm := integral_mono_on_of_le_Ioo (hp i.le_succ)
    (intervalIntegrable_const (c := u i)) (hv i hi).intervalIntegrable (h i hi)
  rw [(hv i hi).intervalIntegral_eq, intervalIntegral.integral_const, hp', one_smul] at hm
  exact hm

private lemma unit_upper_bound {p u : ℕ → ℝ} (hp : Monotone p)
    (hp' : ∀ k, p (k + 1) - p k = 1) (hab : a ≤ b)
    (hg : IntervalIntegrable g volume (p a) (p b))
    (h : ∀ i ∈ Ico a b, ∀ x ∈ Ioo (p i) (p (i + 1)), g x ≤ u i) :
    (∫ x in p a..p b, g x) ≤ ∑ i ∈ Finset.Ico a b, u i := by
  have hn := unit_lower_bound (u := -u) hp hp' hab hg.neg
    (fun i hi x hx ↦ neg_le_neg (h i hi x hx))
  simpa only [Pi.neg_apply, Finset.sum_neg_distrib, Pi.neg_def,
    intervalIntegral.integral_neg hg.intervalIntegralExists, neg_le_neg_iff] using hn

lemma sum_Ico_le_integral_of_le (hab : a ≤ b)
    (h : ∀ i ∈ Ico a b, ∀ x ∈ Ico (i : ℝ) ↑(i + 1), f i ≤ g x)
    (hg : IntegrableOn g (Ico a b)) :
    ∑ i ∈ Finset.Ico a b, f i ≤ intervalIntegral g a b volume
      ((intervalIntegrable_iff_integrableOn_Ico_of_le (Nat.cast_le.mpr hab)).mpr hg
        ).intervalIntegralExists :=
  unit_lower_bound (p := fun i ↦ (i : ℝ)) (fun _ _ h ↦ Nat.cast_le.mpr h)
    (by simp) hab ((intervalIntegrable_iff_integrableOn_Ico_of_le (Nat.cast_le.mpr hab)).mpr hg)
    (fun i hi x hx ↦ h i hi x (Ioo_subset_Ico_self hx))

lemma integral_le_sum_Ico_of_le (hab : a ≤ b)
    (h : ∀ i ∈ Ico a b, ∀ x ∈ Ico (i : ℝ) ↑(i + 1), g x ≤ f i)
    (hg : IntegrableOn g (Ico a b)) :
    intervalIntegral g a b volume
      ((intervalIntegrable_iff_integrableOn_Ico_of_le (Nat.cast_le.mpr hab)).mpr hg
        ).intervalIntegralExists ≤
        ∑ i ∈ Finset.Ico a b, f i :=
  unit_upper_bound (p := fun i ↦ (i : ℝ)) (fun _ _ h ↦ Nat.cast_le.mpr h)
    (by simp) hab ((intervalIntegrable_iff_integrableOn_Ico_of_le (Nat.cast_le.mpr hab)).mpr hg)
    (fun i hi x hx ↦ h i hi x (Ioo_subset_Ico_self hx))

theorem AntitoneOn.integral_le_sum_of_integrableOn (hf : AntitoneOn f (Ico x₀ (x₀ + a)))
    (hfi : IntegrableOn f (Icc x₀ (x₀ + a))) :
    intervalIntegral f x₀ (x₀ + a) volume
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by simp)).mpr hfi).intervalIntegralExists ≤
      ∑ i ∈ Finset.range a, f (x₀ + i) := by
  have hi : IntervalIntegrable f volume x₀ (x₀ + a) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by simp)]
    exact hfi
  let p := fun i : ℕ ↦ x₀ + i
  have hp : Monotone p := fun _ _ h ↦ add_le_add_right (Nat.cast_le.mpr h) _
  have hii : IntervalIntegrable f volume (p 0) (p a) := by simpa [p]
  have h := unit_upper_bound (u := fun i ↦ f (p i)) hp
    (by simp [p]) (Nat.zero_le a) hii (by
      intro i hi x hx
      have h1 := hp (Nat.zero_le i)
      have h2 := hp (show i + 1 ≤ a from hi.2)
      have h3 := hp i.le_succ
      rw [show x₀ = p 0 by simp [p], show p 0 + a = p a by simp [p]] at hf
      apply hf <;> grind)
  simpa only [p, Nat.Ico_zero_eq_range, Nat.cast_zero, add_zero] using! h

theorem AntitoneOn.integral_le_sum (hf : AntitoneOn f (Icc x₀ (x₀ + a))) :
    intervalIntegral f x₀ (x₀ + a) volume
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by simp)).mpr
        (hf.integrableOn_isCompact isCompact_Icc)).intervalIntegralExists ≤
      ∑ i ∈ Finset.range a, f (x₀ + i) :=
  (hf.mono Ico_subset_Icc_self).integral_le_sum_of_integrableOn
    (hf.integrableOn_isCompact isCompact_Icc)

theorem AntitoneOn.integral_le_sum_Ico (hab : a ≤ b) (hf : AntitoneOn f (Icc a b)) :
    intervalIntegral f a b volume
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (Nat.cast_le.mpr hab)).mpr
        (hf.integrableOn_isCompact isCompact_Icc)).intervalIntegralExists ≤
        ∑ i ∈ Finset.Ico a b, f i := by
  have hi : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (Nat.cast_le.mpr hab)).mpr
    (hf.integrableOn_isCompact isCompact_Icc)
  refine unit_upper_bound (p := fun i ↦ (i : ℝ))
    (fun _ _ h ↦ Nat.cast_le.mpr h) (by simp) hab hi ?_
  intro i hii x hx
  have h1 := Nat.cast_le (α := ℝ) |>.mpr hii.1
  have h2 := Nat.cast_le (α := ℝ) |>.mpr (show i + 1 ≤ b from hii.2)
  apply hf <;> grind

theorem AntitoneOn.sum_le_integral_of_integrableOn (hf : AntitoneOn f (Ioc x₀ (x₀ + a)))
    (hfi : IntegrableOn f (Icc x₀ (x₀ + a))) :
    ∑ i ∈ Finset.range a, f (x₀ + ↑(i + 1)) ≤
      intervalIntegral f x₀ (x₀ + a) volume
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by simp)).mpr hfi
        ).intervalIntegralExists := by
  have hi : IntervalIntegrable f volume x₀ (x₀ + a) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by simp)]
    exact hfi
  let p := fun i : ℕ ↦ x₀ + i
  have hp : Monotone p := fun _ _ h ↦ add_le_add_right (Nat.cast_le.mpr h) _
  have hii : IntervalIntegrable f volume (p 0) (p a) := by simpa [p]
  have h := unit_lower_bound (u := fun i ↦ f (p (i + 1))) hp
    (by simp [p]) (Nat.zero_le a) hii (by
      intro i hi x hx
      have h1 := hp (Nat.zero_le i)
      have h2 := hp (show i + 1 ≤ a from hi.2)
      have h3 := hp i.le_succ
      rw [show x₀ = p 0 by simp [p], show p 0 + a = p a by simp [p]] at hf
      apply hf <;> grind)
  simpa only [p, Nat.Ico_zero_eq_range, Nat.cast_zero, add_zero] using! h

theorem AntitoneOn.sum_le_integral (hf : AntitoneOn f (Icc x₀ (x₀ + a))) :
    ∑ i ∈ Finset.range a, f (x₀ + ↑(i + 1)) ≤
      intervalIntegral f x₀ (x₀ + a) volume
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by simp)).mpr
        (hf.integrableOn_isCompact isCompact_Icc)).intervalIntegralExists :=
  (hf.mono Ioc_subset_Icc_self).sum_le_integral_of_integrableOn
    (hf.integrableOn_isCompact isCompact_Icc)

theorem AntitoneOn.sum_le_integral_Ico (hab : a ≤ b) (hf : AntitoneOn f (Icc a b)) :
    ∑ i ∈ Finset.Ico a b, f ↑(i + 1) ≤
      intervalIntegral f a b volume
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (Nat.cast_le.mpr hab)).mpr
        (hf.integrableOn_isCompact isCompact_Icc)).intervalIntegralExists := by
  have hi : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (Nat.cast_le.mpr hab)).mpr
    (hf.integrableOn_isCompact isCompact_Icc)
  refine unit_lower_bound (p := fun i ↦ (i : ℝ))
    (fun _ _ h ↦ Nat.cast_le.mpr h) (by simp) hab hi ?_
  intro i hii x hx
  have h1 := Nat.cast_le (α := ℝ) |>.mpr hii.1
  have h2 := Nat.cast_le (α := ℝ) |>.mpr (show i + 1 ≤ b from hii.2)
  apply hf <;> grind

theorem MonotoneOn.sum_le_integral_of_integrableOn (hf : MonotoneOn f (Ico x₀ (x₀ + a)))
    (hfi : IntegrableOn f (Icc x₀ (x₀ + a))) :
    ∑ i ∈ Finset.range a, f (x₀ + i) ≤
      intervalIntegral f x₀ (x₀ + a) volume
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by simp)).mpr hfi
        ).intervalIntegralExists := by
  have hi : IntervalIntegrable f volume x₀ (x₀ + a) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by simp)]
    exact hfi
  let p := fun i : ℕ ↦ x₀ + i
  have hp : Monotone p := fun _ _ h ↦ add_le_add_right (Nat.cast_le.mpr h) _
  have hii : IntervalIntegrable f volume (p 0) (p a) := by simpa [p]
  have h := unit_lower_bound (u := fun i ↦ f (p i)) hp
    (by simp [p]) (Nat.zero_le a) hii (by
      intro i hi x hx
      have h1 := hp (Nat.zero_le i)
      have h2 := hp (show i + 1 ≤ a from hi.2)
      have h3 := hp i.le_succ
      rw [show x₀ = p 0 by simp [p], show p 0 + a = p a by simp [p]] at hf
      apply hf <;> grind)
  simpa only [p, Nat.Ico_zero_eq_range, Nat.cast_zero, add_zero] using! h

theorem MonotoneOn.sum_le_integral (hf : MonotoneOn f (Icc x₀ (x₀ + a))) :
    ∑ i ∈ Finset.range a, f (x₀ + i) ≤
      intervalIntegral f x₀ (x₀ + a) volume
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by simp)).mpr
        (hf.integrableOn_isCompact isCompact_Icc)).intervalIntegralExists :=
  (hf.mono Ico_subset_Icc_self).sum_le_integral_of_integrableOn
    (hf.integrableOn_isCompact isCompact_Icc)

theorem MonotoneOn.sum_le_integral_Ico (hab : a ≤ b) (hf : MonotoneOn f (Icc a b)) :
    ∑ i ∈ Finset.Ico a b, f i ≤
      intervalIntegral f a b volume
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (Nat.cast_le.mpr hab)).mpr
        (hf.integrableOn_isCompact isCompact_Icc)).intervalIntegralExists := by
  have hi : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (Nat.cast_le.mpr hab)).mpr
    (hf.integrableOn_isCompact isCompact_Icc)
  refine unit_lower_bound (p := fun i ↦ (i : ℝ))
    (fun _ _ h ↦ Nat.cast_le.mpr h) (by simp) hab hi ?_
  intro i hii x hx
  have h1 := Nat.cast_le (α := ℝ) |>.mpr hii.1
  have h2 := Nat.cast_le (α := ℝ) |>.mpr (show i + 1 ≤ b from hii.2)
  apply hf <;> grind

theorem MonotoneOn.integral_le_sum_of_integrableOn (hf : MonotoneOn f (Ioc x₀ (x₀ + a)))
    (hfi : IntegrableOn f (Icc x₀ (x₀ + a))) :
    intervalIntegral f x₀ (x₀ + a) volume
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by simp)).mpr hfi).intervalIntegralExists ≤
      ∑ i ∈ Finset.range a, f (x₀ + ↑(i + 1)) := by
  have hi : IntervalIntegrable f volume x₀ (x₀ + a) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by simp)]
    exact hfi
  let p := fun i : ℕ ↦ x₀ + i
  have hp : Monotone p := fun _ _ h ↦ add_le_add_right (Nat.cast_le.mpr h) _
  have hii : IntervalIntegrable f volume (p 0) (p a) := by simpa [p]
  have h := unit_upper_bound (u := fun i ↦ f (p (i + 1))) hp
    (by simp [p]) (Nat.zero_le a) hii (by
      intro i hi x hx
      have h1 := hp (Nat.zero_le i)
      have h2 := hp (show i + 1 ≤ a from hi.2)
      have h3 := hp i.le_succ
      rw [show x₀ = p 0 by simp [p], show p 0 + a = p a by simp [p]] at hf
      apply hf <;> grind)
  simpa only [p, Nat.Ico_zero_eq_range, Nat.cast_zero, add_zero] using! h

theorem MonotoneOn.integral_le_sum (hf : MonotoneOn f (Icc x₀ (x₀ + a))) :
    intervalIntegral f x₀ (x₀ + a) volume
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by simp)).mpr
        (hf.integrableOn_isCompact isCompact_Icc)).intervalIntegralExists ≤
      ∑ i ∈ Finset.range a, f (x₀ + ↑(i + 1)) :=
  (hf.mono Ioc_subset_Icc_self).integral_le_sum_of_integrableOn
    (hf.integrableOn_isCompact isCompact_Icc)

theorem MonotoneOn.integral_le_sum_Ico (hab : a ≤ b) (hf : MonotoneOn f (Icc a b)) :
    intervalIntegral f a b volume
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (Nat.cast_le.mpr hab)).mpr
        (hf.integrableOn_isCompact isCompact_Icc)).intervalIntegralExists ≤
        ∑ i ∈ Finset.Ico a b, f ↑(i + 1) := by
  have hi : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (Nat.cast_le.mpr hab)).mpr
    (hf.integrableOn_isCompact isCompact_Icc)
  refine unit_upper_bound (p := fun i ↦ (i : ℝ))
    (fun _ _ h ↦ Nat.cast_le.mpr h) (by simp) hab hi ?_
  intro i hii x hx
  have h1 := Nat.cast_le (α := ℝ) |>.mpr hii.1
  have h2 := Nat.cast_le (α := ℝ) |>.mpr (show i + 1 ≤ b from hii.2)
  apply hf <;> grind

theorem integrableOn_monotone_mul_antitone_shift
    (hf : MonotoneOn f (Icc a b))
    (hg : AntitoneOn g (Icc ((a : ℝ) - 1) ((b : ℝ) - 1))) :
    IntegrableOn (fun x ↦ f x * g (x - 1)) (Ico a b) volume := by
  apply Integrable.mono_measure _ (volume.restrict_mono_set Ico_subset_Icc_self)
  apply (hf.integrableOn_isCompact isCompact_Icc).mul_of_top_left
  apply AntitoneOn.memLp_isCompact isCompact_Icc
  intro _ _ _ _ _
  apply hg <;> grind

lemma sum_mul_Ico_le_integral_of_monotone_antitone
    (hab : a ≤ b) (hf : MonotoneOn f (Icc a b))
    (hg : AntitoneOn g (Icc ((a : ℝ) - 1) ((b : ℝ) - 1)))
    (fpos : 0 ≤ f a) (gpos : 0 ≤ g ((b : _root_.Real) - 1)) :
    ∑ i ∈ .Ico a b, f i * g i ≤ intervalIntegral (fun x ↦ f x * g (x - 1)) a b volume
      ((intervalIntegrable_iff_integrableOn_Ico_of_le (Nat.cast_le.mpr hab)).mpr
        (integrableOn_monotone_mul_antitone_shift hf hg)).intervalIntegralExists := by
  apply sum_Ico_le_integral_of_le (f := fun x ↦ f x * g x) hab
  · intro i hi x hx
    simp only [Nat.cast_add, Nat.cast_one, mem_Ico, ← Nat.add_one_le_iff] at hx hi
    rify at hi
    gcongr
    · grw [gpos]; apply hg <;> grind
    · grw [fpos]; apply hf <;> grind
    · apply hf <;> grind
    · apply hg <;> grind
  · exact integrableOn_monotone_mul_antitone_shift hf hg

theorem integrableOn_antitone_mul_monotone_shift
    (hf : AntitoneOn f (Icc a b))
    (hg : MonotoneOn g (Icc ((a : ℝ) - 1) ((b : ℝ) - 1))) :
    IntegrableOn (fun x ↦ f x * g (x - 1)) (Ico a b) volume := by
  apply Integrable.mono_measure _ (volume.restrict_mono_set Ico_subset_Icc_self)
  apply (hf.integrableOn_isCompact isCompact_Icc).mul_of_top_left
  apply MonotoneOn.memLp_isCompact isCompact_Icc
  intro _ _ _ _ _
  apply hg <;> grind

lemma integral_le_sum_mul_Ico_of_antitone_monotone
    (hab : a ≤ b) (hf : AntitoneOn f (Icc a b))
    (hg : MonotoneOn g (Icc ((a : ℝ) - 1) ((b : ℝ) - 1)))
    (fpos : 0 ≤ f b) (gpos : 0 ≤ g ((a : _root_.Real) - 1)) :
    intervalIntegral (fun x ↦ f x * g (x - 1)) a b volume
      ((intervalIntegrable_iff_integrableOn_Ico_of_le (Nat.cast_le.mpr hab)).mpr
        (integrableOn_antitone_mul_monotone_shift hf hg)).intervalIntegralExists ≤
      ∑ i ∈ .Ico a b, f i * g i := by
  apply integral_le_sum_Ico_of_le (f := fun x ↦ f x * g x) hab
  · intro i hi x hx
    simp only [Nat.cast_add, Nat.cast_one, mem_Ico, ← Nat.add_one_le_iff] at hx hi
    rify at hi
    gcongr
    · grw [gpos]; apply hg <;> grind
    · grw [fpos]; apply hf <;> grind
    · apply hf <;> grind
    · apply hg <;> grind
  · exact integrableOn_antitone_mul_monotone_shift hf hg


/-! ## Comparison of infinite sums and integrals -/

/-- The partial sums of a nonnegative antitone function are bounded
by the integral over `(a, ∞)`. -/
lemma AntitoneOn.sum_Ico_le_integral {a b : ℕ} (anti : AntitoneOn f (Icc a b))
    (integrable : IntegrableOn f (Ioi a)) (nonneg : ∀ t ∈ Ioi (a : ℝ), 0 ≤ f t) :
    ∑ n ∈ .Ico a b, f ↑(n + 1) ≤
      integral (volume.restrict (Ioi (a : ℝ))) f integrable.bochnerIntegralExists := by
  by_cases! hab : b < a
  · rw [Finset.Ico_eq_empty_of_le hab.le, Finset.sum_empty]
    exact setIntegral_nonneg measurableSet_Ioi nonneg integrable
  have hi : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_le.mpr hab)).mpr
      (integrable.mono_set Ioc_subset_Ioi_self)
  refine (anti.sum_le_integral_Ico hab).trans ?_
  rw [integral_of_le (Nat.cast_le.mpr hab) hi.intervalIntegralExists]
  exact setIntegral_mono_set integrable.bochnerIntegralExists
    (ae_restrict_of_forall_mem measurableSet_Ioi nonneg)
    Ioc_subset_Ioi_self.eventuallySubset
    (integrable.mono_set Ioc_subset_Ioi_self).bochnerIntegralExists

/-- The partial sums of a nonnegative function are bounded by the integral over `(0, ∞)`. -/
lemma AntitoneOn.sum_range_le_integral {N : ℕ} (anti : AntitoneOn f (Icc 0 (N : ℝ)))
    (integrable : IntegrableOn f (Ioi 0)) (nonneg : ∀ t ∈ Ioi 0, 0 ≤ f t) :
    ∑ n ∈ Finset.range N, f ((n + 1 : ℕ)) ≤
      integral (volume.restrict (Ioi 0)) f integrable.bochnerIntegralExists := by
  rw [Finset.range_eq_Ico]
  exact_mod_cast AntitoneOn.sum_Ico_le_integral (a := 0) (mod_cast anti)
    (mod_cast integrable) (mod_cast nonneg)

/-- **Integral test**: A function which is nonnegative, integrable and antitone
for sufficiently large `n` is summable. -/
theorem AntitoneOn.summable_of_integrableOn_Ioi {N : ℕ} (anti : AntitoneOn f (Ici (N : ℝ)))
    (integrable : IntegrableOn f (Ioi (N : ℝ))) (nonneg : ∀ t ∈ Ioi (N : ℝ), 0 ≤ f t) :
    Summable (fun (n : ℕ) ↦ f n) := by
  rw [← summable_nat_add_iff (N + 1)]
  refine summable_of_sum_range_le
    (c := integral (volume.restrict (Ioi (N : ℝ))) f integrable.bochnerIntegralExists)
    (by grind) fun M ↦ ?_
  calc
    _ = ∑ n ∈ Finset.Ico N (N + M), f (n + 1 : ℕ) := by rw [Finset.sum_Ico_eq_sum_range]; grind
    _ ≤ _ := (anti.mono Icc_subset_Ici_self).sum_Ico_le_integral integrable nonneg

/-- **Integral test**: a nonnegative antitone function is summable if it is integrable. -/
theorem AntitoneOn.summable_of_integrableOn_Ioi_zero (anti : AntitoneOn f (Ici 0))
    (integrable : IntegrableOn f (Ioi 0)) (nonneg : ∀ t ∈ Ioi 0, 0 ≤ f t) :
    Summable (fun (n : ℕ) ↦ f n) :=
  summable_of_integrableOn_Ioi (N := 0) (mod_cast anti) (mod_cast integrable) (mod_cast nonneg)

open Filter Finset in
theorem AntitoneOn.tsum_comp_add_le_integral (N : ℕ) (anti : AntitoneOn f (Ici (N : ℝ)))
    (integrable : IntegrableOn f (Ioi (N : ℝ))) (nonneg : ∀ t ∈ Ioi (N : ℝ), 0 ≤ f t) :
    have h : Summable (fun n : ℕ ↦ f (n + N + 1 : ℕ)) := by
      simpa only [Nat.add_assoc] using (summable_nat_add_iff (N + 1)).mpr
        (anti.summable_of_integrableOn_Ioi integrable nonneg)
    ∑' (n : ℕ),  f (n + N + 1 : ℕ) ≤
      integral (volume.restrict (Ioi (N : ℝ))) f integrable.bochnerIntegralExists := by
  intro h
  refine h.tsum_le_of_sum_le fun s ↦ ?_
  obtain ⟨t, ht⟩ := tendsto_finset_range.eventually (Ici_mem_atTop s) |>.exists
  calc
    ∑ i ∈ s, f ↑(i + N + 1) ≤ ∑ i ∈ range t, f ↑(i + N + 1) :=
      sum_le_sum_of_subset_of_nonneg ht <| by grind
    _ = ∑ i ∈ Ico N (N + t), f ↑(i + 1) := by rw [Finset.sum_Ico_eq_sum_range]; grind
    _ ≤ _ :=
      (anti.mono <| by grind).sum_Ico_le_integral integrable nonneg

/-- **Integral test**: bounds the sum from 1 by an integral. -/
theorem AntitoneOn.tsum_add_one_le_integral (anti : AntitoneOn f (Ici 0))
    (integrable : IntegrableOn f (Ioi 0)) (nonneg : ∀ t ∈ Ioi 0, 0 ≤ f t) :
    have := (summable_nat_add_iff 1).mpr (anti.summable_of_integrableOn_Ioi_zero integrable nonneg)
    ∑' (n : ℕ),  f (n + 1 : ℕ) ≤
      integral (volume.restrict (Ioi 0)) f integrable.bochnerIntegralExists := by
  exact_mod_cast AntitoneOn.tsum_comp_add_le_integral 0 (mod_cast anti) (mod_cast integrable)
    (mod_cast nonneg)

/-- **Integral test**: bounds the sum of a nonnegative antitone function by an integral. -/
theorem AntitoneOn.tsum_le_integral (anti : AntitoneOn f (Ici 0))
    (integrable : IntegrableOn f (Ioi 0)) (nonneg : ∀ t ∈ Ioi 0, 0 ≤ f t) :
    have := anti.summable_of_integrableOn_Ioi_zero integrable nonneg
    ∑' (n : ℕ),  f n ≤ f 0 +
      integral (volume.restrict (Ioi 0)) f integrable.bochnerIntegralExists := by
  grind [(anti.summable_of_integrableOn_Ioi_zero integrable nonneg).tsum_eq_zero_add,
    anti.tsum_add_one_le_integral integrable nonneg]

/-- Bounds the difference between a sum and its partial sums by an integral. -/
theorem AntitoneOn.abs_tsum_sub_sum_range_le_integral {N : ℕ} (hN : 1 ≤ N)
    (anti : AntitoneOn f (Ici ((N : _root_.Real) - 1 : ℝ)))
    (integrable : IntegrableOn f (Ioi ((N : ℝ) - 1 : ℝ)))
    (nonneg : ∀ t ∈ Ioi ((N : ℝ) - 1 : ℝ), 0 ≤ f t) :
    have h : Summable (fun n : ℕ ↦ f n) := by
      apply AntitoneOn.summable_of_integrableOn_Ioi (N := N ∸ 1)
      all_goals rwa [Nat.cast_monus hN, Nat.cast_one]
    |(∑' (n : ℕ), f n) - ∑ n ∈ Finset.range N, f n| ≤
      integral (volume.restrict (Ioi ((N : ℝ) - 1))) f integrable.bochnerIntegralExists := by
  intro h
  rw [← h.sum_add_tsum_nat_add N, add_sub_cancel_left,
    abs_of_nonneg (tsum_nonneg <| by grind)]
  convert! AntitoneOn.tsum_comp_add_le_integral (N ∸ 1) (mod_cast anti) (mod_cast integrable)
      (mod_cast nonneg) using 1
  · congr; ext; congr 2; grind
  · norm_cast

private theorem integral_le_sum_shift (N M : ℕ) (anti : AntitoneOn f (Ici (N : ℝ))) :
    intervalIntegral f N (N + (M : ℝ)) volume
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (by simp)).mpr
        ((anti.mono Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)
        ).intervalIntegralExists ≤ ∑ n ∈ Finset.range M, f (n + N : ℕ) := by
  simpa only [Nat.cast_add, add_comm (N : ℝ) (_ : ℝ)] using!
    AntitoneOn.integral_le_sum (a := M) (x₀ := N) (anti.mono Icc_subset_Ici_self)

open Filter in
/-- A nonnegative antitone function with summable values is integrable. -/
theorem AntitoneOn.integrableOn_Ioi_of_summable_comp_add {N : ℕ} (anti : AntitoneOn f (Ici (N : ℝ)))
    (summable : Summable (fun n ↦ f (n + N : ℕ))) (nonneg : ∀ t ∈ Ioi (N : ℝ), 0 ≤ f t) :
    IntegrableOn f (Ioi (N : ℝ)) := by
  have hlim : Tendsto (fun M : ℕ ↦ (N : ℝ) + M) atTop atTop :=
    tendsto_atTop_add_const_left atTop (N : ℝ) tendsto_natCast_atTop_atTop
  have hi (M : ℕ) : IntervalIntegrable f volume (N : ℝ) (N + (M : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by simp)).mpr
      ((anti.mono Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (∑' n : ℕ, f (n + N : ℕ))
    _ (fun n ↦ (hi n).1) hlim ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  refine ⟨_, (hi M).hasIntervalIntegral.congr_ae ?_, (integral_le_sum_shift N M anti).trans ?_⟩
  · rw [uIoc_of_le (by simp)]
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
      (Real.norm_of_nonneg (nonneg t ht.1)).symm
  · exact summable.sum_le_tsum _ (by grind [Nat.cast_pos])

/-- A nonnegative antitone function with summable values is integrable. -/
theorem AntitoneOn.integrableOn_Ioi_zero_of_summable (anti : AntitoneOn f (Ici 0))
    (summable : Summable (fun (n : ℕ) ↦ f n)) (nonneg : ∀ t ∈ Ioi 0, 0 ≤ f t) :
    IntegrableOn f (Ioi 0) :=
  mod_cast AntitoneOn.integrableOn_Ioi_of_summable_comp_add (N := 0) (mod_cast anti) summable
    (mod_cast nonneg)

open Filter in
/-- The sum of a nonnegative, antitone function is bounded below by its integral. -/
theorem AntitoneOn.integral_le_tsum_comp_add (N : ℕ) (anti : AntitoneOn f (Ici (N : ℝ)))
    (summable : Summable (fun (n : ℕ) ↦ f n)) (nonneg : ∀ t ∈ Ioi (N : ℝ), 0 ≤ f t) :
    have := (summable_nat_add_iff N).mpr summable
    integral (volume.restrict (Ioi (N : ℝ))) f
      (anti.integrableOn_Ioi_of_summable_comp_add this nonneg).bochnerIntegralExists ≤
      ∑' n : ℕ, f (n + N : ℕ) := by
  intro hs
  have hlim : Tendsto (fun M : ℕ ↦ (N : ℝ) + M) atTop atTop :=
    tendsto_atTop_add_const_left atTop (N : ℝ) tendsto_natCast_atTop_atTop
  have hi (M : ℕ) : IntervalIntegrable f volume (N : ℝ) (N + (M : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by simp)).mpr
      ((anti.mono Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)
  have integrable := anti.integrableOn_Ioi_of_summable_comp_add hs nonneg
  refine le_of_tendsto_of_tendsto (intervalIntegral_tendsto_integral_Ioi N
    (hasBochnerIntegral_integral integrable.bochnerIntegralExists) hlim
    (.of_forall fun M ↦ (hi M).hasIntervalIntegral)) hs.tendsto_sum_tsum_nat ?_
  exact .of_forall fun M ↦ integral_le_sum_shift N M anti

/-- The sum of a nonnegative, antitone function is bounded below by its integral. -/
theorem AntitoneOn.integral_le_tsum (anti : AntitoneOn f (Ici 0))
    (summable : Summable (fun (n : ℕ) ↦ f n)) (nonneg : ∀ t ∈ Ioi 0, 0 ≤ f t) :
    integral (volume.restrict (Ioi 0)) f
      (anti.integrableOn_Ioi_zero_of_summable summable nonneg).bochnerIntegralExists ≤
      ∑' n : ℕ, f n :=
  mod_cast AntitoneOn.integral_le_tsum_comp_add 0 (mod_cast anti) summable (mod_cast nonneg)
