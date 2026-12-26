/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Convergence

/-!
# Primitives on a closed interval

Continuity on an interval uses the integral identities there. Values away from the
interval play no role in the statement or proof.
-/

public section

open MeasureTheory Set Filter
open scoped Topology Interval

namespace intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : ℝ} {f P : ℝ → E}

/-- A primitive represented by integrals from a fixed endpoint is continuous on the
interval, including when the target is incomplete. -/
theorem continuousOn_of_hasIntervalIntegral {c : ℝ} (hf : IntegrableOn f (Icc a b) volume)
    (h : ∀ x ∈ Icc a b, HasIntervalIntegral f (P x) volume c x) :
    ContinuousOn P (Icc a b) := by
  intro x hx
  let V (y : ℝ) := if x ≤ y then P y - P x else -(P y - P x)
  have hu : Tendsto (fun y ↦ volume (Ι x y)) (𝓝[Icc a b] x) (𝓝 0) := by
    simp only [Real.volume_uIoc]
    have hd : Tendsto (fun y ↦ y - x) (𝓝[Icc a b] x) (𝓝 0) := by
      simpa only [sub_self] using (show Tendsto (fun y ↦ y) (𝓝[Icc a b] x)
        (𝓝 x) from nhdsWithin_le_nhds).sub_const x
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp hd.abs
  have ht : Tendsto V (𝓝[Icc a b] x) (𝓝 0) := by
    refine hf.hasFiniteIntegral.tendsto_of_hasBochnerIntegral (s := fun y ↦ Ι x y) ?_ ?_
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
        (fun _ ↦ zero_le) (fun _ ↦ Measure.restrict_le_self _)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      rw [Measure.restrict_restrict_of_subset
        (show Ι x y ⊆ Icc a b from uIoc_subset_uIcc.trans (uIcc_subset_Icc hx hy))]
      exact (h y hy).right_of_trans (h x hx)
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hn : ∀ y, ‖P y - P x‖ = ‖V y‖ := by
    intro y
    unfold V
    split <;> simp only [norm_neg]
  simpa only [hn, norm_zero] using ht.norm

/-- Integral values on an interval can be used simultaneously in a local argument. -/
theorem exists_continuousOn_primitive [CompleteSpace E]
    (hf : IntegrableOn f (Icc a b) volume) (c : ℝ) (hc : c ∈ Icc a b) :
    ∃ P : ℝ → E, ContinuousOn P (Icc a b) ∧
      ∀ x ∈ Icc a b, HasIntervalIntegral f (P x) volume c x := by
  have h (x : ℝ) (hx : x ∈ Icc a b) : ∃ v, HasIntervalIntegral f v volume c x := by
    have hsub : Ι c x ⊆ Icc a b := uIoc_subset_uIcc.trans (uIcc_subset_Icc hc hx)
    exact (intervalIntegrable_iff.mpr (hf.mono_set hsub)).intervalIntegralExists
  choose! P hP using h
  exact ⟨P, continuousOn_of_hasIntervalIntegral hf hP, hP⟩

end intervalIntegral
