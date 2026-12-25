/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# A conditional sum is not an unconditional sum

The alternating harmonic series has a unique limit in natural order. It cannot be
evaluated on the unconditional filter, even in the presence of the ordered witness.
-/

open Filter SummationFilter
open scoped Topology

noncomputable section

private def alternating (n : ℕ) : ℝ := (-1) ^ n * (1 / ((n : ℝ) + 1))

private theorem ordered : Summable alternating (conditional ℕ) := by
  have h : Antitone (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) := by
    intro m n hmn
    dsimp
    gcongr
  obtain ⟨a, ha⟩ := h.tendsto_alternating_series_of_tendsto_zero
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨a, ?_⟩
  rwa [HasSum, conditional_filter_eq_map_range, tendsto_map'_iff]

example :
    have := ordered
    HasSum alternating (∑'[conditional ℕ] n, alternating n) (conditional ℕ) :=
  ordered.hasSum

example : ¬Summable alternating := by
  intro h
  have hn : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ (1 : ℝ)) := by
    simpa [alternating, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos,
      show ∀ n : ℕ, 0 < (n : ℝ) + 1 from fun _ ↦ by positivity] using h.norm
  exact (lt_irrefl (1 : ℝ)) (Real.summable_one_div_nat_add_one_rpow.mp hn)

/--
error: could not prove existence and uniqueness for this summation filter
h : Summable alternating (conditional ℕ)
⊢ HasUniqueSum fun n => alternating n
-/
#guard_msgs in
example (h : Summable alternating (conditional ℕ)) : ℝ := ∑' n, alternating n

open scoped ENNReal NNReal

-- Every term is finite. Conversion of the total still requires a distinct witness.
example : (∑' _ : ℕ, (1 : ℝ≥0∞)) = ∞ ∧ ¬Summable (fun _ : ℕ ↦ (1 : ℝ≥0)) := by
  have h : (∑' _ : ℕ, (1 : ℝ≥0∞)) = ∞ := ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  refine ⟨h, fun hs ↦ (ENNReal.tsum_coe_ne_top_iff_summable.mpr hs) ?_⟩
  simp [h]

example {ι : Type*} (f : ι → ℝ≥0∞) (h : ∑' i, f i ≠ ∞) :
    (∑' i, f i).toReal = tsum _ _ (ENNReal.summable_toReal h).hasUniqueSum :=
  ENNReal.tsum_toReal_eq h

-- An arbitrary filter need not give a limit even for nonnegative extended sums.
private def samples : SummationFilter Unit :=
  ⟨principal ({∅, {()}} : Set (Finset Unit))⟩

example : ¬Summable (fun _ : Unit ↦ (1 : ℝ≥0∞)) samples := by
  rintro ⟨a, ha⟩
  have eq (s : Finset Unit) (hs : s ∈ ({∅, {()}} : Set (Finset Unit))) :
      (∑ _i ∈ s, (1 : ℝ≥0∞)) = a := by
    have h : Tendsto (fun t : Finset Unit ↦ ∑ _i ∈ t, (1 : ℝ≥0∞)) (pure s) (𝓝 a) :=
      ha.mono_left (le_principal_iff.mpr hs)
    exact tendsto_nhds_unique (tendsto_pure_nhds _ _) h
  have he := (eq ∅ (by simp)).trans (eq {()} (by simp)).symm
  simp at he
