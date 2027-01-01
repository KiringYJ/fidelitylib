/-
Copyright (c) 2027 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.Probability.Kernel.RadonNikodym

/-!
# Finite references for s-finite kernels

An s-finite kernel admits a uniformly finite reference with exactly the same null sets at
each parameter. When the parameter is countable or the target is countably generated, a
dominating finite kernel also supplies a jointly measurable density. The density may be infinite.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α β : Type*} [SigmaAlgebra α] [SigmaAlgebra β]

/-- Reweight the finite summands by strictly positive constants chosen using their uniform
bounds. This preserves the null sets of each row and gives one bound for all rows. -/
theorem exists_finite_reference (κ : Kernel α β) [IsSFiniteKernel κ] :
    ∃ ν : Kernel α β, IsFiniteKernel ν ∧ ∀ a, κ a ≪ ν a ∧ ν a ≪ κ a := by
  obtain ⟨c, hc₀, hc⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable ENNReal.top_ne_zero
    (fun n ↦ (seq κ n).bound) fun n ↦ (seq κ n).bound_ne_top
  let ν : Kernel α β := {
    toFun a := Measure.sum fun n ↦ c n • seq κ n a
    measurable' := by
      refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
      simp_rw [Measure.sum_apply _ hs, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
      exact Measurable.tsum fun n ↦ measurable_const.mul ((seq κ n).measurable_coe hs) }
  have hnull (a : α) {s : Set β} : ν a s = 0 ↔ κ a s = 0 := by
    conv_rhs => rw [← measure_sum_seq κ a]
    simp [ν, (hc₀ _).ne']
  refine ⟨ν, ⟨⟨_, hc, fun a ↦ ?_⟩⟩, fun a ↦ ⟨fun _ ↦ (hnull a).1, fun _ ↦ (hnull a).2⟩⟩
  change Measure.sum (fun n ↦ c n • seq κ n a) Set.univ ≤ _
  rw [Measure.sum_apply _ .univ]
  refine ENNReal.tsum_le_tsum fun n ↦ ?_
  rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_comm]
  exact mul_le_mul_left ((seq κ n).measure_le_bound a Set.univ) _

/-- Summing the jointly measurable densities of the finite summands represents the original
kernel on every row. The reference need only dominate the original kernel, not conversely. -/
theorem exists_density_of_isSFiniteKernel (κ ν : Kernel α β) [IsSFiniteKernel κ]
    [IsFiniteKernel ν] [SigmaAlgebra.CountableOrCountablyGenerated α β] (h : ∀ a, κ a ≪ ν a) :
    ∃ g : α → β → ℝ≥0∞, Measurable (Function.uncurry g) ∧ ∀ a, (ν a).withDensity (g a) = κ a := by
  have hac (a : α) (n : ℕ) : seq κ n a ≪ ν a := by
    refine (Measure.absolutelyContinuous_of_le ?_).trans (h a)
    rw [← measure_sum_seq κ a]
    exact Measure.le_sum (fun m ↦ seq κ m a) n
  choose f hf using fun n ↦ exists_isRNDeriv (seq κ n) ν
  refine ⟨fun a b ↦ ∑' n, f n a b, Measurable.tsum fun n ↦ (hf n).measurable, fun a ↦ ?_⟩
  ext s hs
  rw [MeasureTheory.withDensity_apply _ hs, lintegral_tsum
    (fun n ↦ ((hf n).row a).measurable.aemeasurable)]
  conv_rhs => rw [← measure_sum_seq κ a, Measure.sum_apply _ hs]
  exact tsum_congr fun n ↦ ((hf n).row a).setLIntegral_eq_of_measurable (hac a n) hs

variable {Ω : Type*} [SigmaAlgebra Ω]

/-- Weight a joint kernel by the reciprocal of one plus its marginal density. Where this weight
vanishes, use the finite reference joint instead. Each term has mass at most the uniform bound
of the reference, including on rows with infinite original mass. -/
lemma exists_finite_weighted_joint (κ L : Kernel α (β × Ω)) [IsSFiniteKernel κ] [IsFiniteKernel L]
    {g : α → β → ℝ≥0∞} (hg : Measurable (Function.uncurry g))
    (hd : ∀ a, (L a).fst.withDensity (g a) = (κ a).fst) :
    ∃ J : Kernel α (β × Ω), IsFiniteKernel J ∧ ∀ a,
      J a = (κ a).withDensity (fun p ↦ (1 + g a p.1)⁻¹) +
        (L a).restrict (Prod.fst ⁻¹' {b | g a b = ∞}) := by
  let w (a : α) (b : β) := (1 + g a b)⁻¹
  let T (a : α) : Set (β × Ω) := Prod.fst ⁻¹' {b | g a b = ∞}
  have hg' (a : α) : Measurable (g a) := hg.comp measurable_prodMk_left
  have hT (a : α) : MeasurableSet (T a) :=
    measurable_fst (measurableSet_eq_fun (hg' a) measurable_const)
  have hprod : Measurable fun p : α × β × Ω ↦ g p.1 p.2.1 :=
    hg.comp (measurable_fst.prodMk measurable_snd.fst)
  have hw : Measurable (Function.uncurry fun a (p : β × Ω) ↦ w a p.1) :=
    (measurable_const.add hprod).inv
  have hi : Measurable (Function.uncurry fun a ↦ (T a).indicator (1 : β × Ω → ℝ≥0∞)) := by
    change Measurable ({p : α × β × Ω | g p.1 p.2.1 = ∞}.indicator (1 : α × β × Ω → ℝ≥0∞))
    exact measurable_const.indicator (measurableSet_eq_fun hprod measurable_const)
  let J := κ.withDensity (fun a p ↦ w a p.1) (measurable_withDensity hw) +
    L.withDensity (fun a ↦ (T a).indicator 1) (measurable_withDensity hi)
  have hJ (a : α) : J a = (κ a).withDensity (fun p ↦ w a p.1) + (L a).restrict (T a) := by
    rw [← withDensity_indicator_one (hT a)]
    rfl
  refine ⟨J, ⟨⟨L.bound + L.bound, ENNReal.add_lt_top.mpr ⟨L.bound_lt_top, L.bound_lt_top⟩,
    fun a ↦ ?_⟩⟩, hJ⟩
  rw [hJ, Measure.add_apply]
  refine add_le_add ?_ ((Measure.restrict_le_self _).trans (L.measure_le_bound a _))
  have hwa : Measurable (w a) := (measurable_const.add (hg' a)).inv
  have hle : (L a).fst.withDensity (g a * w a) ≤ (L a).fst := by
    refine (withDensity_mono (g := 1) ?_).trans (by rw [MeasureTheory.withDensity_one])
    filter_upwards with b
    exact (mul_le_mul_left (le_add_self : g a b ≤ 1 + g a b) _).trans
      (ENNReal.mul_inv_le_one _)
  rw [← Measure.fst_univ, Measure.fst_withDensity_fst hwa, ← hd a,
    ← MeasureTheory.withDensity_mul _ (hg' a) hwa]
  exact (hle _).trans (by rw [Measure.fst_univ]; exact L.measure_le_bound a _)

end ProbabilityTheory.Kernel
