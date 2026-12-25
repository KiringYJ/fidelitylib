/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Countable
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Testing completeness by dyadic averages

On the discrete probability space with masses `(1 / 2) ^ (n + 1)`, every bounded function
is integrable in norm. Its average in the completion can be any point of the completion,
even when the values of the function lie in the original space. Consequently, requiring
all these averages to exist in the original space characterizes completeness.
-/

public section

open Filter Set UniformSpace
open scoped Topology

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasSum_dyadic_weights : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) 1 := by
  simpa only [pow_succ, show (2 : ℝ) * (1 / 2) = 1 by norm_num] using
    hasSum_geometric_two.mul_right (1 / 2 : ℝ)

private lemma summable_norm_dyadic {f : ℕ → E} {C : ℝ} (hf : ∀ n, ‖f n‖ ≤ C) :
    Summable (fun n ↦ ‖(1 / 2 : ℝ) ^ (n + 1) • f n‖) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
    (hasSum_dyadic_weights.summable.mul_right C)
  intro n
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hf n) (by positivity)

private lemma hasSum_dyadic_of_tendsto {f u : ℕ → E} {z : Completion E} {C : ℝ}
    (hu₀ : u 0 = 0) (hu : Tendsto (fun n ↦ (u n : Completion E)) atTop (𝓝 z))
    (hb : ∀ n, ‖f n‖ ≤ C)
    (hf : ∀ n, (1 / 2 : ℝ) ^ (n + 1) • f n = u (n + 1) - u n) :
    HasSum (fun n ↦ (1 / 2 : ℝ) ^ (n + 1) • (f n : Completion E)) z := by
  have hb' (n : ℕ) : ‖(f n : Completion E)‖ ≤ C := by
    rw [Completion.norm_coe]
    exact hb n
  have he (n : ℕ) : (1 / 2 : ℝ) ^ (n + 1) • (f n : Completion E) =
      (u (n + 1) : Completion E) - (u n : Completion E) := by
    rw [← Completion.coe_smul, hf, Completion.coe_sub]
  rw [hasSum_iff_tendsto_nat_of_summable_norm
    (summable_norm_dyadic (f := fun n ↦ (f n : Completion E)) (C := C) hb')]
  simp_rw [he, Finset.sum_range_sub (fun n ↦ (u n : Completion E)), hu₀,
    Completion.coe_zero, sub_zero]
  exact hu

/-- Every point of the completion is the dyadic average of a bounded sequence in the
original space. The partial sums telescope through a sequence of geometric approximations. -/
theorem exists_bounded_hasSum_dyadic (z : Completion E) :
    ∃ f : ℕ → E, Bornology.IsBounded (range f) ∧
      HasSum (fun n ↦ (1 / 2 : ℝ) ^ (n + 1) • (f n : Completion E)) z := by
  let C := ‖z‖ + 1
  have hC : 0 < C := by unfold C; positivity
  have approx (n : ℕ) : ∃ x : E, (n = 0 → x = 0) ∧
      dist (x : Completion E) z ≤ C * (1 / 2 : ℝ) ^ n := by
    by_cases hn : n = 0
    · subst n
      exact ⟨0, fun _ ↦ rfl, by simp [C, Completion.coe_zero]⟩
    obtain ⟨x, hx⟩ := Completion.denseRange_coe.exists_dist_lt z
      (show 0 < C * (1 / 2 : ℝ) ^ n by positivity)
    exact ⟨x, fun h ↦ (hn h).elim, (dist_comm _ _).trans_le hx.le⟩
  choose u hu₀ hu using approx
  let f := fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) • (u (n + 1) - u n)
  have hf (n : ℕ) : (1 / 2 : ℝ) ^ (n + 1) • f n = u (n + 1) - u n := by
    unfold f
    rw [smul_smul, ← mul_pow]
    norm_num
  have hb (n : ℕ) : ‖f n‖ ≤ 3 * C := by
    have hp : 0 < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    apply le_of_mul_le_mul_left _ hp
    calc
      (1 / 2 : ℝ) ^ (n + 1) * ‖f n‖ = ‖(1 / 2 : ℝ) ^ (n + 1) • f n‖ := by
        rw [norm_smul _ (f n), Real.norm_of_nonneg hp.le]
      _ = dist (u (n + 1) : Completion E) (u n) := by
        rw [hf, Completion.dist_eq, dist_eq_norm]
      _ ≤ C * (1 / 2 : ℝ) ^ (n + 1) + C * (1 / 2 : ℝ) ^ n :=
        (dist_triangle_right _ _ z).trans (add_le_add (hu _) (hu _))
      _ = _ := by rw [pow_succ]; ring
  refine ⟨f, isBounded_iff_forall_norm_le.mpr ⟨3 * C, forall_mem_range.mpr hb⟩, ?_⟩
  refine hasSum_dyadic_of_tendsto (hu₀ 0 rfl) ?_ hb hf
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ ↦ dist_nonneg) hu
  simpa using summable_geometric_two.tendsto_atTop_zero.const_mul C

/-- The dyadic averages of all bounded sequences exist in the original target exactly
when it is complete. -/
theorem completeSpace_iff_summable_dyadic (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    CompleteSpace E ↔ ∀ f : ℕ → E, Bornology.IsBounded (range f) →
      Summable (fun n ↦ (1 / 2 : ℝ) ^ (n + 1) • f n) := by
  constructor
  · intro h f hf
    obtain ⟨C, hC⟩ := hf.exists_norm_le
    exact (summable_norm_dyadic (f := f) (C := C) (fun n ↦ hC _ (mem_range_self n))).of_norm
  · intro h
    suffices hs : Function.Surjective ((↑) : E → Completion E) from
      ((Completion.isUniformInducing_coe E).completeSpace_congr hs).mpr inferInstance
    intro z
    obtain ⟨f, hf, hz⟩ := exists_bounded_hasSum_dyadic z
    obtain ⟨x, hx⟩ := h f hf
    refine ⟨x, HasSum.unique ?_ hz⟩
    simp_rw [← Completion.coe_smul]
    exact (hasSum_iff_hasSum_compl _ _).mpr hx

/-- The dyadic weights are the masses of a probability measure on the natural numbers. -/
theorem exists_probabilityMeasure_dyadic :
    ∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧
      ∀ n : ℕ, μ.real {n} = (1 / 2 : ℝ) ^ (n + 1) := by
  refine ⟨Measure.sum (fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) • .dirac n),
    hasSum_dyadic_weights.isProbabilityMeasure_sum_dirac (fun n ↦ by positivity), ?_⟩
  intro n
  rw [measureReal_def, Measure.sum_smul_dirac_singleton, ENNReal.toReal_ofReal (by positivity)]

section Truncation

omit [NormedSpace ℝ E]

private def truncate (f : ℕ → E) (N : ℕ) : SimpleFunc ℕ E where
  toFun n := if n < N then f n else 0
  measurableSet_fiber' _ := .of_discrete
  finite_range' := by
    refine (((finite_Iio N).image f).insert 0).subset ?_
    rintro _ ⟨n, rfl⟩
    dsimp only
    split_ifs with h
    · exact Or.inr ⟨n, h, rfl⟩
    · exact Or.inl rfl

private lemma norm_truncate_le (f : ℕ → E) (N n : ℕ) : ‖truncate f N n‖ ≤ ‖f n‖ := by
  change ‖if n < N then f n else 0‖ ≤ ‖f n‖
  split <;> simp

private lemma tendsto_truncate (f : ℕ → E) (n : ℕ) :
    Tendsto (fun N ↦ truncate f N n) atTop (𝓝 (f n)) :=
  tendsto_const_nhds.congr' <| (eventually_gt_atTop n).mono fun _ h ↦ (ite_eq_left h).symm

end Truncation

variable {μ : Measure ℕ} [IsProbabilityMeasure μ] {f : ℕ → E}

/-- A bounded sequence has a given Bochner integral for the dyadic measure exactly when
the series of weighted vectors has that sum in the target. -/
theorem hasBochnerIntegral_dyadic_iff (hμ : ∀ n : ℕ, μ.real {n} = (1 / 2 : ℝ) ^ (n + 1))
    (hb : Bornology.IsBounded (range f)) {x : E} :
    HasBochnerIntegral f x μ ↔ HasSum (fun n ↦ (1 / 2 : ℝ) ^ (n + 1) • f n) x := by
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  have hf : Integrable f μ :=
    ⟨.of_discrete, .of_bounded (ae_of_all _ (fun n ↦ hC _ (mem_range_self n)))⟩
  simpa only [hμ] using
    (hf.hasBochnerIntegral_iff_hasSum (fun n ↦ measure_ne_top μ {n}) (v := x))

/-- Completeness can be tested on the bounded functions of one discrete probability space. -/
theorem completeSpace_iff_bochnerIntegralExists_dyadic
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hμ : ∀ n : ℕ, μ.real {n} = (1 / 2 : ℝ) ^ (n + 1)) :
    CompleteSpace E ↔ ∀ f : ℕ → E, Bornology.IsBounded (range f) →
      BochnerIntegralExists f μ := by
  rw [completeSpace_iff_summable_dyadic]
  exact forall_congr' fun _ ↦ forall_congr' fun hb ↦
    exists_congr fun _ ↦ (hasBochnerIntegral_dyadic_iff hμ hb).symm

/-- On the dyadic probability space, closure of the integral domain under a.e. limits
of uniformly bounded simple functions characterizes completeness. -/
theorem completeSpace_iff_bochnerIntegralExists_of_tendsto_ae_dyadic
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hμ : ∀ n : ℕ, μ.real {n} = (1 / 2 : ℝ) ^ (n + 1)) :
    CompleteSpace E ↔ ∀ (s : ℕ → SimpleFunc ℕ E) (f : ℕ → E) (C : ℝ),
      (∀ N, ∀ᵐ n ∂μ, ‖s N n‖ ≤ C) →
      (∀ᵐ n ∂μ, Tendsto (fun N ↦ s N n) atTop (𝓝 (f n))) →
      BochnerIntegralExists f μ := by
  rw [completeSpace_iff_bochnerIntegralExists_dyadic E hμ]
  constructor
  · intro h s f C hC hlim
    refine h f (isBounded_iff_forall_norm_le.mpr ⟨C, forall_mem_range.mpr ?_⟩)
    intro n
    have hn : μ {n} ≠ 0 := by
      have hp : 0 < μ.real {n} := by rw [hμ]; positivity
      exact fun h ↦ by simp [measureReal_def, h] at hp
    exact le_of_tendsto' (ae_iff_of_countable.mp hlim n hn).norm
      (fun N ↦ ae_iff_of_countable.mp (hC N) n hn)
  · intro h f hb
    obtain ⟨C, hC⟩ := hb.exists_norm_le
    exact h (truncate f) f C
      (fun N ↦ ae_of_all _ fun n ↦ (norm_truncate_le f N n).trans (hC _ (mem_range_self n)))
      (ae_of_all _ (tendsto_truncate f))

/-- On the dyadic probability space, the dense domain of the target integral is proper
for every incomplete real normed space. -/
theorem L1.integralDomain_eq_top_iff_completeSpace_dyadic
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hμ : ∀ n : ℕ, μ.real {n} = (1 / 2 : ℝ) ^ (n + 1)) :
    (L1.integralDomain : Submodule ℝ (ℕ →₁[μ] E)) = ⊤ ↔ CompleteSpace E := by
  constructor
  · intro h
    apply (completeSpace_iff_bochnerIntegralExists_dyadic E hμ).mpr
    intro f hb
    obtain ⟨C, hC⟩ := hb.exists_norm_le
    have hf : Integrable f μ :=
      ⟨.of_discrete, .of_bounded (ae_of_all _ (fun n ↦ hC _ (mem_range_self n)))⟩
    rw [hf.bochnerIntegralExists_iff, h]
    exact Submodule.mem_top
  · intro h
    exact L1.integralDomain_eq_top

end MeasureTheory
