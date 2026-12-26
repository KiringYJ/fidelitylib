/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion, Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Convergence
public import Mathlib.Topology.Algebra.InfiniteSum.GroupCompletion

/-!
# Summing target-valued integrals over measures

Given the integrals for each measure, the integral for their sum is characterized by
unconditional convergence in the target and integrability for the sum of the measures.
This does not require completeness or countability of the index type.
-/

public section

open Filter Set UniformSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {ι X E : Type*} {m : SigmaAlgebra X} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : ι → Measure X} {f : X → E} {v : E} {z : ι → E}

theorem HasBochnerIntegral.finsetSum_measure {s : Finset ι}
    (h : ∀ i ∈ s, HasBochnerIntegral f (z i) (μ i)) :
    HasBochnerIntegral f (∑ i ∈ s, z i) (∑ i ∈ s, μ i) := by
  induction s using Finset.cons_induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact HasBochnerIntegral.zero.congr (by simp [EventuallyEq])
  | cons a s ha ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.sum_cons, Finset.sum_cons]
    exact h.1.add_measure (ih h.2)

theorem HasBochnerIntegral.hasSum_measure (h : HasBochnerIntegral f v (Measure.sum μ))
    (hi : ∀ i, HasBochnerIntegral f (z i) (μ i)) : HasSum z v := by
  have hf := h.integrable
  refine Metric.nhds_basis_ball.tendsto_right_iff.mpr fun ε ε0 ↦ ?_
  lift ε to ℝ≥0 using ε0.le
  have hf_lt : (∫⁻ x, ‖f x‖ₑ ∂Measure.sum μ) < ∞ := hf.2
  have hmem : ∀ᶠ y in 𝓝 (∫⁻ x, ‖f x‖ₑ ∂Measure.sum μ), (∫⁻ x, ‖f x‖ₑ ∂Measure.sum μ) < y + ε := by
    refine tendsto_id.add tendsto_const_nhds (lt_mem_nhds (α := ℝ≥0∞) <| ENNReal.lt_add_right ?_ ?_)
    exacts [hf_lt.ne, ENNReal.coe_ne_zero.2 (NNReal.coe_ne_zero.1 ε0.ne')]
  refine ((hasSum_lintegral_measure (fun x ↦ ‖f x‖ₑ) μ).eventually hmem).mono fun s hs ↦ ?_
  obtain ⟨ν, hν⟩ : ∃ ν, (∑ i ∈ s, μ i) + ν = Measure.sum μ := by
    refine ⟨Measure.sum fun i : ↥(sᶜ : Set ι) ↦ μ i, ?_⟩
    simpa only [← Measure.sum_coe_finset] using! Measure.sum_add_sum_compl (s : Set ι) μ
  rw [← hν] at h
  have ht := h.right_of_add_measure
    (HasBochnerIntegral.finsetSum_measure (s := s) fun i _ ↦ hi i)
  rw [Metric.mem_ball, ← coe_nndist, NNReal.coe_lt_coe, ← ENNReal.coe_lt_coe,
    nndist_comm, nndist_eq_nnnorm]
  rw [← hν, lintegral_add_measure, lintegral_finsetSum_measure] at hs
  have hb := enorm_le_iff_norm_le.mpr ht.norm_le
  rw [Integrable.enorm_toL1] at hb
  exact hb.trans_lt (lt_of_add_lt_add_left hs)

theorem Integrable.hasBochnerIntegral_sum_iff (hf : Integrable f (Measure.sum μ))
    (hi : ∀ i, HasBochnerIntegral f (z i) (μ i)) :
    HasBochnerIntegral f v (Measure.sum μ) ↔ HasSum z v := by
  refine ⟨fun h ↦ h.hasSum_measure hi, fun hs ↦ ⟨hf, ?_⟩⟩
  let j : E →L[ℝ] Completion E := Completion.toComplL
  have h := (j.integrable_comp hf).hasBochnerIntegral.hasSum_measure
    (fun i ↦ (hi i).continuousLinearMap j)
  rw [L1.completedIntegral_apply]
  exact h.unique (hs.mapL j)

end MeasureTheory
