/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.HasIntegral
public import Mathlib.Topology.Algebra.InfiniteSum.GroupCompletion

/-!
# Bochner integrals on countable spaces

For a countable domain with finite singleton masses, decompose an integrable function into
singleton indicators in `L¹`. Its integral belongs to the original target precisely when
the weighted vectors have a sum there.
-/

public section

open Filter UniformSpace
open scoped ENNReal Topology

namespace MeasureTheory

variable {α E : Type*} [Countable α] {m : SigmaAlgebra α} [MeasurableSingletonClass α]
  [NormedAddCommGroup E] {μ : Measure α} {f : α → E}

/-- The sum of the singleton indicators recovers an integrable function in `L¹`, even if
the target is incomplete. -/
theorem Integrable.hasSum_indicatorConstLp (hf : Integrable f μ) (hμ : ∀ x, μ {x} ≠ ∞) :
    HasSum (fun x ↦ indicatorConstLp 1 (measurableSet_singleton x) (hμ x) (f x))
      (hf.toL1 f) := by
  classical
  let I := fun x ↦ indicatorConstLp 1 (measurableSet_singleton x) (hμ x) (f x)
  have hI (x : α) : ⇑(I x) =ᵐ[μ] ({x} : Set α).indicator (fun _ ↦ f x) :=
    indicatorConstLp_coeFn
  have hi (s : Finset α) : Integrable ((s : Set α).indicator f) μ :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr hf).indicator s.measurableSet)
  have hs (s : Finset α) : ∑ x ∈ s, I x =
      (hi s).toL1 ((s : Set α).indicator f) := by
    apply Lp.ext
    refine (Lp.coeFn_fun_finsetSum s I).trans ?_
    refine EventuallyEq.trans ?_ (hi s).coeFn_toL1.symm
    filter_upwards [ae_all_iff.mpr hI] with y hy
    simp [hy, Set.indicator_apply]
  change Tendsto (fun s : Finset α ↦ ∑ x ∈ s, I x) atTop (𝓝 (hf.toL1 f))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [hs, ← Integrable.toL1_sub, Integrable.norm_toL1_eq_lintegral_norm, Pi.sub_apply]
  let g (s : Finset α) (x : α) := ENNReal.ofReal ‖(s : Set α).indicator f x - f x‖
  have hlim : Tendsto (fun s ↦ ∫⁻ x, g s x ∂μ) atTop (𝓝 0) := by
    rw [← lintegral_zero (μ := μ)]
    refine tendsto_lintegral_filter_of_dominated_convergence (fun x ↦ ‖f x‖ₑ)
      (Eventually.of_forall fun _ ↦ .of_discrete) ?_ hf.2.ne ?_
    · refine Eventually.of_forall fun s ↦ ae_of_all _ fun x ↦ ?_
      by_cases h : x ∈ s <;> simp [g, h]
    · refine ae_of_all _ fun x ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ({x} : Finset α)] with s hs
      have hx : x ∈ s := hs (Finset.mem_singleton_self _)
      simp [g, hx]
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim

variable [NormedSpace ℝ E]

/-- On a countable space with finite singleton masses, the completed integral is the
unconditional sum of the completed weighted vectors. -/
theorem Integrable.hasSum_completedIntegral_countable (hf : Integrable f μ)
    (hμ : ∀ x, μ {x} ≠ ∞) :
    HasSum (fun x ↦ μ.real {x} • (f x : Completion E))
      (L1.completedIntegral (hf.toL1 f)) := by
  simpa only [L1.completedIntegral_indicatorConstLp, Completion.coe_smul]
    using L1.completedIntegral.hasSum (hf.hasSum_indicatorConstLp hμ)

/-- For an integrable function on a countable space with finite singleton masses, its
Bochner integral is characterized by a sum in the original target. -/
theorem Integrable.hasBochnerIntegral_iff_hasSum (hf : Integrable f μ)
    (hμ : ∀ x, μ {x} ≠ ∞) {v : E} :
    HasBochnerIntegral f v μ ↔ HasSum (fun x ↦ μ.real {x} • f x) v := by
  have hs := hf.hasSum_completedIntegral_countable hμ
  rw [← hasSum_iff_hasSum_compl]
  change _ ↔ HasSum (fun x ↦ (↑(μ.real {x} • f x) : Completion E)) ↑v
  simp_rw [Completion.coe_smul]
  exact ⟨fun h ↦ h.completedIntegral_eq ▸ hs, fun h ↦ ⟨hf, hs.unique h⟩⟩

end MeasureTheory
