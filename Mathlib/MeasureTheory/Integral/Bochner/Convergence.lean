/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.HasIntegral

/-!
# Limits of target-valued Bochner integrals

A parametrized family need only have integrals eventually along the filter under study.
The relation specifies their values there. In particular, a statement of continuity on a
set imposes no integrability condition outside that set. For an incomplete target the
limit of the integrals belongs to the target precisely when the limiting function has
the corresponding Bochner integral.
-/

public section

open Filter
open scoped Topology ENNReal

namespace MeasureTheory

variable {α E ι : Type*} {m : SigmaAlgebra α} {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : α → E} {v w : E}
  {l : Filter ι} {F : ι → α → E} {V : ι → E}

theorem HasBochnerIntegral.edist_le (hf : HasBochnerIntegral f v μ)
    (hg : HasBochnerIntegral g w μ) :
    edist v w ≤ ∫⁻ a, edist (f a) (g a) ∂μ := by
  simp only [edist_eq_enorm_sub]
  have hn := enorm_le_iff_norm_le.mpr (hf.sub hg).norm_le
  rwa [Integrable.enorm_toL1] at hn

/-- Convergence in L¹ gives convergence of the corresponding target integrals when they exist. -/
theorem HasBochnerIntegral.tendsto_of_L1 (hf : HasBochnerIntegral f v μ)
    (hF : ∀ᶠ i in l, HasBochnerIntegral (F i) (V i) μ)
    (hlim : Tendsto (fun i ↦ ∫⁻ x, ‖F i x - f x‖ₑ ∂μ) l (𝓝 0)) :
    Tendsto V l (𝓝 v) := by
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hF] with i hi
  simpa only [edist_eq_enorm_sub] using hi.edist_le hf

/-- Absolute continuity of the integral on a family of restrictions admitting target values. -/
theorem HasFiniteIntegral.tendsto_of_hasBochnerIntegral {s : ι → Set α}
    (hf : HasFiniteIntegral f μ) (hs : Tendsto (μ ∘ s) l (𝓝 0))
    (h : ∀ᶠ i in l, HasBochnerIntegral f (V i) (μ.restrict (s i))) :
    Tendsto V l (𝓝 0) := by
  rw [tendsto_iff_edist_tendsto_0]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_setLIntegral_zero (ne_of_lt hf) hs) (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [h] with i hi
  simpa only [Pi.zero_apply, edist_zero_right] using hi.edist_le HasBochnerIntegral.zero

/-- Dominated convergence for a family of specified integrals on a filter. -/
theorem HasBochnerIntegral.tendsto_of_dominated_convergence [l.IsCountablyGenerated]
    (hf : HasBochnerIntegral f v μ) (hF : ∀ᶠ i in l, HasBochnerIntegral (F i) (V i) μ)
    {bound : α → ℝ} (hb : Integrable bound μ)
    (hbound : ∀ᶠ i in l, ∀ᵐ a ∂μ, ‖F i a‖ ≤ bound a)
    (hlim : ∀ᵐ a ∂μ, Tendsto (fun i ↦ F i a) l (𝓝 (f a))) :
    Tendsto V l (𝓝 v) := by
  rw [tendsto_iff_seq_tendsto]
  intro u hu
  obtain ⟨k, hk⟩ := eventually_atTop.1 (hu.eventually (hF.and hbound))
  rw [← tendsto_add_atTop_iff_nat k]
  refine (hasBochnerIntegral_iff_tendsto_of_dominated_convergence
    (fs := fun n ↦ F (u (n + k))) (f := f) (vs := fun n ↦ V (u (n + k)))
    (fun n ↦ (hk _ (Nat.le_add_left k n)).1) hb
    (fun n ↦ (hk _ (Nat.le_add_left k n)).2) ?_).mp hf
  filter_upwards [hlim] with a ha
  exact ha.comp (show Tendsto (fun n ↦ u (n + k)) atTop l by rwa [tendsto_add_atTop_iff_nat])

theorem HasBochnerIntegral.continuousOn_of_dominated [TopologicalSpace ι]
    [FirstCountableTopology ι] {s : Set ι} (hF : ∀ i ∈ s, HasBochnerIntegral (F i) (V i) μ)
    {bound : α → ℝ} (hb : Integrable bound μ) (hbound : ∀ i ∈ s, ∀ᵐ a ∂μ, ‖F i a‖ ≤ bound a)
    (hc : ∀ᵐ a ∂μ, ContinuousOn (fun i ↦ F i a) s) :
    ContinuousOn V s := by
  intro i hi
  exact (hF i hi).tendsto_of_dominated_convergence
    (eventually_mem_nhdsWithin.mono fun j hj ↦ hF j hj) hb
    (eventually_mem_nhdsWithin.mono fun j hj ↦ hbound j hj) (hc.mono fun _ h ↦ h i hi)

end MeasureTheory
