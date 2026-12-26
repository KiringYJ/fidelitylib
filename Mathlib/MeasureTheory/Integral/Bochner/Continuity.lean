/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.CheckedBasic

/-!
# Continuity and estimates on the domain of the integral

For continuity on a set the graph of the integral is specified only on that set.
For continuity on the whole space the checked value can be used directly.
-/

public section

open Filter Set
open scoped Topology ENNReal

namespace MeasureTheory

variable {α E X : Type*} {m : SigmaAlgebra α} {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {f : α → E}

theorem tendsto_integral_of_L1' {ι : Type*} {F : ι → α → E} {l : Filter ι}
    (hf : BochnerIntegralExists f μ) (hF : ∀ i, BochnerIntegralExists (F i) μ)
    (hlim : Tendsto (fun i ↦ eLpNorm (F i - f) 1 μ) l (𝓝 0)) :
    Tendsto (fun i ↦ integral μ (F i) (hF i)) l (𝓝 (integral μ f hf)) := by
  apply tendsto_integral_of_L1 hf hF
  simpa only [eLpNorm_one_eq_lintegral_enorm, Pi.sub_apply] using hlim

theorem tendsto_setIntegral_of_L1 {ι : Type*} {F : ι → α → E} {l : Filter ι} (s : Set α)
    (hf : BochnerIntegralExists f (μ.restrict s))
    (hF : ∀ i, BochnerIntegralExists (F i) (μ.restrict s))
    (hlim : Tendsto (fun i ↦ ∫⁻ x, ‖F i x - f x‖ₑ ∂μ) l (𝓝 0)) :
    Tendsto (fun i ↦ integral (μ.restrict s) (F i) (hF i)) l (𝓝 (integral (μ.restrict s) f hf)) :=
  tendsto_integral_of_L1 hf hF (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le) (fun _ ↦ lintegral_mono' Measure.restrict_le_self le_rfl))

theorem HasFiniteIntegral.tendsto_setIntegral_nhds_zero {ι : Type*} (hf : HasFiniteIntegral f μ)
    {l : Filter ι} {s : ι → Set α} (hs : Tendsto (μ ∘ s) l (𝓝 0))
    (he : ∀ i, BochnerIntegralExists f (μ.restrict (s i))) :
    Tendsto (fun i ↦ integral (μ.restrict (s i)) f (he i)) l (𝓝 0) :=
  hf.tendsto_of_hasBochnerIntegral hs
    (Eventually.of_forall fun i ↦ hasBochnerIntegral_integral (he i))

@[continuity]
theorem continuous_integral [CompleteSpace E] :
    Continuous fun u : α →₁[μ] E ↦ integral μ u (L1.integrable_coeFn u).bochnerIntegralExists := by
  simp_rw [← L1.integral_eq_integral]
  exact L1.continuous_integral

variable [TopologicalSpace X] [FirstCountableTopology X]
  {F : X → α → E} {V : X → E} {x : X} {s : Set X} {b : α → ℝ}

theorem continuousWithinAt_of_dominated
    (hx : HasBochnerIntegral (F x) (V x) μ)
    (hF : ∀ᶠ i in 𝓝[s] x, HasBochnerIntegral (F i) (V i) μ)
    (hbound : ∀ᶠ i in 𝓝[s] x, ∀ᵐ a ∂μ, ‖F i a‖ ≤ b a) (hb : Integrable b μ)
    (hc : ∀ᵐ a ∂μ, ContinuousWithinAt (fun i ↦ F i a) s x) : ContinuousWithinAt V s x :=
  hx.tendsto_of_dominated_convergence hF hb hbound hc

theorem continuousAt_of_dominated
    (hx : HasBochnerIntegral (F x) (V x) μ)
    (hF : ∀ᶠ i in 𝓝 x, HasBochnerIntegral (F i) (V i) μ)
    (hbound : ∀ᶠ i in 𝓝 x, ∀ᵐ a ∂μ, ‖F i a‖ ≤ b a) (hb : Integrable b μ)
    (hc : ∀ᵐ a ∂μ, ContinuousAt (fun i ↦ F i a) x) : ContinuousAt V x :=
  hx.tendsto_of_dominated_convergence hF hb hbound hc

theorem continuousOn_of_dominated
    (hF : ∀ i ∈ s, HasBochnerIntegral (F i) (V i) μ)
    (hbound : ∀ i ∈ s, ∀ᵐ a ∂μ, ‖F i a‖ ≤ b a) (hb : Integrable b μ)
    (hc : ∀ᵐ a ∂μ, ContinuousOn (fun i ↦ F i a) s) : ContinuousOn V s :=
  HasBochnerIntegral.continuousOn_of_dominated hF hb hbound hc

theorem continuous_of_dominated (hF : ∀ i, BochnerIntegralExists (F i) μ)
    (hbound : ∀ i, ∀ᵐ a ∂μ, ‖F i a‖ ≤ b a) (hb : Integrable b μ)
    (hc : ∀ᵐ a ∂μ, Continuous fun i ↦ F i a) :
    Continuous fun i ↦ integral μ (F i) (hF i) := by
  rw [continuous_iff_continuousAt]
  intro i
  exact (hasBochnerIntegral_integral (hF i)).tendsto_of_dominated_convergence
    (Eventually.of_forall fun j ↦ hasBochnerIntegral_integral (hF j)) hb
    (Eventually.of_forall hbound) (hc.mono fun _ h ↦ h.continuousAt)

end MeasureTheory
