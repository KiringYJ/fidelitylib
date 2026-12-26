/-
Copyright (c) 2025 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Kernel.Integral

/-! # Integral against a kernel over a set

This file contains lemmas about the integral against a kernel and over a set.

-/

public section

open MeasureTheory ProbabilityTheory

namespace ProbabilityTheory.Kernel

variable {X Y E : Type*} {mX : SigmaAlgebra X} {mY : SigmaAlgebra Y}
  [NormedAddCommGroup E] [NormedSpace ℝ E] (κ : Kernel X Y)

lemma integral_integral_indicator (μ : Measure X) (f : X → Y → E) {s : Set X}
    (hs : MeasurableSet s) {g : X → E}
    (h : ∀ᵐ x ∂μ.restrict s, HasBochnerIntegral (f x) (g x) (κ x)) {v : E} :
    HasBochnerIntegral g v (μ.restrict s) ↔
      ∃ u : X → E, (∀ᵐ x ∂μ, HasBochnerIntegral (fun y ↦ s.indicator (f · y) x) (u x) (κ x)) ∧
        HasBochnerIntegral u v μ := by
  have hu : ∀ᵐ x ∂μ,
      HasBochnerIntegral (fun y ↦ s.indicator (f · y) x) (s.indicator g x) (κ x) := by
    filter_upwards [(ae_restrict_iff' hs).mp h] with x hx
    by_cases hxs : x ∈ s
    · simpa [hxs] using hx hxs
    · simp only [Set.indicator_of_notMem hxs]
      exact HasBochnerIntegral.zero
  rw [← hasBochnerIntegral_indicator_iff hs]
  refine ⟨fun hv ↦ ⟨_, hu, hv⟩, ?_⟩
  rintro ⟨u, h₁, h₂⟩
  exact h₂.congr ((h₁.and hu).mono fun _ h' ↦ h'.1.unique h'.2)

end ProbabilityTheory.Kernel
