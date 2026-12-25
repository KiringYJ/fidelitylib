/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.HasIntegral

/-!
# Finite events and the Bochner integral

The integral of a constant on a finite event is its value scaled by the event's mass.
Summing this action on nonzero fibers computes the Bochner integral of an integrable simple
function in any real normed space. In a complete target the extension to L¹ is the usual
continuous linear integral.
-/

@[expose] public section

noncomputable section

open UniformSpace

namespace MeasureTheory

variable {α : Type*} {m : SigmaAlgebra α} {μ : Measure α}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Measure.FiniteEvent

theorem toL1_weightedSMul [CompleteSpace E] :
    (dominated_weightedSMul E μ).toL1 = L1.integralCLM := by
  apply Dominated.toL1_unique
  intro A x
  apply Completion.coe_injective E
  rw [← L1.integral_eq, ← L1.completedIntegral_eq, L1.completedIntegral_indicatorConstLp]
  rfl

/-- Indicators of finite events have their expected integral even in an incomplete target. -/
theorem hasBochnerIntegral_indicator (A : μ.FiniteEvent) (x : E) :
    HasBochnerIntegral ((A : Set α).indicator fun _ ↦ x) (μ.real A • x) μ := by
  let h := memLp_indicator_const 1 A.measurableSet x (Or.inr A.measure_ne_top)
  exact ⟨memLp_one_iff_integrable.mp h, L1.completedIntegral_indicatorConstLp A.measurableSet
    A.measure_ne_top x⟩

end Measure.FiniteEvent

end MeasureTheory
