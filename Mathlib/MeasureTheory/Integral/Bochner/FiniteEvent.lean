/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.HasIntegral
public import Mathlib.MeasureTheory.Integral.FiniteEventL1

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

variable (E) in
/-- The integral of a vector over an event of finite measure, linear in the vector. -/
def weightedSMul (A : μ.FiniteEvent) : E →L[ℝ] E :=
  μ.real A • ContinuousLinearMap.id ℝ E

@[simp]
theorem weightedSMul_apply (A : μ.FiniteEvent) (x : E) :
    weightedSMul E A x = μ.real A • x :=
  rfl

variable (E) in
theorem dominated_weightedSMul (μ : Measure α) : Dominated (μ := μ) (weightedSMul E) 1 := by
  constructor
  · intro A B hd
    rw [weightedSMul, coe_union, measureReal_union hd B.measurableSet A.measure_ne_top
      B.measure_ne_top, add_smul]
    rfl
  · intro A
    rw [one_mul, weightedSMul, norm_smul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le measureReal_nonneg).trans
      (mul_one _).le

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

namespace SimpleFunc

open Measure.FiniteEvent

/-- Only the nonzero fibers contribute, even if the zero fiber has infinite mass. -/
theorem hasBochnerIntegral_applySimple (f : SimpleFunc α E) (hf : Integrable f μ) :
    HasBochnerIntegral f (applySimple (Measure.FiniteEvent.weightedSMul E) f hf) μ := by
  classical
  have he : applySimple (Measure.FiniteEvent.weightedSMul E) f hf = f.integral μ := by
    rw [integral_eq_sum_filter]
    simp only [applySimple, Measure.FiniteEvent.weightedSMul_apply, coe_finiteFiber, nonzeroRange]
    exact Finset.sum_subtype_eq_sum_filter (fun x ↦ μ.real (f ⁻¹' {x}) • x)
  rw [he]
  exact f.hasBochnerIntegral hf

end SimpleFunc

end MeasureTheory
