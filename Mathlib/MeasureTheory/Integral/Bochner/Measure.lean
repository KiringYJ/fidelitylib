/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.HasIntegral

/-!
# Additivity of target-valued Bochner integrals in the measure

The integral in the completion is additive in the measure for every integrable function.
Thus any two target-valued integrals for `μ`, `ν` and `μ + ν` determine the third. For disjoint
events this gives the corresponding rules for their restrictions and their union. The integral
on the union alone need not give a target-valued integral on either part.
-/

public section

open UniformSpace
open scoped ENNReal

namespace MeasureTheory

variable {α E : Type*} {m : SigmaAlgebra α} {μ ν : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {f : α → E} {v w : E} {s t : Set α}

namespace L1

omit [NormedSpace ℝ E] in
/-- Passing from an integrable class to a smaller measure contracts the `L¹` distance. -/
theorem lipschitzWith_toL1_of_measure_le (h : ν ≤ μ) :
    LipschitzWith 1 fun f : α →₁[μ] E ↦ ((integrable_coeFn f).mono_measure h).toL1 f := by
  intro f g
  rw [Integrable.edist_toL1_toL1, ENNReal.coe_one, one_mul, edist_def]
  exact lintegral_mono' h le_rfl

/-- The sum formula in the completion needs no descent hypothesis on either summand. -/
theorem completedIntegral_add_measure (f : α →₁[μ + ν] E) :
    completedIntegral f =
      completedIntegral ((integrable_coeFn f).left_of_add_measure.toL1 f) +
        completedIntegral ((integrable_coeFn f).right_of_add_measure.toL1 f) := by
  have hcont {ρ : Measure α} (hρ : ρ ≤ μ + ν) :
      Continuous fun u : α →₁[μ + ν] E ↦
        completedIntegral (((integrable_coeFn u).mono_measure hρ).toL1 u) :=
    completedIntegral.continuous.comp (lipschitzWith_toL1_of_measure_le hρ).continuous
  refine (Lp.simpleFunc.denseRange ENNReal.one_ne_top).induction_on f
    (isClosed_eq completedIntegral.continuous
      ((hcont (Measure.le_add_right le_rfl)).add (hcont (Measure.le_add_left le_rfl)))) ?_
  intro u
  have hu {ρ : Measure α} (hρ : ρ ≤ μ + ν) :
      HasBochnerIntegral (u : α →₁[μ + ν] E)
        ((Lp.simpleFunc.toSimpleFunc u).integral ρ ((SimpleFunc.integrable u).mono_measure hρ)) ρ :=
    ((Lp.simpleFunc.toSimpleFunc u).hasBochnerIntegral
      ((SimpleFunc.integrable u).mono_measure hρ)).congr
        (ae_mono hρ (Lp.simpleFunc.toSimpleFunc_eq_toFun u))
  rw [completedIntegral_simpleFunc, SimpleFunc.integral_eq_integral,
    MeasureTheory.SimpleFunc.integral_add_measure _ (SimpleFunc.integrable u), Completion.coe_add]
  exact congrArg₂ (· + ·) (hu (Measure.le_add_right le_rfl)).completedIntegral_eq.symm
    (hu (Measure.le_add_left le_rfl)).completedIntegral_eq.symm

end L1

theorem Integrable.completedIntegral_add_measure (hf : Integrable f (μ + ν)) :
    L1.completedIntegral (hf.toL1 f) =
      L1.completedIntegral (hf.left_of_add_measure.toL1 f) +
        L1.completedIntegral (hf.right_of_add_measure.toL1 f) := by
  rw [L1.completedIntegral_add_measure]
  refine congrArg₂ (· + ·) (congrArg L1.completedIntegral ?_) (congrArg L1.completedIntegral ?_)
  · exact (Integrable.toL1_eq_toL1_iff _ _ _ _).mpr
      (ae_mono (Measure.le_add_right le_rfl) hf.coeFn_toL1)
  · exact (Integrable.toL1_eq_toL1_iff _ _ _ _).mpr
      (ae_mono (Measure.le_add_left le_rfl) hf.coeFn_toL1)

namespace HasBochnerIntegral

theorem add_measure (hμ : HasBochnerIntegral f v μ) (hν : HasBochnerIntegral f w ν) :
    HasBochnerIntegral f (v + w) (μ + ν) := by
  refine ⟨hμ.integrable.add_measure hν.integrable, ?_⟩
  rw [Integrable.completedIntegral_add_measure, hμ.completedIntegral_eq,
    hν.completedIntegral_eq, Completion.coe_add]

theorem left_of_add_measure (h : HasBochnerIntegral f v (μ + ν))
    (hν : HasBochnerIntegral f w ν) : HasBochnerIntegral f (v - w) μ := by
  refine ⟨h.integrable.left_of_add_measure, ?_⟩
  rw [Completion.coe_sub, eq_sub_iff_add_eq, ← hν.completedIntegral_eq,
    ← h.integrable.completedIntegral_add_measure, h.completedIntegral_eq]

theorem right_of_add_measure (h : HasBochnerIntegral f v (μ + ν))
    (hμ : HasBochnerIntegral f w μ) : HasBochnerIntegral f (v - w) ν := by
  rw [add_comm] at h
  exact h.left_of_add_measure hμ

theorem union (hs : HasBochnerIntegral f v (μ.restrict s))
    (ht : HasBochnerIntegral f w (μ.restrict t)) (hst : Disjoint s t) (hmt : MeasurableSet t) :
    HasBochnerIntegral f (v + w) (μ.restrict (s ∪ t)) := by
  rw [Measure.restrict_union hst hmt]
  exact hs.add_measure ht

theorem left_of_union (h : HasBochnerIntegral f v (μ.restrict (s ∪ t)))
    (ht : HasBochnerIntegral f w (μ.restrict t)) (hst : Disjoint s t) (hmt : MeasurableSet t) :
    HasBochnerIntegral f (v - w) (μ.restrict s) := by
  rw [Measure.restrict_union hst hmt] at h
  exact h.left_of_add_measure ht

theorem right_of_union (h : HasBochnerIntegral f v (μ.restrict (s ∪ t)))
    (hs : HasBochnerIntegral f w (μ.restrict s)) (hst : Disjoint s t) (hmt : MeasurableSet t) :
    HasBochnerIntegral f (v - w) (μ.restrict t) := by
  rw [Measure.restrict_union hst hmt] at h
  exact h.right_of_add_measure hs

end HasBochnerIntegral

namespace BochnerIntegralExists

theorem add_measure (hμ : BochnerIntegralExists f μ) (hν : BochnerIntegralExists f ν) :
    BochnerIntegralExists f (μ + ν) :=
  (hμ.choose_spec.add_measure hν.choose_spec).bochnerIntegralExists

theorem left_of_add_measure (h : BochnerIntegralExists f (μ + ν))
    (hν : BochnerIntegralExists f ν) : BochnerIntegralExists f μ :=
  (h.choose_spec.left_of_add_measure hν.choose_spec).bochnerIntegralExists

theorem right_of_add_measure (h : BochnerIntegralExists f (μ + ν))
    (hμ : BochnerIntegralExists f μ) : BochnerIntegralExists f ν :=
  (h.choose_spec.right_of_add_measure hμ.choose_spec).bochnerIntegralExists

theorem union (hs : BochnerIntegralExists f (μ.restrict s))
    (ht : BochnerIntegralExists f (μ.restrict t)) (hst : Disjoint s t) (hmt : MeasurableSet t) :
    BochnerIntegralExists f (μ.restrict (s ∪ t)) :=
  (hs.choose_spec.union ht.choose_spec hst hmt).bochnerIntegralExists

theorem left_of_union (h : BochnerIntegralExists f (μ.restrict (s ∪ t)))
    (ht : BochnerIntegralExists f (μ.restrict t)) (hst : Disjoint s t) (hmt : MeasurableSet t) :
    BochnerIntegralExists f (μ.restrict s) :=
  (h.choose_spec.left_of_union ht.choose_spec hst hmt).bochnerIntegralExists

theorem right_of_union (h : BochnerIntegralExists f (μ.restrict (s ∪ t)))
    (hs : BochnerIntegralExists f (μ.restrict s)) (hst : Disjoint s t) (hmt : MeasurableSet t) :
    BochnerIntegralExists f (μ.restrict t) :=
  (h.choose_spec.right_of_union hs.choose_spec hst hmt).bochnerIntegralExists

end BochnerIntegralExists

end MeasureTheory
