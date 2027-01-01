/-
Copyright (c) 2027 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.Probability.Kernel.Disintegration.Unique

/-!
# Failure of normalization for a non-semifinite first marginal

A Markov disintegration can be doubled on a positive set without changing the joint law
when the first marginal is not semifinite. This distinguishes automatic normalization
of all disintegrations from uniqueness among Markov disintegrations.
-/

public section

open Set ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace MeasureTheory.Measure

variable {α Ω : Type*} [SigmaAlgebra α] [SigmaAlgebra Ω] {ρ : Measure (α × Ω)}

/-- When a Markov disintegration exists, semifiniteness of the first marginal is necessary
for automatic normalization, and even for a.e. uniqueness among finite disintegrations.
On a positive set with no subset of finite positive mass, adding another copy of the
kernel leaves the full composition-product unchanged. -/
theorem IsCondKernel.exists_not_ae_isProbabilityMeasure (η : Kernel α Ω) [IsMarkovKernel η]
    [ρ.IsCondKernel η] (h : ¬ Semifinite ρ.fst) :
    ∃ ξ : Kernel α Ω, IsFiniteKernel ξ ∧ ρ.IsCondKernel ξ ∧
      ¬ (∀ᵐ a ∂ρ.fst, IsProbabilityMeasure (ξ a)) ∧ ¬ (ξ =ᵐ[ρ.fst] η) := by
  classical
  have hn : ¬ ∀ s, MeasurableSet s → 0 < ρ.fst s →
      ∃ t ⊆ s, MeasurableSet t ∧ 0 < ρ.fst t ∧ ρ.fst t < ∞ := fun he ↦ h ⟨he⟩
  push Not at hn
  obtain ⟨s, hs, hpos, htop⟩ := hn
  have hμ : ρ.fst + ρ.fst.restrict s = ρ.fst := by
    ext t ht
    rw [Measure.add_apply, restrict_apply ht]
    rcases eq_zero_or_pos (ρ.fst (t ∩ s)) with hz | hp
    · rw [hz, add_zero]
    · have htop' : ∞ ≤ ρ.fst t :=
        (htop _ inter_subset_right (ht.inter hs) hp).trans (measure_mono inter_subset_left)
      simp [top_unique htop']
  let κ := Kernel.piecewise hs η 0
  have hκ : ρ.fst ⊗ₘ κ = ρ.fst.restrict s ⊗ₘ η := by
    ext t ht
    rw [compProd_apply ht, compProd_apply ht, ← lintegral_indicator hs]
    apply lintegral_congr
    intro a
    by_cases ha : a ∈ s <;> simp [κ, Kernel.piecewise_apply, ha]
  have hξ : ρ.IsCondKernel (η + κ) := by
    refine ⟨inferInstance, ?_⟩
    rw [compProd_add_right, hκ, ← compProd_add_left, compProd_congr_measure hμ,
      ρ.disintegrate η]
  have hprob : ¬ (∀ᵐ a ∂ρ.fst, IsProbabilityMeasure ((η + κ) a)) := by
    intro he
    apply hpos.ne'
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [he] with a ha has
    have hm := ha.measure_univ
    simp [κ, Kernel.piecewise_apply, has] at hm
  refine ⟨η + κ, inferInstance, hξ, hprob, fun he ↦ hprob ?_⟩
  filter_upwards [he] with a ha
  rw [ha]
  infer_instance

end MeasureTheory.Measure
