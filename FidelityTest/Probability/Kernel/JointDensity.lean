/-
Copyright (c) 2027 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.Posterior

/-!
# Joint densities of identity experiments

Both data laws are σ-finite and both posteriors contain the identity kernel. The diagonal
indicator gives a density for integer counting measure, while the real diagonal is product-null.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

private lemma diagonal_section {α : Type*} (a : α) :
    Prod.mk a ⁻¹' diagonal α = {a} := by
  ext b
  exact eq_comm

example : Kernel.id ∈ (Kernel.id : Kernel ℤ ℤ)†Measure.count :=
  id_mem_posterior_id _

private lemma integer_joint : (Measure.count : Measure ℤ) ⊗ₘ Kernel.id =
    ((Measure.count : Measure ℤ).prod Measure.count).withDensity
      ((diagonal ℤ).indicator 1) := by
  have hd : MeasurableSet (diagonal ℤ) := measurableSet_diagonal
  rw [withDensity_indicator_one hd]
  ext s hs
  rw [Measure.compProd_apply hs, Measure.restrict_apply hs, Measure.prod_apply (hs.inter hd)]
  refine lintegral_congr fun a ↦ ?_
  rw [Kernel.id_apply, preimage_inter, diagonal_section,
    ← Measure.restrict_apply (measurable_prodMk_left hs), Measure.restrict_singleton]
  simp

-- The joint theorem works for every representative of the posterior class.
example {η : Kernel ℤ ℤ} (hη : η ∈ (Kernel.id : Kernel ℤ ℤ)†Measure.count) :
    ∀ᵐ b ∂(Measure.count : Measure ℤ), η b =
      Measure.count.withDensity (fun a ↦ (diagonal ℤ).indicator (1 : ℤ × ℤ → ℝ≥0∞) (a, b)) := by
  have h := integer_joint
  rw [Measure.prod_eq_productBySections (Measure.count : Measure ℤ)
    (Measure.count : Measure ℤ)] at h
  have hd : Measurable ((diagonal ℤ).indicator (1 : ℤ × ℤ → ℝ≥0∞)) :=
    measurable_const.indicator measurableSet_diagonal
  simpa using posterior_eq_of_jointDensity hη hd (by simpa using h)

-- Every reverse section gives the posterior at that observation.
example (b : ℤ) : (Kernel.id : Kernel ℤ ℤ) b =
    Measure.count.withDensity (fun a ↦ (diagonal ℤ).indicator (1 : ℤ × ℤ → ℝ≥0∞) (a, b)) := by
  change Kernel.id b = Measure.count.withDensity (({b} : Set ℤ).indicator 1)
  rw [Kernel.id_apply, withDensity_indicator_one (measurableSet_singleton b),
    Measure.restrict_singleton]
  simp

example : Kernel.id ∈ (Kernel.id : Kernel ℝ ℝ)†volume :=
  id_mem_posterior_id _

private lemma diagonal_null : ((volume : Measure ℝ).prod volume) (diagonal ℝ) = 0 := by
  rw [Measure.prod_apply measurableSet_diagonal]
  simp [diagonal_section]

example : (volume : Measure ℝ) ⊗ₘ Kernel.id ⟂ₘ (volume : Measure ℝ).prod volume := by
  symm
  refine ⟨diagonal ℝ, measurableSet_diagonal, diagonal_null, ?_⟩
  rw [Measure.compProd_id, Measure.map_apply measurableSet_diagonal.compl
    measurable_diag.aemeasurable]
  simp [preimage, diagonal, Function.diag]

example : ¬ (volume : Measure ℝ) ⊗ₘ Kernel.id ≪ (volume : Measure ℝ).prod volume := by
  intro hac
  have h := hac diagonal_null
  rw [Measure.compProd_id, Measure.map_apply measurableSet_diagonal
    measurable_diag.aemeasurable] at h
  simp [preimage, diagonal, Function.diag] at h
