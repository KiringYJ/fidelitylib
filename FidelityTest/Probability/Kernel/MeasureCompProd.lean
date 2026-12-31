/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.MeasureTheory.Measure.Decomposition.Exhaustion
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# The section criterion and its limits

The diagonal examples take a set outside the completion of a finite Borel measure.
For the pure base we also assume that projections of Borel sets are null-measurable
for that measure. The examples isolate the measure-theoretic consequences of those inputs.
-/

open scoped ENNReal
open Function ProbabilityTheory Set

namespace MeasureTheory.Measure

section Domain

variable {α β : Type*} [SigmaAlgebra α] [SigmaAlgebra β] {μ ν ξ : Measure α}
  {κ η : Kernel α β}

example [SFinite μ] :
    μ.HasCompProd κ ↔
      (∀ ⦃s : Set (α × β)⦄, MeasurableSet s →
        AEMeasurable (fun a ↦ κ a (Prod.mk a ⁻¹' s)) (μ.restrict μ.sigmaFiniteSet)) ∧
      ∀ ⦃s : Set (α × β)⦄, MeasurableSet s →
        ∃ g : α → ℝ≥0∞, Measurable g ∧ g ≤ (fun a ↦ κ a (Prod.mk a ⁻¹' s)) ∧
          support g =ᵐ[μ.restrict μ.sigmaFiniteSetᶜ] support (fun a ↦ κ a (Prod.mk a ⁻¹' s)) := by
  have : SigmaFinite (μ.restrict μ.sigmaFiniteSetᶜᶜ) := by rw [compl_compl]; infer_instance
  simpa only [compl_compl] using hasCompProd_iff_of_sFinite (μ := μ) (κ := κ)
    measurableSet_sigmaFiniteSet.compl (fun s _ ↦ restrict_compl_sigmaFiniteSet_eq_zero_or_top μ s)

example [SigmaFinite μ] [SigmaFinite ν] [μ.HasCompProd κ] [ν.HasCompProd η]
    (h : μ ⊗ₘ κ ⟂ₘ ν ⊗ₘ η) (hμ : ξ ≪ μ) (hν : ξ ≪ ν) :
    letI := hμ.hasCompProd κ
    letI := hν.hasCompProd η
    ξ ⊗ₘ κ ⟂ₘ ξ ⊗ₘ η :=
  mutuallySingular_compProd_iff.mp h ξ hμ hν

example [SigmaFinite μ] [SigmaFinite ν] [μ.HasCompProd κ] [ν.HasCompProd η]
    (h : μ ⊗ₘ κ ⟂ₘ ν ⊗ₘ η) (hac : μ ≪ ν) :
    letI := hac.hasCompProd η
    μ ⊗ₘ κ ⟂ₘ μ ⊗ₘ η :=
  hac.mutuallySingular_compProd_iff.mp h

-- Zero rows erase the base measure.
example [NeZero μ] : μ ⊗ₘ (0 : Kernel α β) ≪ (0 : Measure α) ⊗ₘ (0 : Kernel α β) ∧
    ¬ μ ≪ 0 := by
  simp [absolutelyContinuous_zero_iff, NeZero.ne μ]

end Domain

example {α β : Type*} [SigmaAlgebra α] [SigmaAlgebra β] {μ ξ : Measure α}
    [SigmaFinite μ] (κ : Kernel α β) [μ.HasCompProd κ] (h : ξ ≪ μ) :
    ξ.HasCompProd κ :=
  h.hasCompProd κ

variable {ρ : Measure ℝ} {T : Set ℝ}

private lemma diagonal_fiber (a : ℝ) : Prod.mk a ⁻¹' diagonal ℝ = {a} := by
  ext b
  exact eq_comm

private lemma diagonal_count (hT : ¬ NullMeasurableSet T ρ) :
    ¬ AEMeasurable (fun a ↦ count.restrict T (Prod.mk a ⁻¹' diagonal ℝ))
      ρ := by
  intro h
  apply hT
  have hpre : (fun a ↦ count.restrict T (Prod.mk a ⁻¹' diagonal ℝ)) ⁻¹' {1} = T := by
    ext a
    rw [mem_preimage, mem_singleton_iff, diagonal_fiber, restrict_apply (measurableSet_singleton a)]
    by_cases ha : a ∈ T <;> simp [ha]
  exact hpre ▸ h.nullMeasurableSet_preimage (measurableSet_singleton 1)

private lemma diagonal_count_add (hT : ¬ NullMeasurableSet T ρ) :
    ¬ AEMeasurable (fun a ↦ (count.restrict T + count : Measure ℝ) (Prod.mk a ⁻¹' diagonal ℝ))
      ρ := by
  intro h
  apply hT
  have hpre : (fun a ↦ (count.restrict T + count : Measure ℝ) (Prod.mk a ⁻¹' diagonal ℝ)) ⁻¹'
      {1 + 1} = T := by
    ext a
    rw [mem_preimage, mem_singleton_iff, diagonal_fiber, add_apply,
      count_singleton, ENNReal.add_left_inj ENNReal.one_ne_top,
      restrict_apply (measurableSet_singleton a)]
    by_cases ha : a ∈ T <;> simp [ha]
  exact hpre ▸ h.nullMeasurableSet_preimage (measurableSet_singleton (1 + 1))

private lemma projected_support {s : Set (ℝ × ℝ)} :
    support (fun a ↦ (count.restrict T + count : Measure ℝ) (Prod.mk a ⁻¹' s)) = Prod.fst '' s := by
  ext a
  rw [mem_support, add_apply]
  constructor
  · intro h
    by_contra hn
    have hempty : Prod.mk a ⁻¹' s = ∅ := eq_empty_of_forall_notMem fun b hb ↦ hn ⟨(a, b), hb, rfl⟩
    simp [hempty] at h
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    exact ne_of_gt (lt_of_lt_of_le (pos_of_ne_zero (count_ne_zero ⟨b, hab⟩)) le_add_self)

example [IsFiniteMeasure ρ] (hT : ¬ NullMeasurableSet T ρ) :
    ρ ≪ count ∧ (count : Measure ℝ).HasCompProd (Kernel.const ℝ (count.restrict T)) ∧
      ¬ ρ.HasCompProd (Kernel.const ℝ (count.restrict T)) := by
  refine ⟨fun s hs ↦ ?_, inferInstance, fun h ↦ diagonal_count hT ?_⟩
  · rw [count_eq_zero_iff] at hs
    rw [hs, measure_empty]
  · exact HasCompProd.aemeasurable (κ := Kernel.const ℝ (count.restrict T)) measurableSet_diagonal

private lemma hasCompProd_diagonal
    (hproj : ∀ ⦃s : Set (ℝ × ℝ)⦄, MeasurableSet s → NullMeasurableSet (Prod.fst '' s) ρ) :
    ((∞ : ℝ≥0∞) • ρ).HasCompProd (Kernel.const ℝ (count.restrict T + count)) := by
  refine HasCompProd.of_support_ae_eq ?_ ?_
  · intro s _
    by_cases hs : ρ s = 0 <;> simp [hs]
  · intro s hs
    obtain ⟨u, hus, hu, he⟩ := (hproj hs).exists_measurable_subset_ae_eq
    refine ⟨u.indicator (fun _ ↦ 1), measurable_const.indicator hu, ?_, ?_⟩
    · intro a
      by_cases ha : a ∈ u
      · obtain ⟨⟨x, b⟩, hb, rfl⟩ := hus ha
        rw [indicator_of_mem ha]
        change 1 ≤ (count.restrict T + count : Measure ℝ) (Prod.mk x ⁻¹' s)
        rw [add_apply, ← count_singleton b]
        have hsub : {b} ⊆ Prod.mk x ⁻¹' s := singleton_subset_iff.mpr hb
        exact (measure_mono (μ := (count : Measure ℝ)) hsub).trans le_add_self
      · rw [indicator_of_notMem ha]
        exact zero_le
    · simp only [Kernel.const_apply, projected_support, support_indicator,
        support_const one_ne_zero, inter_univ]
      exact ae_smul_measure he (∞ : ℝ≥0∞)

example [IsFiniteMeasure ρ] (hT : ¬ NullMeasurableSet T ρ)
    (hproj : ∀ ⦃s : Set (ℝ × ℝ)⦄, MeasurableSet s → NullMeasurableSet (Prod.fst '' s) ρ) :
    let μ := (∞ : ℝ≥0∞) • ρ
    let κ := Kernel.const ℝ (count.restrict T + count)
    SFinite μ ∧ ρ ≪ μ ∧ μ ≪ ρ ∧ μ.HasCompProd κ ∧ ¬ ρ.HasCompProd κ ∧
      ¬ AEMeasurable (fun a ↦ κ a (Prod.mk a ⁻¹' diagonal ℝ)) μ := by
  intro μ κ
  refine ⟨inferInstance, absolutelyContinuous_smul ENNReal.top_ne_zero, smul_absolutelyContinuous,
    hasCompProd_diagonal hproj, fun h ↦ diagonal_count_add hT ?_, ?_⟩
  · exact HasCompProd.aemeasurable (κ := κ) measurableSet_diagonal
  · exact fun h ↦ diagonal_count_add hT ((aemeasurable_smul_measure_iff ENNReal.top_ne_zero).mp h)

example [IsProbabilityMeasure ρ] : ρ ≤ count := by
  refine Measure.le_iff'.mpr fun s ↦ ?_
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · apply prob_le_one.trans
    rw [← count_singleton x]
    exact measure_mono (singleton_subset_iff.mpr hx)

example : ρ ≤ (∞ : ℝ≥0∞) • ρ := by
  refine Measure.le_iff'.mpr fun s ↦ ?_
  by_cases hs : ρ s = 0 <;> simp [hs]

end MeasureTheory.Measure
