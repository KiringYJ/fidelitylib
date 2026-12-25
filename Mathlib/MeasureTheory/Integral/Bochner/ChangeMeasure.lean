/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.FiniteEvent
public import Mathlib.MeasureTheory.Integral.FiniteEventMap

/-!
# Changes of measure for Bochner integrals

Compute the Bochner integral via the finite-event action of real mass on vectors.
Multiplication by a finite nonzero scalar preserves and reflects target-valued existence.
For the infinite multiple the exact domain consists of functions that vanish almost everywhere.
A measurable embedding preserves and reflects both integrability and the target value.
-/

public section

open Filter UniformSpace
open scoped ENNReal NNReal

namespace MeasureTheory

variable {α β E : Type*} {m : SigmaAlgebra α} {m' : SigmaAlgebra β}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β}
  {f : α → E} {v : E} {c : ℝ≥0∞}

namespace Measure.FiniteEvent

theorem completedToL1_weightedSMul :
    (dominated_weightedSMul E μ).completedToL1 = L1.completedIntegral := by
  apply (dominated_weightedSMul E μ).completed.toL1_unique
  intro s x
  rw [L1.completedIntegral_indicatorConstLp]
  rfl

/-- The finite-event action on simple functions and the completion integral specify the same
relation without a completeness assumption. -/
theorem hasIntegral_weightedSMul_iff :
    (dominated_weightedSMul E μ).HasIntegral f v ↔ HasBochnerIntegral f v μ := by
  constructor
  · intro h
    refine ⟨h.integrable, ?_⟩
    rw [← completedToL1_weightedSMul]
    exact h.completedToL1_eq
  · intro h
    refine ⟨h.integrable, ?_⟩
    rw [completedToL1_weightedSMul, h.completedIntegral_eq]

end Measure.FiniteEvent

open Measure.FiniteEvent

theorem Integrable.completedIntegral_smul_measure (hf : Integrable f μ) (hc : c ≠ ∞) :
    L1.completedIntegral ((hf.smul_measure hc).toL1 f) =
      c.toReal • L1.completedIntegral (hf.toL1 f) := by
  have hT := (dominated_weightedSMul E μ).smul c.toReal
  have hL : hT.completedToL1 = c.toReal • L1.completedIntegral := by
    apply hT.completed.toL1_unique
    intro s x
    rw [_root_.smul_apply, L1.completedIntegral_indicatorConstLp]
    exact (Completion.coe_smul c.toReal (μ.real s • x)).symm
  have hU := dominated_weightedSMul E (c • μ)
  have he : hT.completedToL1 = hU.completedToL1.comp (L1.toL1OfMeasureLE hc le_rfl) := by
    apply hT.completedToL1_eq_comp_of_measure_le_smul hU
    intro s
    ext x
    simp only [_root_.smul_apply, Measure.FiniteEvent.weightedSMul_apply, coe_ofLE,
      coe_smulMeasure, measureReal_ennreal_smul_apply, smul_smul]
  have h := congrArg (fun L : (α →₁[μ] E) →L[ℝ] Completion E ↦ L (hf.toL1 f)) (he.symm.trans hL)
  simpa only [ContinuousLinearMap.comp_apply, L1.toL1OfMeasureLE_toL1, _root_.smul_apply,
    completedToL1_weightedSMul] using h

theorem HasBochnerIntegral.smul_measure (hf : HasBochnerIntegral f v μ) (hc : c ≠ ∞) :
    HasBochnerIntegral f (c.toReal • v) (c • μ) := by
  refine ⟨hf.integrable.smul_measure hc, ?_⟩
  rw [hf.integrable.completedIntegral_smul_measure hc, hf.completedIntegral_eq, Completion.coe_smul]

theorem HasBochnerIntegral.smul_nnreal_measure (hf : HasBochnerIntegral f v μ) (r : ℝ≥0) :
    HasBochnerIntegral f (r • v) (r • μ) :=
  hf.smul_measure (c := r) ENNReal.coe_ne_top

theorem BochnerIntegralExists.smul_measure (hf : BochnerIntegralExists f μ) (hc : c ≠ ∞) :
    BochnerIntegralExists f (c • μ) :=
  (hf.choose_spec.smul_measure hc).bochnerIntegralExists

theorem bochnerIntegralExists_smul_measure_iff (h₀ : c ≠ 0) (hc : c ≠ ∞) :
    BochnerIntegralExists f (c • μ) ↔ BochnerIntegralExists f μ := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.smul_measure hc⟩
  simpa only [smul_smul, ENNReal.inv_mul_cancel h₀ hc, one_smul] using
    hf.smul_measure (ENNReal.inv_ne_top.mpr h₀)

theorem HasBochnerIntegral.zero_measure : HasBochnerIntegral f 0 (0 : Measure α) :=
  HasBochnerIntegral.zero.congr (by simp [EventuallyEq])

@[simp]
theorem bochnerIntegralExists_zero_measure : BochnerIntegralExists f (0 : Measure α) :=
  HasBochnerIntegral.zero_measure.bochnerIntegralExists

omit [NormedSpace ℝ E] in
theorem integrable_top_smul_measure_iff :
    Integrable f ((∞ : ℝ≥0∞) • μ) ↔ f =ᵐ[μ] 0 := by
  constructor
  · intro hf
    have hz : (∫⁻ x, ‖f x‖ₑ ∂(∞ : ℝ≥0∞) • μ) = 0 := by
      have h := hf.hasFiniteIntegral.ne
      rw [lintegral_smul_measure, smul_eq_mul] at h ⊢
      by_cases h₀ : (∫⁻ x, ‖f x‖ₑ ∂μ) = 0
      · rw [h₀, mul_zero]
      · exact (h (ENNReal.top_mul h₀)).elim
    have h := (lintegral_eq_zero_iff' hf.aestronglyMeasurable.enorm).mp hz
    rw [Measure.ae_ennreal_smul_measure_eq ENNReal.top_ne_zero] at h
    exact h.mono fun x hx ↦ enorm_eq_zero.mp hx
  · intro hf
    exact (integrable_zero _ _ _).congr (Measure.ae_smul_measure hf.symm _)

/-- Infinite scaling admits just the a.e. zero functions, and the only value is zero. -/
theorem hasBochnerIntegral_top_smul_measure_iff :
    HasBochnerIntegral f v ((∞ : ℝ≥0∞) • μ) ↔ f =ᵐ[μ] 0 ∧ v = 0 := by
  constructor
  · intro hf
    have h := integrable_top_smul_measure_iff.mp hf.integrable
    exact ⟨h, hf.unique (HasBochnerIntegral.zero.congr (Measure.ae_smul_measure h.symm _))⟩
  · rintro ⟨h, rfl⟩
    exact HasBochnerIntegral.zero.congr (Measure.ae_smul_measure h.symm _)

theorem bochnerIntegralExists_top_smul_measure_iff :
    BochnerIntegralExists f ((∞ : ℝ≥0∞) • μ) ↔ f =ᵐ[μ] 0 :=
  ⟨fun h ↦ integrable_top_smul_measure_iff.mp h.integrable,
    fun h ↦ ⟨0, hasBochnerIntegral_top_smul_measure_iff.mpr ⟨h, rfl⟩⟩⟩

theorem hasBochnerIntegral_smul_measure_iff (h₀ : c ≠ 0) (hc : c ≠ ∞) :
    HasBochnerIntegral f (c.toReal • v) (c • μ) ↔ HasBochnerIntegral f v μ := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.smul_measure hc⟩
  simpa only [smul_smul, ← ENNReal.toReal_mul, ENNReal.inv_mul_cancel h₀ hc, ENNReal.toReal_one,
    one_smul] using hf.smul_measure (ENNReal.inv_ne_top.mpr h₀)

@[simp]
theorem hasBochnerIntegral_zero_measure_iff :
    HasBochnerIntegral f v (0 : Measure α) ↔ v = 0 :=
  ⟨fun h ↦ h.unique HasBochnerIntegral.zero_measure, fun h ↦ h.symm ▸
    HasBochnerIntegral.zero_measure⟩

section Map

variable {φ : α → β} {g : β → E}

/-- Change of variables for a measurable map, without completeness of the target. -/
theorem hasBochnerIntegral_map_iff_of_measurable (hφ : Measurable φ)
    (hg : AEStronglyMeasurable g (μ.map φ hφ.aemeasurable)) :
    HasBochnerIntegral g v (μ.map φ hφ.aemeasurable) ↔ HasBochnerIntegral (g ∘ φ) v μ := by
  by_cases hi : Integrable (g ∘ φ) μ
  · rw [← hasIntegral_weightedSMul_iff, ← hasIntegral_weightedSMul_iff]
    refine (dominated_weightedSMul E μ).hasIntegral_iff_of_le_map
      (dominated_weightedSMul E _) hφ le_rfl ?_ hi hg
    intro s
    ext x
    simp only [Measure.FiniteEvent.weightedSMul_apply, coe_ofLE, coe_preimage,
      map_measureReal_apply hφ s.measurableSet]
  · exact ⟨fun h ↦ (hi (h.integrable.comp_measurable hφ)).elim, fun h ↦ (hi h.integrable).elim⟩

/-- The change of variables formula is independent of the chosen measurable representative. -/
theorem hasBochnerIntegral_map_iff (hφ : AEMeasurable φ μ)
    (hg : AEStronglyMeasurable g (μ.map φ hφ)) :
    HasBochnerIntegral g v (μ.map φ hφ) ↔ HasBochnerIntegral (g ∘ φ) v μ := by
  have hm : μ.map φ hφ = μ.map (hφ.mk φ) hφ.measurable_mk.aemeasurable :=
    Measure.map_congr hφ.ae_eq_mk hφ
  rw [hm] at hg ⊢
  rw [hasBochnerIntegral_map_iff_of_measurable hφ.measurable_mk hg]
  exact ⟨fun h ↦ h.congr (hφ.ae_eq_mk.symm.fun_comp g),
    fun h ↦ h.congr (hφ.ae_eq_mk.fun_comp g)⟩

theorem HasBochnerIntegral.comp_aemeasurable (hφ : AEMeasurable φ μ)
    (h : HasBochnerIntegral g v (μ.map φ hφ)) : HasBochnerIntegral (g ∘ φ) v μ :=
  (hasBochnerIntegral_map_iff hφ h.integrable.aestronglyMeasurable).mp h

theorem HasBochnerIntegral.map (h : HasBochnerIntegral (g ∘ φ) v μ) (hφ : AEMeasurable φ μ)
    (hg : AEStronglyMeasurable g (μ.map φ hφ)) : HasBochnerIntegral g v (μ.map φ hφ) :=
  (hasBochnerIntegral_map_iff hφ hg).mpr h

/-- Even when strong measurability under the pushforward is unknown, the exact obligation
is the conjunction of that condition with the integral relation for the composite. -/
theorem hasBochnerIntegral_map_iff_aestronglyMeasurable_and_comp (hφ : AEMeasurable φ μ) :
    HasBochnerIntegral g v (μ.map φ hφ) ↔
      AEStronglyMeasurable g (μ.map φ hφ) ∧ HasBochnerIntegral (g ∘ φ) v μ :=
  ⟨fun h ↦ ⟨h.integrable.aestronglyMeasurable, h.comp_aemeasurable hφ⟩,
    fun ⟨hg, h⟩ ↦ h.map hφ hg⟩

theorem bochnerIntegralExists_map_iff (hφ : AEMeasurable φ μ)
    (hg : AEStronglyMeasurable g (μ.map φ hφ)) :
    BochnerIntegralExists g (μ.map φ hφ) ↔ BochnerIntegralExists (g ∘ φ) μ :=
  exists_congr fun _ ↦ hasBochnerIntegral_map_iff hφ hg

theorem _root_.MeasurableEmbedding.hasBochnerIntegral_map_iff (hφ : MeasurableEmbedding φ) :
    HasBochnerIntegral g v (μ.map φ hφ.measurable.aemeasurable) ↔ HasBochnerIntegral (g ∘ φ) v μ :=
  ⟨fun h ↦ h.comp_aemeasurable hφ.measurable.aemeasurable, fun h ↦
    h.map hφ.measurable.aemeasurable
      (hφ.aestronglyMeasurable_map_iff.mpr h.integrable.aestronglyMeasurable)⟩

theorem _root_.MeasurableEmbedding.bochnerIntegralExists_map_iff (hφ : MeasurableEmbedding φ) :
    BochnerIntegralExists g (μ.map φ hφ.measurable.aemeasurable) ↔
      BochnerIntegralExists (g ∘ φ) μ :=
  exists_congr fun _ ↦ hφ.hasBochnerIntegral_map_iff

theorem MeasurePreserving.hasBochnerIntegral_comp_iff (hφ : MeasurePreserving φ μ ν)
    (hg : AEStronglyMeasurable g ν) :
    HasBochnerIntegral (g ∘ φ) v μ ↔ HasBochnerIntegral g v ν := by
  rw [← hφ.map_eq] at hg ⊢
  exact (hasBochnerIntegral_map_iff hφ.measurable.aemeasurable hg).symm

theorem HasBochnerIntegral.comp_measurePreserving (h : HasBochnerIntegral g v ν)
    (hφ : MeasurePreserving φ μ ν) : HasBochnerIntegral (g ∘ φ) v μ :=
  (hφ.hasBochnerIntegral_comp_iff h.integrable.aestronglyMeasurable).mpr h

end Map

end MeasureTheory
