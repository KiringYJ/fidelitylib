/-
Copyright (c) 2019 Zhouhang Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhouhang Zhou, Yury Kudryashov, Sébastien Gouëzel, Rémy Degenne
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Evaluation
public import Mathlib.MeasureTheory.Integral.Bochner.Convergence
public import Mathlib.MeasureTheory.Integral.Bochner.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Measure

/-!
# Evaluation laws for the Bochner integral

Each occurrence of a Bochner integral carries its existence evidence. Linearity and
order laws follow from their relational forms, including for incomplete targets.
-/

@[expose] public section

noncomputable section

open Filter ENNReal Set Topology
open scoped NNReal ENNReal MeasureTheory

namespace MeasureTheory

variable {α E : Type*} {m : SigmaAlgebra α} {μ ν : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {f g : α → E}

theorem integral_add_measure (hμ : BochnerIntegralExists f μ)
    (hν : BochnerIntegralExists f ν) :
    integral (μ + ν) f (hμ.add_measure hν) = integral μ f + integral ν f :=
  ((hasBochnerIntegral_integral hμ).add_measure (hasBochnerIntegral_integral hν)).integral_eq

theorem integral_zero' : integral μ (0 : α → E) = 0 :=
  HasBochnerIntegral.zero.integral_eq

theorem setIntegral_measure_zero (f : α → E) {s : Set α} (hs : μ s = 0) :
    integral (μ.restrict s) f (by rw [Measure.restrict_eq_zero.mpr hs]; bochner_integral_exists) =
      0 := by
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  rw [Measure.restrict_eq_zero.mpr hs]
  exact hasBochnerIntegral_zero_measure f

theorem integral_dirac [MeasurableSingletonClass α] (f : α → E) (a : α) :
    integral (Measure.dirac a) f
      ((hasBochnerIntegral_const (μ := Measure.dirac a) (f a)).congr
        (ae_eq_dirac f).symm).bochnerIntegralExists = f a :=
  integral_eq_const (ae_eq_dirac f)

theorem tendsto_integral_of_L1 {ι : Type*} {F : ι → α → E} {l : Filter ι}
    (hf : BochnerIntegralExists f μ) (hF : ∀ i, BochnerIntegralExists (F i) μ)
    (hlim : Tendsto (fun i ↦ ∫⁻ x, ‖F i x - f x‖ₑ ∂μ) l (𝓝 0)) :
    Tendsto (fun i ↦ integral μ (F i) (hF i)) l (𝓝 (integral μ f hf)) :=
  (hasBochnerIntegral_integral hf).tendsto_of_L1
    (.of_forall fun i ↦ hasBochnerIntegral_integral (hF i)) hlim

section Order

variable [PartialOrder E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] [ClosedIciTopology E]

lemma integral_nonneg_of_ae (hf : 0 ≤ᵐ[μ] f)
    (hi : BochnerIntegralExists f μ := by bochner_integral_exists) : 0 ≤ ∫ x, f x ∂μ :=
  (hasBochnerIntegral_integral hi).nonneg hf

lemma integral_nonneg (hf : 0 ≤ f)
    (hi : BochnerIntegralExists f μ := by bochner_integral_exists) : 0 ≤ ∫ x, f x ∂μ :=
  integral_nonneg_of_ae (ae_of_all _ hf) hi

lemma integral_nonpos_of_ae (hf : f ≤ᵐ[μ] 0)
    (hi : BochnerIntegralExists f μ := by bochner_integral_exists) : (∫ x, f x ∂μ) ≤ 0 :=
  (hasBochnerIntegral_integral hi).nonpos hf

lemma integral_nonpos (hf : f ≤ 0)
    (hi : BochnerIntegralExists f μ := by bochner_integral_exists) : (∫ x, f x ∂μ) ≤ 0 :=
  integral_nonpos_of_ae (ae_of_all _ hf) hi

lemma integral_mono_ae (hf : BochnerIntegralExists f μ) (hg : BochnerIntegralExists g μ)
    (h : f ≤ᵐ[μ] g) : (∫ x, f x ∂μ) ≤ ∫ x, g x ∂μ :=
  (hasBochnerIntegral_integral hf).mono (hasBochnerIntegral_integral hg) h

@[gcongr, mono]
lemma integral_mono (hf : BochnerIntegralExists f μ) (hg : BochnerIntegralExists g μ)
    (h : f ≤ g) : (∫ x, f x ∂μ) ≤ ∫ x, g x ∂μ :=
  integral_mono_ae hf hg (ae_of_all _ h)

end Order

/-- The Bochner integral of a real-valued function `f : α → ℝ` is the difference between the
  integral of the positive part of `f` and the integral of the negative part of `f`. -/
theorem integral_eq_lintegral_pos_part_sub_lintegral_neg_part {f : α → ℝ} (hf : Integrable f μ) :
    ∫ a, f a ∂μ =
      ENNReal.toReal (∫⁻ a, .ofReal (f a) ∂μ) - ENNReal.toReal (∫⁻ a, .ofReal (-f a) ∂μ) := by
  let f₁ := hf.toL1 f
  -- Go to the `L¹` space
  have eq₁ : ENNReal.toReal (∫⁻ a, ENNReal.ofReal (f a) ∂μ) = ‖Lp.posPart f₁‖ := by
    rw [L1.norm_def]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [Lp.coeFn_posPart f₁, hf.coeFn_toL1] with _ h₁ h₂
    rw [h₁, h₂, ENNReal.ofReal]
    congr 1
    apply NNReal.eq
    rw [Real.nnnorm_of_nonneg (le_max_right _ _)]
    rw [Real.coe_toNNReal', NNReal.coe_mk]
  -- Go to the `L¹` space
  have eq₂ : ENNReal.toReal (∫⁻ a, ENNReal.ofReal (-f a) ∂μ) = ‖Lp.negPart f₁‖ := by
    rw [L1.norm_def]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [Lp.coeFn_negPart f₁, hf.coeFn_toL1] with _ h₁ h₂
    rw [h₁, h₂, ENNReal.ofReal]
    congr 1
    apply NNReal.eq
    simp only [Real.coe_toNNReal', coe_nnnorm, nnnorm_neg]
    rw [Real.norm_of_nonpos (min_le_right _ _), ← max_neg_neg, neg_zero]
  rw [eq₁, eq₂, integral_eq _ hf]
  exact L1.integral_eq_norm_posPart_sub _

theorem integral_eq_lintegral_of_nonneg_ae {f : α → ℝ} (hf : 0 ≤ᵐ[μ] f)
    (hfi : Integrable f μ) :
    ∫ a, f a ∂μ = ENNReal.toReal (∫⁻ a, ENNReal.ofReal (f a) ∂μ) := by
  have hfm := hfi.aestronglyMeasurable
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hfi]
    have h_min : ∫⁻ a, ENNReal.ofReal (-f a) ∂μ = 0 := by
      rw [lintegral_eq_zero_iff']
      · refine hf.mono ?_
        simp only [Pi.zero_apply]
        intro a h
        simp only [h, neg_nonpos, ofReal_eq_zero]
      · exact measurable_ofReal.comp_aemeasurable hfm.aemeasurable.neg
    rw [h_min, toReal_zero, _root_.sub_zero]

theorem integral_norm_eq_lintegral_enorm {P : Type*} [NormedAddCommGroup P] {f : α → P}
    (hf : Integrable f μ) : ∫ x, ‖f x‖ ∂μ = (∫⁻ x, ‖f x‖ₑ ∂μ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae _ hf.norm]
  · simp_rw [ofReal_norm]
  · filter_upwards; simp_rw [Pi.zero_apply, norm_nonneg, imp_true_iff]

theorem ofReal_integral_norm_eq_lintegral_enorm {P : Type*} [NormedAddCommGroup P] {f : α → P}
    (hf : Integrable f μ) : ENNReal.ofReal (∫ x, ‖f x‖ ∂μ) = ∫⁻ x, ‖f x‖ₑ ∂μ := by
  rw [integral_norm_eq_lintegral_enorm hf, ENNReal.ofReal_toReal]
  exact lt_top_iff_ne_top.mp (hasFiniteIntegral_iff_enorm.mpr hf.2)

end MeasureTheory
