/-
Copyright (c) 2019 Zhouhang Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhouhang Zhou, Yury Kudryashov, Sébastien Gouëzel, Rémy Degenne, Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Continuity
public import Mathlib.MeasureTheory.Integral.Bochner.Holder
public import Mathlib.MeasureTheory.Integral.Bochner.EvaluateMeasure

/-!
# Bochner integration

`Integrable f μ` supplies an L¹ class, hence an integral in the completion.
`HasBochnerIntegral f v μ` specifies a target value by its image in that completion.
The notation `∫ x, f x ∂μ` requires `BochnerIntegralExists f μ`. In a complete space
integrability suffices. For a set integral the same obligation is checked against the
restriction, independently of whether the integral over the whole space exists.

See `Mathlib.MeasureTheory.Integral.Bochner.Dyadic` for the completeness criterion and
`Mathlib.MeasureTheory.Integral.Bochner.Fubini` for a.e. classes of section integrals.
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped Topology ENNReal

namespace MeasureTheory

variable {α E : Type*} {m : SigmaAlgebra α} {μ ν : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {f g : α → E}

theorem SimpleFunc.integral_eq_sum (s : SimpleFunc α E) (hs : Integrable s μ) :
    MeasureTheory.integral μ s (s.bochnerIntegralExists hs) =
      ∑ x ∈ s.nonzeroRange, μ.real (s.finiteFiber hs x.val x.property) • x.val :=
  (s.integral_eq_integral hs).symm.trans (s.integral_eq μ hs)

theorem tendsto_integral_approxOn_of_measurable [SigmaAlgebra E] [BorelSpace E]
    {s : Set E} [SeparableSpace s] (hf : BochnerIntegralExists f μ) (hfm : Measurable f)
    (hs : ∀ᵐ x ∂μ, f x ∈ closure s) {y₀ : E} (h₀ : y₀ ∈ s) (h₀i : Integrable (fun _ ↦ y₀) μ) :
    Tendsto (fun n ↦ (SimpleFunc.approxOn f hfm s y₀ h₀ n).integral μ
      (SimpleFunc.integrable_approxOn hfm hf.integrable h₀ h₀i n))
      atTop (𝓝 (integral μ f hf)) :=
  (Measure.FiniteEvent.hasIntegral_weightedSMul_iff.mpr
    (hasBochnerIntegral_integral hf)).tendsto_approxOn_of_measurable hfm hs h₀ h₀i

theorem tendsto_integral_approxOn_of_measurable_of_range_subset
    [SigmaAlgebra E] [BorelSpace E] (hfm : Measurable f) (hf : BochnerIntegralExists f μ)
    (s : Set E) [SeparableSpace s] (hs : range f ∪ {0} ⊆ s) :
    Tendsto (fun n ↦ (SimpleFunc.approxOn f hfm s 0 (hs <| by simp) n).integral μ
      (SimpleFunc.integrable_approxOn hfm hf.integrable (hs (mem_union_right _ rfl))
        (integrable_zero _ _ _) n)) atTop (𝓝 (integral μ f hf)) :=
  tendsto_integral_approxOn_of_measurable hf hfm
    (.of_forall fun x ↦ subset_closure (hs (mem_union_left _ (mem_range_self x))))
    _ (integrable_zero _ _ _)

theorem integral_mono_measure [PartialOrder E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]
    [OrderClosedTopology E] (hle : μ ≤ ν) (hf : 0 ≤ᵐ[ν] f)
    (hi : BochnerIntegralExists f ν) (hj : BochnerIntegralExists f μ) :
    integral μ f hj ≤ integral ν f hi := by
  borelize E
  obtain ⟨g, hg, hg_nonneg, hfg⟩ := hi.integrable.1.exists_stronglyMeasurable_range_subset
    isClosed_Ici.measurableSet (Set.nonempty_Ici (a := 0)) hf
  rw [integral_congr_ae (ae_mono hle hfg) hj, integral_congr_ae hfg hi]
  have _ := hg.separableSpace_range_union_singleton (b := 0)
  apply le_of_tendsto_of_tendsto'
    (tendsto_integral_approxOn_of_measurable_of_range_subset hg.measurable
      (hj.congr (ae_mono hle hfg)) _ le_rfl)
    (tendsto_integral_approxOn_of_measurable_of_range_subset hg.measurable
      (hi.congr hfg) _ le_rfl)
  exact fun n ↦ SimpleFunc.integral_mono_measure
    (Eventually.of_forall <| SimpleFunc.approxOn_range_nonneg hg_nonneg n) hle
    (SimpleFunc.integrable_approxOn_range _ (hi.integrable.congr hfg) n)

theorem norm_integral_le_of_norm_le_const [IsFiniteMeasure μ] {C : ℝ}
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) (hf : BochnerIntegralExists f μ := by bochner_integral_exists) :
    ‖integral μ f hf‖ ≤ C * μ.real univ := by
  refine (norm_integral_le_of_norm_le (integrable_const C) h hf).trans_eq ?_
  rw [integral_const, smul_eq_mul, mul_comm]

theorem integral_const_mul {L : Type*} [RCLike L] (r : L) (f : α → L)
    (hf : BochnerIntegralExists f μ := by bochner_integral_exists) :
    integral μ (fun x ↦ r * f x) (hf.choose_spec.smul_of_comm r).bochnerIntegralExists =
      r * integral μ f hf :=
  integral_smul r f hf

theorem integral_mul_const {L : Type*} [RCLike L] (r : L) (f : α → L)
    (hf : BochnerIntegralExists f μ := by bochner_integral_exists) :
    integral μ (fun x ↦ f x * r) (by
      simp_rw [mul_comm _ r]
      exact (hf.choose_spec.smul_of_comm r).bochnerIntegralExists) = integral μ f hf * r := by
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  simp_rw [mul_comm _ r]
  exact (hasBochnerIntegral_integral hf).smul_of_comm r

theorem integral_div {L : Type*} [RCLike L] (r : L) (f : α → L) {hr : IsUnit r}
    (hf : BochnerIntegralExists f μ := by bochner_integral_exists) :
    integral μ (fun x ↦ f x / r) (by
      simp_rw [div_eq_mul_inv₀, mul_comm _ (Checked.inv r hr)]
      exact (hf.choose_spec.smul_of_comm (Checked.inv r hr)).bochnerIntegralExists) =
      integral μ f hf / r := by
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  simp_rw [div_eq_mul_inv₀, mul_comm _ (Checked.inv r hr)]
  exact (hasBochnerIntegral_integral hf).smul_of_comm (Checked.inv r hr)

theorem integral_eq_integral_pos_part_sub_integral_neg_part {f : α → ℝ} (hf : Integrable f μ) :
    integral μ f hf.bochnerIntegralExists =
      integral μ (fun x ↦ (Real.toNNReal (f x) : ℝ)) hf.real_toNNReal.bochnerIntegralExists -
      integral μ (fun x ↦ (Real.toNNReal (-f x) : ℝ))
        hf.neg.real_toNNReal.bochnerIntegralExists := by
  have hp := hasBochnerIntegral_integral hf.real_toNNReal.bochnerIntegralExists
  have hn := hasBochnerIntegral_integral hf.neg.real_toNNReal.bochnerIntegralExists
  exact ((hp.sub hn).congr (g := f) (ae_of_all _ fun x ↦ by simp)).integral_eq

theorem integral_abs_eq_two_mul_integral_posPart_sub_integral {f : α → ℝ} (hf : Integrable f μ) :
    integral μ (fun x ↦ |f x|) hf.norm.bochnerIntegralExists =
      2 * integral μ (fun x ↦ (f x)⁺) hf.pos_part.bochnerIntegralExists - ∫ x, f x ∂μ := by
  have hp := hasBochnerIntegral_integral hf.pos_part.bochnerIntegralExists
  have h := (hp.smul 2).sub (hasBochnerIntegral_integral hf.bochnerIntegralExists)
  refine (h.congr (g := fun x ↦ |f x|) (ae_of_all _ fun x ↦ ?_)).integral_eq
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  grind

theorem integral_abs_eq_two_mul_integral_negPart_add_integral {f : α → ℝ} (hf : Integrable f μ) :
    integral μ (fun x ↦ |f x|) hf.norm.bochnerIntegralExists =
      2 * integral μ (fun x ↦ (f x)⁻) hf.neg_part.bochnerIntegralExists + ∫ x, f x ∂μ := by
  have hp := hasBochnerIntegral_integral hf.neg_part.bochnerIntegralExists
  have h := (hp.smul 2).add (hasBochnerIntegral_integral hf.bochnerIntegralExists)
  refine (h.congr (g := fun x ↦ |f x|) (ae_of_all _ fun x ↦ ?_)).integral_eq
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  grind

end MeasureTheory
