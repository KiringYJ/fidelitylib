/-
Copyright (c) 2023 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# Log-likelihood ratio

The log-likelihood ratio is an extended-real germ along the reference measure. Its
representative for a density `d` is `ENNReal.log ∘ d`, so zero and infinite likelihoods
give the two infinite endpoints. When the numerator is σ-finite and absolutely continuous
with respect to the reference measure, the density is finite and positive almost everywhere
for the numerator. In that case the real integrals below use `fun x ↦ log (d x).toReal`
on that conull set. No version of the density is selected.
-/

@[expose] public section

open Real

open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {α : Type*} {mα : SigmaAlgebra α} {μ ν : Measure α} {f : α → ℝ}
  {d e : α → ℝ≥0∞}

/-- Extended-real logarithm of the Radon–Nikodym derivative germ. -/
noncomputable def llr (μ ν : Measure α) [μ.HasUniqueRNDeriv ν] : Filter.Germ (ae ν) EReal :=
  Filter.Germ.map ENNReal.log (μ.rnDeriv ν)

lemma Measure.IsRNDeriv.mem_llr [μ.HasUniqueRNDeriv ν] (hd : μ.IsRNDeriv ν d) :
    (ENNReal.log ∘ d) ∈ llr μ ν := by
  rw [llr, Filter.Germ.eq_coe_of_mem hd.mem_rnDeriv]
  exact Filter.Germ.coe_mem _

/-- Exponentiating the extended log-likelihood ratio recovers the derivative, including
on the sets where the density vanishes or is infinite. -/
lemma exp_llr (μ ν : Measure α) [μ.HasUniqueRNDeriv ν] :
    Filter.Germ.map EReal.exp (llr μ ν) = μ.rnDeriv ν := by
  obtain ⟨d, hd, hmem⟩ := Measure.exists_isRNDeriv_mem μ ν
  rw [Filter.Germ.eq_coe_of_mem hd.mem_llr, Filter.Germ.eq_coe_of_mem hmem, Filter.Germ.map_coe]
  exact Filter.Germ.coe_eq.2 (ae_of_all _ fun _ ↦ ENNReal.exp_log _)

lemma llr_self (μ : Measure α) [μ.HasUniqueRNDeriv μ] : llr μ μ = 0 := by
  rw [Filter.Germ.eq_coe_of_mem (Measure.IsRNDeriv.self μ).mem_llr]
  have h : ENNReal.log ∘ (1 : α → ℝ≥0∞) = 0 := by ext; simp
  rw [h]
  rfl

/-- The real logarithm agrees with the extended one almost everywhere for the numerator. -/
lemma Measure.IsRNDeriv.log_eq_real [SigmaFinite μ] (hd : μ.IsRNDeriv ν d) (hμν : μ ≪ ν) :
    ENNReal.log ∘ d =ᵐ[μ] fun x ↦ (log (d x).toReal : EReal) := by
  filter_upwards [hd.pos hμν, hμν.ae_le hd.ae_ne_top] with x hx hy
  exact ENNReal.log_pos_real hx.ne' hy

lemma exp_llr_of_ac [SigmaFinite μ] (hd : μ.IsRNDeriv ν d) (hμν : μ ≪ ν) :
    (fun x ↦ exp (log (d x).toReal)) =ᵐ[μ] fun x ↦ (d x).toReal := by
  filter_upwards [hd.pos hμν, hμν.ae_le hd.ae_ne_top] with x hx hy
  exact exp_log (ENNReal.toReal_pos hx.ne' hy)

lemma exp_llr_of_ac' [SigmaFinite μ] (hd : μ.IsRNDeriv ν d) (hνμ : ν ≪ μ) :
    (fun x ↦ exp (log (d x).toReal)) =ᵐ[ν] fun x ↦ (d x).toReal := by
  filter_upwards [hd.pos_of_dominating hνμ, hd.ae_ne_top] with x hx hy
  exact exp_log (ENNReal.toReal_pos hx.ne' hy)

lemma neg_llr [SigmaFinite μ] (hd : μ.IsRNDeriv ν d) (he : ν.IsRNDeriv μ e) (hμν : μ ≪ ν) :
    (fun x ↦ -log (d x).toReal) =ᵐ[μ] fun x ↦ log (e x).toReal := by
  filter_upwards [hd.inv he hμν, hd.pos hμν, hμν.ae_le hd.ae_ne_top] with x hx hp ht
  have hRN := (ENNReal.toReal_pos hp.ne' ht).ne'.isUnit
  change (d x)⁻¹ = e x at hx
  rw [← hx, ENNReal.toReal_inv (ha := hRN), log_inv (hx := hRN)]

lemma exp_neg_llr [SigmaFinite μ] [SigmaFinite ν]
    (hd : μ.IsRNDeriv ν d) (he : ν.IsRNDeriv μ e) (hμν : μ ≪ ν) :
    (fun x ↦ exp (-log (d x).toReal)) =ᵐ[μ] fun x ↦ (e x).toReal := by
  filter_upwards [neg_llr hd he hμν, exp_llr_of_ac' he hμν] with x hx hy
  rw [hx, hy]

lemma exp_neg_llr' [SigmaFinite ν]
    (hd : μ.IsRNDeriv ν d) (he : ν.IsRNDeriv μ e) (hνμ : ν ≪ μ) :
    (fun x ↦ exp (-log (d x).toReal)) =ᵐ[ν] fun x ↦ (e x).toReal := by
  filter_upwards [neg_llr he hd hνμ, exp_llr_of_ac he hνμ] with x hx hy
  rw [← hx, neg_neg, hy]

lemma Measure.IsRNDeriv.measurable_log (hd : μ.IsRNDeriv ν d) :
    Measurable fun x ↦ log (d x).toReal :=
  hd.measurable.ennreal_toReal.log

lemma Measure.IsRNDeriv.stronglyMeasurable_log (hd : μ.IsRNDeriv ν d) :
    StronglyMeasurable fun x ↦ log (d x).toReal :=
  hd.measurable_log.stronglyMeasurable

lemma llr_smul_left [SigmaFinite μ] (hd : μ.IsRNDeriv ν d) (hμν : μ ≪ ν)
    (c : ℝ≥0∞) (hc : c ≠ 0) (hc_ne_top : c ≠ ∞) (he : (c • μ).IsRNDeriv ν e) :
    (fun x ↦ log (e x).toReal) =ᵐ[μ] fun x ↦ log (d x).toReal + log c.toReal := by
  have := he.haveLebesgueDecomposition
  have : SigmaFinite (c • μ) := by
    lift c to ℝ≥0 using hc_ne_top
    rw [Measure.coe_nnreal_smul]
    infer_instance
  filter_upwards [hμν.ae_le (he.ae_eq (hd.smul_left c)), hd.pos hμν, hμν.ae_le hd.ae_ne_top]
    with x hx hp ht
  rw [hx, Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    log_mul (ENNReal.toReal_pos hc hc_ne_top).ne' (ENNReal.toReal_pos hp.ne' ht).ne', add_comm]

lemma llr_smul_nnreal_left [SigmaFinite μ] (hd : μ.IsRNDeriv ν d) (hμν : μ ≪ ν)
    (c : ℝ≥0) (hc : c ≠ 0) (he : (c • μ).IsRNDeriv ν e) :
    (fun x ↦ log (e x).toReal) =ᵐ[μ] fun x ↦ log (d x).toReal + log c := by
  simpa using llr_smul_left hd hμν (c : ℝ≥0∞) (by simpa) (by simp) he

lemma llr_smul_right [SigmaFinite μ] (hd : μ.IsRNDeriv ν d) (hμν : μ ≪ ν)
    (c : ℝ≥0∞) (hc : c ≠ 0) (hc_ne_top : c ≠ ∞) (he : μ.IsRNDeriv (c • ν) e) :
    (fun x ↦ log (e x).toReal) =ᵐ[μ] fun x ↦ log (d x).toReal - log c.toReal := by
  have := he.haveLebesgueDecomposition
  have hcu := (ENNReal.toReal_pos hc hc_ne_top).ne'.isUnit
  have h := (hμν.smul_right hc).ae_le (he.ae_eq (hd.smul_right hc hc_ne_top))
  filter_upwards [h, hd.pos hμν, hμν.ae_le hd.ae_ne_top] with x hx hp ht
  rw [hx, Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv (ha := hcu), log_mul (inv_ne_zero (ha := hcu))
      (ENNReal.toReal_pos hp.ne' ht).ne', log_inv (hx := hcu), sub_eq_add_neg, add_comm]

lemma llr_smul_nnreal_right [SigmaFinite μ] (hd : μ.IsRNDeriv ν d) (hμν : μ ≪ ν)
    (c : ℝ≥0) (hc : c ≠ 0) (he : μ.IsRNDeriv (c • ν) e) :
    (fun x ↦ log (e x).toReal) =ᵐ[μ] fun x ↦ log (d x).toReal - log c := by
  simpa using llr_smul_right hd hμν (c : ℝ≥0∞) (by simpa) (by simp) he

lemma llr_smul_inv_left_eq_smul_right [SigmaFinite μ] (hd : μ.IsRNDeriv ν d) (hμν : μ ≪ ν)
    (c : ℝ≥0∞) (hc : c ≠ 0) (hc_ne_top : c ≠ ∞) {r : α → ℝ≥0∞}
    (he : (c⁻¹ • μ).IsRNDeriv ν e) (hr : μ.IsRNDeriv (c • ν) r) :
    (fun x ↦ log (e x).toReal) =ᵐ[μ] fun x ↦ log (r x).toReal := by
  have hcu := (ENNReal.toReal_pos hc hc_ne_top).ne'.isUnit
  refine (llr_smul_left hd hμν c⁻¹ (by simp [hc_ne_top]) (by simp [hc]) he).trans ?_
  simpa [ENNReal.toReal_inv (ha := hcu), sub_eq_add_neg] using
    (llr_smul_right hd hμν c hc hc_ne_top hr).symm

lemma llr_smul_same [SigmaFinite μ] (hd : μ.IsRNDeriv ν d) (hμν : μ ≪ ν)
    (c : ℝ≥0∞) (hc : c ≠ 0) (hc_ne_top : c ≠ ∞) (he : (c • μ).IsRNDeriv (c • ν) e) :
    (fun x ↦ log (e x).toReal) =ᵐ[μ] fun x ↦ log (d x).toReal := by
  have := he.haveLebesgueDecomposition
  have : SigmaFinite (c • μ) := by
    lift c to ℝ≥0 using hc_ne_top
    rw [Measure.coe_nnreal_smul]
    infer_instance
  filter_upwards [(hμν.smul_right hc).ae_le (he.ae_eq (hd.smul_same c))] with x hx
  rw [hx]

lemma llr_smul_nnreal_same [SigmaFinite μ] (hd : μ.IsRNDeriv ν d) (hμν : μ ≪ ν)
    (c : ℝ≥0) (hc : c ≠ 0) (he : (c • μ).IsRNDeriv (c • ν) e) :
    (fun x ↦ log (e x).toReal) =ᵐ[μ] fun x ↦ log (d x).toReal :=
  llr_smul_same hd hμν c (by simpa) (by simp) he

lemma integrable_rnDeriv_mul_log_iff [SigmaFinite μ] (hd : μ.IsRNDeriv ν d) (hμν : μ ≪ ν) :
    Integrable (fun a ↦ (d a).toReal * log (d a).toReal) ν
      ↔ Integrable (fun x ↦ log (d x).toReal) μ :=
  integrable_rnDeriv_smul_iff hd hμν

lemma integral_rnDeriv_mul_log [SigmaFinite μ] (hd : μ.IsRNDeriv ν d) (hμν : μ ≪ ν)
    (h : Integrable (fun x ↦ log (d x).toReal) μ) :
    integral ν (fun a ↦ (d a).toReal * log (d a).toReal)
      ((integrable_rnDeriv_mul_log_iff hd hμν).mpr h).bochnerIntegralExists =
        ∫ a, log (d a).toReal ∂μ :=
  integral_rnDeriv_smul hd hμν h.bochnerIntegralExists

section llr_tilted

lemma llr_tilted_left [SigmaFinite μ] [SigmaFinite ν] (hμν : μ ≪ ν)
    (hfν : AEMeasurable f ν) {h : ExponentialTiltExists f μ}
    (hd : μ.IsRNDeriv ν d) (he : (μ.tilted f h).IsRNDeriv ν e) :
    (fun x ↦ log (e x).toReal) =ᵐ[μ] fun x ↦
      f x - log (integral μ _ h.integrable.bochnerIntegralExists) + log (d x).toReal := by
  filter_upwards [hμν.ae_le (toReal_rnDeriv_tilted_left hfν hd he), hd.pos hμν,
    hμν.ae_le hd.ae_lt_top] with x hx hx_pos hx_lt_top
  have hRN : (d x).toReal ≠ 0 := (ENNReal.toReal_pos hx_pos.ne' hx_lt_top.ne).ne'
  rw [hx, log_mul (tiltedDensity_pos h x).ne' hRN, tiltedDensity,
    log_div (exp_pos _).ne', log_exp]

lemma integrable_llr_tilted_left [IsFiniteMeasure μ] [SigmaFinite ν]
    (hμν : μ ≪ ν) (hf : Integrable f μ) (h_int : Integrable (fun x ↦ log (d x).toReal) μ)
    (hfν : AEMeasurable f ν) {h : ExponentialTiltExists f μ}
    (hd : μ.IsRNDeriv ν d) (he : (μ.tilted f h).IsRNDeriv ν e) :
    Integrable (fun x ↦ log (e x).toReal) μ := by
  rw [integrable_congr (llr_tilted_left hμν hfν hd he)]
  exact Integrable.add (hf.sub (integrable_const _)) h_int

lemma integral_llr_tilted_left [IsProbabilityMeasure μ] [SigmaFinite ν]
    (hμν : μ ≪ ν) (hf : Integrable f μ) (h_int : Integrable (fun x ↦ log (d x).toReal) μ)
    (hfν : AEMeasurable f ν) {h : ExponentialTiltExists f μ}
    (hd : μ.IsRNDeriv ν d) (he : (μ.tilted f h).IsRNDeriv ν e) :
    integral μ (fun x ↦ log (e x).toReal)
      (integrable_llr_tilted_left hμν hf h_int hfν hd he).bochnerIntegralExists =
      ∫ x, log (d x).toReal ∂μ + ∫ x, f x ∂μ -
        log (integral μ _ h.integrable.bochnerIntegralExists) := by
  let c := log (integral μ _ h.integrable.bochnerIntegralExists)
  have hc : HasBochnerIntegral (fun _ ↦ c) c μ := by
    simpa using hasBochnerIntegral_const (μ := μ) c
  have hval := ((hasBochnerIntegral_integral hf.bochnerIntegralExists).sub hc).add
    (hasBochnerIntegral_integral h_int.bochnerIntegralExists)
  rw [(hval.congr (llr_tilted_left hμν hfν hd he).symm).integral_eq]
  unfold c
  abel

lemma llr_tilted_right [SigmaFinite μ] [SigmaFinite ν] (hμν : μ ≪ ν)
    {h : ExponentialTiltExists f ν}
    (hd : μ.IsRNDeriv ν d) (he : μ.IsRNDeriv (ν.tilted f h) e) :
    (fun x ↦ log (e x).toReal) =ᵐ[μ] fun x ↦
      -f x + log (integral ν _ h.integrable.bochnerIntegralExists) + log (d x).toReal := by
  filter_upwards [hμν.ae_le (toReal_rnDeriv_tilted_right hd he), hd.pos hμν,
    hμν.ae_le hd.ae_lt_top] with x hx hx_pos hx_lt_top
  have hRN : (d x).toReal ≠ 0 := (ENNReal.toReal_pos hx_pos.ne' hx_lt_top.ne).ne'
  rw [hx, log_mul (mul_ne_zero (exp_pos _).ne' h.isUnit.ne_zero) hRN,
    log_mul (exp_pos _).ne' h.isUnit.ne_zero, log_exp]

lemma integrable_llr_tilted_right [IsFiniteMeasure μ] [SigmaFinite ν]
    (hμν : μ ≪ ν) (hfμ : Integrable f μ)
    (h_int : Integrable (fun x ↦ log (d x).toReal) μ) {h : ExponentialTiltExists f ν}
    (hd : μ.IsRNDeriv ν d) (he : μ.IsRNDeriv (ν.tilted f h) e) :
    Integrable (fun x ↦ log (e x).toReal) μ := by
  rw [integrable_congr (llr_tilted_right hμν hd he)]
  exact Integrable.add (hfμ.neg.add (integrable_const _)) h_int

lemma integral_llr_tilted_right [IsProbabilityMeasure μ] [SigmaFinite ν]
    (hμν : μ ≪ ν) (hfμ : Integrable f μ) (h_int : Integrable (fun x ↦ log (d x).toReal) μ)
    {h : ExponentialTiltExists f ν}
    (hd : μ.IsRNDeriv ν d) (he : μ.IsRNDeriv (ν.tilted f h) e) :
    integral μ (fun x ↦ log (e x).toReal)
      (integrable_llr_tilted_right hμν hfμ h_int hd he).bochnerIntegralExists =
      ∫ x, log (d x).toReal ∂μ - ∫ x, f x ∂μ +
        log (integral ν _ h.integrable.bochnerIntegralExists) := by
  let c := log (integral ν _ h.integrable.bochnerIntegralExists)
  have hc : HasBochnerIntegral (fun _ ↦ c) c μ := by
    simpa using hasBochnerIntegral_const (μ := μ) c
  have hval := ((hasBochnerIntegral_integral hfμ.bochnerIntegralExists).neg.add hc).add
    (hasBochnerIntegral_integral h_int.bochnerIntegralExists)
  rw [(hval.congr (llr_tilted_right hμν hd he).symm).integral_eq]
  unfold c
  abel

end llr_tilted

end MeasureTheory
