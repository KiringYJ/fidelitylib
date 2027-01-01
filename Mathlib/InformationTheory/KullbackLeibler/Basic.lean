/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Lorenzo Luccioli
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Kullback-Leibler divergence

The Kullback-Leibler divergence, or I-divergence, is a measure of the difference between two
measures. In the formulas below, `d` denotes any measurable version of the Radon–Nikodym
derivative of `μ` relative to `ν`.

## Main definitions

* `klDiv μ ν`: Kullback-Leibler divergence of a σ-finite measure `μ` from a σ-finite measure `ν`,
  with value in `ℝ≥0∞`, defined as `∫⁻ x, ENNReal.ofReal (klFun (d x).toReal) ∂ν` if `μ`
  is absolutely continuous with respect to `ν`, where `klFun x = x * log x + 1 - x`, and as `∞`
  otherwise.

## Main statements

* `klDiv_of_ac_of_integrable`: for finite measures `μ ≪ ν` such that the log-likelihood ratio
  `fun x ↦ log (d x).toReal` is integrable with respect to `μ`, the divergence is
  `ENNReal.ofReal (∫ x, log (d x).toReal ∂μ + ν.real univ - μ.real univ)`. It is infinite if the
  log-density is not integrable (`klDiv_of_not_integrable`).
* `klDiv_eq_zero_iff` : the Kullback-Leibler divergence between two finite measures is zero if and
  only if the two measures are equal.

## Implementation details

For σ-finite measures `μ ≪ ν`, the Radon–Nikodym density `d` is finite `ν`-almost
everywhere and the integrand `klFun (d x).toReal` is nonnegative, so the integral is
defined in `ℝ≥0∞` without an integrability condition. This is the I-divergence of σ-finite measures,
the `φ`-divergence for `φ t = t * log t - t + 1` (I. Csiszár and F. Matúš, *Generalized
minimizers of convex integral functionals, Bregman distance, Pythagorean identities*,
Kybernetika 48 (2012), Appendix C, eq. (44)), and it makes `klDiv μ ν` an f-divergence.

The Kullback-Leibler divergence of probability measures is `∫ x, log (d x).toReal ∂μ`
if `μ ≪ ν` and the log-likelihood ratio is integrable, and `∞` otherwise. For finite measures,
the correction `ν.real univ - μ.real univ` accounts for the difference of the total masses.
The corrected formula is undefined for a measure `ν` of infinite mass, for which the
divergence of `0` from `ν` is `ν univ = ∞`.

Note that our Kullback-Leibler divergence is nonnegative by definition (it takes value in `ℝ≥0∞`).
For finite measures `μ ≪ ν`, `∫ x, log (d x).toReal ∂μ + ν.real univ - μ.real univ` is nonnegative,
as proved in `integral_llr_add_sub_measure_univ_nonneg`. This is Gibbs' inequality.

-/

@[expose] public section

open Real MeasureTheory Set

open scoped ENNReal NNReal

namespace InformationTheory

variable {α : Type*} {mα : SigmaAlgebra α} {μ ν : Measure α}

variable {d : α → ℝ≥0∞}

open scoped Classical in
/-- Every measurable version of the derivative gives the same divergence. -/
theorem existsUnique_klDiv (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν] :
    ∃! z : ℝ≥0∞, ∀ d, μ.IsRNDeriv ν d →
      z = if μ ≪ ν then ∫⁻ x, ENNReal.ofReal (klFun (d x).toReal) ∂ν else ∞ := by
  obtain ⟨d, hd⟩ := Measure.exists_isRNDeriv μ ν
  refine ⟨if μ ≪ ν then ∫⁻ x, ENNReal.ofReal (klFun (d x).toReal) ∂ν else ∞,
    fun e he ↦ ?_, fun z hz ↦ hz d hd⟩
  split
  · refine lintegral_congr_ae ?_
    filter_upwards [hd.ae_eq he] with x hx
    rw [hx]
  · rfl

/-- The I-divergence of σ-finite measures. For `μ ≪ ν` it is the common integral of
`klFun` applied to any version of the density. Otherwise it is infinite. -/
noncomputable def klDiv (μ ν : Measure α) [SigmaFinite μ] [SigmaFinite ν] : ℝ≥0∞ :=
  (existsUnique_klDiv μ ν).exists.choose

section SigmaFinite

variable [SigmaFinite μ] [SigmaFinite ν]

open scoped Classical in
lemma klDiv_eq_lintegral_klFun (hd : μ.IsRNDeriv ν d) :
    klDiv μ ν = if μ ≪ ν then ∫⁻ x, ENNReal.ofReal (klFun (d x).toReal) ∂ν else ∞ :=
  (existsUnique_klDiv μ ν).exists.choose_spec d hd

lemma klDiv_eq_lintegral_klFun_of_ac (hd : μ.IsRNDeriv ν d) (h_ac : μ ≪ ν) :
    klDiv μ ν = ∫⁻ x, ENNReal.ofReal (klFun (d x).toReal) ∂ν := by
  rw [klDiv_eq_lintegral_klFun hd, ite_eq_left h_ac]

@[simp]
lemma klDiv_of_not_ac (h : ¬ μ ≪ ν) : klDiv μ ν = ∞ := by
  obtain ⟨d, hd⟩ := Measure.exists_isRNDeriv μ ν
  rw [klDiv_eq_lintegral_klFun hd, ite_eq_right h]

end SigmaFinite

@[simp]
lemma klDiv_self (μ : Measure α) [SigmaFinite μ] : klDiv μ μ = 0 := by
  rw [klDiv_eq_lintegral_klFun_of_ac (Measure.IsRNDeriv.self μ) Measure.AbsolutelyContinuous.rfl]
  simp [klFun_one]

/-- The divergence of the zero measure from `ν` is the total mass of `ν`. -/
@[simp]
lemma klDiv_zero_left [SigmaFinite ν] : klDiv 0 ν = ν univ := by
  rw [klDiv_eq_lintegral_klFun_of_ac (Measure.IsRNDeriv.zero ν)
    (Measure.AbsolutelyContinuous.zero _)]
  simp [klFun_zero]

@[simp]
lemma klDiv_zero_right [SigmaFinite μ] [NeZero μ] : klDiv μ 0 = ∞ :=
  klDiv_of_not_ac (Measure.absolutelyContinuous_zero_iff.mp.mt (NeZero.ne _))

section Finite

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

open scoped Classical in
lemma klDiv_eq_integral_klFun (hd : μ.IsRNDeriv ν d) :
    klDiv μ ν = if h : μ ≪ ν ∧ Integrable (fun x ↦ log (d x).toReal) μ
      then ENNReal.ofReal (integral ν (fun x ↦ klFun (d x).toReal)
        ((integrable_klFun_rnDeriv_iff hd h.1).mpr h.2).bochnerIntegralExists)
      else ∞ := by
  have hd' := hd.measurable
  rw [klDiv_eq_lintegral_klFun hd]
  by_cases hμν : μ ≪ ν
  swap; · simp [hμν]
  have h_int_iff := lintegral_ofReal_ne_top_iff_integrable
    (f := fun x ↦ klFun (d x).toReal) (μ := ν) ?_ ?_
  rotate_left
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · exact ae_of_all _ fun _ ↦ klFun_nonneg ENNReal.toReal_nonneg
  by_cases h_int : Integrable (fun x ↦ log (d x).toReal) μ
  · rw [ite_eq_left hμν, dite_eq_left ⟨hμν, h_int⟩]
    rw [ofReal_integral_eq_lintegral_ofReal]
    · rwa [integrable_klFun_rnDeriv_iff hd hμν]
    · exact ae_of_all _ fun _ ↦ klFun_nonneg ENNReal.toReal_nonneg
  · rw [← not_iff_not, ne_eq, Decidable.not_not] at h_int_iff
    simp [hμν, h_int, h_int_iff, integrable_klFun_rnDeriv_iff hd hμν]

lemma klDiv_of_ac_of_integrable (hd : μ.IsRNDeriv ν d) (h1 : μ ≪ ν)
    (h2 : Integrable (fun x ↦ log (d x).toReal) μ) :
    klDiv μ ν = ENNReal.ofReal (∫ x, log (d x).toReal ∂μ + ν.real univ - μ.real univ) := by
  rw [klDiv_eq_integral_klFun hd, dite_eq_left ⟨h1, h2⟩, integral_klFun_rnDeriv hd h1 h2]

lemma klDiv_of_not_integrable (hd : μ.IsRNDeriv ν d)
    (h : ¬ Integrable (fun x ↦ log (d x).toReal) μ) : klDiv μ ν = ∞ := by
  rw [klDiv_eq_integral_klFun hd, dite_eq_right (not_and_of_not_right _ h)]

lemma klDiv_eq_top_iff (hd : μ.IsRNDeriv ν d) :
    klDiv μ ν = ∞ ↔ μ ≪ ν → ¬ Integrable (fun x ↦ log (d x).toReal) μ := by
  constructor <;> intro h
  · contrapose! h
    simp [klDiv_of_ac_of_integrable hd h.1 h.2]
  · rcases or_not_of_imp h with (h | h)
    · exact klDiv_of_not_integrable hd h
    · exact klDiv_of_not_ac h

lemma klDiv_ne_top_iff (hd : μ.IsRNDeriv ν d) :
    klDiv μ ν ≠ ∞ ↔ μ ≪ ν ∧ Integrable (fun x ↦ log (d x).toReal) μ := by
  simp [ne_eq, klDiv_eq_top_iff hd]

lemma klDiv_ne_top (hd : μ.IsRNDeriv ν d) (hμν : μ ≪ ν)
    (h_int : Integrable (fun x ↦ log (d x).toReal) μ) : klDiv μ ν ≠ ∞ :=
  (klDiv_ne_top_iff hd).mpr ⟨hμν, h_int⟩

end Finite

section Real

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- **Gibbs' inequality**: the Kullback-Leibler divergence is nonnegative.
Note that since `klDiv` takes value in `ℝ≥0∞` (defined when it is finite as `ENNReal.ofReal (...)`),
it is nonnegative by definition. This lemma proves that the argument of `ENNReal.ofReal`
is also nonnegative. -/
lemma integral_llr_add_sub_measure_univ_nonneg (hd : μ.IsRNDeriv ν d) (hμν : μ ≪ ν)
    (h_int : Integrable (fun x ↦ log (d x).toReal) μ) :
    0 ≤ ∫ x, log (d x).toReal ∂μ + ν.real univ - μ.real univ := by
  rw [← integral_klFun_rnDeriv hd hμν h_int]
  exact integral_nonneg (fun x ↦ klFun_nonneg ENNReal.toReal_nonneg)
    ((integrable_klFun_rnDeriv_iff hd hμν).mpr h_int).bochnerIntegralExists

lemma toReal_klDiv (hd : μ.IsRNDeriv ν d) (h : μ ≪ ν)
    (h_int : Integrable (fun x ↦ log (d x).toReal) μ) :
    (klDiv μ ν).toReal = ∫ a, log (d a).toReal ∂μ + ν.real univ - μ.real univ := by
  rw [klDiv_of_ac_of_integrable hd h h_int, ENNReal.toReal_ofReal]
  exact integral_llr_add_sub_measure_univ_nonneg hd h h_int

/-- For measures of equal mass, finite divergence is the integral of the log-likelihood ratio. -/
lemma toReal_klDiv_of_measure_eq (hd : μ.IsRNDeriv ν d) (h : μ ≪ ν) (h_eq : μ univ = ν univ)
    (h_int : Integrable (fun x ↦ log (d x).toReal) μ) :
    (klDiv μ ν).toReal = ∫ a, log (d a).toReal ∂μ := by
  simp [toReal_klDiv hd h h_int, h_eq, measureReal_def]

lemma toReal_klDiv_eq_integral_klFun (hd : μ.IsRNDeriv ν d) (h : μ ≪ ν)
    (h_int : Integrable (fun x ↦ log (d x).toReal) μ) :
    (klDiv μ ν).toReal = integral ν (fun x ↦ klFun (d x).toReal)
      ((integrable_klFun_rnDeriv_iff hd h).mpr h_int).bochnerIntegralExists := by
  rw [integral_klFun_rnDeriv hd h h_int, toReal_klDiv hd h h_int]

lemma toReal_klDiv_smul_left (hd : μ.IsRNDeriv ν d)
    (hμν : μ ≪ ν) (h_int : Integrable (fun x ↦ log (d x).toReal) μ) (c : ℝ≥0) :
    (klDiv (c • μ) ν).toReal =
      c * (klDiv μ ν).toReal + (1 - c) * ν.real univ + c * log c * μ.real univ := by
  by_cases hc : c = 0
  · simp [hc, measureReal_def]
  obtain ⟨e, he⟩ := Measure.exists_isRNDeriv (c • μ) ν
  have h_llr := llr_smul_nnreal_left hd hμν c hc he
  rw [toReal_klDiv hd hμν h_int, toReal_klDiv he (hμν.smul_left c)]
  swap
  · refine Integrable.smul_measure_nnreal ?_
    rw [integrable_congr h_llr]
    fun_prop
  have hi : Integrable (fun x ↦ log (e x).toReal) μ := by
    rw [integrable_congr h_llr]
    fun_prop
  rw [integral_smul_nnreal_measure _ _ hi.bochnerIntegralExists,
    measureReal_nnreal_smul_apply, integral_congr_ae h_llr hi.bochnerIntegralExists]
  erw [integral_add h_int.bochnerIntegralExists
    (hasBochnerIntegral_const (μ := μ) (log c)).bochnerIntegralExists]
  have h_smul (a : ℝ) : c • a = c * a := rfl
  simp [h_smul]
  ring

end Real

lemma klDiv_smul_same [SigmaFinite μ] [SigmaFinite ν] (c : ℝ≥0) :
    klDiv (c • μ) (c • ν) = c * klDiv μ ν := by
  by_cases hc : c = 0
  · simp [hc]
  by_cases hμν : μ ≪ ν
  · obtain ⟨d, hd⟩ := Measure.exists_isRNDeriv μ ν
    have hdc : (c • μ).IsRNDeriv (c • ν) d := hd.smul_same c
    rw [klDiv_eq_lintegral_klFun_of_ac hdc (hμν.smul c),
      klDiv_eq_lintegral_klFun_of_ac hd hμν, lintegral_smul_measure]
    rfl
  · have h : ¬ c • μ ≪ c • ν := by
      intro h
      apply hμν
      have hinv (ξ : Measure α) : c⁻¹ • (c • ξ) = ξ := by
        rw [smul_smul, inv_mul_cancel₀, one_smul]
      simpa only [hinv] using h.smul c⁻¹
    rw [klDiv_of_not_ac h, klDiv_of_not_ac hμν, ENNReal.mul_top (by simpa)]

lemma klDiv_smul_right_eq_smul_left [SigmaFinite μ] [SigmaFinite ν] {c : ℝ≥0} (hc : c ≠ 0) :
    klDiv μ (c • ν) = c * klDiv (c⁻¹ • μ) ν := by
  have hinv : c • (c⁻¹ • μ) = μ := by rw [smul_smul, mul_inv_cancel₀, one_smul]
  simpa only [hinv] using klDiv_smul_same (μ := c⁻¹ • μ) (ν := ν) c

lemma toReal_klDiv_smul_same [SigmaFinite μ] [SigmaFinite ν] (c : ℝ≥0)
    (h : klDiv μ ν ≠ ∞) :
    (klDiv (c • μ) (c • ν)).toReal = c * (klDiv μ ν).toReal := by
  rw [klDiv_smul_same]
  nth_rw 1 [← ENNReal.ofReal_toReal h]
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal (by positivity)]

lemma toReal_klDiv_smul_right_eq_smul_left [SigmaFinite μ] [SigmaFinite ν]
    {c : ℝ≥0} (hc : c ≠ 0) (h : klDiv (c⁻¹ • μ) ν ≠ ∞) :
    (klDiv μ (c • ν)).toReal = c * (klDiv (c⁻¹ • μ) ν).toReal := by
  have hinv : c • (c⁻¹ • μ) = μ := by rw [smul_smul, mul_inv_cancel₀, one_smul]
  simpa only [hinv] using toReal_klDiv_smul_same c h

section Inequalities

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

lemma toReal_klDiv_smul_right (hd : μ.IsRNDeriv ν d)
    (hμν : μ ≪ ν) (h_int : Integrable (fun x ↦ log (d x).toReal) μ)
    {c : ℝ≥0} (hc : c ≠ 0) :
    (klDiv μ (c • ν)).toReal =
      (klDiv μ ν).toReal + (c - 1) * ν.real univ - log c * μ.real univ := by
  have hfin : klDiv (c⁻¹ • μ) ν ≠ ∞ := by
    obtain ⟨e, he⟩ := Measure.exists_isRNDeriv (c⁻¹ • μ) ν
    refine klDiv_ne_top he (hμν.smul_left _) (Integrable.smul_measure_nnreal ?_)
    rw [integrable_congr (llr_smul_nnreal_left hd hμν c⁻¹ (by simp) he)]
    exact h_int.add (integrable_const _)
  rw [toReal_klDiv_smul_right_eq_smul_left hc hfin, toReal_klDiv_smul_left hd hμν h_int c⁻¹]
  simp only [NNReal.coe_inv, log_inv, mul_neg, neg_mul, ← sub_eq_add_neg]
  field_simp

lemma integral_llr_add_mul_log_nonneg (hd : μ.IsRNDeriv ν d) (hμν : μ ≪ ν)
    (h_int : Integrable (fun x ↦ log (d x).toReal) μ) :
    0 ≤ ∫ x, log (d x).toReal ∂μ + μ.real univ * log (ν.real univ) + 1 - μ.real univ := by
  by_cases hμ : μ = 0
  · simp [hμ]
  by_cases hν : ν = 0
  · refine absurd ?_ hμ
    rw [hν] at hμν
    exact Measure.absolutelyContinuous_zero_iff.mp hμν
  have : NeZero ν := ⟨hν⟩
  let ν' := (ν univ)⁻¹ • ν
  have hμν' : μ ≪ ν' := hμν.trans (Measure.absolutelyContinuous_smul (by simp))
  have hne : (ν univ)⁻¹ ≠ ∞ := by simp [hν]
  have he' : μ.IsRNDeriv ν' ((ν univ)⁻¹⁻¹ • d) := hd.smul_right (by simp) hne
  have he := llr_smul_right hd hμν (ν univ)⁻¹ (by simp) hne he'
  have hi : Integrable (fun x ↦ log (((ν univ)⁻¹⁻¹ • d) x).toReal) μ := by
    rw [integrable_congr he]
    exact h_int.sub (integrable_const _)
  have h := integral_llr_add_sub_measure_univ_nonneg he' hμν' hi
  rw [integral_congr_ae he hi.bochnerIntegralExists] at h
  erw [integral_sub h_int.bochnerIntegralExists
    (hasBochnerIntegral_const (μ := μ) (log (ν univ)⁻¹.toReal)).bochnerIntegralExists,
    integral_const, smul_eq_mul] at h
  have hνunit : IsUnit (ν univ).toReal := (measureReal_univ_ne_zero (μ := ν)).isUnit
  simpa [ENNReal.toReal_inv (ν univ) (ha := hνunit), log_inv _ (hx := hνunit)] using! h

lemma mul_klFun_le_toReal_klDiv [NeZero ν] (hd : μ.IsRNDeriv ν d) (hμν : μ ≪ ν)
    (h_int : Integrable (fun x ↦ log (d x).toReal) μ) :
    ν.real univ * klFun (Checked.div (μ.real univ) (ν.real univ) measureReal_univ_ne_zero.isUnit)
      ≤ (klDiv μ ν).toReal := by
  have : IsUnit (ν.real univ) := measureReal_univ_ne_zero.isUnit
  have hi := (integrable_klFun_rnDeriv_iff hd hμν).mpr h_int
  calc ν.real univ * klFun (μ.real univ / ν.real univ)
  _ ≤ ∫ x, klFun (d x).toReal ∂ν := by
    refine mul_le_integral_rnDeriv_of_ac hd convexOn_klFun
      continuous_klFun.continuousWithinAt ?_ hμν
    rwa [integrable_klFun_rnDeriv_iff hd hμν]
  _ = (klDiv μ ν).toReal := by rw [toReal_klDiv_eq_integral_klFun hd hμν h_int]

lemma mul_log_le_toReal_klDiv [NeZero ν] (hd : μ.IsRNDeriv ν d) (hμν : μ ≪ ν)
    (h_int : Integrable (fun x ↦ log (d x).toReal) μ) :
    μ.real univ * log (Checked.div (μ.real univ) (ν.real univ) measureReal_univ_ne_zero.isUnit)
      + ν.real univ - μ.real univ
      ≤ (klDiv μ ν).toReal := by
  have : IsUnit (ν.real univ) := measureReal_univ_ne_zero.isUnit
  refine (le_of_eq ?_).trans (mul_klFun_le_toReal_klDiv hd hμν h_int)
  have : ν.real univ * (μ.real univ / ν.real univ) = μ.real univ := by
    rw [mul_div_cancel₀]
  rw [klFun, mul_sub, mul_add, mul_one, ← mul_assoc, this]

lemma mul_log_le_klDiv (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NeZero ν] :
    ENNReal.ofReal (μ.real univ *
        log (Checked.div (μ.real univ) (ν.real univ) measureReal_univ_ne_zero.isUnit)
        + ν.real univ - μ.real univ)
      ≤ klDiv μ ν := by
  by_cases hμν : μ ≪ ν
  swap; · simp [hμν]
  obtain ⟨d, hd⟩ := Measure.exists_isRNDeriv μ ν
  by_cases h_int : Integrable (fun x ↦ log (d x).toReal) μ
  swap; · simp [klDiv_of_not_integrable hd h_int]
  rw [← ENNReal.ofReal_toReal (a := klDiv μ ν)]
  · exact ENNReal.ofReal_le_ofReal (mul_log_le_toReal_klDiv hd hμν h_int)
  · rw [klDiv_ne_top_iff hd]
    exact ⟨hμν, h_int⟩

end Inequalities

/-- **Converse Gibbs' inequality**: the Kullback-Leibler divergence between two finite measures is
zero if and only if the two measures are equal. -/
lemma klDiv_eq_zero_iff [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ klDiv_self _⟩
  have h_ne : klDiv μ ν ≠ ⊤ := by simp [h]
  obtain ⟨d, hd⟩ := Measure.exists_isRNDeriv μ ν
  have hm := hd.measurable
  rw [klDiv_ne_top_iff hd] at h_ne
  rw [klDiv_eq_lintegral_klFun hd, ite_eq_left h_ne.1, lintegral_eq_zero_iff (by fun_prop)] at h
  refine (hd.eq_one_iff_eq h_ne.1).mp ?_
  filter_upwards [h] with x hx
  simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at hx
  have hx' : klFun (d x).toReal = 0 := le_antisymm hx (klFun_nonneg ENNReal.toReal_nonneg)
  rwa [klFun_eq_zero_iff ENNReal.toReal_nonneg, ENNReal.toReal_eq_one_iff] at hx'

end InformationTheory
