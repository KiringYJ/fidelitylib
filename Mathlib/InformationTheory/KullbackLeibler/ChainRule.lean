/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Lorenzo Luccioli
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.RadonNikodym

/-!
# Chain rule for the Kullback-Leibler divergence

Suppose that we have two finite joint measures on a product `𝓧 × 𝓨`, which can be decomposed as
`μ ⊗ₘ κ` and `ν ⊗ₘ η`, where `μ` and `ν` are measures on `𝓧` and `κ` and `η` are Markov kernels
from `𝓧` to `𝓨`. Then we can express the Kullback-Leibler divergence between these two joint
measures as a sum of `klDiv μ ν` and the conditional Kullback-Leibler divergence between the kernels
`κ` and `η`, averaged over `μ`. The resulting equality is most often written as
`klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) = klDiv μ ν + ∫ x, klDiv (κ x) (η x) ∂μ`.

Here we first prove the following version:
`klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) = klDiv μ ν + klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η)`.
This version avoids the issue of measurability of the function `x ↦ klDiv (κ x) (η x)`, which is not
always guaranteed, and thus holds for all measurable spaces `𝓧` and `𝓨`, without any assumptions.

## Main statements

* `klDiv_compProd_eq_add`: `klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) = klDiv μ ν + klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η)`
* `klDiv_compProd_left`: `klDiv (μ ⊗ₘ κ) (ν ⊗ₘ κ) = klDiv μ ν`

## Proof

The main ingredient is the chain rule for Radon-Nikodym derivatives:
`∂(μ ⊗ₘ κ)/∂(ν ⊗ₘ η) = ∂μ/∂ν * ∂(μ ⊗ₘ κ)/∂(μ ⊗ₘ η)`.
Then, omitting edge cases, the Kullback-Leibler divergence is an integral of a logarithm of the
derivative on the left, which decomposes into a sum of two integrals of logarithms.
We now give a more detailed outline of the proof.

Choose measurable density versions `d` for the marginals, `e` for the conditional
comparison, and `D` for the joint laws. Under absolute continuity,
`D p = d p.1 * e p` almost everywhere. Multiplying the logarithmic identity by
the joint density makes it valid on its zero set as well. Convexity of
`x ↦ x * log x` implies that integrability of the joint log-density entails
integrability of the marginal log-density. The identity then gives integrability
of the conditional term. This accounts for both finite and infinite divergence.

## TODO

Add a version of the chain rule for the integral form of the conditional KL divergence, i.e.
`∫ x, klDiv (κ x) (η x) ∂μ`.

-/

public section

open Real MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace InformationTheory

variable {𝓧 𝓨 : Type*} {m𝓧 : SigmaAlgebra 𝓧} {m𝓨 : SigmaAlgebra 𝓨}
  {μ ν : Measure 𝓧} {κ η : Kernel 𝓧 𝓨}
  {d : 𝓧 → ℝ≥0∞} {e D : 𝓧 × 𝓨 → ℝ≥0∞}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsMarkovKernel κ] [IsMarkovKernel η]

/-- If the log-likelihood ratio between two composition-products is integrable, then so is the
log-likelihood ratio between the two measures on the first space. -/
lemma integrable_llr_of_integrable_llr_compProd
    (hd : μ.IsRNDeriv ν d) (hD : (μ ⊗ₘ κ).IsRNDeriv (ν ⊗ₘ η) D)
    (h_ac : μ ⊗ₘ κ ≪ ν ⊗ₘ η) (h_int : Integrable (fun p ↦ log (D p).toReal) (μ ⊗ₘ κ)) :
    Integrable (fun x ↦ log (d x).toReal) μ := by
  have ⟨hμν_ac, hκη_ac⟩ := Measure.absolutelyContinuous_compProd_iff.mp h_ac
  rw [← integrable_rnDeriv_mul_log_iff hD h_ac] at h_int
  replace h_int := convexOn_mul_log.integrable_apply_rnDeriv_of_integrable_compProd
    continuous_mul_log.stronglyMeasurable continuous_mul_log.continuousWithinAt hd hD h_int hκη_ac
  exact (integrable_rnDeriv_mul_log_iff hd hμν_ac).mp h_int

lemma rnDeriv_compProd_mul_log_eq_mul_add
    (hd : μ.IsRNDeriv ν d) (he : (μ ⊗ₘ κ).IsRNDeriv (μ ⊗ₘ η) e)
    (hD : (μ ⊗ₘ κ).IsRNDeriv (ν ⊗ₘ η) D) (h_ac : μ ⊗ₘ κ ≪ μ ⊗ₘ η) :
    ∀ᵐ p ∂(ν ⊗ₘ η), (D p).toReal * log (D p).toReal =
      ((D p).toReal * (log (d p.1).toReal +
        log (e p).toReal)) := by
  filter_upwards [hD.ae_eq (rnDeriv_compProd h_ac hd he)] with p hp
  simp_rw [hp, ENNReal.toReal_mul]
  by_cases h_zero1 : (d p.1).toReal = 0
  · simp [h_zero1]
  by_cases h_zero2 : (e p).toReal = 0
  · simp [h_zero2]
  simp [log_mul h_zero1 h_zero2]

lemma integrable_llr_compProd_iff
    (hd : μ.IsRNDeriv ν d) (he : (μ ⊗ₘ κ).IsRNDeriv (μ ⊗ₘ η) e)
    (hD : (μ ⊗ₘ κ).IsRNDeriv (ν ⊗ₘ η) D) (h_ac : μ ⊗ₘ κ ≪ ν ⊗ₘ η) :
    Integrable (fun p ↦ log (D p).toReal) (μ ⊗ₘ κ) ↔
      Integrable (fun x ↦ log (d x).toReal) μ ∧ Integrable (fun p ↦ log (e p).toReal) (μ ⊗ₘ κ) := by
  have ⟨h_ac_μν, h_ac_κη⟩ := Measure.absolutelyContinuous_compProd_iff.mp h_ac
  rw [← integrable_rnDeriv_mul_log_iff hD h_ac,
    integrable_congr (rnDeriv_compProd_mul_log_eq_mul_add hd he hD h_ac_κη),
    integrable_toReal_rnDeriv_mul_iff hD h_ac]
  have h_iff_κ : Integrable (fun x ↦ log (d x).toReal) μ ↔
      Integrable (fun x ↦ log (d x.1).toReal) (μ ⊗ₘ κ) := by
    have hp : MeasurePreserving Prod.fst (μ ⊗ₘ κ) μ :=
      ⟨measurable_fst, Measure.fst_compProd μ κ⟩
    exact (hp.integrable_comp (g := fun x ↦ log (d x).toReal)
      hd.measurable_log.aestronglyMeasurable).symm
  rw [h_iff_κ]
  -- Goal of the form `Integrable (f + g) ↔ Integrable f ∧ Integrable g`
  refine ⟨fun h_int ↦ ?_, fun ⟨h_int1, h_int2⟩ ↦ h_int1.add h_int2⟩
  -- We now prove `Integrable (f + g) → Integrable f ∧ Integrable g`.
  -- We have one of those implications from the lemma `integrable_llr_of_integrable_llr_compProd`,
  -- say `Integrable (f + g) → Integrable f`.
  -- But given `Integrable f`, we have `Integrable (f + g) ↔ Integrable g` and thus we can also
  -- conclude `Integrable g`.
  have h_int_iff : Integrable (fun p ↦ log (D p).toReal) (μ ⊗ₘ κ) ↔
      Integrable (fun x ↦ log (d x.1).toReal +
        log (e x).toReal) (μ ⊗ₘ κ) := by
    have ⟨h_ac_μν, h_ac_κη⟩ := Measure.absolutelyContinuous_compProd_iff.mp h_ac
    rw [← integrable_rnDeriv_mul_log_iff hD h_ac,
      integrable_congr (rnDeriv_compProd_mul_log_eq_mul_add hd he hD h_ac_κη)]
    exact integrable_toReal_rnDeriv_mul_iff hD h_ac
  have h_int1 := integrable_llr_of_integrable_llr_compProd hd hD h_ac (h_int_iff.2 h_int)
  rw [h_iff_κ] at h_int1
  rw [integrable_add_iff_integrable_right'] at h_int
  · exact ⟨h_int1, h_int⟩
  · exact h_int1

/-- Chain rule for the integral of the log-likelihood ratio, under absolute continuity and
integrability assumptions. -/
lemma integral_llr_compProd_eq_add
    (hd : μ.IsRNDeriv ν d) (he : (μ ⊗ₘ κ).IsRNDeriv (μ ⊗ₘ η) e)
    (hD : (μ ⊗ₘ κ).IsRNDeriv (ν ⊗ₘ η) D) (h_ac : μ ⊗ₘ κ ≪ ν ⊗ₘ η)
    (h_int : Integrable (fun p ↦ log (D p).toReal) (μ ⊗ₘ κ)) :
    ∫ p, log (D p).toReal ∂μ ⊗ₘ κ =
      integral μ (fun x ↦ log (d x).toReal)
        (((integrable_llr_compProd_iff hd he hD h_ac).mp h_int).1.bochnerIntegralExists) +
      integral (μ ⊗ₘ κ) (fun p ↦ log (e p).toReal)
        (((integrable_llr_compProd_iff hd he hD h_ac).mp h_int).2.bochnerIntegralExists) := by
  have ⟨_, hκη⟩ := Measure.absolutelyContinuous_compProd_iff.mp h_ac
  obtain ⟨h₁, h₂⟩ := (integrable_llr_compProd_iff hd he hD h_ac).mp h_int
  have hp : MeasurePreserving Prod.fst (μ ⊗ₘ κ) μ :=
    ⟨measurable_fst, Measure.fst_compProd μ κ⟩
  have hleft := (hasBochnerIntegral_integral h₁.bochnerIntegralExists).comp_measurePreserving hp
  have hright := hasBochnerIntegral_integral h₂.bochnerIntegralExists
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  apply (hasBochnerIntegral_rnDeriv_smul_iff hD h_ac).mp
  exact ((hasBochnerIntegral_rnDeriv_smul_iff hD h_ac).mpr (hleft.add hright)).congr
    (Filter.EventuallyEq.symm (rnDeriv_compProd_mul_log_eq_mul_add hd he hD hκη))

variable (μ ν κ) in
@[simp]
lemma klDiv_compProd_left : klDiv (μ ⊗ₘ κ) (ν ⊗ₘ κ) = klDiv μ ν := by
  -- first, if we don't have absolute continuity, both sides are `∞`
  by_cases h_ac : μ ⊗ₘ κ ≪ ν ⊗ₘ κ
  swap
  · rw [klDiv_of_not_ac h_ac, klDiv_of_not_ac]
    rwa [Measure.absolutelyContinuous_compProd_left_iff] at h_ac
  obtain ⟨d, hd⟩ := Measure.exists_isRNDeriv μ ν
  rw [klDiv_eq_lintegral_klFun_of_ac (rnDeriv_measure_compProd_left hd κ) h_ac,
    klDiv_eq_lintegral_klFun_of_ac hd (Measure.absolutelyContinuous_compProd_left_iff.mp h_ac)]
  have hm := hd.measurable
  rw [Measure.lintegral_compProd (by fun_prop)]
  simp

variable (μ ν κ η) in
/-- **Chain rule** for the Kullback-Leibler divergence, with conditional KL expressed using
composition-products.
This version holds without any assumption on the measurable spaces. -/
theorem klDiv_compProd_eq_add : klDiv (μ ⊗ₘ κ) (ν ⊗ₘ η) = klDiv μ ν + klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) := by
  -- first, if we don't have absolute continuity, both sides are `∞`
  by_cases h_ac : μ ⊗ₘ κ ≪ ν ⊗ₘ η
  swap
  · rw [klDiv_of_not_ac h_ac]
    rw [Measure.absolutelyContinuous_compProd_iff] at h_ac
    simp only [not_and_or] at h_ac
    cases h_ac with
    | inl h => simp [h]
    | inr h => simp [h]
  obtain ⟨d, hd⟩ := Measure.exists_isRNDeriv μ ν
  obtain ⟨e, he⟩ := Measure.exists_isRNDeriv (μ ⊗ₘ κ) (μ ⊗ₘ η)
  obtain ⟨D, hD⟩ := Measure.exists_isRNDeriv (μ ⊗ₘ κ) (ν ⊗ₘ η)
  by_cases h_int : Integrable (fun p ↦ log (D p).toReal) (μ ⊗ₘ κ)
  swap
  · rw [klDiv_of_not_integrable hD h_int]
    rw [integrable_llr_compProd_iff hd he hD h_ac] at h_int
    rcases not_and_or.mp h_int with h | h
    · simp [klDiv_of_not_integrable hd h]
    · simp [klDiv_of_not_integrable he h]
  have ⟨h_ac_μν, h_ac_κη⟩ := Measure.absolutelyContinuous_compProd_iff.mp h_ac
  have ⟨h_int_μν, h_int_κη⟩ := (integrable_llr_compProd_iff hd he hD h_ac).mp h_int
  simp_rw [klDiv_of_ac_of_integrable hD h_ac h_int,
    klDiv_of_ac_of_integrable hd h_ac_μν h_int_μν,
    klDiv_of_ac_of_integrable he h_ac_κη h_int_κη,
    ← ENNReal.ofReal_add (integral_llr_add_sub_measure_univ_nonneg hd h_ac_μν h_int_μν)
    (integral_llr_add_sub_measure_univ_nonneg he h_ac_κη h_int_κη), measureReal_def,
    Measure.compProd_apply_univ, add_sub_cancel_right]
  suffices ∫ p, log (D p).toReal ∂μ ⊗ₘ κ =
      ∫ a, log (d a).toReal ∂μ + ∫ p, log (e p).toReal ∂(μ ⊗ₘ κ) by rw [this]; ring_nf
  exact integral_llr_compProd_eq_add hd he hD h_ac h_int

end InformationTheory
