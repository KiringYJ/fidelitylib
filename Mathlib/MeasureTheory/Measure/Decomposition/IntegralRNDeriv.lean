/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Lorenzo Luccioli
-/
module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import Mathlib.Analysis.Convex.Approximation
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.RadonNikodym

/-!
# Integrals of functions of Radon-Nikodym derivatives

The inequalities apply to every measurable version `d` of the derivative of `μ` with respect
to `ν`, and to every version `D` for the indicated composition-products.

## Main statements

* `mul_le_integral_rnDeriv_of_ac`: for a convex continuous function `f` on `[0, ∞)`, if `μ`
  is absolutely continuous with respect to a nonzero finite measure `ν`, then
  `ν.real univ * f (μ.real univ / ν.real univ) ≤ ∫ x, f (d x).toReal ∂ν`.
* `ConvexOn.integrable_apply_rnDeriv_of_integrable_compProd`: for `f` a convex function on `[0, ∞)`,
  if `f (D (a, b)).toReal` is integrable, then `f (d a).toReal` is integrable.

-/

public section


open Set ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory

variable {𝓧 : Type*} {m𝓧 : SigmaAlgebra 𝓧} {μ ν : Measure 𝓧} {f : ℝ → ℝ} {d : 𝓧 → ℝ≥0∞}

lemma Measure.integrable_toReal_rnDeriv [IsFiniteMeasure μ] (hd : μ.IsRNDeriv ν d) :
    Integrable (fun x ↦ (d x).toReal) ν :=
  integrable_toReal_of_lintegral_ne_top hd.measurable.aemeasurable
    hd.lintegral_lt_top.ne

/-- For a convex continuous function `f` on `[0, ∞)`, if `μ` is absolutely continuous
with respect to a probability measure `ν`, then
`f μ.real univ ≤ ∫ x, f (d x).toReal ∂ν`. -/
lemma le_integral_rnDeriv_of_ac [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    (hd : μ.IsRNDeriv ν d) (hf_cvx : ConvexOn ℝ (Ici 0) f)
    (hf_cont : ContinuousWithinAt f (Ici 0) 0)
    (hf_int : Integrable (fun x ↦ f (d x).toReal) ν) (hμν : μ ≪ ν) :
    f (μ.real univ) ≤ ∫ x, f (d x).toReal ∂ν := by
  have hf_cont' : ContinuousOn f (Ici 0) := hf_cvx.continuousOn_Ici hf_cont
  have hi := Measure.integrable_toReal_rnDeriv hd
  calc f (μ.real univ)
    = f (∫ x, (d x).toReal ∂ν) := by rw [hd.integral_toReal_eq hμν]
  _ ≤ ∫ x, f (d x).toReal ∂ν := by
    exact ConvexOn.map_integral_le hf_cvx hf_cont' isClosed_Ici (by simp)
      hi.bochnerIntegralExists hf_int

/-- For a convex continuous function `f` on `[0, ∞)`, if `μ` is absolutely continuous
with respect to a nonzero finite measure `ν`, then
`ν.real univ * f (μ.real univ / ν.real univ) ≤ ∫ x, f (d x).toReal ∂ν`. -/
lemma mul_le_integral_rnDeriv_of_ac [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NeZero ν]
    (hd : μ.IsRNDeriv ν d) (hf_cvx : ConvexOn ℝ (Ici 0) f)
    (hf_cont : ContinuousWithinAt f (Ici 0) 0)
    (hf_int : Integrable (fun x ↦ f (d x).toReal) ν) (hμν : μ ≪ ν) :
    ν.real univ * f (Checked.div (μ.real univ) (ν.real univ) measureReal_univ_ne_zero.isUnit)
      ≤ ∫ x, f (d x).toReal ∂ν := by
  have hν : ν ≠ 0 := NeZero.ne ν
  have hνunit : IsUnit (ν.real univ) := measureReal_univ_ne_zero.isUnit
  let μ' := (ν univ)⁻¹ • μ
  let ν' := (ν univ)⁻¹ • ν
  have : IsFiniteMeasure μ' := μ.smul_finite (by simp [hν])
  have hμν' : μ' ≪ ν' := hμν.smul _
  have hd' : μ'.IsRNDeriv ν' d := hd.smul_same _
  have hc : (ν univ)⁻¹ ≠ ∞ := by simp [hν]
  have hi' : Integrable (fun x ↦ f (d x).toReal) ν' := hf_int.smul_measure hc
  have h_eq : ∫ x, f (d x).toReal ∂ν' = (ν.real univ)⁻¹ * ∫ x, f (d x).toReal ∂ν := by
    rw [integral_smul_measure _ _ hc hf_int.bochnerIntegralExists, smul_eq_mul,
      ENNReal.toReal_inv (ν univ) (ha := hνunit)]
    rfl
  have h := le_integral_rnDeriv_of_ac hd' hf_cvx hf_cont hi' hμν'
  have hμ'_mass : μ'.real univ = μ.real univ / ν.real univ := by
    simp only [div_eq_inv_mul₀, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_inv (ν univ) (ha := hνunit), μ', measureReal_def]
  rw [h_eq, hμ'_mass] at h
  rw [mul_comm]
  apply (le_div_iff₀ measureReal_univ_pos).mp
  simpa only [div_eq_inv_mul₀] using h

section Integrable

variable {𝓨 : Type*} {m𝓨 : SigmaAlgebra 𝓨} {κ η : Kernel 𝓧 𝓨} {f : ℝ → ℝ}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] {D E : 𝓧 × 𝓨 → ℝ≥0∞}

lemma lintegral_rnDeriv_compProd [IsSFiniteKernel κ] [IsFiniteKernel η]
    (hE : (μ ⊗ₘ κ).IsRNDeriv (μ ⊗ₘ η) E) (hκη : μ ⊗ₘ κ ≪ μ ⊗ₘ η) :
    ∀ᵐ a ∂μ, ∫⁻ b, E (a, b) ∂η a = κ a univ := by
  have := hE.measurable
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (by fun_prop) (κ.measurable_coe .univ) ?_
  intro s hs hsμ
  calc ∫⁻ a in s, ∫⁻ b, E (a, b) ∂(η a) ∂μ
  _ = ∫⁻ a in s, ∫⁻ b in univ, E (a, b) ∂(η a) ∂μ := by simp
  _ = ∫⁻ a in s, (κ a) univ ∂μ := by
    rw [← Measure.setLIntegral_compProd (by fun_prop) hs .univ, hE.setLIntegral_eq hκη,
      Measure.compProd_apply_prod hs .univ]

variable [IsMarkovKernel κ] [IsMarkovKernel η]

/-- The value of a convex function applied at a Radon-Nikodym derivative can be bounded by the
integral of the function applied to the Radon-Nikodym derivative of composition-products. -/
lemma _root_.ConvexOn.apply_rnDeriv_ae_le_integral (hf : StronglyMeasurable f)
    (hf_cvx : ConvexOn ℝ (Ici 0) f) (hf_cont_at : ContinuousWithinAt f (Ici 0) 0)
    (hd : μ.IsRNDeriv ν d) (hD : (μ ⊗ₘ κ).IsRNDeriv (ν ⊗ₘ η) D)
    (h_int : Integrable (fun p ↦ f (D p).toReal) (ν ⊗ₘ η))
    (hκη : μ ⊗ₘ κ ≪ μ ⊗ₘ η) {g : 𝓧 → ℝ}
    (hg : ∀ᵐ a ∂ν, HasBochnerIntegral
      (fun b ↦ f (D (a, b)).toReal) (g a) (η a)) :
    (fun a ↦ f (d a).toReal) ≤ᵐ[ν] g := by
  have := hd.measurable
  have := hD.measurable
  have hf_cont : ContinuousOn f (Ici 0) := hf_cvx.continuousOn_Ici hf_cont_at
  obtain ⟨E, hE⟩ := Measure.exists_isRNDeriv (μ ⊗ₘ κ) (μ ⊗ₘ η)
  have := hE.measurable
  have h_lt_top : ∀ᵐ a ∂ν, ∀ᵐ b ∂η a, D (a, b) < ∞ :=
    Measure.ae_ae_of_ae_compProd <| hD.ae_lt_top
  have h_integrable : Integrable (fun x ↦ (D x).toReal) (ν ⊗ₘ η) :=
    Measure.integrable_toReal_rnDeriv hD
  rw [Measure.integrable_compProd_iff] at h_integrable h_int
  rotate_left
  · exact StronglyMeasurable.aestronglyMeasurable (by fun_prop)
  · exact StronglyMeasurable.aestronglyMeasurable (by fun_prop)
  have h_ae1 : ∀ᵐ a ∂ν,
      d a * ∫⁻ b, E (a, b) ∂(η a) = d a := by
    filter_upwards [hd.ae_of_ne_zero (lintegral_rnDeriv_compProd hE hκη)]
      with a ha
    by_cases h0 : d a = 0
    · simp [h0]
    · simp [ha h0]
  have h_ae2 : ∀ᵐ a ∂ν, ∀ᵐ b ∂(η a), d a * E (a, b) =
      D (a, b) := by
    exact Measure.ae_ae_of_ae_compProd ((rnDeriv_compProd hκη hd hE).ae_eq hD)
  filter_upwards [h_ae1, h_ae2, h_lt_top, h_integrable.1, h_int.1, hg]
    with a h_eq_one h_mul_eq h_lt_top h_int' h_int ha
  rw [← ha.integral_eq]
  calc f (d a).toReal
    = f (d a * ∫⁻ b, E (a, b) ∂(η a)).toReal := by simp [h_eq_one]
  _ = f (∫⁻ b, (d a) * E (a, b) ∂(η a)).toReal := by
    rw [lintegral_const_mul _ (by fun_prop)]
  _ = f (∫⁻ b, D (a, b) ∂(η a)).toReal := by
    congr 2
    refine lintegral_congr_ae ?_
    filter_upwards [h_mul_eq] with b hb using hb
  _ = f (∫ b, (D (a, b)).toReal ∂(η a)) := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ ENNReal.toReal_nonneg) h_int']
    congr 2
    exact lintegral_congr_ae (h_lt_top.mono fun _ hx ↦ (ENNReal.ofReal_toReal hx.ne).symm)
  _ ≤ ∫ b, f (D (a, b)).toReal ∂(η a) := by
    exact ConvexOn.map_integral_le hf_cvx hf_cont isClosed_Ici (by simp)
      h_int'.bochnerIntegralExists h_int

/-- For `f` a convex function on `Ici 0`, if `f (D (a, b)).toReal` is integrable,
then `f (d a).toReal` is integrable. -/
lemma _root_.ConvexOn.integrable_apply_rnDeriv_of_integrable_compProd (hf : StronglyMeasurable f)
    (hf_cvx : ConvexOn ℝ (Ici 0) f) (hf_cont_at : ContinuousWithinAt f (Ici 0) 0)
    (hd : μ.IsRNDeriv ν d) (hD : (μ ⊗ₘ κ).IsRNDeriv (ν ⊗ₘ η) D)
    (hf_int : Integrable (fun p ↦ f (D p).toReal) (ν ⊗ₘ η))
    (hκη : μ ⊗ₘ κ ≪ μ ⊗ₘ η) :
    Integrable (fun a ↦ f (d a).toReal) ν := by
  have := hd.measurable
  have := hD.measurable
  have hf_cont : ContinuousOn f (Ici 0) := hf_cvx.continuousOn_Ici hf_cont_at
  obtain ⟨c, c', h⟩ : ∃ c c', ∀ x, 0 ≤ x → c * x + c' ≤ f x :=
    hf_cvx.exists_affine_le_real isClosed_Ici hf_cont.lowerSemicontinuousOn
  let u := fun p ↦ f (D p).toReal
  have hi := (Measure.integrable_compProd_iff hf_int.aestronglyMeasurable).mp hf_int |>.1
  have hex : ∀ a, Integrable (fun b ↦ u (a, b)) (η a) →
      ∃ v, HasBochnerIntegral (fun b ↦ u (a, b)) v (η a) :=
    fun _ h ↦ h.bochnerIntegralExists
  choose! g hg using hex
  have hsec : ∀ᵐ a ∂ν, HasBochnerIntegral (fun b ↦ u (a, b)) (g a) (η a) :=
    hi.mono fun a ha ↦ hg a ha
  have hi_d := Measure.integrable_toReal_rnDeriv hd
  refine integrable_of_le_of_le (f := fun a ↦ f (d a).toReal)
    (g₁ := fun x ↦ c * (d x).toReal + c')
    (g₂ := g)
    ?_ ?_ ?_ (by fun_prop) ?_
  · exact StronglyMeasurable.aestronglyMeasurable (by fun_prop)
  · exact ae_of_all _ fun x ↦ h _ ENNReal.toReal_nonneg
  · exact hf_cvx.apply_rnDeriv_ae_le_integral hf hf_cont_at hd hD hf_int hκη hsec
  · exact Measure.integrable_section_of_compProd hf_int hsec

end Integrable

end MeasureTheory
