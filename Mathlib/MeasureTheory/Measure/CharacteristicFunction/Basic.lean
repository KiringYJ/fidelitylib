/-
Copyright (c) 2024 Jakob Stiefel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jakob Stiefel, Rémy Degenne, Thomas Zhu
-/
module

public import Mathlib.Analysis.Fourier.BoundedContinuousFunctionChar
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt

/-!
# Characteristic Function of a Finite Measure

This file defines the characteristic function of a finite measure on a topological vector space `V`.

The characteristic function of a finite measure `P` on `V` is the mapping
`W → ℂ, w => ∫ v, e (L v w) ∂P`,
where `e` is a continuous additive character and `L : V →ₗ[ℝ] W →ₗ[ℝ] ℝ` is a bilinear map.

A typical example is `V = W = ℝ` and `L v w = v * w`.

The integral is expressed as `∫ v, char he hL w v ∂P`, where `char he hL w` is the
bounded continuous function `fun v ↦ e (L v w)` and `he`, `hL` are continuity hypotheses on `e`
and `L`.

## Main definitions

* `innerProbChar`: the bounded continuous map `x ↦ exp(⟪x, t⟫ * I)` in an inner product space.
  This is `char` for the inner product bilinear map and the additive character `e = probChar`.
* `charFun μ t`: the characteristic function of a measure `μ` at `t` in an inner product space `E`.
  This is defined as `∫ x, exp (⟪x, t⟫ * I) ∂μ`, where `⟪x, t⟫` is the inner product on `E`.
  It is equal to `∫ v, innerProbChar w v ∂P` (see `charFun_eq_integral_innerProbChar`).
* `probCharDual`: the bounded continuous map `x ↦ exp (L x * I)`, for a continuous linear form `L`.
* `charFunDual μ L`: the characteristic function of a measure `μ` at `L : Dual ℝ E` in
  a normed space `E`. This is the integral `∫ v, exp (L v * I) ∂μ`.

## Main statements

* `ext_of_integral_char_eq`: Assume `e` and `L` are non-trivial. If the integrals of `char`
  with respect to two finite measures `P` and `P'` coincide, then `P = P'`.
* `Measure.ext_of_charFun`: If the characteristic functions `charFun` of two finite measures
  `μ` and `ν` on a complete second-countable inner product space coincide, then `μ = ν`.
* `Measure.ext_of_charFunDual`: If the characteristic functions `charFunDual` of two finite measures
  `μ` and `ν` on a Banach space coincide, then `μ = ν`.

-/

@[expose] public section

open BoundedContinuousFunction Real Complex WithLp

open scoped RealInnerProductSpace ComplexConjugate

open scoped ENNReal

namespace BoundedContinuousFunction

variable {E F : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- The bounded continuous map `x ↦ exp(⟪x, t⟫ * I)`. -/
noncomputable
def innerProbChar (t : E) : E →ᵇ ℂ :=
  char continuous_probChar (L := innerₗ E) continuous_inner t

lemma innerProbChar_apply (t x : E) : innerProbChar t x = exp (⟪x, t⟫ * I) := rfl

set_option backward.isDefEq.respectTransparency.types false in
@[simp]
lemma innerProbChar_zero : innerProbChar (0 : E) = 1 := by simp [innerProbChar]

/-- The bounded continuous map `x ↦ exp (L x * I)`, for a continuous linear form `L`. -/
noncomputable
def probCharDual (L : StrongDual ℝ F) : F →ᵇ ℂ :=
  char continuous_probChar
    (L := isBoundedBilinearMap_apply.symm.toContinuousLinearMap.toLinearMap₁₂)
    isBoundedBilinearMap_apply.symm.continuous L

lemma probCharDual_apply (L : StrongDual ℝ F) (x : F) : probCharDual L x = exp (L x * I) := rfl

set_option backward.isDefEq.respectTransparency.types false in
@[simp]
lemma probCharDual_zero : probCharDual (0 : StrongDual ℝ F) = 1 := by simp [probCharDual]

end BoundedContinuousFunction

namespace MeasureTheory

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    {e : AddChar ℝ Circle}

section ext

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [PseudoEMetricSpace V] [SigmaAlgebra V]
    [BorelSpace V] [CompleteSpace V] [SecondCountableTopology V] {L : V →ₗ[ℝ] W →ₗ[ℝ] ℝ}

/-- If the integrals of `char` with respect to two finite measures `P` and `P'` coincide, then
`P = P'`. -/
theorem ext_of_integral_char_eq (he : Continuous e) (he' : e ≠ 1)
    (hL' : ∀ v ≠ 0, L v ≠ 0) (hL : Continuous fun p : V × W ↦ L p.1 p.2)
    {P P' : Measure V} [IsFiniteMeasure P] [IsFiniteMeasure P']
    (h : ∀ w, ∫ v, char he hL w v ∂P = ∫ v, char he hL w v ∂P') :
    P = P' := by
  apply ext_of_forall_mem_subalgebra_integral_eq_of_pseudoEMetric_complete_countable
      (separatesPoints_charPoly he he' hL hL')
  intro g hg
  simp only [mem_charPoly] at hg
  obtain ⟨w, hw⟩ := hg
  have hsum (ρ : Measure V) [IsFiniteMeasure ρ] :
      HasBochnerIntegral g
        (∑ a ∈ w.coeff.support, w.coeff a * integral ρ (char he hL a)
          ((char he hL a).integrable ρ).bochnerIntegralExists) ρ := by
    let φ (a : Multiplicative W) (v : V) := w.coeff a * e (L v a)
    have hs := HasBochnerIntegral.sum (s := w.coeff.support)
      (u := φ)
      (z := fun a ↦ w.coeff a * integral ρ (char he hL a)
        ((char he hL a).integrable ρ).bochnerIntegralExists)
      (fun a _ ↦ (hasBochnerIntegral_integral
        ((char he hL a).integrable ρ).bochnerIntegralExists).smul_of_comm (w.coeff a))
    refine hs.congr (.of_forall fun v ↦ ?_)
    rw [Finset.sum_apply, hw]
    rfl
  refine (hsum P).integral_eq.trans (Eq.trans ?_ (hsum P').integral_eq.symm)
  exact Finset.sum_congr rfl fun a _ ↦ congrArg (w.coeff a * ·) (h a)

end ext

section InnerProductSpace

variable {E : Type*} {mE : SigmaAlgebra E} {μ : Measure E} {t : E}

lemma integrable_innerProbChar [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    [OpensSigmaAlgebra E] [IsFiniteMeasure μ] (t : E) :
    Integrable (fun x ↦ exp (⟪x, t⟫ * I)) μ :=
  (innerProbChar t).integrable μ

/-- Verify integrability of a character from an explicit proof or the finite measure criterion. -/
syntax (name := charFunIntegrableTac) "char_fun_integrable" : tactic

macro_rules
  | `(tactic| char_fun_integrable) => `(tactic| first
    | assumption
    | exact MeasureTheory.integrable_innerProbChar _
    | exact MeasureTheory.integrable_zero_measure
    | fail "expected an integrable character")

/-- The characteristic function evaluated at a frequency with integrable character. -/
noncomputable def charFun [Inner ℝ E] (μ : Measure E) (t : E)
    (h : Integrable (fun x ↦ exp (⟪x, t⟫ * I)) μ := by char_fun_integrable) : ℂ :=
  integral μ _ h.bochnerIntegralExists

lemma charFun_apply [Inner ℝ E] (t : E)
    (h : Integrable (fun x ↦ exp (⟪x, t⟫ * I)) μ := by char_fun_integrable) :
    charFun μ t h = integral μ (fun x ↦ exp (⟪x, t⟫ * I)) h.bochnerIntegralExists := rfl

lemma charFun_apply_real {μ : Measure ℝ} [IsFiniteMeasure μ] (t : ℝ) :
    charFun μ t = integral μ (fun x ↦ exp (t * x * I))
      (by simpa using (integrable_innerProbChar (μ := μ) t).bochnerIntegralExists) := by
  simp [charFun_apply]

variable [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

@[simp]
lemma charFun_zero (μ : Measure E) [IsFiniteMeasure μ] :
    charFun μ 0 (by simp) = μ.real Set.univ := by
  simp [charFun_apply]

@[simp]
lemma charFun_zero_measure : charFun (0 : Measure E) t = 0 := by simp [charFun_apply]

section Finite

variable [OpensSigmaAlgebra E] [IsFiniteMeasure μ]

@[simp]
lemma charFun_neg (t : E) : charFun μ (-t) = conj (charFun μ t) := by
  simp [charFun_apply, ← integral_conj (integrable_innerProbChar t), ← exp_conj]

lemma charFun_eq_integral_innerProbChar :
    charFun μ t = ∫ v, innerProbChar t v ∂μ := rfl

lemma charFun_eq_integral_probChar (t : E) :
    charFun μ t = integral μ (fun x ↦ (probChar ⟪x, t⟫ : ℂ))
      (by simpa [probChar_apply] using
        (integrable_innerProbChar (μ := μ) t).bochnerIntegralExists) :=
  rfl

lemma norm_charFun_le (t : E) : ‖charFun μ t‖ ≤ μ.real Set.univ := by
  refine (norm_integral_le_of_norm_le_const (f := innerProbChar t) (C := 1)
    ?_ ((innerProbChar t).integrable μ).bochnerIntegralExists).trans_eq (one_mul _)
  exact .of_forall fun x ↦ by simp [innerProbChar_apply]

/-- Integral against the standard character using the frequency `-t`. -/
lemma charFun_eq_fourierIntegral [BorelSpace E] (t : E) :
    charFun μ t = VectorFourier.fourierIntegral probChar μ (innerₗ E) 1 (-t)
      ((VectorFourier.fourierIntegral_convergent_iff continuous_probChar
        (L := innerₗ E) continuous_inner _).mpr
        (integrable_const (1 : ℂ))) := by
  rw [VectorFourier.fourierIntegral_probChar, charFun_apply]
  exact integral_congr_ae (.of_forall fun x ↦ by simp)
    (integrable_innerProbChar t).bochnerIntegralExists

/-- Characteristic functions with the frequency convention of the Fourier transform. -/
lemma charFun_eq_fourierIntegral' [BorelSpace E] (t : E) :
    charFun μ t = VectorFourier.fourierIntegral fourierChar μ (innerₗ E) 1 (-(2 * π)⁻¹ • t)
      ((VectorFourier.fourierIntegral_convergent_iff continuous_fourierChar
        (L := innerₗ E) continuous_inner _).mpr
        (integrable_const (1 : ℂ))) := by
  rw [charFun_apply, VectorFourier.fourierIntegral]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
    (integrable_innerProbChar t).bochnerIntegralExists
  simp only [neg_smul, innerₗ_apply_apply, inner_neg_right, inner_smul_right, neg_neg,
    fourierChar_apply', Pi.ofNat_apply, Circle.smul_def, Circle.coe_exp, ofReal_mul, ofReal_ofNat,
    ofReal_inv, smul_eq_mul, mul_one]
  have hc : IsUnit (2 * (π : ℂ)) := (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr pi_ne_zero)).isUnit
  rw [← mul_assoc, mul_inv_cancel₀ (ha := hc), one_mul]

@[fun_prop]
lemma stronglyMeasurable_charFun [SecondCountableTopology E] :
    StronglyMeasurable (fun t ↦ charFun μ t) :=
  (Measurable.stronglyMeasurable (f := Function.uncurry
    (fun x t : E ↦ exp (⟪x, t⟫ * I))) (by fun_prop)).integral_prod_left
    (fun t ↦ hasBochnerIntegral_integral (integrable_innerProbChar t).bochnerIntegralExists)

@[fun_prop]
lemma measurable_charFun [SecondCountableTopology E] :
    Measurable (fun t ↦ charFun μ t) :=
  stronglyMeasurable_charFun.measurable

lemma intervalIntegrable_charFun {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ} :
    IntervalIntegrable (fun t ↦ charFun μ t) volume a b :=
  IntervalIntegrable.mono_fun' (g := fun _ ↦ μ.real Set.univ) (by simp)
    stronglyMeasurable_charFun.aestronglyMeasurable (ae_of_all _ norm_charFun_le)

end Finite

variable [OpensSigmaAlgebra E]

lemma norm_charFun_le_one [IsProbabilityMeasure μ] (t : E) : ‖charFun μ t‖ ≤ 1 :=
  (norm_charFun_le _).trans_eq (by simp)

lemma norm_one_sub_charFun_le_two [IsProbabilityMeasure μ] : ‖1 - charFun μ t‖ ≤ 2 :=
  calc ‖1 - charFun μ t‖
  _ ≤ ‖(1 : ℂ)‖ + ‖charFun μ t‖ := norm_sub_le _ _
  _ ≤ 1 + 1 := by simp [norm_charFun_le_one]
  _ = 2 := by norm_num

lemma hasBochnerIntegral_charFun [IsFiniteMeasure μ] (t : E) :
    HasBochnerIntegral (fun x ↦ exp (⟪x, t⟫ * I)) (charFun μ t) μ :=
  hasBochnerIntegral_integral (integrable_innerProbChar t).bochnerIntegralExists

lemma charFun_map_eq_charFun_map_inner_one {α : Type*} {mα : SigmaAlgebra α}
    {μ : Measure α} [IsFiniteMeasure μ] {Y : α → E} (hY : AEMeasurable Y μ) (t : E) :
    charFun (μ.map Y hY) t = charFun (μ.map (⟪Y ·, t⟫) (by fun_prop)) (1 : ℝ) := by
  have h := (hasBochnerIntegral_charFun (μ := μ.map Y hY) t).comp_aemeasurable hY
  have h' : AEMeasurable (fun x ↦ ⟪Y x, t⟫) μ := by fun_prop
  refine (h.congr ?_).unique ((hasBochnerIntegral_charFun (1 : ℝ)).comp_aemeasurable h')
  exact .of_forall fun _ ↦ by simp

lemma charFun_map_smul [IsFiniteMeasure μ] [BorelSpace E] (r : ℝ) (t : E) :
    charFun (μ.map (r • ·)) t = charFun μ (r • t) := by
  have hm : AEMeasurable (fun x ↦ r • x) μ := by fun_prop
  have h := (hasBochnerIntegral_charFun (μ := μ.map _ hm) t).comp_aemeasurable hm
  refine (h.congr ?_).unique (hasBochnerIntegral_charFun (μ := μ) (r • t))
  exact .of_forall fun x ↦ by simp [inner_smul_right, ← real_inner_smul_left]

lemma charFun_map_smul_comp {X : Type*} {mX : SigmaAlgebra X} {μ : Measure X}
    [IsFiniteMeasure μ] [BorelSpace E] {f : X → E} (hf : AEMeasurable f μ) (r : ℝ) (t : E) :
    charFun (μ.map (fun x ↦ r • (f x)) (by fun_prop)) t =
      charFun (μ.map f hf) (r • t) := by
  have hmap : μ.map (fun x ↦ r • f x) (by fun_prop) =
      μ.map ((r • ·) ∘ f) (hf.comp_aemeasurable (by fun_prop)) := by
    apply Measure.map_congr (hf := by fun_prop)
    filter_upwards with x
    rfl
  apply (hasBochnerIntegral_charFun t).unique
  rw [hmap, ← Measure.map_map hf (by fun_prop)]
  have hh := hasBochnerIntegral_charFun (μ := (μ.map f hf).map (r • ·)) t
  rw [charFun_map_smul r t] at hh
  exact hh

lemma charFun_map_mul {μ : Measure ℝ} [IsFiniteMeasure μ] (r t : ℝ) :
    charFun (μ.map (r * ·)) t = charFun μ (r * t) := charFun_map_smul r t

lemma charFun_map_mul_comp {X : Type*} {mX : SigmaAlgebra X} {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : AEMeasurable f μ) (r t : ℝ) :
    charFun (μ.map (fun x ↦ r * (f x)) (by fun_prop)) t = charFun (μ.map f hf) (r * t) :=
  charFun_map_smul_comp hf r t


variable {E : Type*} [SigmaAlgebra E] {μ ν : Measure E} {t : E}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[simp]
lemma charFun_dirac [OpensSigmaAlgebra E] {x : E} (t : E) :
    charFun (Measure.dirac x) t = cexp (⟪x, t⟫ * I) :=
  integral_dirac (innerProbChar t) x

lemma charFun_map_add_const [BorelSpace E] [IsFiniteMeasure μ] (r t : E) :
    charFun (μ.map (· + r)) t = charFun μ t * cexp (⟪r, t⟫ * I) := by
  have hm : AEMeasurable (fun x ↦ x + r) μ := by fun_prop
  have h := (hasBochnerIntegral_charFun (μ := μ.map _ hm) t).comp_aemeasurable hm
  rw [mul_comm]
  refine (h.congr ?_).unique ((hasBochnerIntegral_charFun (μ := μ) t).smul_of_comm
    (cexp (⟪r, t⟫ * I)))
  exact .of_forall fun x ↦ by
    simp only [Function.comp_apply, inner_add_left, ofReal_add, add_mul, Complex.exp_add,
      smul_eq_mul]
    rw [mul_comm]

lemma charFun_map_const_add [BorelSpace E] [IsFiniteMeasure μ] (r t : E) :
    charFun (μ.map (r + ·)) t = charFun μ t * cexp (⟪r, t⟫ * I) := by
  simpa only [add_comm r] using charFun_map_add_const (μ := μ) r t

variable [BorelSpace E] [SecondCountableTopology E]

/-- If the characteristic functions `charFun` of two finite measures `μ` and `ν` on
a complete second-countable inner product space coincide, then `μ = ν`. -/
theorem Measure.ext_of_charFun [CompleteSpace E]
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : (fun t ↦ charFun μ t) = fun t ↦ charFun ν t) :
    μ = ν := by
  simp_rw [funext_iff, charFun_eq_integral_innerProbChar] at h
  refine ext_of_integral_char_eq continuous_probChar probChar_ne_one (L := innerₗ E)
    ?_ ?_ h
  · exact fun v hv ↦ DFunLike.ne_iff.mpr ⟨v, inner_self_ne_zero.mpr hv⟩
  · exact continuous_inner

/-- The characteristic function of a convolution is the product of the transforms. -/
lemma charFun_conv [IsFiniteMeasure μ] [IsFiniteMeasure ν] (t : E) :
    charFun (μ ∗ ν) t = charFun μ t * charFun ν t := by
  have h := (hasBochnerIntegral_charFun (μ := μ) t).prod_smul
    (hasBochnerIntegral_charFun (μ := ν) t)
  apply (hasBochnerIntegral_charFun t).unique
  unfold Measure.conv
  refine HasBochnerIntegral.map ?_ measurable_add.aemeasurable (by fun_prop)
  refine h.congr (.of_forall fun x ↦ ?_)
  simp [inner_add_left, add_mul, Complex.exp_add]

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] {mE : SigmaAlgebra E}
    {mF : SigmaAlgebra F}

lemma hasBochnerIntegral_charFun_prod {μ : Measure E} {ν : Measure F} [SFinite ν]
    (t : WithLp 2 (E × F))
    (hx : Integrable (fun x ↦ cexp (⟪x, (ofLp t).1⟫ * I)) μ)
    (hy : Integrable (fun y ↦ cexp (⟪y, (ofLp t).2⟫ * I)) ν) :
    HasBochnerIntegral (fun p ↦ cexp (⟪p, t⟫ * I))
      (charFun μ (ofLp t).1 hx * charFun ν (ofLp t).2 hy)
      ((μ.productBySections ν).map (toLp 2)) := by
  apply (MeasurableEquiv.toLp 2 (E × F)).measurableEmbedding.hasBochnerIntegral_map_iff.mpr
  refine ((hasBochnerIntegral_integral hx.bochnerIntegralExists).prod_smul
    (hasBochnerIntegral_integral hy.bochnerIntegralExists)).congr ?_
  exact Filter.Eventually.of_forall fun x ↦ by
    simp [prod_inner_apply, ofReal_add, add_mul, Complex.exp_add]

lemma charFun_prod {μ : Measure E} {ν : Measure F} [SFinite ν] (t : WithLp 2 (E × F))
    (hx : Integrable (fun x ↦ cexp (⟪x, (ofLp t).1⟫ * I)) μ := by char_fun_integrable)
    (hy : Integrable (fun y ↦ cexp (⟪y, (ofLp t).2⟫ * I)) ν := by char_fun_integrable) :
    charFun ((μ.productBySections ν).map (toLp 2)) t
      (hasBochnerIntegral_charFun_prod t hx hy).integrable =
      charFun μ (ofLp t).1 hx * charFun ν (ofLp t).2 hy :=
  (hasBochnerIntegral_charFun_prod t hx hy).integral_eq

variable [CompleteSpace E] [CompleteSpace F] [SecondCountableTopology E] [SecondCountableTopology F]
    [BorelSpace E] [BorelSpace F]

/-- The characteristic function of a measure is a product of
characteristic functions if and only if it is a product measure.
This is the version for Hilbert spaces, see `charFunDual_eq_prod_iff`
for the Banach space version. -/
lemma charFun_eq_prod_iff {μ : Measure E} {ν : Measure F} {ξ : Measure (E × F)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ξ] :
    (∀ t, charFun (ξ.map (toLp 2)) t = charFun μ (ofLp t).1 * charFun ν (ofLp t).2) ↔
    ξ = μ.prod ν where
  mp h := by
    rw [Measure.prod_eq_productBySections μ ν]
    let e := MeasurableEquiv.toLp 2 (E × F)
    refine e.map_measurableEquiv_injective
      <| Measure.ext_of_charFun <| funext fun t ↦ ?_
    exact (h t).trans (charFun_prod t).symm
  mpr h := by
    rw [Measure.prod_eq_productBySections μ ν] at h
    subst ξ
    intro t
    exact charFun_prod t

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] {mE : ∀ i, SigmaAlgebra (E i)}


lemma hasBochnerIntegral_charFun_pi {μ : (i : ι) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    (t : PiLp 2 E) (h : ∀ i, Integrable (fun x ↦ cexp (⟪x, t i⟫ * I)) (μ i)) :
    HasBochnerIntegral (fun p ↦ cexp (⟪p, t⟫ * I)) (∏ i, charFun (μ i) (t i) (h i))
      ((Measure.pi μ).map (toLp 2)) := by
  apply (MeasurableEquiv.toLp 2 (Π i, E i)).measurableEmbedding.hasBochnerIntegral_map_iff.mpr
  refine (HasBochnerIntegral.fintype_prod
    (f := fun i x ↦ cexp (⟪x, t i⟫ * I))
    (v := fun i ↦ charFun (μ i) (t i) (h i))
    (fun i ↦ hasBochnerIntegral_integral (h i).bochnerIntegralExists)).congr ?_
  exact Filter.Eventually.of_forall fun x ↦ by
    simp [PiLp.inner_apply, ofReal_sum, Finset.sum_mul, Complex.exp_sum]

lemma charFun_pi {μ : (i : ι) → Measure (E i)} [∀ i, SigmaFinite (μ i)] (t : PiLp 2 E)
    (h : ∀ i, Integrable (fun x ↦ cexp (⟪x, t i⟫ * I)) (μ i) := by intro i; char_fun_integrable) :
    charFun ((Measure.pi μ).map (toLp 2)) t (hasBochnerIntegral_charFun_pi t h).integrable =
      ∏ i, charFun (μ i) (t i) (h i) :=
  (hasBochnerIntegral_charFun_pi t h).integral_eq

variable [∀ i, CompleteSpace (E i)] [∀ i, SecondCountableTopology (E i)] [∀ i, BorelSpace (E i)]

/-- The characteristic function of a measure is a product of
characteristic functions if and only if it is a product measure.
This is the version for Hilbert spaces, see `charFunDual_eq_pi_iff`
for the Banach space version. -/
lemma charFun_eq_pi_iff {μ : (i : ι) → Measure (E i)} {ν : Measure (Π i, E i)}
    [∀ i, IsFiniteMeasure (μ i)] [IsFiniteMeasure ν] :
    (∀ t, charFun (ν.map (toLp 2)) t = ∏ i, charFun (μ i) (t i)) ↔ ν = Measure.pi μ where
  mp h := by
    let e := MeasurableEquiv.toLp 2 (Π i, E i)
    refine e.map_measurableEquiv_injective
      <| Measure.ext_of_charFun <| funext fun t ↦ ?_
    exact (h t).trans (charFun_pi t).symm
  mpr h := by
    subst ν
    intro t
    exact charFun_pi t

end InnerProductSpace



section NormedSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {mE : SigmaAlgebra E}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {mF : SigmaAlgebra F}
  {μ : Measure E} {ν : Measure F}

theorem integrable_probCharDual [IsFiniteMeasure μ] [OpensSigmaAlgebra E]
    (L : StrongDual ℝ E) : Integrable (fun x ↦ exp (L x * I)) μ :=
  (probCharDual L).integrable μ

/-- The dual characteristic function at an integrable character. -/
noncomputable def charFunDual (μ : Measure E) (L : StrongDual ℝ E)
    (h : Integrable (fun x ↦ exp (L x * I)) μ := by
      first | assumption | exact integrable_probCharDual _) : ℂ :=
  integral μ _ h.bochnerIntegralExists

lemma charFunDual_apply (L : StrongDual ℝ E)
    (h : Integrable (fun x ↦ exp (L x * I)) μ := by
      first | assumption | exact integrable_probCharDual _) :
    charFunDual μ L h = integral μ (fun v ↦ exp (L v * I)) h.bochnerIntegralExists := rfl

section Finite

variable [IsFiniteMeasure μ]

lemma hasBochnerIntegral_charFunDual [OpensSigmaAlgebra E] (L : StrongDual ℝ E) :
    HasBochnerIntegral (fun x ↦ exp (L x * I)) (charFunDual μ L) μ :=
  hasBochnerIntegral_integral (integrable_probCharDual L).bochnerIntegralExists

lemma charFun_map_eq_charFunDual_smul [OpensSigmaAlgebra E] (L : StrongDual ℝ E) (u : ℝ) :
    charFun (μ.map L) u = charFunDual μ (u • L) := by
  have hm : AEMeasurable L μ := by fun_prop
  have he := (hasBochnerIntegral_charFun (μ := μ.map L) u).comp_aemeasurable hm
  refine (he.congr ?_).unique (hasBochnerIntegral_charFunDual (μ := μ) (u • L))
  exact Filter.Eventually.of_forall fun x ↦ by simp

lemma charFunDual_eq_charFun_map_one [OpensSigmaAlgebra E] (L : StrongDual ℝ E) :
    charFunDual μ L = charFun (μ.map L) 1 := by
  rw [charFun_map_eq_charFunDual_smul]
  simp

lemma charFun_eq_charFunDual_toDualMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {mE : SigmaAlgebra E} {μ : Measure E} [IsFiniteMeasure μ] [OpensSigmaAlgebra E] (t : E) :
    charFun μ t = charFunDual μ (InnerProductSpace.toDualMap ℝ E t) := by
  refine (hasBochnerIntegral_charFun t).unique ?_
  refine (hasBochnerIntegral_charFunDual (InnerProductSpace.toDualMap ℝ E t)).congr ?_
  exact Filter.Eventually.of_forall fun x ↦ by simp [real_inner_comm]

@[simp]
lemma charFun_toDual_symm_eq_charFunDual {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    [InnerProductSpace ℝ E] {mE : SigmaAlgebra E} {μ : Measure E} [IsFiniteMeasure μ]
    [OpensSigmaAlgebra E] (L : StrongDual ℝ E) :
    charFun μ ((InnerProductSpace.toDual ℝ E).symm L) = charFunDual μ L := by
  simp [charFun_eq_charFunDual_toDualMap, ← InnerProductSpace.toDual_apply_eq_toDualMap_apply]

lemma charFunDual_map [OpensSigmaAlgebra E] [BorelSpace F] (L : E →L[ℝ] F)
    (L' : StrongDual ℝ F) : charFunDual (μ.map L) L' = charFunDual μ (L'.comp L) :=
  ((hasBochnerIntegral_charFunDual (μ := μ.map L) L').comp_aemeasurable
    L.continuous.measurable.aemeasurable).unique
      (hasBochnerIntegral_charFunDual (μ := μ) (L'.comp L))

@[simp]
lemma charFunDual_dirac [OpensSigmaAlgebra E] {x : E} (L : StrongDual ℝ E) :
    charFunDual (Measure.dirac x) L = cexp (L x * I) :=
  integral_dirac (probCharDual L) x

lemma charFunDual_map_add_const [BorelSpace E] (r : E) (L : StrongDual ℝ E) :
    charFunDual (μ.map (· + r)) L = charFunDual μ L * cexp (L r * I) := by
  have hm : AEMeasurable (fun x ↦ x + r) μ := by fun_prop
  have h := (hasBochnerIntegral_charFunDual (μ := μ.map _ hm) L).comp_aemeasurable hm
  rw [mul_comm]
  refine (h.congr ?_).unique ((hasBochnerIntegral_charFunDual (μ := μ) L).smul_of_comm
    (cexp (L r * I)))
  exact Filter.Eventually.of_forall fun x ↦ by
    simp only [Function.comp_apply, map_add, ofReal_add, add_mul, Complex.exp_add, smul_eq_mul]
    rw [mul_comm]

lemma charFunDual_map_const_add [BorelSpace E] (r : E) (L : StrongDual ℝ E) :
    charFunDual (μ.map (r + ·)) L = charFunDual μ L * cexp (L r * I) := by
  simpa only [add_comm r] using charFunDual_map_add_const (μ := μ) r L

end Finite

section Prod

variable [OpensSigmaAlgebra E] [OpensSigmaAlgebra F] [IsFiniteMeasure μ] [IsFiniteMeasure ν]

lemma hasBochnerIntegral_charFunDual_prod (L : StrongDual ℝ (E × F)) :
    HasBochnerIntegral (fun x ↦ exp (L x * I))
      (charFunDual μ (L.comp (.inl ℝ E F)) * charFunDual ν (L.comp (.inr ℝ E F)))
      (μ.productBySections ν) := by
  refine ((hasBochnerIntegral_charFunDual (L.comp (.inl ℝ E F))).prod_smul
    (hasBochnerIntegral_charFunDual (L.comp (.inr ℝ E F)))).congr ?_
  exact Filter.Eventually.of_forall fun x ↦ by
    simp only [← L.comp_inl_add_comp_inr x, ofReal_add, add_mul, Complex.exp_add, smul_eq_mul]

lemma charFunDual_prod (L : StrongDual ℝ (E × F)) :
    charFunDual (μ.productBySections ν) L
      (hasBochnerIntegral_charFunDual_prod L).integrable =
      charFunDual μ (L.comp (.inl ℝ E F)) * charFunDual ν (L.comp (.inr ℝ E F)) :=
  (hasBochnerIntegral_charFunDual_prod L).integral_eq

lemma charFunDual_prod' (p : ℝ≥0∞) [Fact (1 ≤ p)] (L : StrongDual ℝ (WithLp p (E × F))) :
    let A := L.comp (prodContinuousLinearEquiv p ℝ E F).symm.toContinuousLinearMap
    charFunDual ((μ.productBySections ν).map (toLp p)) L
      (by
        apply (MeasurableEquiv.toLp p (E × F)).measurableEmbedding.integrable_map_iff.mpr
        exact (hasBochnerIntegral_charFunDual_prod (μ := μ) (ν := ν) A).integrable) =
      charFunDual μ (A.comp (.inl ℝ E F)) * charFunDual ν (A.comp (.inr ℝ E F)) := by
  intro A
  unfold charFunDual
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  apply (MeasurableEquiv.toLp p (E × F)).measurableEmbedding.hasBochnerIntegral_map_iff.mpr
  exact hasBochnerIntegral_charFunDual_prod (μ := μ) (ν := ν) A

end Prod

section Pi

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] {mE : ∀ i, SigmaAlgebra (E i)}
    [∀ i, OpensSigmaAlgebra (E i)] {μ : (i : ι) → Measure (E i)} [∀ i, IsFiniteMeasure (μ i)]

lemma hasBochnerIntegral_charFunDual_pi (L : StrongDual ℝ (Π i, E i)) :
    HasBochnerIntegral (fun x ↦ exp (L x * I))
      (∏ i, charFunDual (μ i) (L.comp (.single ℝ E i))) (Measure.pi μ) := by
  refine (HasBochnerIntegral.fintype_prod
    (f := fun i x ↦ cexp ((L.comp (.single ℝ E i)) x * I))
    (v := fun i ↦ charFunDual (μ i) (L.comp (.single ℝ E i)))
    (fun i ↦ hasBochnerIntegral_charFunDual _)).congr ?_
  exact Filter.Eventually.of_forall fun x ↦ by
    dsimp only
    rw [← L.sum_comp_single ℝ E x, ofReal_sum, Finset.sum_mul, Complex.exp_sum]

lemma charFunDual_pi (L : StrongDual ℝ (Π i, E i)) :
    charFunDual (Measure.pi μ) L (hasBochnerIntegral_charFunDual_pi L).integrable =
      ∏ i, charFunDual (μ i) (L.comp (.single ℝ E i)) :=
  (hasBochnerIntegral_charFunDual_pi L).integral_eq

lemma charFunDual_pi' (p : ℝ≥0∞) [Fact (1 ≤ p)] (L : StrongDual ℝ (PiLp p E)) :
    let A := L.comp (PiLp.continuousLinearEquiv p ℝ E).symm.toContinuousLinearMap
    charFunDual ((Measure.pi μ).map (toLp p)) L
      (by
        apply (MeasurableEquiv.toLp p (Π i, E i)).measurableEmbedding.integrable_map_iff.mpr
        exact (hasBochnerIntegral_charFunDual_pi (μ := μ) A).integrable) =
      ∏ i, charFunDual (μ i) (A.comp (.single ℝ E i)) := by
  intro A
  unfold charFunDual
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  apply (MeasurableEquiv.toLp p (Π i, E i)).measurableEmbedding.hasBochnerIntegral_map_iff.mpr
  exact hasBochnerIntegral_charFunDual_pi (μ := μ) A

end Pi

variable [BorelSpace E] [SecondCountableTopology E]

/-- If two finite measures have the same characteristic function, then they are equal. -/
theorem Measure.ext_of_charFunDual [CompleteSpace E]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : (fun L ↦ charFunDual μ L) = fun L ↦ charFunDual ν L) :
    μ = ν := by
  refine ext_of_integral_char_eq (W := StrongDual ℝ E) continuous_probChar probChar_ne_one
    (L := isBoundedBilinearMap_apply.symm.toContinuousLinearMap.toLinearMap₁₂)
    ?_ isBoundedBilinearMap_apply.symm.continuous ?_
  · exact fun v hv ↦ DFunLike.ne_iff.mpr <| SeparatingDual.exists_ne_zero hv
  · intro L
    exact congrFun h L

/-- The characteristic function of a measure is a product of
characteristic functions if and only if it is a product measure.
This is the version for Banach spaces, see `charFun_eq_prod_iff`
for the Hilbert space version. -/
lemma charFunDual_eq_prod_iff [BorelSpace F] [SecondCountableTopology F] [CompleteSpace E]
    [CompleteSpace F] {ξ : Measure (E × F)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [IsFiniteMeasure ξ] :
    (∀ L, charFunDual ξ L =
      charFunDual μ (L.comp (.inl ℝ E F)) * charFunDual ν (L.comp (.inr ℝ E F))) ↔
    ξ = μ.prod ν where
  mp h := by
    rw [Measure.prod_eq_productBySections μ ν]
    refine Measure.ext_of_charFunDual <| funext fun t ↦ ?_
    exact (h t).trans (charFunDual_prod t).symm
  mpr h := by
    rw [Measure.prod_eq_productBySections μ ν] at h
    subst ξ
    exact charFunDual_prod

/-- The characteristic function of a measure is a product of
characteristic functions if and only if it is a product measure.
This is `charFunDual_eq_prod_iff` for `WithLp`.
See `charFun_eq_prod_iff` for the Hilbert space version. -/
lemma charFunDual_eq_prod_iff' (p : ℝ≥0∞) [Fact (1 ≤ p)] [BorelSpace F]
    [SecondCountableTopology F] [CompleteSpace E] [CompleteSpace F] {ξ : Measure (E × F)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ξ] :
    (∀ L, charFunDual (ξ.map (toLp p)) L =
      charFunDual μ (L.comp
        ((WithLp.prodContinuousLinearEquiv p ℝ E F).symm.toContinuousLinearMap.comp
          (.inl ℝ E F))) *
      charFunDual ν (L.comp
        ((WithLp.prodContinuousLinearEquiv p ℝ E F).symm.toContinuousLinearMap.comp
          (.inr ℝ E F)))) ↔
    ξ = μ.prod ν where
  mp h := by
    rw [Measure.prod_eq_productBySections μ ν]
    let e := MeasurableEquiv.toLp p (E × F)
    refine e.map_measurableEquiv_injective
      <| Measure.ext_of_charFunDual <| funext fun L ↦ ?_
    exact (h L).trans (charFunDual_prod' p L).symm
  mpr h := by
    rw [Measure.prod_eq_productBySections μ ν] at h
    subst ξ
    exact charFunDual_prod' p

/-- The characteristic function of a measure is a product of
characteristic functions if and only if it is a product measure.
This is the version for Banach spaces, see `charFun_eq_pi_iff`
for the Hilbert space version. -/
lemma charFunDual_eq_pi_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] {mE : ∀ i, SigmaAlgebra (E i)}
    [∀ i, BorelSpace (E i)] [∀ i, SecondCountableTopology (E i)] [∀ i, CompleteSpace (E i)]
    {μ : (i : ι) → Measure (E i)} {ν : Measure (Π i, E i)} [∀ i, IsFiniteMeasure (μ i)]
    [IsFiniteMeasure ν] :
    (∀ L, charFunDual ν L = ∏ i, charFunDual (μ i) (L.comp (.single ℝ E i))) ↔
    ν = Measure.pi μ where
  mp h := by
    refine Measure.ext_of_charFunDual <| funext fun t ↦ ?_
    exact (h t).trans (charFunDual_pi t).symm
  mpr h := by subst ν; exact charFunDual_pi

/-- The characteristic function of a measure is a product of
characteristic functions if and only if it is a product measure.
This is `charFunDual_eq_pi_iff` for `PiLp`.
See `charFun_eq_pi_iff` for the Hilbert space version. -/
lemma charFunDual_eq_pi_iff' (p : ℝ≥0∞) [Fact (1 ≤ p)] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {mE : ∀ i, SigmaAlgebra (E i)} [∀ i, BorelSpace (E i)] [∀ i, SecondCountableTopology (E i)]
    [∀ i, CompleteSpace (E i)] {μ : (i : ι) → Measure (E i)} {ν : Measure (Π i, E i)}
    [∀ i, IsFiniteMeasure (μ i)] [IsFiniteMeasure ν] :
    (∀ L, charFunDual (ν.map (toLp p)) L =
      ∏ i, charFunDual (μ i) (L.comp
        ((PiLp.continuousLinearEquiv p ℝ E).symm.toContinuousLinearMap.comp (.single ℝ E i)))) ↔
    ν = Measure.pi μ where
  mp h := by
    let e := MeasurableEquiv.toLp p (Π i, E i)
    refine e.map_measurableEquiv_injective
      <| Measure.ext_of_charFunDual <| funext fun L ↦ ?_
    exact (h L).trans (charFunDual_pi' p L).symm
  mpr h := by subst ν; exact charFunDual_pi' p

/-- The characteristic function of a convolution of measures
is the product of the respective characteristic functions. -/
lemma charFunDual_conv {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (L : StrongDual ℝ E) : charFunDual (μ ∗ ν) L = charFunDual μ L * charFunDual ν L := by
  have h := (hasBochnerIntegral_charFunDual (μ := μ) L).prod_smul
    (hasBochnerIntegral_charFunDual (μ := ν) L)
  apply (hasBochnerIntegral_charFunDual L).unique
  unfold Measure.conv
  refine HasBochnerIntegral.map ?_ measurable_add.aemeasurable (by fun_prop)
  refine h.congr (.of_forall fun x ↦ ?_)
  simp [add_mul, Complex.exp_add]

end NormedSpace

end MeasureTheory
