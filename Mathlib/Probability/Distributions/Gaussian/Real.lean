/-
Copyright (c) 2023 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lorenzo Luccioli, Rémy Degenne, Alexander Bentkamp
-/
module

public import Mathlib.Data.Nat.Monus
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Gaussian distributions over ℝ

We define a Gaussian measure over the reals.

## Main definitions

* `gaussianPDFReal`: the function `μ v x ↦ (1 / (sqrt (2 * pi * v))) * exp (- (x - μ)^2 / (2 * v))`
  for `v ≠ 0`, which is the probability density function of a Gaussian distribution with mean `μ`
  and variance `v`.
* `gaussianPDF`: `ℝ≥0∞`-valued pdf,
  `gaussianPDF μ v hv x = ENNReal.ofReal (gaussianPDFReal μ v hv x)`.
* `gaussianReal`: a Gaussian measure on `ℝ`, parametrized by its mean `μ` and variance `v`.
  If `v = 0`, this is `dirac μ`, otherwise it is defined as the measure with density
  `gaussianPDF μ v hv` with respect to the Lebesgue measure.

## Parameter domain

`gaussianReal μ v` is defined for every variance `v : ℝ≥0`. A Gaussian measure on `ℝ` is either a
Dirac measure or a measure with a normal density ([bogachev1998], Definition 1.1.1), so the
degenerate Gaussian distribution `gaussianReal μ 0` is `dirac μ`; Siegrist likewise treats a
constant as a normal random variable with variance zero where convenient ([siegrist_random],
§5.6). For every `v`, `gaussianReal μ v` is the probability measure with characteristic function
`t ↦ exp (t * μ * I - v * t ^ 2 / 2)` (`charFun_gaussianReal`), and the degenerate distributions
make the family closed under all linear maps, including the zero map
(`gaussianReal_map_const_mul`), as Gaussian measures on vector spaces require.

A Dirac measure has no density with respect to the Lebesgue measure, and the density formula does
not hold for it ([siegrist_random], §5.6). So `gaussianPDFReal` and `gaussianPDF` take a proof
`hv : v ≠ 0`, and the Radon-Nikodym derivative of the degenerate distribution vanishes
(`rnDeriv_gaussianReal_zero_var`). The proof is an explicit argument without a default value: a
default would take the point in `gaussianPDFReal μ v x` as a proof.

## Main results

* `gaussianReal_add_const`: if `X` is a random variable with Gaussian distribution with mean `μ` and
  variance `v`, then `X + y` is Gaussian with mean `μ + y` and variance `v`.
* `gaussianReal_const_mul`: if `X` is a random variable with Gaussian distribution with mean `μ` and
  variance `v`, then `c * X` is Gaussian with mean `c * μ` and variance `c ^ 2 * v`.

## References

* [V. I. Bogachev, *Gaussian measures*][bogachev1998]
* [K. Siegrist, *Probability, Mathematical Statistics, and Stochastic Processes*][siegrist_random]
-/

@[expose] public section

open scoped ENNReal NNReal Real Complex

open MeasureTheory

namespace ProbabilityTheory

section GaussianPDF

/-- Probability density function of the Gaussian distribution with mean `μ` and variance `v`,
defined for `v ≠ 0`. -/
noncomputable
def gaussianPDFReal (μ : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (x : ℝ) : ℝ :=
  have hv' : 0 < (v : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  Checked.inv (√(2 * π * v))
    (Real.sqrt_pos.2 (mul_pos (mul_pos zero_lt_two Real.pi_pos) hv')).ne'.isUnit *
    rexp (Checked.div (-(x - μ) ^ 2) (2 * v) (mul_pos zero_lt_two hv').ne'.isUnit)

lemma gaussianPDFReal_def (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianPDFReal μ v hv =
      fun x ↦ (√(2 * π * v))⁻¹ * rexp (-(x - μ) ^ 2 / (2 * (v : ℝ))) := rfl

/-- The Gaussian pdf is positive. -/
lemma gaussianPDFReal_pos (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    0 < gaussianPDFReal μ v hv x := by
  rw [gaussianPDFReal]
  positivity

/-- The Gaussian pdf is nonnegative. -/
lemma gaussianPDFReal_nonneg (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    0 ≤ gaussianPDFReal μ v hv x :=
  (gaussianPDFReal_pos μ hv x).le

/-- The Gaussian pdf is measurable jointly in its parameters and its argument. -/
@[fun_prop]
lemma _root_.Measurable.gaussianPDFReal {α : Type*} {mα : SigmaAlgebra α} {m : α → ℝ}
    {v : α → ℝ≥0} {x : α → ℝ} (hm : Measurable m) (hv : Measurable v) (hx : Measurable x)
    (h₀ : ∀ a, v a ≠ 0) :
    Measurable fun a ↦ gaussianPDFReal (m a) (v a) (h₀ a) (x a) := by
  have hv_pos (a : α) : 0 < (v a : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (h₀ a))
  have h_scale (a : α) : IsUnit (2 * (v a : ℝ)) := (mul_pos zero_lt_two (hv_pos a)).ne'.isUnit
  have h_norm (a : α) : IsUnit (√(2 * π * (v a : ℝ))) :=
    (Real.sqrt_pos.2 (mul_pos (mul_pos zero_lt_two Real.pi_pos) (hv_pos a))).ne'.isUnit
  have h_scale_meas : Measurable fun a ↦ 2 * (v a : ℝ) :=
    measurable_const.mul hv.coe_nnreal_real
  have h_norm_meas : Measurable fun a ↦ √(2 * π * (v a : ℝ)) :=
    (measurable_const.mul hv.coe_nnreal_real).sqrt
  simp_rw [gaussianPDFReal_def]
  exact (h_norm_meas.inv₀ (hf := h_norm)).mul
    (((hx.sub hm).pow_const (2 : ℕ)).neg.div₀ (hgUnit := h_scale) h_scale_meas).exp

lemma measurable_gaussianPDFReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Measurable (gaussianPDFReal μ v hv) := by
  fun_prop

/-- The Gaussian pdf is strongly measurable. -/
lemma stronglyMeasurable_gaussianPDFReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    StronglyMeasurable (gaussianPDFReal μ v hv) := by
  fun_prop

open Set Real in
private lemma radial_gaussian_integral (b : ℝ) (hb : 0 < b) :
    ENNReal.ofReal (2 * b) * (∫⁻ r : ℝ in Ioi 0,
      ENNReal.ofReal r * ENNReal.ofReal (exp (-b * r ^ 2))) = 1 := by
  let φ (r : ℝ) := exp (-b * r ^ 2)
  have hd (r : ℝ) : HasDerivAt φ (-(2 * b * r * φ r)) r := by
    unfold φ
    convert! ((hasDerivAt_pow 2 r).const_mul (-b)).exp using 1
    ring
  have hi : InjOn φ (Ioi 0) := by
    intro x hx y hy he
    have hxy : x ^ 2 = y ^ 2 :=
      mul_left_cancel₀ (neg_ne_zero.mpr hb.ne') (Real.exp_injective he)
    exact (sq_eq_sq₀ (le_of_lt hx) (le_of_lt hy)).mp hxy
  have hr : φ '' Ioi 0 = Ioo 0 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨exp_pos _, exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hb)
        (sq_pos_of_pos hx))⟩
    · intro hy
      have hs := div_pos (neg_pos.mpr (Real.log_neg hy.1 hy.2)) hb
      refine ⟨√(-Real.log y / b), sqrt_pos.mpr hs, ?_⟩
      unfold φ
      rw [sq_sqrt hs.le, neg_mul, mul_div_cancel₀, neg_neg, Real.exp_log hy.1]
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (f := φ)
    (f' := fun r ↦ -(2 * b * r * φ r)) measurableSet_Ioi
    (fun r _ ↦ (hd r).hasDerivWithinAt) hi (fun _ ↦ 1)
  rw [hr, setLIntegral_one, Real.volume_Ioo] at h
  simp only [sub_zero, ENNReal.ofReal_one, mul_one] at h
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hp : 0 < r := hr
  unfold φ
  rw [abs_neg, abs_of_pos (show 0 < 2 * b * r * exp (-b * r ^ 2) by positivity),
    ENNReal.ofReal_mul (show 0 ≤ 2 * b * r by positivity),
    ENNReal.ofReal_mul (show 0 ≤ 2 * b by positivity), mul_assoc]

open Set Real in
private lemma gaussian_scale_lintegral (b : ℝ) (hb : 0 < b) :
    (∫⁻ x : ℝ, ENNReal.ofReal (exp (-b * x ^ 2))).toReal = √(π / b) := by
  let G (x : ℝ) := ENNReal.ofReal (exp (-b * x ^ 2))
  let R (x : ℝ) := ENNReal.ofReal x * G x
  have hG : Measurable G := by unfold G; fun_prop
  have hR : Measurable R := by unfold R; fun_prop
  have hs : (∫⁻ x : ℝ, G x) * (∫⁻ x : ℝ, G x) =
      (∫⁻ r : ℝ in Ioi 0, R r) * ENNReal.ofReal (2 * π) := by
    rw [← lintegral_productBySections_mul hG.aemeasurable hG.aemeasurable,
      ← Measure.volume_eq_productBySections, ← lintegral_comp_polarCoord_symm]
    have ha : (∫⁻ _ : ℝ in Ioo (-π) π, (1 : ℝ≥0∞)) = ENNReal.ofReal (2 * π) := by
      rw [setLIntegral_one, Real.volume_Ioo]
      congr 1
      ring
    rw [← ha, ← lintegral_productBySections_mul hR.aemeasurable aemeasurable_const]
    rw [Measure.productBySections_restrict, ← Measure.volume_eq_productBySections]
    refine lintegral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [G, R, smul_eq_mul, polarCoord_symm_apply, mul_one, ← ENNReal.ofReal_mul
      (exp_pos _).le, ← Real.exp_add]
    congr 3
    rw [← mul_add, mul_pow, mul_pow, ← mul_add, cos_sq_add_sin_sq, mul_one]
  have hr := congrArg ENNReal.toReal (radial_gaussian_integral b hb)
  change (ENNReal.ofReal (2 * b) * ∫⁻ r : ℝ in Ioi 0, R r).toReal = _ at hr
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_one] at hr
  apply (sq_eq_sq₀ ENNReal.toReal_nonneg (sqrt_nonneg _)).mp
  rw [sq_sqrt (div_pos Real.pi_pos hb).le, sq, ← ENNReal.toReal_mul, hs,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), eq_div_iff]
  linear_combination π * hr

/-- The Gaussian distribution pdf integrates to 1. -/
lemma lintegral_gaussianPDFReal_eq_one (μ : ℝ) {v : ℝ≥0} (h : v ≠ 0) :
    ∫⁻ x, ENNReal.ofReal (gaussianPDFReal μ v h x) = 1 := by
  have hv : 0 < (v : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h)
  have hden : 0 < (2 : ℝ) * v := mul_pos zero_lt_two hv
  have hinv : 0 < ((2 : ℝ) * v)⁻¹ := inv_pos.mpr hden
  rw [← ENNReal.toReal_eq_one_iff]
  let b := Checked.inv ((2 : ℝ) * v) hden.ne'.isUnit
  let f (x : ℝ) := ENNReal.ofReal (rexp (-b * x ^ 2))
  have hf : Measurable f := by unfold f; fun_prop
  have hshift : (∫⁻ x : ℝ, f (x - μ)) = ∫⁻ x : ℝ, f x := by
    rw [← lintegral_map hf (measurable_id'.sub_const μ), map_sub_right_eq_self volume μ]
  have hfn (x : ℝ) : ENNReal.ofReal (gaussianPDFReal μ v h x) =
      ENNReal.ofReal ((√(2 * π * v))⁻¹) * f (x - μ) := by
    rw [gaussianPDFReal_def, ENNReal.ofReal_mul (by positivity)]
    simp only [f, b, div_eq_inv_mul₀, mul_neg, neg_mul]
  simp_rw [hfn]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hshift, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), gaussian_scale_lintegral b hinv]
  have he : π / b = 2 * π * v := by
    dsimp only [b]
    rw [div_inv_eq_mul₀]
    ring
  rw [he, inv_mul_cancel₀]

@[fun_prop]
lemma integrable_gaussianPDFReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (gaussianPDFReal μ v hv) := by
  refine ⟨(stronglyMeasurable_gaussianPDFReal μ hv).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (gaussianPDFReal_nonneg μ hv)),
    lintegral_gaussianPDFReal_eq_one μ hv]
  exact ENNReal.one_lt_top

/-- The Gaussian distribution pdf integrates to 1. -/
lemma integral_gaussianPDFReal_eq_one (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, gaussianPDFReal μ v hv x = 1 := by
  have h := lintegral_gaussianPDFReal_eq_one μ hv
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal _ hv)
    (ae_of_all _ (gaussianPDFReal_nonneg _ hv)), ← ENNReal.ofReal_one] at h
  rwa [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (gaussianPDFReal_nonneg _ hv)
    (integrable_gaussianPDFReal _ hv).bochnerIntegralExists) zero_le_one]

lemma gaussianPDFReal_sub {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (x y : ℝ) :
    gaussianPDFReal μ v hv (x - y) = gaussianPDFReal (μ + y) v hv x := by
  simp only [gaussianPDFReal]
  rw [sub_add_eq_sub_sub_swap]

lemma gaussianPDFReal_add {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (x y : ℝ) :
    gaussianPDFReal μ v hv (x + y) = gaussianPDFReal (μ - y) v hv x := by
  rw [sub_eq_add_neg, ← gaussianPDFReal_sub, sub_eq_add_neg, neg_neg]

lemma gaussianPDFReal_inv_mul {μ : ℝ} {v : ℝ≥0} {c : ℝ} (hv : v ≠ 0) (hc : c ≠ 0) (x : ℝ) :
    gaussianPDFReal μ v hv (c⁻¹ * x)
      = |c| * gaussianPDFReal (c * μ) (.mk (c ^ 2) (sq_nonneg _) * v)
          (mul_ne_zero (fun h ↦ hc (by simpa using congrArg NNReal.toReal h)) hv) x := by
  have hv' : 0 < (v : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have hpos : 0 < 2 * π * (v : ℝ) := by positivity
  have h0 : 0 < (2 : ℝ) * v := by positivity
  have h1 : 0 < (2 : ℝ) * (c ^ 2 * v) := by positivity
  have hnorm : √(2 * π * (c ^ 2 * v)) = |c| * √(2 * π * v) := by
    calc
      _ = √(c ^ 2 * (2 * π * v)) := by congr 1; ring
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  have hnorm_pos : 0 < √(2 * π * (c ^ 2 * v)) := by positivity
  have hcoeff : |c| * (√(2 * π * (c ^ 2 * v)))⁻¹ = (√(2 * π * v))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left₀
    rw [mul_right_comm, ← hnorm, mul_inv_cancel₀]
  have hlin : (c⁻¹ * x - μ) * c = x - c * μ := by
    rw [sub_mul, mul_right_comm, inv_mul_cancel₀, one_mul, mul_comm μ c]
  have hexp : -(c⁻¹ * x - μ) ^ 2 / (2 * (v : ℝ)) = -(x - c * μ) ^ 2 / (2 * (c ^ 2 * v)) := by
    apply div_eq_div_iff.2
    rw [← hlin]
    ring
  simp only [gaussianPDFReal_def, NNReal.coe_mul, NNReal.coe_mk]
  rw [← mul_assoc, hcoeff, hexp]

lemma gaussianPDFReal_mul {μ : ℝ} {v : ℝ≥0} {c : ℝ} (hv : v ≠ 0) (hc : c ≠ 0) (x : ℝ) :
    gaussianPDFReal μ v hv (c * x)
      = |c⁻¹| * gaussianPDFReal (c⁻¹ * μ) (.mk (c⁻¹ ^ 2) (sq_nonneg _) * v)
          (mul_ne_zero (NNReal.coe_ne_zero.1 (pow_ne_zero _ (inv_ne_zero (ha := hc.isUnit)))) hv)
          x := by
  simpa only [inv_inv₀] using gaussianPDFReal_inv_mul hv (inv_ne_zero (ha := hc.isUnit)) x

/-- The pdf of a Gaussian distribution on ℝ with mean `μ` and variance `v`, defined for
`v ≠ 0`. -/
noncomputable
def gaussianPDF (μ : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (gaussianPDFReal μ v hv x)

lemma gaussianPDF_def (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianPDF μ v hv = fun x ↦ ENNReal.ofReal (gaussianPDFReal μ v hv x) := rfl

@[simp]
lemma toReal_gaussianPDF {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    (gaussianPDF μ v hv x).toReal = gaussianPDFReal μ v hv x := by
  rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg μ hv x)]

lemma gaussianPDF_pos (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) : 0 < gaussianPDF μ v hv x := by
  rw [gaussianPDF, ENNReal.ofReal_pos]
  exact gaussianPDFReal_pos _ hv _

lemma gaussianPDF_lt_top {μ : ℝ} {v : ℝ≥0} {hv : v ≠ 0} {x : ℝ} : gaussianPDF μ v hv x < ∞ := by
  simp [gaussianPDF]

lemma gaussianPDF_ne_top {μ : ℝ} {v : ℝ≥0} {hv : v ≠ 0} {x : ℝ} : gaussianPDF μ v hv x ≠ ∞ := by
  simp [gaussianPDF]

@[simp]
lemma support_gaussianPDF {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    Function.support (gaussianPDF μ v hv) = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true]
  exact (gaussianPDF_pos _ hv x).ne'

/-- The Gaussian pdf is measurable jointly in its parameters and its argument. -/
@[fun_prop]
lemma _root_.Measurable.gaussianPDF {α : Type*} {mα : SigmaAlgebra α} {m : α → ℝ}
    {v : α → ℝ≥0} {x : α → ℝ} (hm : Measurable m) (hv : Measurable v) (hx : Measurable x)
    (h₀ : ∀ a, v a ≠ 0) :
    Measurable fun a ↦ gaussianPDF (m a) (v a) (h₀ a) (x a) :=
  (hm.gaussianPDFReal hv hx h₀).ennreal_ofReal

lemma measurable_gaussianPDF (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Measurable (gaussianPDF μ v hv) := by
  fun_prop

lemma stronglyMeasurable_gaussianPDF (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    StronglyMeasurable (gaussianPDF μ v hv) := by
  fun_prop

@[simp]
lemma lintegral_gaussianPDF_eq_one (μ : ℝ) {v : ℝ≥0} (h : v ≠ 0) :
    ∫⁻ x, gaussianPDF μ v h x = 1 :=
  lintegral_gaussianPDFReal_eq_one μ h

end GaussianPDF

section GaussianReal

/-- A Gaussian distribution on `ℝ` with mean `μ` and variance `v`: the measure with density
`gaussianPDF μ v hv` if `hv : v ≠ 0`, and the degenerate Gaussian distribution `dirac μ` if
`v = 0`. -/
@[wikidata Q133871]
noncomputable
def gaussianReal (μ : ℝ) (v : ℝ≥0) : Measure ℝ :=
  if hv : v = 0 then Measure.dirac μ else volume.withDensity (gaussianPDF μ v hv)

lemma gaussianReal_of_var_ne_zero (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal μ v = volume.withDensity (gaussianPDF μ v hv) := dite_eq_right hv

@[simp]
lemma gaussianReal_zero_var (μ : ℝ) : gaussianReal μ 0 = Measure.dirac μ := dite_eq_left rfl

instance instIsProbabilityMeasureGaussianReal (μ : ℝ) (v : ℝ≥0) :
    IsProbabilityMeasure (gaussianReal μ v) where
  measure_univ := by by_cases h : v = 0 <;> simp [gaussianReal_of_var_ne_zero, h]

lemma nullSingletonClass_gaussianReal {μ : ℝ} {v : ℝ≥0} (h : v ≠ 0) :
    NullSingletonClass (gaussianReal μ v) := by
  rw [gaussianReal_of_var_ne_zero _ h]
  infer_instance

@[deprecated (since := "2026-06-09")]
alias noAtoms_gaussianReal := nullSingletonClass_gaussianReal

lemma gaussianReal_apply (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (s : Set ℝ) :
    gaussianReal μ v s = ∫⁻ x in s, gaussianPDF μ v hv x := by
  rw [gaussianReal_of_var_ne_zero _ hv, withDensity_apply' _ s]

lemma gaussianReal_apply_eq_integral (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (s : Set ℝ) :
    gaussianReal μ v s = ENNReal.ofReal (integral (volume.restrict s) (gaussianPDFReal μ v hv)
      (integrable_gaussianPDFReal _ hv).restrict.bochnerIntegralExists) := by
  rw [gaussianReal_apply _ hv s, ofReal_integral_eq_lintegral_ofReal]
  · rfl
  · exact (integrable_gaussianPDFReal _ hv).restrict
  · exact ae_of_all _ (gaussianPDFReal_nonneg _ hv)

lemma gaussianReal_absolutelyContinuous (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal μ v ≪ volume := by
  rw [gaussianReal_of_var_ne_zero _ hv]
  exact withDensity_absolutelyContinuous _ _

lemma gaussianReal_absolutelyContinuous' (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    volume ≪ gaussianReal μ v := by
  rw [gaussianReal_of_var_ne_zero _ hv]
  refine withDensity_absolutelyContinuous' ?_ ?_
  · exact (measurable_gaussianPDF _ hv).aemeasurable
  · exact ae_of_all _ (fun _ ↦ (gaussianPDF_pos _ hv _).ne')

/-- At positive variance the Gaussian density represents the entire law. -/
lemma rnDeriv_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal μ v).rnDeriv volume = (gaussianPDF μ v hv : (ae volume).Germ ℝ≥0∞) := by
  have h : (gaussianReal μ v).IsRNDeriv volume (gaussianPDF μ v hv) := by
    rw [gaussianReal_of_var_ne_zero _ hv]
    exact .of_withDensity _ (measurable_gaussianPDF μ hv)
  exact (Filter.Germ.mem_def.mp h.mem_rnDeriv).symm

/-- The degenerate Gaussian distribution is singular with respect to the Lebesgue measure, so its
Radon-Nikodym derivative vanishes almost everywhere. -/
lemma rnDeriv_gaussianReal_zero_var (μ : ℝ) : (gaussianReal μ 0).rnDeriv volume = 0 := by
  have h : (gaussianReal μ 0).IsRNDeriv volume 0 := by
    rw [gaussianReal_zero_var]
    exact .of_mutuallySingular (mutuallySingular_dirac μ volume)
  exact (Filter.Germ.mem_def.mp h.mem_rnDeriv).symm

lemma hasBochnerIntegral_gaussianReal_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : ℝ} {v : ℝ≥0} {f : ℝ → E} {a : E} (hv : v ≠ 0) :
    HasBochnerIntegral f a (gaussianReal μ v) ↔
      HasBochnerIntegral (fun x ↦ gaussianPDFReal μ v hv x • f x) a volume := by
  rw [gaussianReal_of_var_ne_zero _ hv,
    hasBochnerIntegral_withDensity_toReal_iff (measurable_gaussianPDF _ hv).aemeasurable
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  simp only [toReal_gaussianPDF]

lemma integral_gaussianReal_eq_integral_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : ℝ} {v : ℝ≥0} {f : ℝ → E} (hv : v ≠ 0)
    (hf : BochnerIntegralExists f (gaussianReal μ v) := by bochner_integral_exists) :
    ∫ x, f x ∂(gaussianReal μ v) = integral volume (fun x ↦ gaussianPDFReal μ v hv x • f x)
      ((hasBochnerIntegral_gaussianReal_iff hv).mp
        (hasBochnerIntegral_integral hf)).bochnerIntegralExists :=
  ((hasBochnerIntegral_gaussianReal_iff hv).mp (hasBochnerIntegral_integral hf)).integral_eq.symm

@[fun_prop]
lemma measurable_gaussianReal :
    Measurable gaussianReal.uncurry :=
  Measurable.dite (s := {p : ℝ × ℝ≥0 | p.2 = 0}) (f := fun p ↦ Measure.dirac p.1.1) (by fun_prop)
    (measurable_withDensity (f := fun (p : ({p : ℝ × ℝ≥0 | p.2 = 0}ᶜ : Set (ℝ × ℝ≥0))) x ↦
      gaussianPDF p.1.1 p.1.2 p.2 x) (by fun_prop))
    (measurableSet_eq_fun measurable_snd measurable_const)

section Transformations

variable {μ : ℝ} {v : ℝ≥0}

lemma _root_.MeasurableEmbedding.integrableOn_gaussianPDFReal_comp (hv : v ≠ 0)
    {f : ℝ → ℝ} (hf : MeasurableEmbedding f)
    {f' : ℝ → ℝ} (h_deriv : ∀ x, HasDerivAt f (f' x) x) {s : Set ℝ} (hs : MeasurableSet s) :
    Integrable (fun x ↦ |f' x| * gaussianPDFReal μ v hv (f x)) (volume.restrict s) :=
  (integrableOn_image_iff_integrableOn_abs_deriv_smul hs
    (fun x _ ↦ (h_deriv x).hasDerivWithinAt) hf.injective.injOn (gaussianPDFReal μ v hv)).mp
      (integrable_gaussianPDFReal μ hv).integrableOn

lemma _root_.MeasurableEmbedding.gaussianReal_comap_apply (hv : v ≠ 0)
    {f : ℝ → ℝ} (hf : MeasurableEmbedding f)
    {f' : ℝ → ℝ} (h_deriv : ∀ x, HasDerivAt f (f' x) x) {s : Set ℝ} (hs : MeasurableSet s) :
    (gaussianReal μ v).comap f s
      = ENNReal.ofReal (integral (volume.restrict s) (fun x ↦ |f' x| * gaussianPDFReal μ v hv (f x))
          (hf.integrableOn_gaussianPDFReal_comp hv h_deriv hs).bochnerIntegralExists) := by
  rw [Measure.comap_apply f hf.injective (fun _ ↦ hf.measurableSet_image.mpr) _ hs,
    gaussianReal_apply μ hv, lintegral_image_eq_lintegral_abs_deriv_mul hs
      (fun x _ ↦ (h_deriv x).hasDerivWithinAt) hf.injective.injOn,
    ofReal_integral_eq_lintegral_ofReal (hf.integrableOn_gaussianPDFReal_comp hv h_deriv hs)
      (ae_of_all _ fun x ↦ mul_nonneg (abs_nonneg _) (gaussianPDFReal_nonneg μ hv _))]
  simp only [gaussianPDF_def, ENNReal.ofReal_mul (abs_nonneg _)]

lemma _root_.MeasurableEquiv.gaussianReal_map_symm_apply (hv : v ≠ 0) (f : ℝ ≃ᵐ ℝ) {f' : ℝ → ℝ}
    (h_deriv : ∀ x, HasDerivAt f (f' x) x) {s : Set ℝ} (hs : MeasurableSet s) :
    ((gaussianReal μ v).map f.symm) s
      = ENNReal.ofReal (integral (volume.restrict s) (fun x ↦ |f' x| * gaussianPDFReal μ v hv (f x))
          (f.measurableEmbedding.integrableOn_gaussianPDFReal_comp
            hv h_deriv hs).bochnerIntegralExists) := by
  rw [MeasurableEquiv.map_symm]
  exact f.measurableEmbedding.gaussianReal_comap_apply hv h_deriv hs

/-- The map of a Gaussian distribution by addition of a constant is a Gaussian. -/
lemma gaussianReal_map_add_const (y : ℝ) :
    (gaussianReal μ v).map (· + y) = gaussianReal (μ + y) v := by
  by_cases hv : v = 0
  · simp [hv, gaussianReal_zero_var]
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.addRight y).symm.toMeasurableEquiv
  have he' : ∀ x, HasDerivAt e ((fun _ ↦ 1) x) x := fun _ ↦ (hasDerivAt_id _).sub_const y
  change (gaussianReal μ v).map e.symm = gaussianReal (μ + y) v
  ext s' hs'
  rw [MeasurableEquiv.gaussianReal_map_symm_apply hv e he' hs']
  simp only [abs_one, one_mul]
  rw [gaussianReal_apply_eq_integral _ hv s']
  simp [e, gaussianPDFReal_sub hv _ y, Homeomorph.addRight, ← sub_eq_add_neg]

/-- The map of a Gaussian distribution by addition of a constant is a Gaussian. -/
lemma gaussianReal_map_const_add (y : ℝ) :
    (gaussianReal μ v).map (y + ·) = gaussianReal (μ + y) v := by
  simp_rw [add_comm y]
  exact gaussianReal_map_add_const y

/-- The map of a Gaussian distribution by multiplication by a constant is a Gaussian. -/
lemma gaussianReal_map_const_mul (c : ℝ) :
    (gaussianReal μ v).map (c * ·) = gaussianReal (c * μ) (.mk (c ^ 2) (sq_nonneg _) * v) := by
  by_cases hv : v = 0
  · simp [hv, mul_zero, gaussianReal_zero_var]
  by_cases hc : c = 0
  · simp [hc, zero_mul]
  have hc' : IsUnit c := (show c ≠ 0 from hc).isUnit
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ c hc).symm.toMeasurableEquiv
  have he' : ∀ x, HasDerivAt e ((fun _ ↦ c⁻¹) x) x := by
    suffices ∀ x, HasDerivAt (fun x => c⁻¹ * x) (c⁻¹ * 1) x by rwa [mul_one] at this
    exact fun _ ↦ HasDerivAt.const_mul _ (hasDerivAt_id _)
  change (gaussianReal μ v).map e.symm = gaussianReal (c * μ) (.mk (c ^ 2) (sq_nonneg _) * v)
  ext s' hs'
  rw [MeasurableEquiv.gaussianReal_map_symm_apply hv e he' hs',
    gaussianReal_apply_eq_integral _ _ s']
  swap
  · simp only [ne_eq, mul_eq_zero, hv, or_false]
    rw [← NNReal.coe_inj]
    simp [hc]
  simp only [e, Homeomorph.toMeasurableEquiv_coe, Homeomorph.mulLeft₀_symm_apply,
    gaussianPDFReal_inv_mul hv hc]
  congr with x
  suffices |c⁻¹| * |c| = 1 by rw [← mul_assoc, this, one_mul]
  rw [abs_inv, inv_mul_cancel₀ (ha := (abs_pos.2 hc).ne'.isUnit)]

/-- The map of a Gaussian distribution by multiplication by a constant is a Gaussian. -/
lemma gaussianReal_map_mul_const (c : ℝ) :
    (gaussianReal μ v).map (· * c) = gaussianReal (c * μ) (.mk (c ^ 2) (sq_nonneg _) * v) := by
  simp_rw [mul_comm _ c]
  exact gaussianReal_map_const_mul c

lemma gaussianReal_map_neg : (gaussianReal μ v).map (fun x ↦ -x) = gaussianReal (-μ) v := by
  simpa using gaussianReal_map_const_mul (μ := μ) (v := v) (-1)

private lemma isUnit_nnreal_sq (c : ℝ) (hc : IsUnit c) : IsUnit (⟨c ^ 2, sq_nonneg _⟩ : ℝ≥0) :=
  (NNReal.coe_ne_zero.1 (show ((⟨c ^ 2, sq_nonneg _⟩ : ℝ≥0) : ℝ) ≠ 0 from
    (hc.pow 2).ne_zero)).isUnit

/-- Scaling a Gaussian distribution by the reciprocal of a nonzero constant is Gaussian. -/
lemma gaussianReal_map_div_const (c : ℝ) {hc : IsUnit c} :
    (gaussianReal μ v).map (fun x : ℝ ↦ x / c) =
      gaussianReal (μ / c)
        (Checked.div v ⟨c ^ 2, sq_nonneg _⟩ (by exact isUnit_nnreal_sq c hc)) := by
  have hinv : (⟨c⁻¹ ^ 2, sq_nonneg _⟩ : ℝ≥0) =
      Checked.inv ⟨c ^ 2, sq_nonneg _⟩ (isUnit_nnreal_sq c hc) := by
    apply NNReal.coe_injective
    exact (inv_pow₀ 2).trans
      (NNReal.coe_inv _ (hr := isUnit_nnreal_sq c hc)).symm
  simp only [div_eq_inv_mul₀, gaussianReal_map_const_mul]
  exact congrArg (gaussianReal (c⁻¹ * μ)) <|
    (congrArg (fun x : ℝ≥0 ↦ x * v) hinv).trans
      (div_eq_inv_mul₀ v _ (hb := isUnit_nnreal_sq c hc)).symm

lemma gaussianReal_map_sub_const (y : ℝ) :
    (gaussianReal μ v).map (· - y) = gaussianReal (μ - y) v := by
  simp_rw [sub_eq_add_neg, gaussianReal_map_add_const]

lemma gaussianReal_map_const_sub (y : ℝ) :
    (gaussianReal μ v).map (y - ·) = gaussianReal (y - μ) v := by
  have hfun : (fun x : ℝ ↦ y - x) = (fun x ↦ y + x) ∘ fun x ↦ -x := by
    ext
    exact sub_eq_add_neg _ _
  calc
    _ = (gaussianReal μ v).map ((fun x ↦ y + x) ∘ fun x ↦ -x) :=
      Measure.map_congr (ae_of_all _ fun x ↦ congrFun hfun x) (by fun_prop)
    _ = ((gaussianReal μ v).map (fun x ↦ -x)).map (fun x ↦ y + x) :=
      (Measure.map_map (by fun_prop) (by fun_prop)).symm
    _ = _ := by rw [gaussianReal_map_neg, gaussianReal_map_const_add, add_comm,
      sub_eq_add_neg]

variable {Ω : Type*} {mΩ : SigmaAlgebra Ω} {P : Measure Ω} {X : Ω → ℝ}

/-- If `X` is a real random variable with Gaussian law with mean `μ` and variance `v`, then `X + y`
has Gaussian law with mean `μ + y` and variance `v`. -/
lemma gaussianReal_add_const (hX : HasLaw X (gaussianReal μ v) P) (y : ℝ) :
    HasLaw (fun ω ↦ X ω + y) (gaussianReal (μ + y) v) P :=
  HasLaw.comp ⟨by fun_prop, gaussianReal_map_add_const y⟩ hX

/-- If `X` is a real random variable with Gaussian law with mean `μ` and variance `v`, then `y + X`
has Gaussian law with mean `μ + y` and variance `v`. -/
lemma gaussianReal_const_add (hX : HasLaw X (gaussianReal μ v) P) (y : ℝ) :
    HasLaw (fun ω ↦ y + X ω) (gaussianReal (μ + y) v) P :=
  HasLaw.comp ⟨by fun_prop, gaussianReal_map_const_add y⟩ hX

/-- If `X` is a real random variable with Gaussian law with mean `μ` and variance `v`, then `X - y`
has Gaussian law with mean `μ - y` and variance `v`. -/
lemma gaussianReal_sub_const (hX : HasLaw X (gaussianReal μ v) P) (y : ℝ) :
    HasLaw (fun ω ↦ X ω - y) (gaussianReal (μ - y) v) P :=
  HasLaw.comp ⟨by fun_prop, gaussianReal_map_sub_const y⟩ hX

/-- If `X` is a real random variable with Gaussian law with mean `μ` and variance `v`, then `c * X`
has Gaussian law with mean `c * μ` and variance `c ^ 2 * v`. -/
lemma gaussianReal_const_mul (hX : HasLaw X (gaussianReal μ v) P) (c : ℝ) :
    HasLaw (fun ω ↦ c * X ω) (gaussianReal (c * μ) (.mk (c ^ 2) (sq_nonneg _) * v)) P :=
  HasLaw.comp ⟨by fun_prop, gaussianReal_map_const_mul c⟩ hX

/-- If `X` is a real random variable with Gaussian law with mean `μ` and variance `v`, then `X * c`
has Gaussian law with mean `c * μ` and variance `c ^ 2 * v`. -/
lemma gaussianReal_mul_const (hX : HasLaw X (gaussianReal μ v) P) (c : ℝ) :
    HasLaw (fun ω ↦ X ω * c) (gaussianReal (c * μ) (.mk (c ^ 2) (sq_nonneg _) * v)) P :=
  HasLaw.comp ⟨by fun_prop, gaussianReal_map_mul_const c⟩ hX

lemma gaussianReal_neg (hX : HasLaw X (gaussianReal μ v) P) :
    HasLaw (-X) (gaussianReal (-μ) v) P := by
  rw [Pi.neg_def, ← Function.comp_def]
  exact HasLaw.comp ⟨by fun_prop, gaussianReal_map_neg⟩ hX

/-- Dividing a Gaussian random variable by a nonzero constant `c` scales its mean by `c⁻¹`
and its variance by `(c ^ 2)⁻¹`. -/
lemma gaussianReal_div_const (hX : HasLaw X (gaussianReal μ v) P) (c : ℝ) {hc : IsUnit c} :
    HasLaw (fun ω ↦ X ω / c)
      (gaussianReal (μ / c)
        (Checked.div v ⟨c ^ 2, sq_nonneg _⟩ (by exact isUnit_nnreal_sq c hc))) P :=
  HasLaw.comp ⟨by fun_prop, gaussianReal_map_div_const c⟩ hX

/-- If `X` is a real random variable with Gaussian law with mean `μ` and variance `v`, then `y - X`
has Gaussian law with mean `y - μ` and variance `v`. -/
lemma gaussianReal_const_sub (hX : HasLaw X (gaussianReal μ v) P) (y : ℝ) :
    HasLaw (fun ω ↦ y - X ω) (gaussianReal (y - μ) v) P :=
  HasLaw.comp ⟨by fun_prop, gaussianReal_map_const_sub y⟩ hX

end Transformations

section CharacteristicFunction

open Real Complex

variable {Ω : Type*} {mΩ : SigmaAlgebra Ω} {p : Measure Ω} {μ : ℝ} {v : ℝ≥0} {X : Ω → ℝ}

private lemma gaussianPDFReal_mul_exp (hv : v ≠ 0) (t x : ℝ) :
    gaussianPDFReal μ v hv x * rexp (t * x) =
      rexp (μ * t + v * t ^ 2 / 2) * gaussianPDFReal (μ + v * t) v hv x := by
  have hvR : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  simp only [gaussianPDFReal_def, mul_assoc]
  rw [mul_left_comm (rexp _) _ (rexp _), ← Real.exp_add, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- Exponential tilting translates a Gaussian density, so the real exponential is
integrable at every parameter. The zero-variance law is a point mass. -/
lemma integrable_exp_mul_gaussianReal (t : ℝ) :
    Integrable (fun x ↦ rexp (t * x)) (gaussianReal μ v) := by
  by_cases hv : v = 0
  · subst v
    rw [gaussianReal_zero_var]
    exact integrable_dirac (by simp)
  rw [gaussianReal_of_var_ne_zero μ hv, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF _ hv) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  simp_rw [toReal_gaussianPDF, smul_eq_mul, gaussianPDFReal_mul_exp hv]
  exact (integrable_gaussianPDFReal _ hv).const_mul _

lemma integrable_cexp_mul_gaussianReal (z : ℂ) :
    Integrable (fun x : ℝ ↦ cexp (z * x)) (gaussianReal μ v) :=
  integrable_cexp_mul_of_re_mem_integrableExpSet (X := id) aemeasurable_id
    (integrable_exp_mul_gaussianReal z.re)

private lemma mgf_id_gaussianReal_apply (t : ℝ) :
    mgf id (gaussianReal μ v) t (integrable_exp_mul_gaussianReal t) =
      rexp (μ * t + v * t ^ 2 / 2) := by
  by_cases hv : v = 0
  · subst v
    simp [mgf_dirac', mul_comm t μ]
  have h := (integral_eq_iff_hasBochnerIntegral (integrable_gaussianPDFReal
    (μ + v * t) hv).bochnerIntegralExists).mp (integral_gaussianPDFReal_eq_one _ hv)
  rw [mgf_eq_integral, integral_eq_iff_hasBochnerIntegral, hasBochnerIntegral_gaussianReal_iff hv]
  have h' := h.smul (rexp (μ * t + v * t ^ 2 / 2))
  rw [smul_eq_mul, mul_one] at h'
  refine h'.congr (ae_of_all _ fun x ↦ ?_)
  exact (gaussianPDFReal_mul_exp hv t x).symm

@[simp]
lemma integrableExpSet_id_gaussianReal : integrableExpSet id (gaussianReal μ v) = Set.univ := by
  ext
  simpa [integrableExpSet] using integrable_exp_mul_gaussianReal _

open Filter Topology in
/-- Completing the square gives the MGF on the real axis, and analytic continuation
then determines the complex MGF at every parameter. -/
theorem complexMGF_id_gaussianReal (z : ℂ) :
    complexMGF id (gaussianReal μ v) z (integrable_cexp_mul_gaussianReal z) =
      cexp (z * μ + v * z ^ 2 / 2) := by
  obtain ⟨F, hF⟩ := exists_isComplexMGFOnStrip id (gaussianReal μ v)
  let G (w : ℂ) := cexp (w * μ + v * w ^ 2 / 2)
  have ha : AnalyticOnNhd ℂ F Set.univ := by
    simpa using analyticOnNhd_complexMGF hF
  have hb : AnalyticOnNhd ℂ G Set.univ := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_univ
    unfold G
    fun_prop
  have he (x : ℝ) : F x = G x := by
    rw [hF.ofReal (by simp), mgf_id_gaussianReal_apply]
    simp [G, mul_comm (x : ℂ)]
  have hf : ∃ᶠ w in 𝓝[≠] (0 : ℂ), F w = G w := by
    have hr : ∃ᶠ (x : ℝ) in 𝓝[≠] (0 : ℝ), F x = G x := .of_forall he
    rw [frequently_iff_seq_forall] at hr ⊢
    obtain ⟨xs, hx, heq⟩ := hr
    refine ⟨fun n ↦ xs n, ?_, heq⟩
    rw [tendsto_nhdsWithin_iff] at hx ⊢
    exact ⟨by simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hx.1,
      by simpa using hx.2⟩
  exact (hF z (by simp)).symm.trans (congrFun (ha.eq_of_frequently_eq hb hf) z)

/-- The complex moment-generating function of a random variable with Gaussian distribution
with mean `μ` and variance `v` is given by `z ↦ exp (z * μ + v * z ^ 2 / 2)`. -/
theorem complexMGF_gaussianReal (hX : HasLaw X (gaussianReal μ v) p) (z : ℂ) :
    complexMGF X p z (hX.integrable_comp (integrable_cexp_mul_gaussianReal z)) =
      cexp (z * μ + v * z ^ 2 / 2) := by
  have hh : HasBochnerIntegral (fun x : ℝ ↦ cexp (z * x))
      (cexp (z * μ + v * z ^ 2 / 2)) (p.map X hX.aemeasurable) := by
    rw [hX.map_eq]
    exact (integral_eq_iff_hasBochnerIntegral (integrable_cexp_mul_gaussianReal
      z).bochnerIntegralExists).mp (complexMGF_id_gaussianReal z)
  exact (hh.comp_aemeasurable hX.aemeasurable).integral_eq

/-- The characteristic function of a Gaussian distribution with mean `μ` and variance `v`
is given by `t ↦ exp (t * μ * I - v * t ^ 2 / 2)`. -/
theorem charFun_gaussianReal (t : ℝ) :
    charFun (gaussianReal μ v) t = cexp (t * μ * I - v * t ^ 2 / 2) := by
  rw [← complexMGF_id_mul_I, complexMGF_id_gaussianReal]
  congr
  simp only [mul_pow, I_sq, mul_neg, mul_one, sub_eq_add_neg]
  push_cast
  ring_nf

/-- The moment-generating function of a random variable with Gaussian distribution
with mean `μ` and variance `v` is given by `t ↦ exp (μ * t + v * t ^ 2 / 2)`. -/
theorem mgf_gaussianReal (hX : HasLaw X (gaussianReal μ v) p) (t : ℝ) :
    mgf X p t (hX.integrable_comp (integrable_exp_mul_gaussianReal t)) =
      rexp (μ * t + v * t ^ 2 / 2) := by
  apply Complex.ofReal_injective
  rw [← complexMGF_ofReal, complexMGF_gaussianReal hX, mul_comm μ, Complex.ofReal_exp]
  push_cast
  rfl

theorem mgf_fun_id_gaussianReal :
    (fun t ↦ mgf (fun x ↦ x) (gaussianReal μ v) t (integrable_exp_mul_gaussianReal t)) =
      fun t ↦ rexp (μ * t + v * t ^ 2 / 2) := by
  funext t
  exact mgf_gaussianReal (μ := μ) (v := v) (by simp) t

theorem mgf_id_gaussianReal :
    (fun t ↦ mgf id (gaussianReal μ v) t (integrable_exp_mul_gaussianReal t)) =
      fun t ↦ rexp (μ * t + v * t ^ 2 / 2) :=
  mgf_fun_id_gaussianReal

/-- The cumulant-generating function of a random variable with Gaussian distribution
with mean `μ` and variance `v` is given by `t ↦ μ * t + v * t ^ 2 / 2`. -/
theorem cgf_gaussianReal (hX : HasLaw X (gaussianReal μ v) p) (t : ℝ) :
    cgf X p t (hX.integrable_comp (integrable_exp_mul_gaussianReal t))
      (by rw [mgf_gaussianReal hX]; exact Real.exp_pos _) = μ * t + v * t ^ 2 / 2 := by
  rw [cgf_eq_log_mgf, mgf_gaussianReal hX t, Real.log_exp]

@[simp]
lemma integrableExpSet_fun_id_gaussianReal :
    integrableExpSet (fun x ↦ x) (gaussianReal μ v) = Set.univ :=
  integrableExpSet_id_gaussianReal

lemma isMGFOnInterior_gaussianReal :
    IsMGFOnInterior (fun x ↦ x) (gaussianReal μ v) (fun t ↦ rexp (μ * t + v * t ^ 2 / 2)) :=
  fun t _ ↦ (congrFun (mgf_fun_id_gaussianReal (μ := μ) (v := v)) t).symm

end CharacteristicFunction

section Moments

variable {μ : ℝ} {v : ℝ≥0}

private lemma hasDerivAt_gaussian_exponent (v : ℝ≥0) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ v * u ^ 2 / 2) (v * t) t := by
  have h := (((hasDerivAt_id t).fun_pow 2).const_mul (v : ℝ)).div_const 2
    (hd := (two_ne_zero : (2 : ℝ) ≠ 0).isUnit)
  let slope : ℝ := (v : ℝ) * (((2 : ℕ) : ℝ) * t ^ ((2 : ℕ) ∸ 1) * 1) / 2
  change HasDerivAt (fun u : ℝ ↦ v * u ^ 2 / 2) slope t at h
  have h_slope : slope = v * t := by
    simp only [slope, Nat.cast_ofNat, Nat.reduceMonus, pow_one, mul_one]
    ring
  exact h_slope ▸ h

/-- All the moments of a real Gaussian distribution are finite. That is, the identity is in Lp for
all finite `p`. -/
lemma memLp_id_gaussianReal (p : ℝ≥0) : MemLp id p (gaussianReal μ v) :=
  memLp_of_mem_interior_integrableExpSet (by simp) p

/-- All the moments of a real Gaussian distribution are finite. That is, the identity is in Lp for
all finite `p`. -/
lemma memLp_id_gaussianReal' (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp id p (gaussianReal μ v) := by
  lift p to ℝ≥0 using hp
  exact memLp_id_gaussianReal p

lemma integrable_id_gaussianReal : Integrable id (gaussianReal μ v) :=
  integrable_of_mem_interior_integrableExpSet (by simp)

lemma varianceExists_id_gaussianReal : VarianceExists id (gaussianReal μ v) :=
  .of_memLp (memLp_id_gaussianReal' 2 (by simp))

/-- A real Gaussian has mean equal to its location parameter. -/
@[simp]
lemma integral_id_gaussianReal :
    integral (gaussianReal μ v) id integrable_id_gaussianReal.bochnerIntegralExists = μ := by
  change integral (gaussianReal μ v) (fun x ↦ x) _ = μ
  rw [← deriv_mgf_zero isMGFOnInterior_gaussianReal (by simp)]
  have h := ((hasDerivAt_id (0 : ℝ)).const_mul μ).add (hasDerivAt_gaussian_exponent v 0)
  simpa using h.exp.deriv

/-- The second central moment equals the variance parameter. -/
@[simp]
lemma variance_fun_id_gaussianReal :
    variance (fun x ↦ x) (gaussianReal μ v) varianceExists_id_gaussianReal = v := by
  have h := varianceExists_id_gaussianReal (μ := μ) (v := v)
  change variance id (gaussianReal μ v) h = _
  rw [variance_eq_sub h.memLp, integral_id_gaussianReal]
  let F := fun t : ℝ ↦ rexp (μ * t + v * t ^ 2 / 2)
  have hd (t : ℝ) : HasDerivAt F (F t * (μ + v * t)) t := by
    simpa [F] using (((hasDerivAt_id t).const_mul μ).add
      (hasDerivAt_gaussian_exponent v t)).exp
  have he : deriv F = fun t ↦ F t * (μ + v * t) := funext fun t ↦ (hd t).deriv
  have h₂ : iteratedDeriv 2 F 0 = (v : ℝ) + μ ^ 2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, he]
    have h' := (hd 0).mul (((hasDerivAt_id (0 : ℝ)).const_mul (v : ℝ)).const_add μ)
    refine h'.deriv.trans ?_
    simp [F]
    ring
  have h₀ := iteratedDeriv_mgf_zero (μ := gaussianReal μ v)
    isMGFOnInterior_gaussianReal (by simp) 2
  refine (congrArg (· - μ ^ 2) h₀.symm).trans ?_
  exact (congrArg (· - μ ^ 2) h₂).trans (add_sub_cancel_right _ _)

@[simp]
lemma variance_id_gaussianReal :
    variance id (gaussianReal μ v) varianceExists_id_gaussianReal = v :=
  variance_fun_id_gaussianReal

end Moments

/-- Two real Gaussian distributions are equal iff they have the same mean and variance. -/
lemma gaussianReal_ext_iff {μ₁ μ₂ : ℝ} {v₁ v₂ : ℝ≥0} :
    gaussianReal μ₁ v₁ = gaussianReal μ₂ v₂ ↔ μ₁ = μ₂ ∧ v₁ = v₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have he : HasBochnerIntegral id μ₁ (gaussianReal μ₁ v₁) :=
    (integral_eq_iff_hasBochnerIntegral _).mp integral_id_gaussianReal
  rw [h] at he
  have hμ : μ₁ = μ₂ := he.unique ((integral_eq_iff_hasBochnerIntegral _).mp
    integral_id_gaussianReal)
  refine ⟨hμ, NNReal.eq ?_⟩
  have hv : HasBochnerIntegral (fun x ↦ (x - μ₁) ^ 2) (v₁ : ℝ) (gaussianReal μ₁ v₁) := by
    have h' := (variance_eq_integral (varianceExists_id_gaussianReal (μ := μ₁) (v := v₁))).symm
    have h'' := (integral_eq_iff_hasBochnerIntegral _).mp (h'.trans variance_id_gaussianReal)
    simpa only [id_eq, integral_id_gaussianReal] using h''
  rw [h, hμ] at hv
  have h' := (variance_eq_integral (varianceExists_id_gaussianReal (μ := μ₂) (v := v₂))).symm
  have h'' := (integral_eq_iff_hasBochnerIntegral _).mp (h'.trans variance_id_gaussianReal)
  exact hv.unique (by simpa only [id_eq, integral_id_gaussianReal] using h'')

section LinearMap

variable {μ : ℝ} {v : ℝ≥0}

lemma gaussianReal_map_linearMap (L : ℝ →ₗ[ℝ] ℝ) :
    (gaussianReal μ v).map L = gaussianReal (L μ) ((L 1 ^ 2).toNNReal * v) := by
  have hfun : (L : ℝ → ℝ) = fun x ↦ L 1 * x := by simp
  calc
    _ = (gaussianReal μ v).map (fun x ↦ L 1 * x) :=
      Measure.map_congr (ae_of_all _ fun x ↦ congrFun hfun x) (by fun_prop)
    _ = gaussianReal (L 1 * μ) ((L 1 ^ 2).toNNReal * v) := by
      simpa [Real.toNNReal_of_nonneg (sq_nonneg (L 1))] using
        (gaussianReal_map_const_mul (μ := μ) (v := v) (L 1))
    _ = _ := by
      congr
      simp

lemma gaussianReal_map_continuousLinearMap (L : ℝ →L[ℝ] ℝ) :
    (gaussianReal μ v).map L = gaussianReal (L μ) ((L 1 ^ 2).toNNReal * v) :=
  gaussianReal_map_linearMap L

lemma integrable_linearMap_gaussianReal (L : ℝ →ₗ[ℝ] ℝ) :
    Integrable L (gaussianReal μ v) :=
  L.toContinuousLinearMap.integrable_comp (integrable_id_gaussianReal (μ := μ) (v := v))

lemma varianceExists_linearMap_gaussianReal (L : ℝ →ₗ[ℝ] ℝ) :
    VarianceExists L (gaussianReal μ v) :=
  .of_memLp (ContinuousLinearMap.comp_memLp' L.toContinuousLinearMap
    (memLp_id_gaussianReal' 2 (by simp)))

@[simp]
lemma integral_linearMap_gaussianReal (L : ℝ →ₗ[ℝ] ℝ) :
    integral (gaussianReal μ v) L (integrable_linearMap_gaussianReal L).bochnerIntegralExists =
      L μ :=
  (L.toContinuousLinearMap.integral_comp_id_comm
    integrable_id_gaussianReal.bochnerIntegralExists).trans (congrArg L integral_id_gaussianReal)

@[simp]
lemma integral_continuousLinearMap_gaussianReal (L : ℝ →L[ℝ] ℝ) :
    integral (gaussianReal μ v) L (integrable_linearMap_gaussianReal L).bochnerIntegralExists =
      L μ := integral_linearMap_gaussianReal L

@[simp]
lemma variance_linearMap_gaussianReal (L : ℝ →ₗ[ℝ] ℝ) :
    variance L (gaussianReal μ v) (varianceExists_linearMap_gaussianReal L) =
      (L 1 ^ 2).toNNReal * v := by
  have hh := variance_id_map (μ := gaussianReal μ v) (varianceExists_linearMap_gaussianReal L)
  simpa only [gaussianReal_map_linearMap, variance_id_gaussianReal, NNReal.coe_mul] using hh.symm

@[simp]
lemma variance_continuousLinearMap_gaussianReal (L : ℝ →L[ℝ] ℝ) :
    variance L (gaussianReal μ v) (varianceExists_linearMap_gaussianReal L) =
      (L 1 ^ 2).toNNReal * v := variance_linearMap_gaussianReal L

end LinearMap

/-- The convolution of two real Gaussian distributions with means `m₁, m₂` and variances `v₁, v₂`
is a real Gaussian distribution with mean `m₁ + m₂` and variance `v₁ + v₂`. -/
lemma gaussianReal_conv_gaussianReal {m₁ m₂ : ℝ} {v₁ v₂ : ℝ≥0} :
    (gaussianReal m₁ v₁) ∗ (gaussianReal m₂ v₂) = gaussianReal (m₁ + m₂) (v₁ + v₂) := by
  refine Measure.ext_of_charFun ?_
  ext t
  simp_rw [charFun_conv, charFun_gaussianReal]
  rw [← Complex.exp_add]
  simp only [Complex.ofReal_add, NNReal.coe_add]
  push_cast
  ring_nf

/- The sum of two real Gaussian variables with means `m₁, m₂` and variances `v₁, v₂` is a real
Gaussian distribution with mean `m₁ + m₂` and variance `v_1 + v_2`. -/
lemma gaussianReal_add_gaussianReal_of_indepFun {Ω} {mΩ : SigmaAlgebra Ω} {P : Measure Ω}
    {m₁ m₂ : ℝ} {v₁ v₂ : ℝ≥0} {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal m₁ v₁) P) (hY : HasLaw Y (gaussianReal m₂ v₂) P) :
    P.map (X + Y) = gaussianReal (m₁ + m₂) (v₁ + v₂) := by
  have hσX : SigmaFinite (P.map X hX.aemeasurable) := by
    simpa only [hX.map_eq] using (inferInstance : SigmaFinite (gaussianReal m₁ v₁))
  have hσY : SigmaFinite (P.map Y hY.aemeasurable) := by
    simpa only [hY.map_eq] using (inferInstance : SigmaFinite (gaussianReal m₂ v₂))
  calc
    _ = P.map X hX.aemeasurable ∗ P.map Y hY.aemeasurable :=
      hXY.map_add_eq_map_conv_map₀' hX.aemeasurable hY.aemeasurable hσX hσY
    _ = gaussianReal m₁ v₁ ∗ gaussianReal m₂ v₂ := by simp only [hX.map_eq, hY.map_eq]
    _ = _ := gaussianReal_conv_gaussianReal

end GaussianReal

end ProbabilityTheory
