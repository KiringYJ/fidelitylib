/-
Copyright (c) 2024 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Kontorovich, David Loeffler, Heather Macbeth, Sébastien Gouëzel, Yi-Jing Tseng
-/
module

public import Mathlib.Data.Nat.Monus.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Derivatives of the Fourier transform

A locally defined family of Fourier integrals can be differentiated at a point
when the derivative integrand is suitably dominated and has a target-valued
integral there. Higher derivatives are characterized using the same relation,
only up to the requested order.

For the Fourier integral of a derivative we integrate along translates of a unit
segment. Translation invariance makes the difference of endpoint integrals vanish.
-/


@[expose] public section

noncomputable section

open Real Complex MeasureTheory Filter TopologicalSpace

open scoped FourierTransform Topology ContDiff

-- without this local instance, Lean tries first the instance
-- `secondCountableTopologyEither_of_right` (whose priority is 100) and takes a very long time to
-- fail. Since we only use the left instance in this file, we make sure it is tried first.
attribute [local instance 101] secondCountableTopologyEither_of_left

namespace Real

lemma hasDerivAt_fourierChar (x : ℝ) : HasDerivAt (𝐞 · : ℝ → ℂ) (2 * π * I * 𝐞 x) x := by
  have h1 (y : ℝ) : 𝐞 y = fourier 1 (y : UnitAddCircle) := by
    rw [fourierChar_apply, fourier_coe_apply]
    push_cast
    ring_nf
  simpa only [h1, Int.cast_one, ofReal_one, div_one₀, mul_one] using hasDerivAt_fourier 1 1 x

lemma differentiable_fourierChar : Differentiable ℝ (𝐞 · : ℝ → ℂ) :=
  fun x ↦ (Real.hasDerivAt_fourierChar x).differentiableAt

lemma deriv_fourierChar (x : ℝ) : deriv (𝐞 · : ℝ → ℂ) x = 2 * π * I * 𝐞 x :=
  (Real.hasDerivAt_fourierChar x).deriv

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W →L[ℝ] ℝ)

lemma hasFDerivAt_fourierChar_neg_bilinear_right (v : V) (w : W) :
    HasFDerivAt (fun w ↦ (𝐞 (-L v w) : ℂ))
      ((-2 * π * I * 𝐞 (-L v w)) • (ofRealCLM ∘L (L v))) w := by
  have ha : HasFDerivAt (fun w' : W ↦ L v w') (L v) w := ContinuousLinearMap.hasFDerivAt (L v)
  convert! (hasDerivAt_fourierChar (-L v w)).hasFDerivAt.comp (coord' := @id ℝ) w ha.neg using 1
  ext y
  simp only [neg_mul, neg_smul, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ofRealCLM_apply, smul_eq_mul, ContinuousLinearMap.comp_neg,
    ContinuousLinearMap.toSpanSingleton_apply, real_smul, neg_inj]
  ring

lemma fderiv_fourierChar_neg_bilinear_right_apply (v : V) (w y : W) :
    fderiv ℝ (fun w ↦ (𝐞 (-L v w) : ℂ)) w id y = -2 * π * I * L v y * 𝐞 (-L v w) := by
  simp only [(hasFDerivAt_fourierChar_neg_bilinear_right L v w).fderiv, neg_mul, neg_smul,
    neg_apply, smul_apply, ContinuousLinearMap.comp_apply, ofRealCLM_apply, smul_eq_mul, neg_inj]
  ring

lemma differentiable_fourierChar_neg_bilinear_right (v : V) :
    Differentiable ℝ (fun w ↦ (𝐞 (-L v w) : ℂ)) :=
  fun w ↦ (hasFDerivAt_fourierChar_neg_bilinear_right L v w).differentiableAt

lemma hasFDerivAt_fourierChar_neg_bilinear_left (v : V) (w : W) :
    HasFDerivAt (fun v ↦ (𝐞 (-L v w) : ℂ))
      ((-2 * π * I * 𝐞 (-L v w)) • (ofRealCLM ∘L (L.flip w))) v :=
  hasFDerivAt_fourierChar_neg_bilinear_right L.flip w v

lemma fderiv_fourierChar_neg_bilinear_left_apply (v y : V) (w : W) :
    fderiv ℝ (fun v ↦ (𝐞 (-L v w) : ℂ)) v id y = -2 * π * I * L y w * 𝐞 (-L v w) := by
  simp only [(hasFDerivAt_fourierChar_neg_bilinear_left L v w).fderiv, neg_mul, neg_smul, neg_apply,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ofRealCLM_apply,
    smul_eq_mul, neg_inj]
  ring

lemma differentiable_fourierChar_neg_bilinear_left (w : W) :
    Differentiable ℝ (fun v ↦ (𝐞 (-L v w) : ℂ)) :=
  fun v ↦ (hasFDerivAt_fourierChar_neg_bilinear_left L v w).differentiableAt

end Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace VectorFourier

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W →L[ℝ] ℝ) (f : V → E)

/-- Send a function `f : V → E` to the function `f : V → Hom (W, E)` given by
`v ↦ (w ↦ -2 * π * I * L (v, w) • f v)`. This is designed so that the Fourier transform of
`fourierSMulRight L f` is the derivative of the Fourier transform of `f`. -/
def fourierSMulRight (v : V) : (W →L[ℝ] E) := -(2 * π * I) • (L v).smulRight (f v)

@[simp] lemma fourierSMulRight_apply (v : V) (w : W) :
    fourierSMulRight L f v w = -(2 * π * I) • L v w • f v := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The `w`-derivative of the Fourier transform integrand. -/
lemma hasFDerivAt_fourierChar_smul (v : V) (w : W) :
    HasFDerivAt (fun w' ↦ 𝐞 (-L v w') • f v) (𝐞 (-L v w) • fourierSMulRight L f v) w := by
  have ha : HasFDerivAt (fun w' : W ↦ L v w') (L v) w := ContinuousLinearMap.hasFDerivAt (L v)
  convert! ((hasDerivAt_fourierChar (-L v w)).hasFDerivAt.comp (coord' := @id ℝ) w
    ha.neg).smul_const (f v)
  ext w' : 1
  simp_rw [fourierSMulRight, smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.toSpanSingleton_apply, ← smul_assoc, smul_comm,
    ← smul_assoc, real_smul, real_smul, Submonoid.smul_def, smul_eq_mul]
  push_cast
  ring_nf

lemma norm_fourierSMulRight (L : V →L[ℝ] W →L[ℝ] ℝ) (f : V → E) (v : V) :
    ‖fourierSMulRight L f v‖ = (2 * π) * ‖L v‖ * ‖f v‖ := by
  rw [fourierSMulRight, norm_smul _ (ContinuousLinearMap.smulRight (L v) (f v)),
    norm_neg, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_of_nonneg pi_pos.le,
    Complex.norm_two, ContinuousLinearMap.norm_smulRight_apply, ← mul_assoc]

lemma norm_fourierSMulRight_le (L : V →L[ℝ] W →L[ℝ] ℝ) (f : V → E) (v : V) :
    ‖fourierSMulRight L f v‖ ≤ 2 * π * ‖L‖ * ‖v‖ * ‖f v‖ := calc
  ‖fourierSMulRight L f v‖ = (2 * π) * ‖L v‖ * ‖f v‖ := norm_fourierSMulRight _ _ _
  _ ≤ (2 * π) * (‖L‖ * ‖v‖) * ‖f v‖ := by gcongr; exact L.le_opNorm _
  _ = 2 * π * ‖L‖ * ‖v‖ * ‖f v‖ := by ring

lemma _root_.MeasureTheory.AEStronglyMeasurable.fourierSMulRight
    [SecondCountableTopologyEither V (W →L[ℝ] ℝ)] [SigmaAlgebra V] [BorelSpace V]
    {L : V →L[ℝ] W →L[ℝ] ℝ} {f : V → E} {μ : Measure V}
    (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun v ↦ fourierSMulRight L f v) μ := by
  apply AEStronglyMeasurable.fun_const_smul
  have aux0 : Continuous fun p : (W →L[ℝ] ℝ) × E ↦ p.1.smulRight p.2 :=
    (ContinuousLinearMap.smulRightL ℝ W E).continuous₂
  have aux1 : AEStronglyMeasurable (fun v ↦ (L v, f v)) μ :=
    L.continuous.aestronglyMeasurable.prodMk hf
  -- Elaboration without the expected type is faster here:
  exact (aux0.comp_aestronglyMeasurable aux1 :)

variable {f}

theorem hasFDerivAt_fourierIntegral
    [SigmaAlgebra V] {μ : Measure V}
    (hf' : Integrable (fun v : V ↦ ‖v‖ * ‖f v‖) μ) (w : W) {u : W → E} {A : W →L[ℝ] E}
    (hu : ∀ᶠ w' in 𝓝 w, HasFourierIntegral 𝐞 μ L.toLinearMap₁₂ f w' (u w'))
    (hA : HasFourierIntegral 𝐞 μ L.toLinearMap₁₂ (fourierSMulRight L f) w A) :
    HasFDerivAt u A w := by
  let F : W → V → E := fun w' v ↦ 𝐞 (-L v w') • f v
  let F' : W → V → W →L[ℝ] E := fun w' v ↦ 𝐞 (-L v w') • fourierSMulRight L f v
  let B : V → ℝ := fun v ↦ 2 * π * ‖L‖ * ‖v‖ * ‖f v‖
  have h4 : (∀ᵐ v ∂μ, ∀ (w' : W), w' ∈ Metric.ball w 1 → ‖F' w' v‖ ≤ B v) := by
    filter_upwards with v w' _
    rw [Circle.norm_smul _ (fourierSMulRight L f v)]
    exact norm_fourierSMulRight_le L f v
  have h5 : Integrable B μ := by simpa only [← mul_assoc] using hf'.const_mul (2 * π * ‖L‖)
  have h6 : ∀ᵐ v ∂μ, ∀ w', w' ∈ Metric.ball w 1 → HasFDerivAt (fun x ↦ F x v) (F' w' v) w' :=
    ae_of_all _ (fun v w' _ ↦ hasFDerivAt_fourierChar_smul L f v w')
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := F) (F' := F')
    (Metric.ball_mem_nhds _ one_pos) hu hA h4 h5 h6

lemma fderiv_fourierIntegral
    [SigmaAlgebra V] {μ : Measure V}
    (hf' : Integrable (fun v : V ↦ ‖v‖ * ‖f v‖) μ) {u : W → E} {A : W → W →L[ℝ] E}
    (hu : ∀ w, HasFourierIntegral 𝐞 μ L.toLinearMap₁₂ f w (u w))
    (hA : ∀ w, HasFourierIntegral 𝐞 μ L.toLinearMap₁₂ (fourierSMulRight L f) w (A w)) :
    fderiv ℝ u = A :=
  funext fun w ↦ (hasFDerivAt_fourierIntegral L hf' w (Eventually.of_forall hu) (hA w)).fderiv

lemma differentiable_fourierIntegral
    [SigmaAlgebra V] {μ : Measure V}
    (hf' : Integrable (fun v : V ↦ ‖v‖ * ‖f v‖) μ) {u : W → E}
    (hu : ∀ w, HasFourierIntegral 𝐞 μ L.toLinearMap₁₂ f w (u w))
    (hA : ∀ w, FourierIntegralExists 𝐞 μ L.toLinearMap₁₂ (fourierSMulRight L f) w) :
    Differentiable ℝ u :=
  fun w ↦ (hasFDerivAt_fourierIntegral L hf' w (Eventually.of_forall hu)
    (hA w).choose_spec).differentiableAt

section Translation

variable [SigmaAlgebra V] [BorelSpace V] [FiniteDimensional ℝ V]
  {μ : Measure V} [Measure.IsAddHaarMeasure μ]

/-- The integral of an integrable line derivative of an integrable function is zero.
Integrate on each translated unit segment, then use invariance for the endpoint difference. -/
private theorem line_derivative_zero {d : V → E} (v : V) (hf : Integrable f μ)
    (hd : Integrable d μ) (h : ∀ x t, HasDerivAt (fun r : ℝ ↦ f (x + r • v)) (d (x + t • v)) t) :
    HasBochnerIntegral d 0 μ := by
  let ρ := (volume : Measure ℝ).restrict (Set.Ioc 0 1)
  have : IsProbabilityMeasure ρ := ⟨by simp [ρ]⟩
  have hτ (t : ℝ) : MeasurePreserving (fun x ↦ x + t • v) μ μ :=
    ⟨measurable_add_const _, map_add_right_eq_self μ _⟩
  let p := fun z : ℝ × V ↦ d (z.2 + z.1 • v)
  have hq : Measure.QuasiMeasurePreserving (fun z : ℝ × V ↦ z.2 + z.1 • v)
      (ρ.productBySections μ) μ :=
    QuasiMeasurePreserving.prod_of_right (by fun_prop)
      (ae_of_all _ fun t ↦ (hτ t).quasiMeasurePreserving)
  have hp : Integrable p (ρ.productBySections μ) := by
    apply (integrable_prod_iff (hd.aestronglyMeasurable.comp_quasiMeasurePreserving hq)).mpr
    exact ⟨ae_of_all _ fun t ↦ (hτ t).integrable_comp_of_integrable hd,
      fun _ ↦ L1.integral (hd.norm.toL1 _),
      ae_of_all _ fun t ↦ hd.norm.hasBochnerIntegral.comp_measurePreserving (hτ t),
      integrable_const _⟩
  have hs : HasBochnerSectionIntegrals (p ∘ Prod.swap) (fun x ↦ f (x + v) - f x) μ ρ := by
    filter_upwards [hp.prod_left_ae] with x hx
    have hi : IntervalIntegrable (fun t ↦ d (x + t • v)) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hx
    have H := intervalIntegral.hasIntervalIntegral_of_hasDerivAt (fun t _ ↦ h x t) hi
    simpa only [one_smul, zero_smul, add_zero] using!
      (hasIntervalIntegral_iff_of_le zero_le_one).mp H
  let j : E →L[ℝ] UniformSpace.Completion E := UniformSpace.Completion.toComplL
  have hd' := (j.integrable_comp hd).hasBochnerIntegral
  let z := L1.integral ((j.integrable_comp hd).toL1 _)
  have ht : HasBochnerSectionIntegrals (j ∘ p) (fun _ ↦ z) ρ μ :=
    ae_of_all _ fun t ↦ hd'.comp_measurePreserving (hτ t)
  have hf' := (j.integrable_comp hf).hasBochnerIntegral
  have he : HasBochnerIntegral (j ∘ fun x ↦ f (x + v) - f x) 0 μ := by
    have he := (hf'.comp_measurePreserving (hτ 1)).sub hf'
    rw [sub_self] at he
    exact he.congr (ae_of_all _ fun x ↦ by simp only [Pi.sub_apply, Function.comp_apply,
      one_smul, map_sub])
  have hu := (ht.swap_iff (hs.continuousLinearMap j) (j.integrable_comp hp)).mpr he
  have hz := (hasBochnerIntegral_const (μ := ρ) z).unique hu
  rw [probReal_univ, one_smul] at hz
  refine ⟨hd, ?_⟩
  rw [L1.completedIntegral_apply, UniformSpace.Completion.coe_zero]
  exact hz

omit [BorelSpace V] [SigmaAlgebra V] in
/-- In finite-dimensional source spaces, the values on a basis determine the
integral of a family of continuous linear maps, even for an incomplete codomain. -/
private theorem hasBochnerIntegral_clm_of_apply {α : Type*} [SigmaAlgebra α] {ν : Measure α}
    {U : α → V →L[ℝ] E} {A : V →L[ℝ] E}
    (h : ∀ v, HasBochnerIntegral (fun x ↦ U x v) (A v) ν) : HasBochnerIntegral U A ν := by
  let b := Module.finBasis ℝ V
  let P := fun i ↦ ContinuousLinearMap.smulRightL ℝ V E (b.coord i).toContinuousLinearMap
  have he (T : V →L[ℝ] E) : ∑ i, P i (T (b i)) = T := by
    ext v
    rw [_root_.sum_apply]
    change (∑ i, b.repr v i • T (b i)) = T v
    simpa only [map_sum, map_smul] using congrArg T (b.sum_repr v)
  have hs := HasBochnerIntegral.sum (s := Finset.univ)
    (fun i _ ↦ (h (b i)).continuousLinearMap (P i))
  rw [he] at hs
  refine hs.congr (ae_of_all _ fun x ↦ ?_)
  simp only [Finset.sum_apply, Function.comp_apply]
  exact he (U x)

/-- Fourier integration of a derivative at a frequency where the original
Fourier integral exists. The derivative integral descends automatically. -/
theorem fourierIntegral_fderiv (h'f : Differentiable ℝ f)
    (hf' : Integrable (fun x ↦ fderiv ℝ f x id) μ) {w : W} {z : E}
    (hf : HasFourierIntegral 𝐞 μ L.toLinearMap₁₂ f w z) :
    HasFourierIntegral 𝐞 μ L.toLinearMap₁₂ (fun x ↦ fderiv ℝ f x id) w
      ((2 * π * I) • (L.flip w).smulRight z) := by
  apply hasBochnerIntegral_clm_of_apply
  intro y
  let U : V → E := fun x ↦ 𝐞 (-L x w) • f x
  let D : V → E := fun x ↦ 𝐞 (-L x w) • fderiv ℝ f x id y
  let c := 2 * ↑π * I * L y w
  have hU : HasBochnerIntegral U z μ := hf
  have hD : Integrable D μ := (Real.fourierIntegrand_integrable_iff' L w).mpr
    (hf'.apply_continuousLinearMap y)
  have hd : HasBochnerIntegral (D - c • U) 0 μ := by
    refine line_derivative_zero y hU.integrable (hD.sub (hU.integrable.smul c)) ?_
    intro x t
    have ht : HasDerivAt (fun r : ℝ ↦ x + r • y) y t := by
      simpa only [zero_add, one_smul, Pi.add_def] using
        (hasDerivAt_const t x).add ((hasDerivAt_id' t).smul_const y)
    have hg := (differentiable_fourierChar_neg_bilinear_left L w).differentiableAt.hasFDerivAt
      |>.comp_hasDerivAt t ht
    rw [fderiv_fourierChar_neg_bilinear_left_apply] at hg
    have hh := (h'f (x + t • y)).hasFDerivAt.comp_hasDerivAt t ht
    convert! hg.smul hh using 1
    simp only [U, D, c, Pi.sub_apply, Pi.smul_apply, Circle.smul_def,
      Function.comp_apply, smul_smul, neg_mul, neg_smul]
    match_scalars <;> ring
  have he := hd.add (hU.smul_of_comm c)
  have hD' : HasBochnerIntegral D (c • z) μ := by
    rw [zero_add] at he
    exact he.congr (ae_of_all _ fun a ↦ sub_add_cancel (D a) _)
  simpa only [D, c, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.flip_apply, smul_apply,
    ← smul_smul, coe_smul] using! hD'

end Translation


/-- The formal multilinear series whose `n`-th term is
`(w₁, ..., wₙ) ↦ (-2πI)^n * L v w₁ * ... * L v wₙ • f v`, as a continuous multilinear map in
the space `W [×n]→L[ℝ] E`.

This is designed so that the Fourier transform of `v ↦ fourierPowSMulRight L f v n` is the
`n`-th derivative of the Fourier transform of `f`.
-/
def fourierPowSMulRight (f : V → E) (v : V) : FormalMultilinearSeries ℝ W E := fun n ↦
  (- (2 * π * I)) ^ n • ((ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (f v)).compContinuousLinearMap
  (fun _ ↦ L v))

/- Increase the priority to make sure that this lemma is used instead of
`FormalMultilinearSeries.apply_eq_prod_smul_coeff` even in dimension 1. -/
@[simp 1100] lemma fourierPowSMulRight_apply {f : V → E} {v : V} {n : ℕ} {m : Fin n → W} :
    fourierPowSMulRight L f v n m = (- (2 * π * I)) ^ n • (∏ i, L v (m i)) • f v := by
  simp [fourierPowSMulRight]

open ContinuousMultilinearMap

/-- Decomposing `fourierPowSMulRight L f v n` as a composition of continuous bilinear and
multilinear maps, to deduce easily its continuity and differentiability properties. -/
lemma fourierPowSMulRight_eq_comp {f : V → E} {v : V} {n : ℕ} :
    fourierPowSMulRight L f v n = (- (2 * π * I)) ^ n • smulRightL ℝ (fun (_ : Fin n) ↦ W) E
      (compContinuousLinearMapLRight
        (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ) (fun _ ↦ L v)) (f v) := rfl

@[continuity, fun_prop]
lemma _root_.Continuous.fourierPowSMulRight {f : V → E} (hf : Continuous f) (n : ℕ) :
    Continuous (fun v ↦ fourierPowSMulRight L f v n) := by
  simp_rw [fourierPowSMulRight_eq_comp]
  apply Continuous.fun_const_smul
  apply (smulRightL ℝ (fun (_ : Fin n) ↦ W) E).continuous₂.comp₂ _ hf
  exact Continuous.comp (map_continuous _) (continuous_pi (fun _ ↦ L.continuous))

lemma _root_.ContDiff.fourierPowSMulRight
    {f : V → E} {k : ℕ∞ω} (hf : ContDiff ℝ k f) (n : ℕ) :
    ContDiff ℝ k (fun v ↦ fourierPowSMulRight L f v n) := by
  simp_rw [fourierPowSMulRight_eq_comp]
  apply ContDiff.const_smul
  apply (smulRightL ℝ (fun (_ : Fin n) ↦ W) E).isBoundedBilinearMap.contDiff.comp₂ _ hf
  apply (ContinuousMultilinearMap.contDiff _).comp
  exact contDiff_pi.2 (fun _ ↦ L.contDiff)

lemma norm_fourierPowSMulRight_le (f : V → E) (v : V) (n : ℕ) :
    ‖fourierPowSMulRight L f v n‖ ≤ (2 * π * ‖L‖) ^ n * ‖v‖ ^ n * ‖f v‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity) (fun m ↦ ?_)
  calc
  ‖fourierPowSMulRight L f v n m‖
    = (2 * π) ^ n * ((∏ x : Fin n, |(L v) (m x)|) * ‖f v‖) := by
      simp [norm_smul]
  _ ≤ (2 * π) ^ n * ((∏ x : Fin n, ‖L‖ * ‖v‖ * ‖m x‖) * ‖f v‖) := by
      gcongr with i _hi
      exact L.le_opNorm₂ v (m i)
  _ = (2 * π * ‖L‖) ^ n * ‖v‖ ^ n * ‖f v‖ * ∏ i : Fin n, ‖m i‖ := by
      simp [Finset.prod_mul_distrib, mul_pow]; ring

/-- The iterated derivative of a function multiplied by `(L v ⬝) ^ n` can be controlled in terms
of the iterated derivatives of the initial function. -/
lemma norm_iteratedFDeriv_fourierPowSMulRight
    {f : V → E} {K : ℕ∞ω} {C : ℝ} (hf : ContDiff ℝ K f) {n : ℕ} {k : ℕ} (hk : k ≤ K)
    {v : V} (hv : ∀ i ≤ k, ∀ j ≤ n, ‖v‖ ^ j * ‖iteratedFDeriv ℝ i f v‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (fun v ↦ fourierPowSMulRight L f v n) v‖ ≤
      (2 * π) ^ n * (2 * n + 2) ^ k * ‖L‖ ^ n * C := by
  /- We write `fourierPowSMulRight L f v n` as a composition of bilinear and multilinear maps,
  thanks to `fourierPowSMulRight_eq_comp`, and then we control the iterated derivatives of these
  thanks to general bounds on derivatives of bilinear and multilinear maps. More precisely,
  `fourierPowSMulRight L f v n m = (- (2 * π * I))^n • (∏ i, L v (m i)) • f v`. Here,
  `(- (2 * π * I))^n` contributes `(2π)^n` to the bound. The second product is bilinear, so the
  iterated derivative is controlled as a weighted sum of those of `v ↦ ∏ i, L v (m i)` and of `f`.

  The harder part is to control the iterated derivatives of `v ↦ ∏ i, L v (m i)`. For this, one
  argues that this is multilinear in `v`, to apply general bounds for iterated derivatives of
  multilinear maps. More precisely, we write it as the composition of a multilinear map `T` (making
  the product operation) and the tuple of linear maps `v ↦ (L v ⬝, ..., L v ⬝)` -/
  simp_rw [fourierPowSMulRight_eq_comp]
  -- first step: controlling the iterated derivatives of `v ↦ ∏ i, L v (m i)`, written below
  -- as `v ↦ T (fun _ ↦ L v)`, or `T ∘ (ContinuousLinearMap.pi (fun (_ : Fin n) ↦ L))`.
  let T : (W →L[ℝ] ℝ) [×n]→L[ℝ] (W [×n]→L[ℝ] ℝ) :=
    compContinuousLinearMapLRight (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ)
  have I₁ m : ‖iteratedFDeriv ℝ m T (fun _ ↦ L v)‖ ≤
      n.descFactorial m * 1 * (‖L‖ * ‖v‖) ^ (n ∸ m) := by
    have : ‖T‖ ≤ 1 := by
      apply (norm_compContinuousLinearMapLRight_le _ _).trans
      simp only [norm_mkPiAlgebra, le_refl]
    apply (ContinuousMultilinearMap.norm_iteratedFDeriv_le _ _ _).trans
    simp only [Fintype.card_fin]
    gcongr
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun _ ↦ ?_)
    exact ContinuousLinearMap.le_opNorm _ _
  have I₂ m : ‖iteratedFDeriv ℝ m (T ∘ (ContinuousLinearMap.pi (fun (_ : Fin n) ↦ L))) v‖ ≤
      (n.descFactorial m * 1 * (‖L‖ * ‖v‖) ^ (n ∸ m)) * ‖L‖ ^ m := by
    rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ (ContinuousMultilinearMap.contDiff _)
      _ (mod_cast le_top)]
    apply (norm_compContinuousLinearMap_le _ _).trans
    simp only [Finset.prod_const, Finset.card_fin]
    gcongr
    · exact I₁ m
    · exact ContinuousLinearMap.norm_pi_le_of_le (fun _ ↦ le_rfl) (norm_nonneg L)
  have I₃ m : ‖iteratedFDeriv ℝ m (T ∘ (ContinuousLinearMap.pi (fun (_ : Fin n) ↦ L))) v‖ ≤
      n.descFactorial m * ‖L‖ ^ n * ‖v‖ ^ (n ∸ m) := by
    apply (I₂ m).trans (le_of_eq _)
    rcases le_or_gt m n with hm | hm
    · rw [show ‖L‖ ^ n = ‖L‖ ^ (m + (n ∸ m)) by rw [Nat.add_monus_cancel_of_le hm], pow_add]
      ring
    · simp only [Nat.descFactorial_eq_zero_iff_lt.mpr hm, CharP.cast_eq_zero, mul_one, zero_mul]
  -- second step: factor out the `(2 * π) ^ n` factor, and cancel it on both sides.
  have A : ContDiff ℝ K (fun y ↦ T (fun _ ↦ L y)) :=
    (ContinuousMultilinearMap.contDiff _).comp (contDiff_pi.2 fun _ ↦ L.contDiff)
  rw [iteratedFDeriv_const_smul_apply' (hf := ((smulRightL ℝ (fun _ ↦ W)
    E).isBoundedBilinearMap.contDiff.comp₂ (A.of_le hk) (hf.of_le hk)).contDiffAt)]
  apply (ContinuousMultilinearMap.opNorm_smul_le (𝕜 := ℝ) (𝕜' := ℂ) _ _).trans
  simp only [mul_assoc, norm_pow, norm_neg, Complex.norm_mul, Complex.norm_ofNat, norm_real,
    Real.norm_eq_abs, abs_pi, norm_I, mul_one, smulRightL_apply]
  gcongr
  -- third step: argue that the scalar multiplication is bilinear to bound the iterated derivatives
  -- of `v ↦ (∏ i, L v (m i)) • f v` in terms of those of `v ↦ (∏ i, L v (m i))` and of `f`.
  -- The former are controlled by the first step, the latter by the assumptions.
  apply (ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear_of_le_one _ A hf _
    hk ContinuousMultilinearMap.norm_smulRightL_le).trans
  calc
  ∑ i ∈ Finset.range (k + 1),
    k.choose i * ‖iteratedFDeriv ℝ i (fun (y : V) ↦ T (fun _ ↦ L y)) v‖ *
      ‖iteratedFDeriv ℝ (k ∸ i) f v‖
    ≤ ∑ i ∈ Finset.range (k + 1),
      k.choose i * (n.descFactorial i * ‖L‖ ^ n * ‖v‖ ^ (n ∸ i)) *
        ‖iteratedFDeriv ℝ (k ∸ i) f v‖ := by
    gcongr with i _hi
    exact I₃ i
  _ = ∑ i ∈ Finset.range (k + 1), (k.choose i * n.descFactorial i * ‖L‖ ^ n) *
        (‖v‖ ^ (n ∸ i) * ‖iteratedFDeriv ℝ (k ∸ i) f v‖) := by
    congr with i
    ring
  _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i * (n + 1 : ℕ) ^ k * ‖L‖ ^ n) * C := by
    gcongr with i hi
    · norm_cast
      calc n.descFactorial i ≤ n ^ i := Nat.descFactorial_le_pow _ _
      _ ≤ (n + 1) ^ i := by gcongr; lia
      _ ≤ (n + 1) ^ k := by gcongr; exact Finset.mem_range_succ_iff.mp hi
    · exact hv _ (by lia) _ (by lia)
  _ = (2 * n + 2) ^ k * (‖L‖ ^ n * C) := by
    simp only [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, mul_one, ← mul_assoc,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, ← mul_pow, mul_add]

variable [SigmaAlgebra V] [BorelSpace V] {μ : Measure V}

section SecondCountableTopology

variable [SecondCountableTopology V]

lemma _root_.MeasureTheory.AEStronglyMeasurable.fourierPowSMulRight
    (hf : AEStronglyMeasurable f μ) (n : ℕ) :
    AEStronglyMeasurable (fun v ↦ fourierPowSMulRight L f v n) μ := by
  simp_rw [fourierPowSMulRight_eq_comp]
  apply AEStronglyMeasurable.fun_const_smul
  apply (smulRightL ℝ (fun (_ : Fin n) ↦ W) E).continuous₂.comp_aestronglyMeasurable₂ _ hf
  apply Continuous.aestronglyMeasurable
  exact Continuous.comp (map_continuous _) (continuous_pi (fun _ ↦ L.continuous))

lemma integrable_fourierPowSMulRight {n : ℕ} (hf : Integrable (fun v ↦ ‖v‖ ^ n * ‖f v‖) μ)
    (h'f : AEStronglyMeasurable f μ) : Integrable (fun v ↦ fourierPowSMulRight L f v n) μ := by
  refine (hf.const_mul ((2 * π * ‖L‖) ^ n)).mono' (h'f.fourierPowSMulRight L n) ?_
  filter_upwards with v
  exact (norm_fourierPowSMulRight_le L f v n).trans (le_of_eq (by ring))

/-- Taylor expansion through the requested order. No value for a higher moment is required. -/
lemma hasFTaylorSeriesUpTo_fourierIntegral {N : ℕ∞ω} {u : W → E}
    {P : W → FormalMultilinearSeries ℝ W E}
    (hf : ∀ (n : ℕ), n ≤ N → Integrable (fun v ↦ ‖v‖ ^ n * ‖f v‖) μ)
    (hu : ∀ w, HasFourierIntegral 𝐞 μ L.toLinearMap₁₂ f w (u w))
    (hP : ∀ (n : ℕ), n ≤ N → ∀ w, HasFourierIntegral 𝐞 μ L.toLinearMap₁₂
      (fun v ↦ fourierPowSMulRight L f v n) w (P w n)) : HasFTaylorSeriesUpTo N u P := by
  have h'f := ((Real.fourierIntegrand_integrable_iff' L 0).mp (hu 0).integrable).1
  constructor
  · intro w
    rw [curry0_apply]
    have h := (hP 0 bot_le w).continuousLinearMap
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ W) E 0)
    apply h.unique
    refine HasBochnerIntegral.congr (hu w) (ae_of_all _ fun v ↦ ?_)
    change 𝐞 (-L v w) • f v = 𝐞 (-L v w) • fourierPowSMulRight L f v 0 0
    simp
  · intro n hn w
    have I₂ : Integrable (fun v ↦ ‖v‖ * ‖fourierPowSMulRight L f v n‖) μ := by
      apply ((hf (n + 1) (ENat.add_one_natCast_le_withTop_of_lt hn)).const_mul
          ((2 * π * ‖L‖) ^ n)).mono'
        (continuous_norm.aestronglyMeasurable.mul (h'f.fourierPowSMulRight L n).norm)
      filter_upwards with v
      simp only [Pi.mul_apply, norm_mul, norm_norm]
      calc
      ‖v‖ * ‖fourierPowSMulRight L f v n‖
        ≤ ‖v‖ * ((2 * π * ‖L‖) ^ n * ‖v‖ ^ n * ‖f v‖) := by
          gcongr; apply norm_fourierPowSMulRight_le
      _ = (2 * π * ‖L‖) ^ n * (‖v‖ ^ (n + 1) * ‖f v‖) := by rw [pow_succ]; ring
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ W) E
    have h := (hP (n + 1) (ENat.add_one_natCast_le_withTop_of_lt hn) w).continuousLinearMap
      e.toLinearIsometry.toContinuousLinearMap
    refine hasFDerivAt_fourierIntegral L I₂ w (u := fun w ↦ P w n)
      (Eventually.of_forall (hP n hn.le)) (HasBochnerIntegral.congr h ?_)
    filter_upwards with v
    ext w' m
    change 𝐞 (-L v w) • fourierPowSMulRight L f v (n + 1) (Fin.cons w' m) =
      𝐞 (-L v w) • fourierSMulRight L (fun v ↦ fourierPowSMulRight L f v n) v w' m
    congr 1
    simp only [fourierPowSMulRight_apply, mul_comm, pow_succ, neg_mul, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, neg_smul, fourierSMulRight_apply,
      neg_apply, smul_apply, smul_comm (M := ℝ) (N := ℂ) (α := E), smul_smul]
  · intro n hn
    have he := fun w ↦ (hP n hn w).bochnerIntegralExists
    refine (fourierIntegral_continuous continuous_fourierChar (L := L.toLinearMap₁₂)
      L.continuous₂ he).congr fun w ↦ ?_
    exact (hP n hn w).integral_eq

lemma hasFTaylorSeriesUpTo_fourierIntegral' {N : ℕ∞} {u : W → E}
    {P : W → FormalMultilinearSeries ℝ W E}
    (hf : ∀ (n : ℕ), n ≤ N → Integrable (fun v ↦ ‖v‖ ^ n * ‖f v‖) μ)
    (hu : ∀ w, HasFourierIntegral 𝐞 μ L.toLinearMap₁₂ f w (u w))
    (hP : ∀ (n : ℕ), n ≤ N → ∀ w, HasFourierIntegral 𝐞 μ L.toLinearMap₁₂
      (fun v ↦ fourierPowSMulRight L f v n) w (P w n)) : HasFTaylorSeriesUpTo N u P :=
  hasFTaylorSeriesUpTo_fourierIntegral L (fun n hn ↦ hf n (mod_cast hn)) hu
    (fun n hn ↦ hP n (mod_cast hn))

theorem contDiff_fourierIntegral {N : ℕ∞} {u : W → E}
    (hf : ∀ (n : ℕ), n ≤ N → Integrable (fun v ↦ ‖v‖ ^ n * ‖f v‖) μ)
    (hu : ∀ w, HasFourierIntegral 𝐞 μ L.toLinearMap₁₂ f w (u w))
    (he : ∀ (n : ℕ), n ≤ N → ∀ w, FourierIntegralExists 𝐞 μ L.toLinearMap₁₂
      (fun v ↦ fourierPowSMulRight L f v n) w) : ContDiff ℝ N u := by
  unfold FourierIntegralExists BochnerIntegralExists at he
  choose! p hp using he
  exact (hasFTaylorSeriesUpTo_fourierIntegral' L hf hu (P := fun w n ↦ p n w) hp).contDiff

lemma iteratedFDeriv_fourierIntegral {N : ℕ∞} {u : W → E}
    (hf : ∀ (n : ℕ), n ≤ N → Integrable (fun v ↦ ‖v‖ ^ n * ‖f v‖) μ)
    (hu : ∀ w, HasFourierIntegral 𝐞 μ L.toLinearMap₁₂ f w (u w))
    (he : ∀ (n : ℕ), n ≤ N → ∀ w, FourierIntegralExists 𝐞 μ L.toLinearMap₁₂
      (fun v ↦ fourierPowSMulRight L f v n) w) {n : ℕ} (hn : n ≤ N) (w : W) :
    HasFourierIntegral 𝐞 μ L.toLinearMap₁₂ (fun v ↦ fourierPowSMulRight L f v n) w
      (iteratedFDeriv ℝ n u w) := by
  unfold FourierIntegralExists BochnerIntegralExists at he
  choose! p hp using he
  have H := hasFTaylorSeriesUpTo_fourierIntegral' L hf hu (P := fun w n ↦ p n w) hp
  rw [← H.eq_iteratedFDeriv (mod_cast hn) w]
  exact hp n hn w

end SecondCountableTopology

/-- The Fourier integral of an iterated derivative descends whenever the original integral
does and the derivatives through the specified order are integrable. -/
theorem fourierIntegral_iteratedFDeriv [FiniteDimensional ℝ V]
    {μ : Measure V} [Measure.IsAddHaarMeasure μ] {N : ℕ∞} (hf : ContDiff ℝ N f)
    (h'f : ∀ (n : ℕ), n ≤ N → Integrable (iteratedFDeriv ℝ n f) μ)
    {u : W → E} (hu : ∀ w, HasFourierIntegral 𝐞 μ L.toLinearMap₁₂ f w (u w))
    {n : ℕ} (hn : n ≤ N) (w : W) :
    HasFourierIntegral 𝐞 μ L.toLinearMap₁₂ (iteratedFDeriv ℝ n f) w
      (fourierPowSMulRight (-L.flip) u w n) := by
  induction n with
  | zero =>
    let e := continuousMultilinearCurryFin0 ℝ V E
    have h := (hu w).continuousLinearMap e.symm.toLinearIsometry.toContinuousLinearMap
    have he : e.symm (u w) = fourierPowSMulRight (-L.flip) u w 0 := by
      ext m
      change u w = _
      simp
    change HasBochnerIntegral _ (e.symm (u w)) μ at h
    rw [he] at h
    refine h.congr (ae_of_all _ fun x ↦ ?_)
    ext m
    change 𝐞 (-L x w) • f x = 𝐞 (-L x w) • iteratedFDeriv ℝ 0 f x m
    rw [iteratedFDeriv_zero_apply]
  | succ n ih =>
    let _ : NormedAddCommGroup (V →L[ℝ] (V [×n]→L[ℝ] E)) :=
      ContinuousLinearMap.toNormedAddCommGroup
    let _ : ContinuousENorm (V →L[ℝ] (V [×n]→L[ℝ] E)) :=
      @SeminormedAddGroup.toContinuousENorm _
        ContinuousLinearMap.toSeminormedAddCommGroup.toSeminormedAddGroup
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ V) E
    have he (x : V) :
        e (iteratedFDeriv ℝ (n + 1) f x) = fderiv ℝ (iteratedFDeriv ℝ n f) x id := by
      rw [iteratedFDeriv_succ_eq_comp_left]
      simp only [e, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
    have J : Integrable (fun x : V ↦ fderiv ℝ (iteratedFDeriv ℝ n f) x id) μ := by
      have hg := h'f (n + 1) hn
      have h : Integrable (fun x : V ↦ e (iteratedFDeriv ℝ (n + 1) f x)) μ := by
        refine ⟨e.continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable, ?_⟩
        simpa only [HasFiniteIntegral, enorm_eq_nnnorm, LinearIsometryEquiv.nnnorm_map]
          using hg.hasFiniteIntegral
      exact h.congr (.of_forall fun x ↦ he x)
    have h'n : n < N := (Nat.cast_lt.mpr n.lt_succ_self).trans_le hn
    have hd := fourierIntegral_fderiv L (hf.differentiable_iteratedFDeriv (mod_cast h'n))
      J (ih h'n.le)
    have h := hd.continuousLinearMap e.symm.toLinearIsometry.toContinuousLinearMap
    have hm : e.symm ((2 * π * I) • (L.flip w).smulRight
        (fourierPowSMulRight (-L.flip) u w n)) = fourierPowSMulRight (-L.flip) u w (n + 1) := by
      ext m
      change (2 * π * I) • (L (m 0) w) •
        fourierPowSMulRight (-L.flip) u w n (Fin.tail m) = _
      simp only [fourierPowSMulRight_apply, neg_apply, ContinuousLinearMap.flip_apply,
        ← coe_smul (E := E), smul_smul]
      congr 1
      simp only [ofReal_prod, ofReal_neg, pow_succ, mul_neg, Fin.prod_univ_succ, neg_mul,
        ofReal_mul, neg_neg, Fin.tail_def]
      ring
    refine HasBochnerIntegral.congr (g := fun v ↦ 𝐞 (-L v w) • iteratedFDeriv ℝ (n + 1) f v)
      (hm ▸ (show HasBochnerIntegral _ (e.symm ((2 * π * I) • (L.flip w).smulRight
        (fourierPowSMulRight (-L.flip) u w n))) μ from h)) ?_
    filter_upwards with v
    ext m
    change 𝐞 (-L v w) • fderiv ℝ (iteratedFDeriv ℝ n f) v id (m 0) (Fin.tail m) =
      𝐞 (-L v w) • iteratedFDeriv ℝ (n + 1) f v m
    rw [iteratedFDeriv_succ_apply_left]


/-- The sum of the moments that control the mixed Fourier derivative. -/
def fourierMomentSum (f : V → E) (k n : ℕ) (v : V) : ℝ :=
  ∑ p ∈ Finset.range (k + 1) ×ˢ Finset.range (n + 1),
    ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 f v‖

omit [SigmaAlgebra V] [BorelSpace V] in
lemma fourierMomentSum_nonneg (f : V → E) (k n : ℕ) (v : V) :
    0 ≤ fourierMomentSum f k n v :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

omit [BorelSpace V] in
lemma integrable_fourierMomentSum {K N : ℕ∞}
    (h'f : ∀ (k n : ℕ), k ≤ K → n ≤ N → Integrable (fun v ↦ ‖v‖ ^ k * ‖iteratedFDeriv ℝ n f v‖) μ)
    {k n : ℕ} (hk : k ≤ K) (hn : n ≤ N) : Integrable (fourierMomentSum f k n) μ := by
  apply integrable_finsetSum _ (fun p hp ↦ ?_)
  simp only [Finset.mem_product, Finset.mem_range_succ_iff] at hp
  exact h'f _ _ ((Nat.cast_le.2 hp.1).trans hk) ((Nat.cast_le.2 hp.2).trans hn)

omit [SigmaAlgebra V] [BorelSpace V] in
lemma norm_iteratedFDeriv_fourierPowSMulRight_le_momentSum {N : ℕ∞} (hf : ContDiff ℝ N f)
    (k : ℕ) {n : ℕ} (hn : n ≤ N) (v : V) :
    ‖iteratedFDeriv ℝ n (fun v ↦ fourierPowSMulRight L f v k) v‖ ≤
      (2 * π) ^ k * (2 * k + 2) ^ n * ‖L‖ ^ k * fourierMomentSum f k n v := by
  refine norm_iteratedFDeriv_fourierPowSMulRight _ hf (mod_cast hn) (fun i hi j hj ↦ ?_)
  apply Finset.single_le_sum (f := fun p ↦ ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 f v‖) (a := (j, i))
  · intro i _hi
    positivity
  · simpa only [Finset.mem_product, Finset.mem_range_succ_iff] using ⟨hj, hi⟩

/-- The `k`-th derivative of the Fourier integral of `f`, multiplied by `(L v w) ^ n`, is the
Fourier integral of the `n`-th derivative of `(L v w) ^ k * f`. -/
theorem fourierPowSMulRight_iteratedFDeriv_fourierIntegral [FiniteDimensional ℝ V]
    {μ : Measure V} [Measure.IsAddHaarMeasure μ] {K N : ℕ∞} (hf : ContDiff ℝ N f)
    (h'f : ∀ (k n : ℕ), k ≤ K → n ≤ N → Integrable (fun v ↦ ‖v‖ ^ k * ‖iteratedFDeriv ℝ n f v‖) μ)
    {u : W → E} (hu : ∀ w, HasFourierIntegral 𝐞 μ L.toLinearMap₁₂ f w (u w))
    (he : ∀ (n : ℕ), n ≤ K → ∀ w, FourierIntegralExists 𝐞 μ L.toLinearMap₁₂
      (fun v ↦ fourierPowSMulRight L f v n) w)
    {k n : ℕ} (hk : k ≤ K) (hn : n ≤ N) (w : W) :
    HasFourierIntegral 𝐞 μ L.toLinearMap₁₂
      (iteratedFDeriv ℝ n (fun v ↦ fourierPowSMulRight L f v k)) w
      (fourierPowSMulRight (-L.flip) (iteratedFDeriv ℝ k u) w n) := by
  apply fourierIntegral_iteratedFDeriv L (hf.fourierPowSMulRight _ _) _ _ hn
  · intro m hm
    have hI := integrable_fourierMomentSum h'f hk hm
    apply (hI.const_mul ((2 * π) ^ k * (2 * k + 2) ^ m * ‖L‖ ^ k)).mono'
      ((hf.fourierPowSMulRight L k).continuous_iteratedFDeriv (mod_cast hm)).aestronglyMeasurable
    exact ae_of_all _ (norm_iteratedFDeriv_fourierPowSMulRight_le_momentSum L hf k hm)
  · intro w
    refine iteratedFDeriv_fourierIntegral L ?_ hu he hk w
    intro i hi
    simpa only [norm_iteratedFDeriv_zero] using h'f i 0 hi bot_le

/-- One can bound the `k`-th derivative of the Fourier integral of `f`, multiplied by `(L v w) ^ n`,
in terms of integrals of iterated derivatives of `f` (of order up to `n`) multiplied by `‖v‖ ^ i`
(for `i ≤ k`).
Auxiliary version in terms of the operator norm of `fourierPowSMulRight (-L.flip) ⬝`. For a version
in terms of `|L v w| ^ n * ⬝`, see `pow_mul_norm_iteratedFDeriv_fourierIntegral_le`.
-/
theorem norm_fourierPowSMulRight_iteratedFDeriv_fourierIntegral_le [FiniteDimensional ℝ V]
    {μ : Measure V} [Measure.IsAddHaarMeasure μ] {K N : ℕ∞} (hf : ContDiff ℝ N f)
    (h'f : ∀ (k n : ℕ), k ≤ K → n ≤ N → Integrable (fun v ↦ ‖v‖ ^ k * ‖iteratedFDeriv ℝ n f v‖) μ)
    {u : W → E} (hu : ∀ w, HasFourierIntegral 𝐞 μ L.toLinearMap₁₂ f w (u w))
    (he : ∀ (n : ℕ), n ≤ K → ∀ w, FourierIntegralExists 𝐞 μ L.toLinearMap₁₂
      (fun v ↦ fourierPowSMulRight L f v n) w)
    {k n : ℕ} (hk : k ≤ K) (hn : n ≤ N) {w : W} {M : ℝ}
    (hM : HasBochnerIntegral (fourierMomentSum f k n) M μ) :
    ‖fourierPowSMulRight (-L.flip) (iteratedFDeriv ℝ k u) w n‖ ≤
      (2 * π) ^ k * (2 * k + 2) ^ n * ‖L‖ ^ k * M := by
  have h := fourierPowSMulRight_iteratedFDeriv_fourierIntegral L hf h'f hu he hk hn w
  have hB := hM.smul_of_comm ((2 * π) ^ k * (2 * k + 2) ^ n * ‖L‖ ^ k)
  rw [← h.integral_eq, ← smul_eq_mul, ← hB.integral_eq]
  refine norm_integral_le_of_norm_le hB.integrable (ae_of_all _ fun v ↦ ?_) _
  rw [Circle.norm_smul]
  exact norm_iteratedFDeriv_fourierPowSMulRight_le_momentSum L hf k hn v

/-- Pointwise decay of the derivatives in a direction tested by the bilinear pairing. -/
lemma pow_mul_norm_iteratedFDeriv_fourierIntegral_le [FiniteDimensional ℝ V]
    {μ : Measure V} [Measure.IsAddHaarMeasure μ] {K N : ℕ∞} (hf : ContDiff ℝ N f)
    (h'f : ∀ (k n : ℕ), k ≤ K → n ≤ N → Integrable (fun v ↦ ‖v‖ ^ k * ‖iteratedFDeriv ℝ n f v‖) μ)
    {u : W → E} (hu : ∀ w, HasFourierIntegral 𝐞 μ L.toLinearMap₁₂ f w (u w))
    (he : ∀ (n : ℕ), n ≤ K → ∀ w, FourierIntegralExists 𝐞 μ L.toLinearMap₁₂
      (fun v ↦ fourierPowSMulRight L f v n) w)
    {k n : ℕ} (hk : k ≤ K) (hn : n ≤ N) {M : ℝ}
    (hM : HasBochnerIntegral (fourierMomentSum f k n) M μ) (v : V) (w : W) :
    |L v w| ^ n * ‖iteratedFDeriv ℝ k u w‖ ≤
      ‖v‖ ^ n * (2 * π * ‖L‖) ^ k * (2 * k + 2) ^ n * M := calc
  |L v w| ^ n * ‖iteratedFDeriv ℝ k u w‖
  _ ≤ (2 * π) ^ n * (|L v w| ^ n * ‖iteratedFDeriv ℝ k u w‖) := by
    apply le_mul_of_one_le_left (by positivity)
    apply one_le_pow₀
    linarith [one_le_pi_div_two]
  _ = ‖fourierPowSMulRight (-L.flip) (iteratedFDeriv ℝ k u) w n (fun _ ↦ v)‖ := by
    simp [norm_smul]
  _ ≤ ‖fourierPowSMulRight (-L.flip) (iteratedFDeriv ℝ k u) w n‖ * ∏ _ : Fin n, ‖v‖ :=
    le_opNorm _ _
  _ ≤ ((2 * π) ^ k * (2 * k + 2) ^ n * ‖L‖ ^ k * M) * ‖v‖ ^ n := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right
      (norm_fourierPowSMulRight_iteratedFDeriv_fourierIntegral_le L hf h'f hu he hk hn hM)
      (by positivity)
  _ = ‖v‖ ^ n * (2 * π * ‖L‖) ^ k * (2 * k + 2) ^ n * M := by
    rw [mul_pow (2 * π)]
    ring

end VectorFourier

namespace Real

open VectorFourier

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [SigmaAlgebra V] [BorelSpace V] (f : fourierDomain V E)

/-- The derivative of the Fourier transform at a frequency with a first moment in the
target space. -/
theorem hasFDerivAt_fourier
    (hvf : Integrable (fun v ↦ ‖v‖ * ‖f.val v‖)) (x : V) {A : V →L[ℝ] E}
    (hA : HasFourierIntegral 𝐞 volume (innerₗ V) (fourierSMulRight (innerSL ℝ) f.val) x A) :
    HasFDerivAt (𝓕 f) A x :=
  VectorFourier.hasFDerivAt_fourierIntegral (innerSL ℝ) hvf x
    (Eventually.of_forall (hasFourierIntegral_fourier f)) hA

/-- The derivative of the Fourier transform is the transform of the first moment. -/
theorem fderiv_fourier (hvf : Integrable (fun v ↦ ‖v‖ * ‖f.val v‖))
    (he : fourierSMulRight (innerSL ℝ) f.val ∈ fourierDomain V (V →L[ℝ] E)) :
    fderiv ℝ (𝓕 f) =
      𝓕 (⟨fourierSMulRight (innerSL ℝ) f.val, he⟩ : fourierDomain V (V →L[ℝ] E)) :=
  VectorFourier.fderiv_fourierIntegral (innerSL ℝ) hvf (hasFourierIntegral_fourier f)
    (hasFourierIntegral_fourier ⟨_, he⟩)

theorem differentiable_fourier (hvf : Integrable (fun v ↦ ‖v‖ * ‖f.val v‖))
    (he : fourierSMulRight (innerSL ℝ) f.val ∈ fourierDomain V (V →L[ℝ] E)) :
    Differentiable ℝ (𝓕 f) :=
  VectorFourier.differentiable_fourierIntegral (innerSL ℝ) hvf
    (hasFourierIntegral_fourier f) (mem_fourierDomain_iff.mp he)

/-- The Fourier transform of the derivative exists and is multiplication by the frequency. -/
theorem fourier_fderiv (h'f : Differentiable ℝ f.val)
    (hf' : Integrable (fun x ↦ fderiv ℝ f.val x id)) (w : V) :
    HasFourierIntegral 𝐞 volume (innerₗ V) (fun x ↦ fderiv ℝ f.val x id) w
      (fourierSMulRight (-innerSL ℝ) (𝓕 f) w) := by
  have h := VectorFourier.fourierIntegral_fderiv (innerSL ℝ) h'f hf'
    (hasFourierIntegral_fourier f w)
  convert! h using 1
  ext v
  simp

/-- In a Banach space the moment estimates alone suffice to put every required
moment in the domain of the Fourier transform. -/
lemma fourierPowSMulRight_mem_fourierDomain [CompleteSpace E] {n : ℕ}
    (hf : Integrable (fun v ↦ ‖v‖ ^ n * ‖f.val v‖)) :
    (fun v ↦ fourierPowSMulRight (innerSL ℝ) f.val v n) ∈
      fourierDomain V (V [×n]→L[ℝ] E) :=
  mem_fourierDomain_iff_integrable.mpr (integrable_fourierPowSMulRight (innerSL ℝ) hf
    (integrable_of_mem_fourierDomain f.property).aestronglyMeasurable)

theorem contDiff_fourier {N : ℕ∞}
    (hf : ∀ (n : ℕ), n ≤ N → Integrable (fun v ↦ ‖v‖ ^ n * ‖f.val v‖))
    (he : ∀ (n : ℕ), n ≤ N → (fun v ↦ fourierPowSMulRight (innerSL ℝ) f.val v n) ∈
      fourierDomain V (V [×n]→L[ℝ] E)) :
    ContDiff ℝ N (𝓕 f) :=
  VectorFourier.contDiff_fourierIntegral (innerSL ℝ) hf (hasFourierIntegral_fourier f)
    (fun n hn ↦ mem_fourierDomain_iff.mp (he n hn))

/-- The iterated derivative of the Fourier transform is the transform of the moment. -/
theorem iteratedFDeriv_fourier {N : ℕ∞}
    (hf : ∀ (n : ℕ), n ≤ N → Integrable (fun v ↦ ‖v‖ ^ n * ‖f.val v‖))
    (he : ∀ (n : ℕ), n ≤ N → (fun v ↦ fourierPowSMulRight (innerSL ℝ) f.val v n) ∈
      fourierDomain V (V [×n]→L[ℝ] E)) {n : ℕ} (hn : n ≤ N) :
    iteratedFDeriv ℝ n (𝓕 f) = 𝓕 (⟨_, he n hn⟩ : fourierDomain V (V [×n]→L[ℝ] E)) := by
  ext w : 1
  exact (VectorFourier.iteratedFDeriv_fourierIntegral (innerSL ℝ) hf
    (hasFourierIntegral_fourier f) (fun i hi ↦ mem_fourierDomain_iff.mp (he i hi)) hn w).unique
      (hasFourierIntegral_fourier ⟨_, he n hn⟩ w)

/-- Each integrable derivative through the specified order has a Fourier integral
determined by that of the original function. -/
theorem fourier_iteratedFDeriv {N : ℕ∞} (hf : ContDiff ℝ N f.val)
    (h'f : ∀ (n : ℕ), n ≤ N → Integrable (iteratedFDeriv ℝ n f.val)) {n : ℕ} (hn : n ≤ N)
    (w : V) :
    HasFourierIntegral 𝐞 volume (innerₗ V) (iteratedFDeriv ℝ n f.val) w
      (fourierPowSMulRight (-innerSL ℝ) (𝓕 f) w n) := by
  rw [← flip_innerSL_real V]
  exact VectorFourier.fourierIntegral_iteratedFDeriv (innerSL ℝ) hf h'f
    (hasFourierIntegral_fourier f) hn w

/-- A mixed derivative estimate in terms of the integral of the finite sum of moments. -/
lemma pow_mul_norm_iteratedFDeriv_fourier_le
    {K N : ℕ∞} (hf : ContDiff ℝ N f.val)
    (h'f : ∀ (k n : ℕ), k ≤ K → n ≤ N →
      Integrable (fun v ↦ ‖v‖ ^ k * ‖iteratedFDeriv ℝ n f.val v‖))
    (he : ∀ (n : ℕ), n ≤ K → (fun v ↦ fourierPowSMulRight (innerSL ℝ) f.val v n) ∈
      fourierDomain V (V [×n]→L[ℝ] E))
    {k n : ℕ} (hk : k ≤ K) (hn : n ≤ N) {M : ℝ}
    (hM : HasBochnerIntegral (fourierMomentSum f.val k n) M volume) (w : V) :
    ‖w‖ ^ n * ‖iteratedFDeriv ℝ k (𝓕 f) w‖ ≤ (2 * π) ^ k * (2 * k + 2) ^ n * M := by
  have hM₀ : 0 ≤ M := hM.nonneg (ae_of_all _ (fourierMomentSum_nonneg _ _ _))
  have Z : ‖w‖ ^ n * (‖w‖ ^ n * ‖iteratedFDeriv ℝ k (𝓕 f) w‖) ≤
      ‖w‖ ^ n * ((2 * (π * ‖innerSL (E := V) ℝ‖)) ^ k * ((2 * k + 2) ^ n * M)) := by
    have := VectorFourier.pow_mul_norm_iteratedFDeriv_fourierIntegral_le (innerSL ℝ) hf h'f
      (hasFourierIntegral_fourier f) (fun i hi ↦ mem_fourierDomain_iff.mp (he i hi)) hk hn hM w w
    simp only [innerSL_apply_apply _ w w, real_inner_self_eq_norm_sq w, abs_pow, abs_norm,
      mul_assoc] at this
    rwa [pow_two, mul_pow, mul_assoc] at this
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [pow_zero, one_mul, mul_one] at Z ⊢
    apply Z.trans
    conv_rhs => rw [← mul_one π]
    gcongr
    exact norm_innerSL_le _
  rcases eq_or_ne w 0 with rfl | hw
  · rw [norm_zero, zero_pow hn, zero_mul]
    positivity
  rw [mul_le_mul_iff_right₀ (pow_pos (by simp [hw]) n)] at Z
  apply Z.trans
  conv_rhs => rw [← mul_one π]
  simp only [mul_assoc]
  gcongr
  exact norm_innerSL_le _

/-- On the real line evaluation at one identifies the weighted scalar integral with
the full derivative. -/
lemma hasDerivAt_fourier (f : fourierDomain ℝ E) (w : ℝ) {z : E}
    (h : HasFourierIntegral 𝐞 volume (innerₗ ℝ)
      (fun x ↦ (-2 * π * I * x) • f.val x) w z) :
    HasDerivAt (𝓕 f) z w := by
  have hI := (fourierIntegrand_integrable_iff w).mp h.integrable
  have hvf : Integrable (fun v : ℝ ↦ ‖v‖ * ‖f.val v‖) := by
    refine hI.norm.mono' ((continuous_norm.aestronglyMeasurable).mul
      (integrable_of_mem_fourierDomain f.property).norm.1) ?_
    filter_upwards with v
    simp only [norm_mul, norm_norm, norm_smul, norm_neg, Complex.norm_two,
      Complex.norm_of_nonneg pi_pos.le, norm_real, norm_I, mul_one]
    gcongr
    apply le_mul_of_one_le_left (by positivity)
    linarith [one_le_pi_div_two]
  let T :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  have hT : HasFourierIntegral 𝐞 volume (innerₗ ℝ)
      (fourierSMulRight (innerSL ℝ) f.val) w (T z) := by
    refine (h.continuousLinearMap T).congr (ae_of_all _ fun v ↦ ?_)
    apply ContinuousLinearMap.ext_ring
    change (1 : ℝ) • 𝐞 (-innerₗ ℝ v w) • ((-2 * π * I * v) • f.val v) =
      𝐞 (-innerₗ ℝ v w) • fourierSMulRight (innerSL ℝ) f.val v 1
    rw [one_smul]
    simp only [fourierSMulRight_apply, innerSL_apply_apply ℝ,
      RCLike.inner_apply', conj_trivial, mul_one, ← coe_smul (E := E), smul_smul, neg_mul]
  have hd := (hasFDerivAt_fourier f hvf w hT).hasDerivAt
  rw [show (T z) 1 = z from one_smul ℝ z] at hd
  exact hd

theorem deriv_fourier (f : fourierDomain ℝ E)
    (he : (fun x : ℝ ↦ (-2 * π * I * x) • f.val x) ∈ fourierDomain ℝ E) :
    deriv (𝓕 f) = 𝓕 (⟨_, he⟩ : fourierDomain ℝ E) :=
  funext fun w ↦ (hasDerivAt_fourier f w (hasFourierIntegral_fourier ⟨_, he⟩ w)).deriv

/-- Fourier transformation takes the derivative to multiplication by `2 π i x`. -/
theorem fourier_deriv (f : fourierDomain ℝ E)
    (h'f : Differentiable ℝ f.val) (hf' : Integrable (deriv f.val)) (x : ℝ) :
    HasFourierIntegral 𝐞 volume (innerₗ ℝ) (deriv f.val) x ((2 * π * I * x) • (𝓕 f x)) := by
  have hi : Integrable (fun x ↦ fderiv ℝ f.val x id) := by
    simpa only [← toSpanSingleton_deriv] using!
      (ContinuousLinearMap.smulRightL ℝ ℝ E 1).integrable_comp hf'
  have h := (fourier_fderiv f h'f hi x).continuousLinearMap (ContinuousLinearMap.apply ℝ E 1)
  simpa only [HasFourierIntegral, ContinuousLinearMap.apply_apply, smul_apply,
    fderiv_apply_one_eq_deriv, fourierSMulRight_apply, neg_apply, innerSL_apply_apply ℝ,
    RCLike.inner_apply', conj_trivial, mul_one, neg_smul, smul_neg, neg_neg, neg_mul,
    ← coe_smul, smul_smul] using! h

theorem iteratedDeriv_fourier (f : fourierDomain ℝ E) {N : ℕ∞} {n : ℕ}
    (hf : ∀ (n : ℕ), n ≤ N → Integrable (fun x ↦ x ^ n • f.val x))
    (he : ∀ (n : ℕ), n ≤ N → (fun v ↦ fourierPowSMulRight (innerSL ℝ) f.val v n) ∈
      fourierDomain ℝ (ℝ [×n]→L[ℝ] E)) (hn : n ≤ N) (x : ℝ) :
    HasFourierIntegral 𝐞 volume (innerₗ ℝ)
      (fun y : ℝ ↦ (-2 * π * I * y) ^ n • f.val y) x (iteratedDeriv n (𝓕 f) x) := by
  have A (n : ℕ) (hn : n ≤ N) : Integrable (fun v ↦ ‖v‖ ^ n * ‖f.val v‖) := by
    convert! (hf n hn).norm with x
    simp [norm_smul]
  rw [iteratedDeriv, iteratedFDeriv_fourier f A he hn]
  have h := (hasFourierIntegral_fourier ⟨_, he n hn⟩ x).continuousLinearMap
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ ℝ) E (fun _ ↦ 1))
  refine h.congr (ae_of_all _ fun y ↦ ?_)
  change 𝐞 (-innerₗ ℝ y x) • fourierPowSMulRight (innerSL ℝ) f.val y n (fun _ ↦ 1) =
    𝐞 (-innerₗ ℝ y x) • ((-2 * π * I * y) ^ n • f.val y)
  congr 1
  simp [innerSL_apply_apply ℝ, ← coe_smul, smul_smul, ← mul_pow]

theorem fourier_iteratedDeriv (f : fourierDomain ℝ E) {N : ℕ∞} {n : ℕ}
    (hf : ContDiff ℝ N f.val) (h'f : ∀ (n : ℕ), n ≤ N → Integrable (iteratedDeriv n f.val))
    (hn : n ≤ N) (x : ℝ) :
    HasFourierIntegral 𝐞 volume (innerₗ ℝ) (iteratedDeriv n f.val) x
      ((2 * π * I * x) ^ n • (𝓕 f x)) := by
  have A : ∀ (n : ℕ), n ≤ N → Integrable (iteratedFDeriv ℝ n f.val) := by
    intro n hn
    rw [iteratedFDeriv_eq_equiv_comp]
    exact (LinearIsometryEquiv.integrable_comp_iff _).2 (h'f n hn)
  have h := (fourier_iteratedFDeriv f hf A hn x).continuousLinearMap
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ ℝ) E (fun _ ↦ 1))
  have hm : fourierPowSMulRight (-innerSL ℝ) (𝓕 f) x n (fun _ ↦ 1) =
      (2 * π * I * x) ^ n • (𝓕 f x) := by
    simp [← coe_smul, smul_smul, ← mul_pow, innerSL_apply_apply ℝ]
  rw [← hm]
  exact h

end Real
