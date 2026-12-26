/-
Copyright (c) 2024 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Integral.PeakFunction
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Fourier inversion

A representative of the Fourier integral need only give the correct values almost
everywhere. If it is integrable, its inverse integral descends at every continuity
point of the original function, including for an incomplete target.

For the proof we first damp the inverse transform by a Gaussian multiplier.
Fubini identifies each regularized value with the convolution by a Gaussian peak.
The two limits agree by dominated convergence and the approximate identity theorem.
-/

public section

open Filter MeasureTheory Complex Module Real Bornology VectorFourier

open scoped Topology FourierTransform RealInnerProductSpace Complex

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [SigmaAlgebra V] [BorelSpace V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] {f : V → E}

namespace Real

/-- Gaussian damping tends to the identity on the exact domain of the integral. -/
lemma hasBochnerIntegral_iff_tendsto_integral_cexp_sq_smul {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] [l.NeBot]
    {a : ι → ℝ} (ha : Tendsto a l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 ≤ a i)
    {I : ι → E} {z : E} (hf : Integrable f)
    (hI : ∀ᶠ i in l, HasBochnerIntegral
      (fun w ↦ (rexp (-a i * ‖w‖ ^ 2) : ℂ) • f w) (I i) volume) :
    HasBochnerIntegral f z volume ↔ Tendsto I l (𝓝 z) := by
  refine hasBochnerIntegral_iff_tendsto_filter_of_dominated_convergence _ hI hf.norm ?_ ?_
  · filter_upwards [hpos] with i hi
    filter_upwards with w
    rw [norm_smul, Complex.norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hi) (sq_nonneg _)))
  · filter_upwards with w
    simpa only [neg_zero, zero_mul, Real.exp_zero, ofReal_one, one_smul] using
      (ha.neg.mul_const (‖w‖ ^ 2)).rexp.ofReal.smul_const (f w)

/-- The normalized Gaussian used for the approximate identity. -/
private noncomputable def inversionKernel (x : V) : ℝ :=
  π ^ ((finrank ℝ V : ℝ) / 2) * rexp (-π ^ 2 * ‖x‖ ^ 2)

private lemma hasBochnerIntegral_inversionKernel :
    HasBochnerIntegral (inversionKernel (V := V)) 1 volume := by
  have hg := GaussianFourier.hasBochnerIntegral_rexp_neg_mul_sq_norm
    (V := V) (show 0 < π ^ 2 by positivity)
  have hπ : π / π ^ 2 = π⁻¹ := by
    simp only [pow_two, div_eq_mul_inv₀, mul_inv_rev₀, mul_inv_cancel_left₀]
  have h := hg.smul (π ^ ((finrank ℝ V : ℝ) / 2))
  simpa only [hπ, inv_rpow pi_pos.le, smul_eq_mul, mul_inv_cancel₀, inversionKernel] using! h

omit [SigmaAlgebra V] [BorelSpace V] [FiniteDimensional ℝ V] in
private lemma tendsto_inversionKernel :
    Tendsto (fun w : V ↦ ‖w‖ ^ finrank ℝ V * inversionKernel w) (cobounded V) (𝓝 0) := by
  have A : Tendsto (fun w : V ↦ π ^ 2 * ‖w‖ ^ 2) (cobounded V) atTop := by
    rw [tendsto_const_mul_atTop_of_pos (by positivity)]
    exact (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop
  have B := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((finrank ℝ V : ℝ) / 2) 1
    zero_lt_one |>.comp A |>.const_mul (π ^ (-(finrank ℝ V : ℝ) / 2))
  rw [mul_zero] at B
  convert! B using 2 with x
  simp only [neg_mul, one_mul, Function.comp_apply, ← mul_assoc, ← rpow_natCast, inversionKernel]
  congr 1
  rw [mul_rpow (by positivity) (by positivity), ← rpow_mul pi_nonneg,
    ← rpow_mul (norm_nonneg _), ← mul_assoc, ← rpow_add pi_pos, mul_comm]
  congr <;> ring

private lemma hasFourierIntegral_damped (v x : V) {c : ℝ} (hc : 0 < c) :
    HasFourierIntegral 𝐞 volume (innerₗ V)
      (fun w ↦ (rexp (-(c ^ 2)⁻¹ * ‖w‖ ^ 2) : ℂ) * 𝐞 ⟪w, v⟫) x
      (↑(c ^ finrank ℝ V * inversionKernel (c • (v - x))) : ℂ) := by
  have hb : 0 < (↑((c ^ 2)⁻¹) : ℂ).re := inv_pos.mpr (sq_pos_of_pos hc)
  have h := hasFourierIntegral_gaussian_innerProductSpace' hb v x
  have hcast (r : ℝ) : (↑(r / 2) : ℂ) = (r : ℂ) / 2 := by
    simpa only [ofReal_ofNat] using ofReal_div r 2
  have hp : (π * c ^ 2) ^ ((finrank ℝ V : ℝ) / 2) =
      c ^ finrank ℝ V * π ^ ((finrank ℝ V : ℝ) / 2) := by
    rw [mul_rpow pi_nonneg (sq_nonneg _), mul_comm, ← rpow_natCast, ← rpow_natCast,
      ← rpow_mul hc.le]
    congr 2
    push_cast
    ring
  have he : (↑(c ^ finrank ℝ V * inversionKernel (c • (v - x))) : ℂ) =
      (Checked.div (π : ℂ) (↑((c ^ 2)⁻¹)) (ne_zero_of_re_pos hb).isUnit) ^
        ((finrank ℝ V : ℂ) / 2) *
      cexp (Checked.div (-(π : ℂ) ^ 2 * ‖v - x‖ ^ 2)
        (↑((c ^ 2)⁻¹)) (ne_zero_of_re_pos hb).isUnit) := by
    rw [inversionKernel, ← mul_assoc, ← hp, ofReal_mul,
      ofReal_cpow (mul_nonneg pi_nonneg (sq_nonneg _)), hcast, ofReal_exp]
    simp only [ofReal_natCast, ofReal_mul, ofReal_neg, ofReal_inv, ofReal_pow, div_inv_eq_mul₀,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    congr 2
    ring
  rw [he]
  apply HasFourierIntegral.congr h
  filter_upwards with w
  rw [Real.fourierChar_apply, ofReal_exp, ← Complex.exp_add, real_inner_comm]
  congr 1
  push_cast
  ring

/-- Each regularized integral can be written in physical space or frequency space. -/
private lemma hasBochnerIntegral_damped_iff {u : V → E} (hf : Integrable f)
    (h : ∀ᵐ w, HasFourierIntegral 𝐞 volume (innerₗ V) f w (u w))
    (v : V) {c : ℝ} (hc : 0 < c) {z : E} :
    HasBochnerIntegral (fun x ↦ (c ^ finrank ℝ V * inversionKernel (c • (v - x))) • f x)
      z volume ↔
    HasBochnerIntegral (fun w ↦ (rexp (-(c ^ 2)⁻¹ * ‖w‖ ^ 2) : ℂ) • 𝐞 ⟪w, v⟫ • u w)
      z volume := by
  let g := fun w ↦ (rexp (-(c ^ 2)⁻¹ * ‖w‖ ^ 2) : ℂ) * 𝐞 ⟪w, v⟫
  have hg : Integrable g := (fourierIntegrand_integrable_iff (0 : V)).mp
    (hasFourierIntegral_damped v 0 hc).integrable
  let M : ℂ →L[ℂ] E →L[ℂ] E := ContinuousLinearMap.lsmul ℂ ℂ
  refine hasIntegral_fourierIntegral_swap (L := innerₗ V) M.flip continuous_fourierChar
    continuous_inner hg hf ?_ ?_
  · filter_upwards with x
    have he := (hasFourierIntegral_damped v x hc).continuousSemilinearMap (M.flip (f x))
    simpa only [M, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply,
      coe_smul] using! he
  · filter_upwards [h] with w hw
    have he := hw.smul_of_comm (g w)
    simp only [g, mul_smul] at he
    refine he.congr (ae_of_all _ fun x ↦ ?_)
    simp only [M, g, ContinuousLinearMap.flip_apply, ContinuousLinearMap.lsmul_apply,
      innerₗ_apply_apply, real_inner_comm w, Circle.smul_def, smul_smul, smul_eq_mul]
    congr 1
    ring

private lemma inversionKernel_approximation [CompleteSpace E] (hf : Integrable f)
    {v : V} (hv : ContinuousAt f v) :
    ∃ U : ℝ → E, (∀ c, HasBochnerIntegral
      (fun x ↦ (c ^ finrank ℝ V * inversionKernel (c • (v - x))) • f x) (U c) volume) ∧
      Tendsto U atTop (𝓝 (f v)) := by
  let _ : Measure.IsNegInvariant (volume : Measure V) :=
    ⟨(LinearIsometryEquiv.neg ℝ (E := V)).measurePreserving.map_eq⟩
  let K := fun c : ℝ ↦ fun x : V ↦ (c ^ finrank ℝ V * inversionKernel (c • (v - x))) • f x
  have hK (c : ℝ) : Integrable (K c) := by
    have hm : Continuous (fun x : V ↦ c ^ finrank ℝ V * inversionKernel (c • (v - x))) := by
      unfold inversionKernel
      fun_prop
    refine (hf.norm.const_mul (‖c ^ finrank ℝ V‖ * π ^ ((finrank ℝ V : ℝ) / 2))).mono'
      (hm.aestronglyMeasurable.smul hf.1) ?_
    filter_upwards with x
    simp only [K, inversionKernel, norm_smul, norm_mul]
    gcongr
    rw [Real.norm_of_nonneg (rpow_nonneg pi_nonneg _), Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg π)) (sq_nonneg _)))
  choose U hU using fun c ↦ (hK c).bochnerIntegralExists
  refine ⟨U, hU, ?_⟩
  exact tendsto_integral_comp_smul_smul_of_integrable'
    (fun x ↦ by unfold inversionKernel; positivity) hasBochnerIntegral_inversionKernel
    tendsto_inversionKernel hf hv (Eventually.of_forall hU)

private lemma recover_from_damping {g : V → E} (hg : Integrable g)
    {U : ℝ → E} {z : E} (hU : Tendsto U atTop (𝓝 z))
    (h : ∀ c : ℝ, ∀ hc : 0 < c, HasBochnerIntegral
      (fun w ↦ (rexp (-(c ^ 2)⁻¹ * ‖w‖ ^ 2) : ℂ) • g w) (U c) volume) :
    HasBochnerIntegral g z volume := by
  let a := fun t : ℝ ↦ rexp (-(2 * t))
  have ha : Tendsto a atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      ((tendsto_const_mul_atTop_of_pos (show (0 : ℝ) < 2 by norm_num)).mpr tendsto_id))
  have hpos : ∀ᶠ t in atTop, 0 ≤ a t := Eventually.of_forall fun t ↦ (exp_pos _).le
  have hM : ∀ᶠ t in atTop, HasBochnerIntegral
      (fun w ↦ (rexp (-a t * ‖w‖ ^ 2) : ℂ) • g w) ((U ∘ rexp) t) volume := by
    filter_upwards with t
    have he : a t = ((rexp t) ^ 2)⁻¹ := by
      simp only [a, Real.exp_neg, two_mul, Real.exp_add, pow_two]
    rw [he]
    exact h (rexp t) (exp_pos t)
  exact (hasBochnerIntegral_iff_tendsto_integral_cexp_sq_smul ha hpos hg hM).mpr
    (hU.comp Real.tendsto_exp_atTop)

/-- Recovery at a continuity point, first in a complete target. -/
private lemma inversion_complete [CompleteSpace E] {u : V → E} (hf : Integrable f)
    (hu : Integrable u) (h : ∀ᵐ w, HasFourierIntegral 𝐞 volume (innerₗ V) f w (u w))
    {v : V} (hv : ContinuousAt f v) :
    HasBochnerIntegral (fun w ↦ 𝐞 ⟪w, v⟫ • u w) (f v) volume := by
  obtain ⟨U, hU, hpeak⟩ := inversionKernel_approximation hf hv
  have hi : Integrable (fun w ↦ 𝐞 ⟪w, v⟫ • u w) := by
    simpa only [inner_neg_right, neg_neg] using (fourierIntegrand_integrable_iff (-v)).mpr hu
  refine recover_from_damping hi hpeak (fun c hc ↦ ?_)
  exact (hasBochnerIntegral_damped_iff hf h v hc).mp (hU c)

/-- Fourier inversion for a specified a.e. representative. The conclusion includes
existence of the inverse integral in the original target. -/
theorem hasBochnerIntegral_fourierInv_fourier {u : V → E} (hf : Integrable f)
    (hu : Integrable u) (h : ∀ᵐ w, HasFourierIntegral 𝐞 volume (innerₗ V) f w (u w))
    {v : V} (hv : ContinuousAt f v) :
    HasBochnerIntegral (fun w ↦ 𝐞 ⟪w, v⟫ • u w) (f v) volume := by
  let j : E →L[ℂ] UniformSpace.Completion E := UniformSpace.Completion.toComplL
  have hj : ∀ᵐ w, HasFourierIntegral 𝐞 volume (innerₗ V) (j ∘ f) w ((j ∘ u) w) := by
    filter_upwards [h] with w hw
    refine (hw.continuousSemilinearMap j).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Function.comp_apply, Circle.smul_def, map_smul]
  have hs := inversion_complete (j.integrable_comp hf) (j.integrable_comp hu) hj
    (j.continuous.continuousAt.comp hv)
  have hi : Integrable (fun w ↦ 𝐞 ⟪w, v⟫ • u w) := by
    simpa only [inner_neg_right, neg_neg] using (fourierIntegrand_integrable_iff (-v)).mpr hu
  refine ⟨hi, ?_⟩
  rw [L1.completedIntegral_apply]
  apply (j.integrable_comp hi).hasBochnerIntegral.unique
  refine hs.congr (ae_of_all _ fun x ↦ ?_)
  simp only [Circle.smul_def, map_smul]

end Real

/-- Pointwise inverse Fourier transformation, with both ordinary inputs in
their exact domains. -/
theorem Real.fourierDomain.fourierInv_fourier_eq (f : fourierDomain V E)
    (h : 𝓕 f ∈ fourierDomain V E) {v : V} (hv : ContinuousAt f.val v) :
    𝓕⁻ (⟨𝓕 f, h⟩ : fourierDomain V E) v = f.val v :=
  (hasFourierIntegral_fourierInv _ v).unique (hasBochnerIntegral_fourierInv_fourier
    (integrable_of_mem_fourierDomain f.property) (integrable_of_mem_fourierDomain h)
    (ae_of_all _ (hasFourierIntegral_fourier f)) hv)

/-- Fourier inversion for a continuous function. -/
theorem Continuous.fourierInv_fourier_eq {f : fourierDomain V E} (hc : Continuous f.val)
    (h : 𝓕 f ∈ fourierDomain V E) :
    𝓕⁻ (⟨𝓕 f, h⟩ : fourierDomain V E) = f.val :=
  funext fun _ ↦ Real.fourierDomain.fourierInv_fourier_eq f h hc.continuousAt

/-- The opposite Fourier inversion formula at a continuity point. -/
theorem Real.fourierDomain.fourier_fourierInv_eq (f : fourierDomain V E)
    (h : 𝓕 f ∈ fourierDomain V E) {v : V} (hv : ContinuousAt f.val v) :
    𝓕 (fourierDomain.compLinearIsometry (LinearIsometryEquiv.neg ℝ)
      (⟨𝓕 f, h⟩ : fourierDomain V E)) v = f.val v := by
  rw [fourierInv_comm]
  exact Real.fourierDomain.fourierInv_fourier_eq f h hv

/-- The opposite Fourier inversion formula for a continuous function. -/
theorem Continuous.fourier_fourierInv_eq {f : fourierDomain V E} (hc : Continuous f.val)
    (h : 𝓕 f ∈ fourierDomain V E) :
    𝓕 (fourierDomain.compLinearIsometry (LinearIsometryEquiv.neg ℝ)
      (⟨𝓕 f, h⟩ : fourierDomain V E)) = f.val :=
  funext fun _ ↦ Real.fourierDomain.fourier_fourierInv_eq f h hc.continuousAt
