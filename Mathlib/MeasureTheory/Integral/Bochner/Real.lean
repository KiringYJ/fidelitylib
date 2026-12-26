/-
Copyright (c) 2019 Zhouhang Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhouhang Zhou, Yury Kudryashov, Sébastien Gouëzel, Rémy Degenne
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.CheckedBasic

/-!
# Real Bochner integrals, order and convergence

The real integral agrees with the lower integral on nonnegative integrable functions.
Finiteness of a lower integral gives integrability only with a measurability hypothesis.
For a monotone sequence with integrable limit, the first term and the limit give an
integrable bound. The converse uses the corresponding lower integral theorem.
-/

@[expose] public section

open Filter ENNReal Set Topology
open scoped NNReal ENNReal MeasureTheory

namespace MeasureTheory

variable {α : Type*} {m : SigmaAlgebra α} {μ : Measure α}

theorem lintegral_coe_eq_integral (f : α → ℝ≥0) (hfi : Integrable (fun x => (f x : ℝ)) μ) :
    ∫⁻ a, f a ∂μ = ENNReal.ofReal (∫ a, f a ∂μ) := by
  simp_rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => (f x).coe_nonneg)
      hfi, ← ENNReal.coe_nnreal_eq]
  rw [ENNReal.ofReal_toReal]
  simpa [← lt_top_iff_ne_top, hasFiniteIntegral_iff_enorm, NNReal.enorm_eq] using
    hfi.hasFiniteIntegral

theorem ofReal_integral_eq_lintegral_ofReal {f : α → ℝ} (hfi : Integrable f μ) (f_nn : 0 ≤ᵐ[μ] f) :
    ENNReal.ofReal (∫ x, f x ∂μ) = ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  have : f =ᵐ[μ] (‖f ·‖) := f_nn.mono fun _x hx ↦ (abs_of_nonneg hx).symm
  simp_rw [integral_congr_ae this hfi.bochnerIntegralExists,
    ofReal_integral_norm_eq_lintegral_enorm hfi, ← ofReal_norm]
  exact lintegral_congr_ae (this.symm.fun_comp ENNReal.ofReal)

/-- A finite lower integral of an a.e. measurable function admits conversion to a real
Bochner integral. A.e. finiteness alone would not ensure integrability. -/
theorem integral_toReal {f : α → ℝ≥0∞} (hfm : AEMeasurable f μ) (hf : ∫⁻ x, f x ∂μ ≠ ∞) :
    integral μ (fun x ↦ (f x).toReal)
      (integrable_toReal_of_lintegral_ne_top hfm hf).bochnerIntegralExists =
        (∫⁻ a, f a ∂μ).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae _ (integrable_toReal_of_lintegral_ne_top hfm hf),
    lintegral_congr_ae (ofReal_toReal_ae_eq (ae_lt_top' hfm hf))]
  exact Eventually.of_forall fun x => ENNReal.toReal_nonneg

theorem lintegral_coe_le_coe_iff_integral_le {f : α → ℝ≥0} (hfi : Integrable (fun x => (f x : ℝ)) μ)
    {b : ℝ≥0} : ∫⁻ a, f a ∂μ ≤ b ↔ ∫ a, (f a : ℝ) ∂μ ≤ b := by
  rw [lintegral_coe_eq_integral f hfi, ENNReal.ofReal, ENNReal.coe_le_coe,
    Real.toNNReal_le_iff_le_coe]

theorem integral_coe_le_of_lintegral_coe_le {f : α → ℝ≥0} {b : ℝ≥0}
    (h : ∫⁻ a, f a ∂μ ≤ b) (hfm : AEMeasurable f μ) :
    integral μ (fun a ↦ (f a : ℝ))
      (integrable_toReal_of_lintegral_ne_top hfm.coe_nnreal_ennreal
        (h.trans_lt ENNReal.coe_lt_top).ne).bochnerIntegralExists ≤ b :=
  (lintegral_coe_le_coe_iff_integral_le
    (integrable_toReal_of_lintegral_ne_top hfm.coe_nnreal_ennreal
      (h.trans_lt ENNReal.coe_lt_top).ne)).mp h

theorem integral_eq_zero_iff_of_nonneg_ae {f : α → ℝ} (hf : 0 ≤ᵐ[μ] f) (hfi : Integrable f μ) :
    ∫ x, f x ∂μ = 0 ↔ f =ᵐ[μ] 0 := by
  simp_rw [integral_eq_lintegral_of_nonneg_ae hf hfi, ENNReal.toReal_eq_zero_iff,
    ← ENNReal.not_lt_top, ← hasFiniteIntegral_iff_ofReal hf, hfi.2, not_true_eq_false, or_false]
  rw [lintegral_eq_zero_iff']
  · rw [← hf.ge_iff_eq', Filter.EventuallyEq, Filter.EventuallyLE]
    simp only [Pi.zero_apply, ofReal_eq_zero]
  · exact (ENNReal.measurable_ofReal.comp_aemeasurable hfi.1.aemeasurable)

theorem integral_eq_zero_iff_of_nonneg {f : α → ℝ} (hf : 0 ≤ f) (hfi : Integrable f μ) :
    ∫ x, f x ∂μ = 0 ↔ f =ᵐ[μ] 0 :=
  integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hf) hfi

lemma integral_eq_iff_of_ae_le {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hfg : f ≤ᵐ[μ] g) :
    ∫ a, f a ∂μ = ∫ a, g a ∂μ ↔ f =ᵐ[μ] g := by
  refine ⟨fun h_le ↦ EventuallyEq.symm ?_, fun h ↦ integral_congr_ae h⟩
  rw [← sub_ae_eq_zero,
    ← integral_eq_zero_iff_of_nonneg_ae ((sub_nonneg_ae _ _).mpr hfg) (hg.sub hf)]
  rw [integral_sub hg.bochnerIntegralExists hf.bochnerIntegralExists, sub_eq_zero]
  exact h_le.symm

theorem integral_pos_iff_support_of_nonneg_ae {f : α → ℝ} (hf : 0 ≤ᵐ[μ] f) (hfi : Integrable f μ) :
    (0 < ∫ x, f x ∂μ) ↔ 0 < μ (Function.support f) := by
  simp_rw [(integral_nonneg_of_ae hf).lt_iff_ne, pos_iff_ne_zero, Ne, @eq_comm ℝ 0,
    integral_eq_zero_iff_of_nonneg_ae hf hfi, Filter.EventuallyEq, ae_iff, Pi.zero_apply,
    Function.support]

theorem integral_pos_iff_support_of_nonneg {f : α → ℝ} (hf : 0 ≤ f) (hfi : Integrable f μ) :
    (0 < ∫ x, f x ∂μ) ↔ 0 < μ (Function.support f) :=
  integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hf) hfi

lemma integral_exp_pos {μ : Measure α} {f : α → ℝ} [hμ : NeZero μ]
    (hf : Integrable (fun x ↦ Real.exp (f x)) μ) :
    0 < ∫ x, Real.exp (f x) ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun x ↦ (Real.exp_pos _).le) hf]
  suffices (Function.support fun x ↦ Real.exp (f x)) = Set.univ by simp [this, hμ.out]
  ext1 x
  simp only [Function.mem_support, ne_eq, (Real.exp_pos _).ne', not_false_eq_true, Set.mem_univ]

/-- Monotone convergence theorem for real-valued functions and Bochner integrals -/
lemma integral_tendsto_of_tendsto_of_monotone {μ : Measure α} {f : ℕ → α → ℝ} {F : α → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hF : Integrable F μ) (h_mono : ∀ᵐ x ∂μ, Monotone fun n ↦ f n x)
    (h_tendsto : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (F x))) :
    Tendsto (fun n ↦ integral μ (f n) (hf n).bochnerIntegralExists) atTop
      (𝓝 (integral μ F hF.bochnerIntegralExists)) := by
  refine (hasBochnerIntegral_integral hF.bochnerIntegralExists).tendsto_of_dominated_convergence
    (F := f) (.of_forall fun i ↦ hasBochnerIntegral_integral (hf i).bochnerIntegralExists)
    ((hf 0).norm.add hF.norm) (.of_forall fun i ↦ ?_) h_tendsto
  filter_upwards [h_mono, h_tendsto] with x hx hlim
  have hle : f i x ≤ F x :=
    ge_of_tendsto hlim (eventually_atTop.mpr ⟨i, fun _ h ↦ hx h⟩)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  exact abs_le.mpr
    ⟨(neg_le_neg (le_add_of_nonneg_right (abs_nonneg _))).trans
      ((neg_abs_le _).trans (hx (Nat.zero_le i))),
      hle.trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))⟩

/-- Monotone convergence theorem for real-valued functions and Bochner integrals -/
lemma integral_tendsto_of_tendsto_of_antitone {μ : Measure α} {f : ℕ → α → ℝ} {F : α → ℝ}
    (hf : ∀ n, Integrable (f n) μ) (hF : Integrable F μ) (h_mono : ∀ᵐ x ∂μ, Antitone fun n ↦ f n x)
    (h_tendsto : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (F x))) :
    Tendsto (fun n ↦ integral μ (f n) (hf n).bochnerIntegralExists) atTop
      (𝓝 (integral μ F hF.bochnerIntegralExists)) := by
  have h := integral_tendsto_of_tendsto_of_monotone (f := fun n ↦ -f n) (F := -F)
    (fun i ↦ (hf i).neg) hF.neg
    (h_mono.mono fun _ hx _ _ hij ↦ neg_le_neg (hx hij)) (h_tendsto.mono fun _ hx ↦ hx.neg)
  simpa only [integral_neg (hf _).bochnerIntegralExists, integral_neg hF.bochnerIntegralExists,
    neg_neg] using h.neg

/-- If a monotone sequence of functions has an upper bound and the sequence of integrals of these
functions tends to the integral of the upper bound, then the sequence of functions converges
almost everywhere to the upper bound. -/
lemma tendsto_of_integral_tendsto_of_monotone {μ : Measure α} {f : ℕ → α → ℝ} {F : α → ℝ}
    (hf_int : ∀ n, Integrable (f n) μ) (hF_int : Integrable F μ)
    (hf_tendsto : Tendsto (fun i ↦ integral μ (f i) (hf_int i).bochnerIntegralExists)
      atTop (𝓝 (integral μ F hF_int.bochnerIntegralExists)))
    (hf_mono : ∀ᵐ a ∂μ, Monotone (fun i ↦ f i a))
    (hf_bound : ∀ᵐ a ∂μ, ∀ i, f i a ≤ F a) :
    ∀ᵐ a ∂μ, Tendsto (fun i ↦ f i a) atTop (𝓝 (F a)) := by
  -- reduce to the `ℝ≥0∞` case
  let f' : ℕ → α → ℝ≥0∞ := fun n a ↦ ENNReal.ofReal (f n a - f 0 a)
  let F' : α → ℝ≥0∞ := fun a ↦ ENNReal.ofReal (F a - f 0 a)
  have hint (g : α → ℝ) (hg : Integrable g μ) (h0 : f 0 ≤ᵐ[μ] g) :
      (∫⁻ a, ENNReal.ofReal (g a - f 0 a) ∂μ) =
        ENNReal.ofReal (integral μ g hg.bochnerIntegralExists -
          integral μ (f 0) (hf_int 0).bochnerIntegralExists) := by
    rw [← integral_sub hg.bochnerIntegralExists (hf_int 0).bochnerIntegralExists]
    exact (ofReal_integral_eq_lintegral_ofReal (hg.sub (hf_int 0))
      ((sub_nonneg_ae _ _).mpr h0)).symm
  have hf'_int_eq (i : ℕ) := hint _ (hf_int i) (hf_mono.mono fun _ hx ↦ hx (Nat.zero_le i))
  have hF'_int_eq := hint _ hF_int (hf_bound.mono fun _ hx ↦ hx 0)
  have h_tendsto : Tendsto (fun i ↦ ∫⁻ a, f' i a ∂μ) atTop (𝓝 (∫⁻ a, F' a ∂μ)) := by
    simp_rw [f', F', hf'_int_eq, hF'_int_eq]
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    rwa [tendsto_sub_const_iff]
  have h_mono : ∀ᵐ a ∂μ, Monotone (fun i ↦ f' i a) := by
    filter_upwards [hf_mono] with a ha_mono i j hij
    refine ENNReal.ofReal_le_ofReal ?_
    simp [ha_mono hij]
  have h_bound : ∀ᵐ a ∂μ, ∀ i, f' i a ≤ F' a := by
    filter_upwards [hf_bound] with a ha_bound i
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [tsub_le_iff_right, sub_add_cancel, ha_bound i]
  -- use the corresponding lemma for `ℝ≥0∞`
  have h := tendsto_of_lintegral_tendsto_of_monotone ?_ h_tendsto h_mono h_bound ?_
  rotate_left
  · exact (hF_int.1.aemeasurable.sub (hf_int 0).1.aemeasurable).ennreal_ofReal
  · exact ((lintegral_ofReal_le_lintegral_enorm _).trans_lt (hF_int.sub (hf_int 0)).2).ne
  filter_upwards [h, hf_mono, hf_bound] with a ha ha_mono ha_bound
  have h1 : (fun i ↦ f i a) = fun i ↦ (f' i a).toReal + f 0 a := by
    unfold f'
    ext i
    rw [ENNReal.toReal_ofReal]
    · abel
    · simp [ha_mono zero_le]
  have h2 : F a = (F' a).toReal + f 0 a := by
    unfold F'
    rw [ENNReal.toReal_ofReal]
    · abel
    · simp [ha_bound 0]
  rw [h1, h2]
  refine Filter.Tendsto.add ?_ tendsto_const_nhds
  exact (ENNReal.continuousAt_toReal (by finiteness)).tendsto.comp ha

/-- If an antitone sequence of functions has a lower bound and the sequence of integrals of these
functions tends to the integral of the lower bound, then the sequence of functions converges
almost everywhere to the lower bound. -/
lemma tendsto_of_integral_tendsto_of_antitone {μ : Measure α} {f : ℕ → α → ℝ} {F : α → ℝ}
    (hf_int : ∀ n, Integrable (f n) μ) (hF_int : Integrable F μ)
    (hf_tendsto : Tendsto (fun i ↦ integral μ (f i) (hf_int i).bochnerIntegralExists)
      atTop (𝓝 (integral μ F hF_int.bochnerIntegralExists)))
    (hf_mono : ∀ᵐ a ∂μ, Antitone (fun i ↦ f i a))
    (hf_bound : ∀ᵐ a ∂μ, ∀ i, F a ≤ f i a) :
    ∀ᵐ a ∂μ, Tendsto (fun i ↦ f i a) atTop (𝓝 (F a)) := by
  let f' : ℕ → α → ℝ := fun i a ↦ - f i a
  let F' : α → ℝ := fun a ↦ - F a
  suffices ∀ᵐ a ∂μ, Tendsto (fun i ↦ f' i a) atTop (𝓝 (F' a)) by
    filter_upwards [this] with a ha_tendsto
    convert! ha_tendsto.neg
    · simp [f']
    · simp [F']
  refine tendsto_of_integral_tendsto_of_monotone (f := fun i ↦ -f i) (F := -F)
    (fun n ↦ (hf_int n).neg) hF_int.neg ?_ ?_ ?_
  · simpa only [integral_neg (hf_int _).bochnerIntegralExists,
      integral_neg hF_int.bochnerIntegralExists] using hf_tendsto.neg
  · filter_upwards [hf_mono] with a ha i j hij
    simp [ha hij]
  · filter_upwards [hf_bound] with a ha i
    simp [ha i]

section NormedAddCommGroup

variable {H : Type*} [NormedAddCommGroup H]

theorem L1.norm_of_fun_eq_integral_norm {f : α → H} (hf : Integrable f μ) :
    ‖hf.toL1 f‖ = ∫ a, ‖f a‖ ∂μ := by
  rw [integral_norm_eq_lintegral_enorm hf, Integrable.norm_toL1_eq_lintegral_enorm]

theorem L1.norm_eq_integral_norm (f : α →₁[μ] H) :
    ‖f‖ = MeasureTheory.integral μ (fun a ↦ ‖f a‖)
      (integrable_coeFn f).norm.bochnerIntegralExists := by
  simpa only [Integrable.toL1_coeFn] using L1.norm_of_fun_eq_integral_norm (integrable_coeFn f)

theorem L1.dist_eq_integral_dist (f g : α →₁[μ] H) :
    dist f g = MeasureTheory.integral μ (fun a ↦ dist (f a) (g a)) (by
      simp only [dist_eq_norm]
      exact ((integrable_coeFn f).sub (integrable_coeFn g)).norm.bochnerIntegralExists) := by
  rw [dist_eq_norm, L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_ (integrable_coeFn (f - g)).norm.bochnerIntegralExists
  filter_upwards [Lp.coeFn_sub f g] with a ha
  rw [ha, Pi.sub_apply, dist_eq_norm]

theorem MemLp.eLpNorm_eq_integral_rpow_norm {f : α → H} {p : ℝ≥0∞} (hp1 : p ≠ 0) (hp2 : p ≠ ∞)
    (hf : MemLp f p μ) :
    eLpNorm f p μ = ENNReal.ofReal ((integral μ (fun a ↦ ‖f a‖ ^ p.toReal)
      (hf.integrable_norm_rpow hp1 hp2).bochnerIntegralExists) ^ (p⁻¹).toReal) := by
  have hpUnit : IsUnit p.toReal := (ENNReal.toReal_pos hp1 hp2).ne'.isUnit
  have A : ∫⁻ a : α, ENNReal.ofReal (‖f a‖ ^ p.toReal) ∂μ = ∫⁻ a : α, ‖f a‖ₑ ^ p.toReal ∂μ := by
    simp_rw [← ofReal_rpow_of_nonneg (norm_nonneg _) toReal_nonneg, ofReal_norm]
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal hp1 hp2,
    ENNReal.toReal_inv (ha := hpUnit), one_div₀]
  rw [integral_eq_lintegral_of_nonneg_ae _ (hf.integrable_norm_rpow hp1 hp2)]
  swap
  · exact ae_of_all _ fun x => by positivity
  rw [A, ← ofReal_rpow_of_nonneg toReal_nonneg (inv_nonneg.2 toReal_nonneg), ofReal_toReal]
  exact (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp1 hp2 hf.2).ne

end NormedAddCommGroup

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem norm_integral_le_integral_norm (f : α → G)
    (hf : BochnerIntegralExists f μ := by bochner_integral_exists) :
    ‖∫ a, f a ∂μ‖ ≤ integral μ (fun a ↦ ‖f a‖) hf.integrable.norm.bochnerIntegralExists :=
  (hasBochnerIntegral_integral hf).norm_le.trans_eq (L1.norm_of_fun_eq_integral_norm hf.integrable)

lemma abs_integral_le_integral_abs {f : α → ℝ} (hf : Integrable f μ) :
    |∫ a, f a ∂μ| ≤ integral μ (fun a ↦ |f a|) hf.norm.bochnerIntegralExists :=
  norm_integral_le_integral_norm f hf.bochnerIntegralExists

theorem norm_integral_le_of_norm_le {f : α → G} {g : α → ℝ} (hg : Integrable g μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ g x)
    (hf : BochnerIntegralExists f μ := by bochner_integral_exists) :
    ‖∫ x, f x ∂μ‖ ≤ ∫ x, g x ∂μ :=
  (norm_integral_le_integral_norm f hf).trans
    (integral_mono_ae hf.integrable.norm.bochnerIntegralExists hg.bochnerIntegralExists h)

end MeasureTheory
