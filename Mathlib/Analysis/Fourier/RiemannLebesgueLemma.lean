/-
Copyright (c) 2022 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Loeffler, Yi-Jing Tseng
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The Riemann-Lebesgue lemma

A half-period translation reverses the sign of the Fourier integral. The norm of
twice its value is bounded by the `L¹` distance from the original function to the
translate. As the frequency goes to infinity, this distance tends to zero by
continuity of translations in `L¹`.

The relation formulation needs the Fourier integrals only eventually along the
cocompact filter, and works for arbitrary complex normed targets.
-/

public section

noncomputable section

open MeasureTheory Filter Complex Set Module

open scoped Filter Topology Real ENNReal FourierTransform RealInnerProductSpace NNReal

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : V → E}

section InnerProductSpace

variable [NormedAddCommGroup V] [SigmaAlgebra V] [BorelSpace V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

local notation3 "halfPeriod" => fun {w : V} (hw : w ≠ 0) ↦
  Checked.div (1 : ℝ) (2 * ‖w‖ ^ 2)
    (mul_pos two_pos (sq_pos_of_pos (norm_pos_iff.mpr hw))).ne'.isUnit • w

variable {μ : Measure V} [μ.IsAddHaarMeasure] {z : E}

omit [FiniteDimensional ℝ V] in
/-- Translation through half a period reverses the sign of a Fourier integral. -/
theorem fourierIntegral_half_period_translate {w : V} (hw : w ≠ 0)
    (h : HasBochnerIntegral (fun v ↦ 𝐞 (-⟪v, w⟫) • f v) z μ) :
    HasBochnerIntegral (fun v ↦ 𝐞 (-⟪v, w⟫) • f (v + halfPeriod hw)) (-z) μ := by
  have hiw : ⟪halfPeriod hw, w⟫ = 1 / 2 := by
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K, RCLike.ofReal_real_eq_id, id,
      RCLike.conj_to_real, div_mul_eq_div_div₀, div_mul_cancel₀]
  have :
    (fun v : V => 𝐞 (-⟪v, w⟫) • f (v + halfPeriod hw)) =
      fun v : V => (fun x : V => -(𝐞 (-⟪x, w⟫) • f x)) (v + halfPeriod hw) := by
    ext1 v
    simp_rw [inner_add_left, hiw, Circle.smul_def, Real.fourierChar_apply, neg_add, mul_add,
      ofReal_add, add_mul, exp_add]
    match_scalars
    linear_combination (norm := ring_nf) cexp (-2 * π * ⟪v, w⟫ * I) * exp_neg_pi_mul_I
  rw [this]
  exact HasBochnerIntegral.of_invariant (fun x ↦ x + halfPeriod hw) (measurable_add_const _)
    (map_add_right_eq_self μ _) h.neg

omit [FiniteDimensional ℝ V] in
theorem fourierIntegral_eq_half_sub_half_period_translate {w : V} (hw : w ≠ 0)
    (h : HasBochnerIntegral (fun v ↦ 𝐞 (-⟪v, w⟫) • f v) z μ) :
    HasBochnerIntegral (fun v ↦ 𝐞 (-⟪v, w⟫) • (f v - f (v + halfPeriod hw))) (z + z) μ := by
  have hh := h.sub (fourierIntegral_half_period_translate hw h)
  rw [sub_neg_eq_add] at hh
  exact hh.congr (ae_of_all _ fun v ↦ (smul_sub ..).symm)

omit [NormedSpace ℂ E] in
/-- Translation is continuous in `L¹` even when the codomain is incomplete. -/
private theorem tendsto_translate_L1 (hf : Integrable f μ) :
    Tendsto (fun t ↦ (hf.comp_add_right t).toL1 (fun v ↦ f (v + t)))
      (𝓝 (0 : V)) (𝓝 (hf.toL1 f)) := by
  let τ : C(V, C(V, V)) := (⟨fun p : V × V ↦ p.2 + p.1, by fun_prop⟩ : C(V × V, V)).curry
  have hm (t : V) : MeasurePreserving (τ t) μ μ :=
    ⟨measurable_add_const t, map_add_right_eq_self μ t⟩
  have hc := (continuous_const (X := V) (y := hf.toL1 f)).compMeasurePreservingLp
    τ.continuous hm ENNReal.one_ne_top
  have hzero : Lp.compMeasurePreserving (τ 0) (hm 0) (hf.toL1 f) = hf.toL1 f := by
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving _ _).trans (ae_of_all _ fun x ↦ ?_)
    change hf.toL1 f (x + 0) = _
    rw [add_zero]
  have hlim := hc.tendsto 0
  rw [hzero] at hlim
  exact hlim

/-- The Riemann-Lebesgue lemma on a finite-dimensional real inner-product space. -/
theorem tendsto_integral_exp_inner_smul_cocompact (f : V → E) {u : V → E}
    (hu : ∀ᶠ w in cocompact V, HasBochnerIntegral (fun v ↦ 𝐞 (-⟪v, w⟫) • f v) (u w) μ) :
    Tendsto u (cocompact V) (𝓝 0) := by
  refine .of_neBot_imp fun hn ↦ ?_
  obtain ⟨w₀, hw₀⟩ := hu.exists
  have hf := (Real.fourierIntegrand_integrable_iff w₀).mp hw₀.integrable
  refine NormedAddGroup.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hs⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp (tendsto_translate_L1 hf) ε hε)
  filter_upwards [hu, tendsto_norm_cocompact_atTop.eventually
    (eventually_ge_atTop (1 / 2 + 1 / (2 * δ)))] with w hw' hw
  have hw_ne : w ≠ 0 := by
    contrapose! hw
    rw [hw, norm_zero]
    exact add_pos one_half_pos (one_div_pos.mpr <| mul_pos two_pos hδ)
  let t := halfPeriod hw_ne
  have htn : ‖t‖ = 1 / (2 * ‖w‖) := by
    rw [norm_smul,
      Real.norm_of_nonneg (one_div_nonneg.mpr (mul_nonneg two_pos.le (sq_nonneg _)))]
    field_simp
  have ht : dist t 0 < δ := by
    rw [dist_zero_right, htn, div_mul_eq_div_div₀, div_lt_iff₀ (norm_pos_iff.mpr hw_ne),
      ← div_lt_iff₀' hδ, div_div₀]
    exact (lt_add_of_pos_left _ one_half_pos).trans_le hw
  have ht' := hs ht
  rw [dist_comm, dist_eq_norm, ← Integrable.toL1_sub,
    Integrable.norm_toL1_eq_lintegral_norm] at ht'
  have h := (fourierIntegral_eq_half_sub_half_period_translate hw_ne hw').norm_le
  rw [Integrable.norm_toL1_eq_lintegral_norm, ← two_smul ℝ, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  simp only [Circle.norm_smul] at h
  exact lt_of_le_of_lt ((le_mul_of_one_le_left (norm_nonneg _) one_le_two).trans h) ht'

/-- The complete-target compact-support case, expressed by checked values. -/
theorem tendsto_integral_exp_inner_smul_cocompact_of_continuous_compact_support
    [CompleteSpace E] (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun w : V ↦ integral volume (fun v ↦ 𝐞 (-⟪v, w⟫) • f v)
      ((Real.fourierIntegrand_integrable_iff w).mpr
        (hf.integrable_of_hasCompactSupport hc)).bochnerIntegralExists)
        (cocompact V) (𝓝 0) :=
  tendsto_integral_exp_inner_smul_cocompact (μ := volume) f
    (Eventually.of_forall fun _ ↦ hasBochnerIntegral_integral _)

theorem Real.tendsto_integral_exp_smul_cocompact (f : ℝ → E) {u : ℝ → E}
    (h : ∀ᶠ w in cocompact ℝ,
      HasBochnerIntegral (fun v ↦ 𝐞 (-(v * w)) • f v) (u w) volume) :
    Tendsto u (cocompact ℝ) (𝓝 0) := by
  refine tendsto_integral_exp_inner_smul_cocompact (μ := volume) f ?_
  filter_upwards [h] with w hw
  refine hw.congr (ae_of_all _ fun v ↦ ?_)
  change 𝐞 (-(v * w)) • f v = _
  rw [mul_comm]
  rfl

theorem Real.zero_at_infty_fourier (f : Real.fourierDomain ℝ E) :
    Tendsto (𝓕 f) (cocompact ℝ) (𝓝 0) :=
  tendsto_integral_exp_inner_smul_cocompact (μ := volume) f.val
    (Eventually.of_forall fun w ↦ Real.hasFourierIntegral_fourier f w)

/-- The dual-space formulation for an inner-product space and an arbitrary Haar measure. -/
theorem tendsto_integral_exp_smul_cocompact_of_inner_product (f : V → E)
    (μ : Measure V) [μ.IsAddHaarMeasure] {u : StrongDual ℝ V → E}
    (h : ∀ᶠ w in cocompact (StrongDual ℝ V),
      HasBochnerIntegral (fun v ↦ 𝐞 (-w v) • f v) (u w) μ) :
    Tendsto u (cocompact (StrongDual ℝ V)) (𝓝 0) := by
  let A := InnerProductSpace.toDual ℝ V
  have h' : Tendsto (u ∘ A) (cocompact V) (𝓝 0) := by
    refine tendsto_integral_exp_inner_smul_cocompact (μ := μ) f ?_
    filter_upwards [A.toHomeomorph.toCocompactMap.cocompact_tendsto'.eventually h] with w hw
    refine hw.congr (ae_of_all _ fun v ↦ ?_)
    change 𝐞 (-(A w) v) • f v = 𝐞 (-⟪v, w⟫) • f v
    rw [real_inner_comm]
    rfl
  have ha : Tendsto A.symm (cocompact (StrongDual ℝ V)) (cocompact V) :=
    A.symm.toHomeomorph.toCocompactMap.cocompact_tendsto'
  exact (h'.comp ha).congr' (Eventually.of_forall fun w ↦ congrArg u (A.apply_symm_apply w))

end InnerProductSpace

section NoInnerProduct

variable [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V]
  [SigmaAlgebra V] [BorelSpace V] [Module ℝ V] [ContinuousSMul ℝ V] [FiniteDimensional ℝ V]

/-- The Riemann-Lebesgue lemma for arbitrary finite-dimensional real vector spaces. -/
theorem tendsto_integral_exp_smul_cocompact (f : V → E) (μ : Measure V) [μ.IsAddHaarMeasure]
    {u : StrongDual ℝ V → E} (h : ∀ᶠ w in cocompact (StrongDual ℝ V),
      HasBochnerIntegral (fun v ↦ 𝐞 (-w v) • f v) (u w) μ) :
    Tendsto u (cocompact (StrongDual ℝ V)) (𝓝 0) := by
  let V' := EuclideanSpace ℝ (Fin (finrank ℝ V))
  let A : V ≃L[ℝ] V' := toEuclidean
  borelize V'
  let Aₘ : MeasurableEquiv V V' := A.toHomeomorph.toMeasurableEquiv
  let D : StrongDual ℝ V ≃L[ℝ] StrongDual ℝ V' := A.arrowCongrSL (.refl _ _)
  have : (μ.map Aₘ Aₘ.measurable.aemeasurable).IsAddHaarMeasure :=
    A.isAddHaarMeasure_map _
  have ht : Tendsto (u ∘ D.symm) (cocompact (StrongDual ℝ V')) (𝓝 0) := by
    refine tendsto_integral_exp_smul_cocompact_of_inner_product (f ∘ A.symm)
      (μ.map Aₘ Aₘ.measurable.aemeasurable) ?_
    filter_upwards [D.symm.toHomeomorph.toCocompactMap.cocompact_tendsto'.eventually h] with w hw
    apply Aₘ.measurableEmbedding.hasBochnerIntegral_map_iff.mpr
    refine hw.congr (ae_of_all _ fun v ↦ ?_)
    simp [Aₘ, D]
  have hd : Tendsto D (cocompact (StrongDual ℝ V)) (cocompact (StrongDual ℝ V')) :=
    D.toHomeomorph.toCocompactMap.cocompact_tendsto'
  exact (ht.comp hd).congr' (Eventually.of_forall fun w ↦ congrArg u (D.symm_apply_apply w))

theorem Real.zero_at_infty_vector_fourierIntegral (f : V → E) (μ : Measure V)
    [μ.IsAddHaarMeasure]
    (h : ∀ w, VectorFourier.FourierIntegralExists 𝐞 μ (topDualPairing ℝ V).flip f w) :
    Tendsto (fun w ↦ VectorFourier.fourierIntegral 𝐞 μ (topDualPairing ℝ V).flip f w (h w))
      (cocompact (StrongDual ℝ V)) (𝓝 0) :=
  _root_.tendsto_integral_exp_smul_cocompact f μ
    (Eventually.of_forall fun w ↦ VectorFourier.hasFourierIntegral_fourierIntegral (h w))

end NoInnerProduct
