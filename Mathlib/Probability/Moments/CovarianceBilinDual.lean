/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Moments.Variance

/-!
# Covariance on the continuous dual

A continuous linear form is a scalar random variable. Its class in `Lp` depends continuously
on the form whenever all these classes exist. This follows from the closed graph theorem,
since convergence in `Lp` admits an almost everywhere convergent subsequence.

* `StrongDual.toLp` takes a form to its class in `Lp`.
* `uncenteredCovarianceBilinDual` is the bilinear form of uncentered second moments.
* `covarianceBilinDual` pairs the centered forms in L². Its domain requires the existence of
  the variance of every continuous linear form. For a finite measure, square integrability of
  the identity suffices. The definition itself requires neither a vector-valued mean nor a
  finite strong second moment.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory NormedSpace Filter
open scoped ENNReal NNReal Real Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] {mE : SigmaAlgebra E} {μ : Measure E} {p : ℝ≥0∞}

namespace StrongDual

section LinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]

/-- The linear map assigning each form its class in `Lp`. -/
noncomputable def toLpₗ (μ : Measure E) (p : ℝ≥0∞)
    (h : ∀ L : StrongDual 𝕜 E, MemLp L p μ) : StrongDual 𝕜 E →ₗ[𝕜] Lp 𝕜 p μ where
  toFun L := MemLp.toLp L (h L)
  map_add' u v := by push_cast; rw [MemLp.toLp_add]
  map_smul' c L := by push_cast; rw [MemLp.toLp_const_smul]; rfl

@[simp]
lemma toLpₗ_apply (h : ∀ L : StrongDual 𝕜 E, MemLp L p μ) (L : StrongDual 𝕜 E) :
    toLpₗ μ p h L = MemLp.toLp L (h L) := rfl

lemma norm_toLpₗ_le (h : MemLp id p μ) (L : StrongDual 𝕜 E) :
    ‖toLpₗ μ p (fun L : StrongDual 𝕜 E ↦ h.continuousLinearMap_comp L) L‖ ≤
      ‖L‖ * (eLpNorm id p μ).toReal := by
  rw [← Lp.norm_toLp id h, toLpₗ_apply]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have hL : MemLp L p μ := h.continuousLinearMap_comp L
  filter_upwards [MemLp.coeFn_toLp hL, MemLp.coeFn_toLp h]
    with x hx hy
  rw [hx, hy]
  exact L.le_opNorm x

end LinearMap

section ContinuousLinearMap

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]

theorem continuous_of_ae_eq [Fact (1 ≤ p)]
    (T : StrongDual 𝕜 E →ₗ[𝕜] Lp 𝕜 p μ) (f : E → StrongDual 𝕜 E → 𝕜)
    (hf : ∀ x, Continuous (f x)) (h : ∀ L, T L =ᵐ[μ] (fun x ↦ f x L)) :
    Continuous T := by
  refine T.continuous_of_seq_closed_graph fun u L g hu hg ↦ ?_
  obtain ⟨φ, hφ, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  apply Lp.ext
  filter_upwards [hlim, h L, ae_all_iff.mpr (fun n ↦ h (u (φ n)))] with x hx hL he
  rw [hL]
  apply tendsto_nhds_unique hx
  exact ((hf x).tendsto L |>.comp (hu.comp hφ.tendsto_atTop)).congr
    (fun n ↦ (he n).symm)

/-- The continuous map from the dual into `Lp` when every form belongs to `Lp`. -/
noncomputable def toLp (μ : Measure E) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (h : ∀ L : StrongDual 𝕜 E, MemLp L p μ) : StrongDual 𝕜 E →L[𝕜] Lp 𝕜 p μ where
  toLinearMap := toLpₗ μ p h
  cont := continuous_of_ae_eq _ (fun x L ↦ L x) (by fun_prop)
    (fun L ↦ MemLp.coeFn_toLp (h L))

@[simp]
lemma toLp_apply [Fact (1 ≤ p)] (h : ∀ L : StrongDual 𝕜 E, MemLp L p μ)
    (L : StrongDual 𝕜 E) : toLp μ p h L = MemLp.toLp L (h L) := rfl

end ContinuousLinearMap

section Centered

variable [NormedSpace ℝ E] (h : ∀ L : StrongDual ℝ E, VarianceExists L μ)

lemma continuous_mean :
    Continuous (fun L : StrongDual ℝ E ↦ integral μ L (h L).integrable.bochnerIntegralExists) := by
  let T := toLp μ 1 fun L : StrongDual ℝ E ↦ memLp_one_iff_integrable.mpr (h L).integrable
  convert! (L1.integralCLM.comp T).continuous using 1
  ext L
  refine (MeasureTheory.integral_eq L (h L).integrable).trans ?_
  rw [L1.integral_eq]
  rfl

/-- A linear form, viewed as a centered element of L². -/
noncomputable def centeredToL2ₗ (h : ∀ L : StrongDual ℝ E, VarianceExists L μ) :
    StrongDual ℝ E →ₗ[ℝ] Lp ℝ 2 μ where
  toFun := fun L ↦ MemLp.toLp _ (h L).centered_memLp
  map_add' := by
    intro L M
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (h (L + M)).centered_memLp,
      Lp.coeFn_add (MemLp.toLp _ (h L).centered_memLp)
        (MemLp.toLp _ (h M).centered_memLp),
      MemLp.coeFn_toLp (h L).centered_memLp, MemLp.coeFn_toLp (h M).centered_memLp]
      with x ha hb hc hd
    simp only [ha, hb, Pi.add_apply, hc, hd]
    exact congrFun (centered_add (h L).integrable (h M).integrable) x
  map_smul' := by
    intro c L
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (h (c • L)).centered_memLp,
      Lp.coeFn_smul c (MemLp.toLp _ (h L).centered_memLp),
      MemLp.coeFn_toLp (h L).centered_memLp] with x ha hb hc
    simp only [RingHom.id_apply, ha, hb, Pi.smul_apply, hc]
    exact congrFun (centered_const_mul c (h L).integrable) x

/-- A continuous linear map sending a form to its centered L² class. -/
noncomputable def centeredToL2 (h : ∀ L : StrongDual ℝ E, VarianceExists L μ) :
    StrongDual ℝ E →L[ℝ] Lp ℝ 2 μ where
  toLinearMap := centeredToL2ₗ h
  cont := continuous_of_ae_eq (centeredToL2ₗ h) (fun x L ↦ centered L μ (h L).integrable x)
    (fun x ↦ (show Continuous fun L : StrongDual ℝ E ↦ L x by fun_prop).sub (continuous_mean h))
    (fun L ↦ MemLp.coeFn_toLp (h L).centered_memLp)

end Centered

end StrongDual

namespace ProbabilityTheory

variable [NormedSpace ℝ E]

theorem _root_.MeasureTheory.MemLp.varianceExists_dual [IsFiniteMeasure μ] (h : MemLp id 2 μ)
    (L : StrongDual ℝ E) : VarianceExists L μ :=
  .of_memLp (h.continuousLinearMap_comp L)

/-- The uncentered second moment form on the continuous dual. -/
noncomputable def uncenteredCovarianceBilinDual (μ : Measure E)
    (h : ∀ L : StrongDual ℝ E, MemLp L 2 μ) :
    StrongDual ℝ E →L[ℝ] StrongDual ℝ E →L[ℝ] ℝ :=
  ContinuousLinearMap.bilinearComp (isBoundedBilinearMap_inner (𝕜 := ℝ)).toContinuousLinearMap
    (StrongDual.toLp μ 2 h) (StrongDual.toLp μ 2 h)

lemma uncenteredCovarianceBilinDual_apply (h : ∀ L : StrongDual ℝ E, MemLp L 2 μ)
    (L₁ L₂ : StrongDual ℝ E) : uncenteredCovarianceBilinDual μ h L₁ L₂ =
      integral μ (fun x ↦ L₁ x * L₂ x) ((h L₁).integrable_mul (h L₂)).bochnerIntegralExists := by
  let f := MemLp.toLp _ (h L₁)
  let g := MemLp.toLp _ (h L₂)
  change ⟪f, g⟫ = _
  apply Eq.symm
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  refine (L2.hasBochnerIntegral_inner f g).congr ?_
  filter_upwards [MemLp.coeFn_toLp (h L₁), MemLp.coeFn_toLp (h L₂)] with x hx hy
  simp only [f, g, hx, hy, RCLike.inner_apply, conj_trivial, mul_comm]

@[simp]
lemma uncenteredCovarianceBilinDual_zero :
    uncenteredCovarianceBilinDual (0 : Measure E) (fun _ ↦ by simp) = 0 := by
  ext L M
  simp [uncenteredCovarianceBilinDual_apply]

lemma norm_uncenteredCovarianceBilinDual_le (h : MemLp id 2 μ) (L₁ L₂ : StrongDual ℝ E) :
    ‖uncenteredCovarianceBilinDual μ (fun L ↦ h.continuousLinearMap_comp L) L₁ L₂‖ ≤
      ‖L₁‖ * ‖L₂‖ * integral μ (fun x ↦ ‖x‖ ^ 2)
        (h.integrable_norm_pow (by simp)).bochnerIntegralExists := by
  have hi : Integrable (fun x ↦ ‖x‖ ^ 2) μ := h.integrable_norm_pow (by simp)
  rw [uncenteredCovarianceBilinDual_apply, ← integral_const_mul _ _ hi.bochnerIntegralExists]
  refine norm_integral_le_of_norm_le (hi.const_mul _) ?_
    ((h.continuousLinearMap_comp L₁).integrable_mul
      (h.continuousLinearMap_comp L₂)).bochnerIntegralExists
  exact .of_forall fun x ↦ by
    change ‖L₁ x * L₂ x‖ ≤ _
    rw [norm_mul, sq, mul_mul_mul_comm ‖L₁‖]
    gcongr
    · exact L₁.le_opNorm x
    · exact L₂.le_opNorm x

lemma _root_.MeasureTheory.memLp_id_of_self_sub_integral {p : ℝ≥0∞}
    (hi : BochnerIntegralExists id μ) (h_Lp : MemLp (fun x ↦ x - integral μ id hi) p μ) :
    MemLp id p μ := by
  have : (id : E → E) = fun x ↦ x - integral μ id hi + integral μ id hi := by ext; simp
  rw [this]
  apply h_Lp.add
  set c := integral μ id hi
  /- We need to check that the constant `c` is in `L^p`, even if `μ` is infinite.
  The constant `c` is controlled by `2 ‖x - c‖` close to `0` (say when `‖x‖ ≤ ‖c‖ / 2`)
  and by a multiple of `‖x‖ ^ (1/p)` away from `0`. Those two functions
  are in `L^p` by assumptions, so the constant `c` also is. -/
  by_cases hx : c = 0
  · simp [hx]
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [aestronglyMeasurable_const]
  rcases eq_or_ne p ∞ with rfl | hptop
  · exact memLp_top_const c
  apply (integrable_norm_rpow_iff (by fun_prop) hp0 hptop).1
  have I : Integrable (fun (x : E) ↦ ‖x‖) μ := hi.integrable.norm
  have := (h_Lp.integrable_norm_rpow hp0 hptop).const_mul (2 ^ p.toReal)
  apply (((I.const_mul (2 * ‖c‖ ^ (p.toReal - 1))).add this)).mono' (by fun_prop)
  filter_upwards [] with y
  lift p to ℝ≥0 using hptop
  simp only [ENNReal.coe_toReal, Real.norm_eq_abs, Pi.add_apply]
  rw [abs_of_nonneg (by positivity)]
  rcases le_total ‖y‖ (‖c‖ / 2)
  · have : ‖c‖ ≤ ‖y‖ + ‖y - c‖ := Eq.trans_le (by abel_nf) (norm_sub_le y (y - c))
    calc ‖c‖ ^ (p : ℝ)
    _ ≤ (2 * ‖y - c‖) ^ (p : ℝ) := by
      gcongr
      linarith
    _ = 0 + 2 ^ (p : ℝ) * ‖y - c‖ ^ (p : ℝ) := by
      rw [Real.mul_rpow (by simp) (by positivity)]
      ring
    _ ≤ 2 * ‖c‖ ^ (p - 1 : ℝ) * ‖y‖ + 2 ^ (p : ℝ) * ‖y - c‖ ^ (p : ℝ) := by
      gcongr
      positivity
  · calc ‖c‖ ^ (p : ℝ)
    _ = ‖c‖ ^ ((p - 1) + 1 : ℝ) := by abel_nf
    _ = ‖c‖ ^ (p - 1 : ℝ) * ‖c‖ := by rw [Real.rpow_add (by positivity), Real.rpow_one]
    _ ≤ ‖c‖ ^ (p - 1 : ℝ) * (2 * ‖y‖) := by gcongr; linarith
    _ = 2 * ‖c‖ ^ (p - 1 : ℝ) * ‖y‖ + 0 := by ring
    _ ≤ 2 * ‖c‖ ^ (p - 1 : ℝ) * ‖y‖ + 2 ^ (p : ℝ) * ‖y - c‖ ^ (p : ℝ) := by gcongr; positivity

/-- The continuous covariance form on the dual. Its diagonal consists of the variances. -/
noncomputable def covarianceBilinDual (μ : Measure E)
    (h : ∀ L : StrongDual ℝ E, VarianceExists L μ) :
    StrongDual ℝ E →L[ℝ] StrongDual ℝ E →L[ℝ] ℝ :=
  ContinuousLinearMap.bilinearComp (isBoundedBilinearMap_inner (𝕜 := ℝ)).toContinuousLinearMap
    (StrongDual.centeredToL2 h) (StrongDual.centeredToL2 h)

variable (h : ∀ L : StrongDual ℝ E, VarianceExists L μ)

lemma covarianceBilinDual_eq_covariance (L₁ L₂ : StrongDual ℝ E) :
    covarianceBilinDual μ h L₁ L₂ = covariance L₁ L₂ μ ((h L₁).covariance (h L₂)) := by
  let f := MemLp.toLp _ (h L₁).centered_memLp
  let g := MemLp.toLp _ (h L₂).centered_memLp
  change ⟪f, g⟫ = _
  unfold covariance
  apply Eq.symm
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  refine (L2.hasBochnerIntegral_inner f g).congr ?_
  filter_upwards [MemLp.coeFn_toLp (h L₁).centered_memLp,
    MemLp.coeFn_toLp (h L₂).centered_memLp] with x hx hy
  simp only [f, g, hx, hy, Pi.mul_apply, RCLike.inner_apply, conj_trivial, mul_comm]

lemma covarianceBilinDual_apply (L₁ L₂ : StrongDual ℝ E) :
    covarianceBilinDual μ h L₁ L₂ =
      integral μ (fun x ↦ (L₁ x - integral μ L₁ (h L₁).integrable.bochnerIntegralExists) *
        (L₂ x - integral μ L₂ (h L₂).integrable.bochnerIntegralExists))
        ((h L₁).covariance (h L₂)).integrable_mul.bochnerIntegralExists :=
  covarianceBilinDual_eq_covariance h L₁ L₂

theorem centered_dual (hi : BochnerIntegralExists id μ) (L : StrongDual ℝ E)
    (hL : Integrable L μ) :
    centered L μ hL = fun x ↦ L (x - integral μ id hi) := by
  funext x
  rw [centered, map_sub, ← L.integral_comp_comm hi]
  rfl

lemma covarianceBilinDual_apply' (hi : BochnerIntegralExists id μ) (L₁ L₂ : StrongDual ℝ E) :
    covarianceBilinDual μ h L₁ L₂ = integral μ
      (fun x ↦ L₁ (x - integral μ id hi) * L₂ (x - integral μ id hi))
      (by
        simpa only [centered_dual hi, Pi.mul_def] using
          ((h L₁).covariance (h L₂)).integrable_mul.bochnerIntegralExists) := by
  rw [covarianceBilinDual_eq_covariance, covariance]
  simp only [centered_dual hi, Pi.mul_def]

lemma covarianceBilinDual_self_eq_variance (L : StrongDual ℝ E) :
    covarianceBilinDual μ h L L = variance L μ (h L) := by
  rw [covarianceBilinDual_eq_covariance, covariance_self (h L)]

@[simp]
lemma covarianceBilinDual_zero :
    covarianceBilinDual (0 : Measure E) (fun _ ↦ .zero_measure) = 0 := by
  ext L M
  simp [covarianceBilinDual_eq_covariance]

lemma covarianceBilinDual_comm (L₁ L₂ : StrongDual ℝ E) :
    covarianceBilinDual μ h L₁ L₂ = covarianceBilinDual μ h L₂ L₁ := by
  rw [covarianceBilinDual_eq_covariance, covarianceBilinDual_eq_covariance,
    covariance_comm _ _ ((h L₁).covariance (h L₂))]

@[simp]
lemma covarianceBilinDual_self_nonneg (L : StrongDual ℝ E) : 0 ≤ covarianceBilinDual μ h L L :=
  (covarianceBilinDual_self_eq_variance h L).symm ▸ variance_nonneg _ _ (h L)

lemma isPosSemidef_covarianceBilinDual : (covarianceBilinDual μ h).toBilinForm.IsPosSemidef where
  eq := covarianceBilinDual_comm h
  nonneg := covarianceBilinDual_self_nonneg h

end ProbabilityTheory
