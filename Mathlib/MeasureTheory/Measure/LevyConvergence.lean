/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.IntegralCharFun
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.TightNormed

/-!
# Lévy's convergence theorem

This file contains developments related to Lévy's convergence theorem, which links convergence of
characteristic functions and convergence in distribution in finite dimensional inner product spaces.

## Main statements

* `isTightMeasureSet_of_tendsto_charFun`: if the characteristic functions of a sequence of measures
  `μ : ℕ → Measure E` on a finite dimensional inner product space converge pointwise
  to a function which is continuous at 0, then `{μ n | n}` is tight.
* `ProbabilityMeasure.tendsto_iff_tendsto_charFun`: the weak convergence of probability measures is
  equivalent to the pointwise convergence of their characteristic functions.

-/

public section

open Filter BoundedContinuousFunction Real RCLike
open scoped Topology RealInnerProductSpace ENNReal

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [SigmaAlgebra E] [BorelSpace E]

/-- If the characteristic functions of a sequence of measures `μ : ℕ → Measure E` converge pointwise
to a function which is continuous at 0, then `{μ n | n}` is tight. -/
lemma isTightMeasureSet_of_tendsto_charFun {μ : ℕ → Measure E} [∀ i, IsProbabilityMeasure (μ i)]
    {f : E → ℂ} (hf : ContinuousAt f 0)
    (h : ∀ t, Tendsto (fun n ↦ charFun (μ n) t) atTop (𝓝 (f t))) :
    IsTightMeasureSet (Set.range μ) := by
  -- it suffices to show that a limsup tends to 0
  refine isTightMeasureSet_range_of_tendsto_limsup_measureReal_inner_of_norm_eq_one ℝ
    (fun z hz ↦ ?_) 1 (.of_forall fun _ ↦ by simp)
  have hf_meas : Measurable f := by
    refine measurable_of_tendsto_metrizable (f := fun n t ↦ charFun (μ n) t) (by fun_prop) ?_
    rwa [tendsto_pi_nhds]
  let G (n : ℕ) (t : ℝ) := 1 - charFun (μ n) (t • z)
  let g (t : ℝ) := 1 - f (t • z)
  have hg_lim (t : ℝ) : Tendsto (fun n ↦ G n t) atTop (𝓝 (g t)) :=
    tendsto_const_nhds.sub (h _)
  have hG (n : ℕ) (a b : ℝ) : IntervalIntegralExists (G n) volume a b :=
    (intervalIntegrable_one_sub_charFun_smul z a b).intervalIntegralExists
  have hg (a b : ℝ) : IntervalIntegralExists g volume a b := by
    apply IntervalIntegrable.intervalIntegralExists
    refine IntervalIntegrable.mono_fun' (g := fun _ ↦ 2) (by simp)
      (Measurable.aestronglyMeasurable (by unfold g; fun_prop)) (.of_forall fun t ↦ ?_)
    exact le_of_tendsto (hg_lim t).norm (.of_forall fun _ ↦ norm_one_sub_charFun_le_two)
  have h_le_4 n r (hr : 0 < r) :
      2⁻¹ * r * ‖intervalIntegral (G n) (-2 * r⁻¹) (2 * r⁻¹) volume (hG n _ _)‖ ≤ 4 := by
    refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const
      (fun _ _ ↦ norm_one_sub_charFun_le_two) (hG n _ _)) (by positivity)).trans ?_
    rw [neg_mul, sub_neg_eq_add, abs_of_nonneg (by positivity)]
    field_simp
    ring_nf
    exact le_rfl
  have h_le n r (hr : 0 < r) : (μ n).real {x | r < |⟪z, x⟫|} ≤
      2⁻¹ * r * ‖intervalIntegral (G n) (-2 * r⁻¹) (2 * r⁻¹) volume (hG n _ _)‖ :=
    measureReal_abs_inner_gt_le_integral_charFun hr
  have h_limsup_le r (hr : 0 < r) :
      limsup (fun n ↦ (μ n).real {x | r < |⟪z, x⟫|}) atTop
        ≤ 2⁻¹ * r * ‖intervalIntegral g (-2 * r⁻¹) (2 * r⁻¹) volume (hg _ _)‖ := by
    have hi : Tendsto (fun n ↦ intervalIntegral (G n) (-2 * r⁻¹) (2 * r⁻¹) volume (hG n _ _))
        atTop (𝓝 (intervalIntegral g (-2 * r⁻¹) (2 * r⁻¹) volume (hg _ _))) :=
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence (F := G)
        (fun _ ↦ 2) (.of_forall fun n ↦ hasIntervalIntegral_intervalIntegral (hG n _ _))
        (.of_forall fun _ ↦ .of_forall fun _ ↦ norm_one_sub_charFun_le_two)
        intervalIntegrable_const (.of_forall hg_lim) (hasIntervalIntegral_intervalIntegral (hg _ _))
    rw [← (hi.norm.const_mul (2⁻¹ * r)).limsup_eq]
    refine limsup_le_limsup (.of_forall fun n ↦ h_le n r hr) ?_ ?_
    · exact IsCoboundedUnder.of_frequently_ge <| .of_forall fun _ ↦ ENNReal.toReal_nonneg
    · refine ⟨4, ?_⟩
      simp only [eventually_map, eventually_atTop]
      exact ⟨0, fun n _ ↦ h_le_4 n r hr⟩
  let B (r : ℝ) : ℝ :=
    2⁻¹ * max r 1 *
      ‖intervalIntegral g (-2 * (max r 1)⁻¹) (2 * (max r 1)⁻¹) volume (hg _ _)‖
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := B) ?_ ?_ ?_
  rotate_left
  · filter_upwards [eventually_gt_atTop 0] with r hr
    refine le_limsup_of_le ?_ fun u hu ↦ ?_
    · refine ⟨4, ?_⟩
      simp only [eventually_map, eventually_atTop]
      exact ⟨0, fun n _ ↦ (h_le n r hr).trans (h_le_4 n r hr)⟩
    · exact ENNReal.toReal_nonneg.trans hu.exists.choose_spec
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    simpa only [B, max_eq_left hr, Real.norm_eq_abs] using h_limsup_le r (zero_lt_one.trans_le hr)
  -- We now show that the upper bound tends to 0.
  -- This will follow from the fact that `f` is continuous at `0`.
  -- `⊢ Tendsto (fun r ↦ 2⁻¹ * r * ‖∫ t in -2 * r⁻¹..2 * r⁻¹, 1 - f (t • z)‖) atTop (𝓝 0)`
  have hf_tendsto := hf.tendsto
  rw [Metric.tendsto_nhds_nhds] at hf_tendsto
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hf0 : f 0 = 1 := by symm; simpa using h 0
  simp only [gt_iff_lt, dist_eq_norm_sub', zero_sub, norm_neg, hf0] at hf_tendsto
  obtain ⟨δ, hδ, hδ_lt⟩ : ∃ δ, 0 < δ ∧ ∀ ⦃x : E⦄, ‖x‖ < δ → ‖1 - f x‖ < ε / 4 :=
    hf_tendsto (ε / 4) (by positivity)
  refine ⟨max 1 (4 * δ⁻¹), fun r hmax ↦ ?_⟩
  have hr₁ : 1 ≤ r := (le_max_left _ _).trans hmax
  have hrδ : 4 * δ⁻¹ ≤ r := (le_max_right _ _).trans hmax
  simp only [B, max_eq_left hr₁, neg_mul, dist_zero_right, norm_mul, norm_inv,
    Real.norm_ofNat, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hrδ
  have hr' : -(2 * r⁻¹) ≤ 2 * r⁻¹ := by rw [neg_le_self_iff]; positivity
  have h_le_Ioc x (hx : x ∈ Set.Ioc (-(2 * r⁻¹)) (2 * r⁻¹)) : ‖1 - f (x • z)‖ ≤ ε / 4 := by
    refine (hδ_lt ?_).le
    simp only [norm_smul, Real.norm_eq_abs, mul_one, hz]
    calc |x|
    _ ≤ 2 * r⁻¹ := by grind
    _ < δ := by
      rw [← lt_div_iff₀' (by positivity), inv_lt_comm₀ hr (by positivity)]
      refine lt_of_lt_of_le ?_ hrδ
      field_simp
      nlinarith [show 0 < δ ^ 3 by positivity]
  rw [abs_of_nonneg hr.le]
  calc 2⁻¹ * r * ‖intervalIntegral g (-(2 * r⁻¹)) (2 * r⁻¹) volume (hg _ _)‖
  _ ≤ 2⁻¹ * r * ∫ _ in -(2 * r⁻¹)..2 * r⁻¹, ε / 4 := by
    exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le hr'
      (.of_forall h_le_Ioc) intervalIntegrable_const (hg _ _)) (by positivity)
  _ = ε / 2 := by simp; field
  _ < ε := by simp [hε]

/-- Let `μ` be a tight sequence of probability measures and `μ₀` a probability measure.
If `A` is a star sub-algebra of bounded continuous scalar functions that separates points
and the integrals of elements of `A` with respect to `μ` converge to the integrals
with respect to `μ₀`, then `μ` converges weakly to `μ₀`. -/
lemma ProbabilityMeasure.tendsto_of_tight_of_separatesPoints (𝕜 : Type*) [RCLike 𝕜]
    {E : Type*} [SigmaAlgebra E] [TopologicalSpace E] [PolishSpace E] [BorelSpace E]
    {ι : Type*} {𝓕 : Filter ι}
    {μ : ι → ProbabilityMeasure E} (h_tight : IsTightMeasureSet {(μ n : Measure E) | n})
    {μ₀ : ProbabilityMeasure E}
    {A : StarSubalgebra 𝕜 (E →ᵇ 𝕜)} (hA : (A.map (toContinuousMapStarₐ 𝕜)).SeparatesPoints)
    (hμ : ∀ g ∈ A, Tendsto (fun n ↦ ∫ x, g x ∂(μ n)) 𝓕 (𝓝 (∫ x, g x ∂μ₀))) :
    Tendsto μ 𝓕 (𝓝 μ₀) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable E
  obtain rfl | _ := 𝓕.eq_or_neBot
  · simp
  refine (Filter.tendsto_iff_ultrafilter _ _ _).2 fun U hU ↦ ?_
  have h_compact : IsCompact (closure {μ n | n}) :=
    isCompact_closure_of_isTightMeasureSet (by simpa using h_tight)
  obtain ⟨μ', -, hμ' : Tendsto _ _ _⟩ := h_compact.ultrafilter_le_nhds (U.map μ)
    (.trans (by simp) (monotone_principal subset_closure))
  suffices (μ' : Measure E) = μ₀ by convert! hμ'; ext; rw [this]
  refine ext_of_forall_mem_subalgebra_integral_eq_of_pseudoEMetric_complete_countable hA
    fun g hg ↦ tendsto_nhds_unique ?_ ((hμ g hg).comp hU)
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto 𝕜] at hμ'
  exact hμ' g

variable {ι : Type*} {𝓕 : Filter ι} {μ₀ : ProbabilityMeasure E}

omit [FiniteDimensional ℝ E] in
lemma ProbabilityMeasure.tendsto_charPoly_of_tendsto_charFun {μ : ι → ProbabilityMeasure E}
    (h : ∀ t : E, Tendsto (fun n ↦ charFun (μ n) t) 𝓕 (𝓝 (charFun μ₀ t)))
    {g : E →ᵇ ℂ} (hg : g ∈ charPoly continuous_probChar (L := innerₗ E) continuous_inner) :
    Tendsto (fun n ↦ ∫ x, g x ∂(μ n)) 𝓕 (𝓝 (∫ x, g x ∂μ₀)) := by
  obtain ⟨w, hw⟩ := (mem_charPoly (he := continuous_probChar) (L := innerₗ E)
    (hL := continuous_inner) g).mp hg
  have h_eq (ρ : Measure E) [IsProbabilityMeasure ρ] :
      (∫ x, g x ∂ρ) = ∑ a ∈ w.coeff.support, w.coeff a * charFun ρ (a : E) := by
    apply (integral_eq_iff_hasBochnerIntegral _).mpr
    let φ (a : Multiplicative E) (v : E) := w.coeff a * Complex.exp (⟪v, (a : E)⟫ * Complex.I)
    have hs := HasBochnerIntegral.sum (s := w.coeff.support)
      (u := φ) (z := fun a ↦ w.coeff a * charFun ρ (a : E))
      (fun a _ ↦ (hasBochnerIntegral_charFun (μ := ρ) (a : E)).smul_of_comm (w.coeff a))
    refine hs.congr (.of_forall fun v ↦ ?_)
    rw [Finset.sum_apply, hw]
    simp [Finsupp.sum, probChar_apply]
  simp_rw [h_eq (μ _), h_eq μ₀]
  exact tendsto_finsetSum _ fun y _ ↦ (h y).const_mul _

variable {μ : ℕ → ProbabilityMeasure E}

/-- If the characteristic functions of a sequence of probability measures converge pointwise to
the characteristic function of a probability measure, then the measures converge weakly. -/
lemma ProbabilityMeasure.tendsto_of_tendsto_charFun
    (h : ∀ t : E, Tendsto (fun n ↦ charFun (μ n) t) atTop (𝓝 (charFun μ₀ t))) :
    Tendsto μ atTop (𝓝 μ₀) := by
  have h_tight : IsTightMeasureSet (𝓧 := E) {μ n | n} :=
    isTightMeasureSet_of_tendsto_charFun continuous_charFun.continuousAt h
  refine tendsto_of_tight_of_separatesPoints h_tight (𝕜 := ℂ)
    (A := charPoly continuous_probChar (L := innerₗ E) continuous_inner) ?_ ?_
  · refine separatesPoints_charPoly continuous_probChar probChar_ne_one _ ?_
    exact fun v hv ↦ DFunLike.ne_iff.mpr ⟨v, inner_self_ne_zero.mpr hv⟩
  · exact fun g ↦ tendsto_charPoly_of_tendsto_charFun h

/-- The **Lévy convergence theorem**: the weak convergence of probability measures is equivalent
to the pointwise convergence of their characteristic functions. -/
theorem ProbabilityMeasure.tendsto_iff_tendsto_charFun :
    Tendsto μ atTop (𝓝 μ₀) ↔
      ∀ t : E, Tendsto (fun n ↦ charFun (μ n) t) atTop (𝓝 (charFun μ₀ t)) := by
  refine ⟨fun h t ↦ ?_, tendsto_of_tendsto_charFun⟩
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ] at h
  simp_rw [charFun_eq_integral_innerProbChar]
  exact h (innerProbChar t)

variable {Ω' : Type*} {Ω : ℕ → Type*} {m : ∀ n, SigmaAlgebra (Ω n)}
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {m' : SigmaAlgebra Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
  {X : (n : ℕ) → Ω n → E} {X' : Ω' → E}

/-- If the characteristic functions of a sequence of pushforward measures converge pointwise to the
characteristic function of a pushforward measure, then the random variables converge in
distribution. -/
lemma TendstoInDistribution.of_tendsto_charFun
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hX' : AEMeasurable X' P')
    (h : ∀ t : E, Tendsto (fun n ↦ charFun ((P n).map (X n)) t) atTop
      (𝓝 (charFun (P'.map X') t))) :
    TendstoInDistribution X atTop X' P P' where
  forall_aemeasurable := hX
  aemeasurable_limit := hX'
  tendsto := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    simpa

/-- If a sequence of random variables converges in distribution to a random variable, then the
characteristic functions of the sequence of pushforward measures under the sequence of random
variables converge pointwise to the characteristic function of the pushforward measure under the
random variable. -/
lemma TendstoInDistribution.tendsto_charFun (h : TendstoInDistribution X atTop X' P P') (t : E) :
    Tendsto (fun n ↦ charFun ((P n).map (X n) (h.forall_aemeasurable n)) t) atTop
      (𝓝 (charFun (P'.map X' h.aemeasurable_limit) t)) := by
  simpa only [ProbabilityMeasure.coe_mk] using
      ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp h.tendsto t

/-- The convergence in distribution of random variables is equivalent to the pointwise convergence
of the characteristic functions of their pushforwards. -/
lemma tendstoInDistribution_iff_tendsto_charFun
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hX' : AEMeasurable X' P') :
    TendstoInDistribution X atTop X' P P' ↔
    (∀ t : E, Tendsto (fun n ↦ charFun ((P n).map (X n) (hX n)) t) atTop
      (𝓝 (charFun (P'.map X' hX') t))) where
  mp := TendstoInDistribution.tendsto_charFun
  mpr := TendstoInDistribution.of_tendsto_charFun hX hX'

end MeasureTheory
