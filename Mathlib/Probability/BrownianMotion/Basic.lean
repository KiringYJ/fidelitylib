/-
Copyright (c) 2025 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/
module

public import Mathlib.Probability.BrownianMotion.GaussianProjectiveFamily
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic

import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.Process.HasIndepIncrements.IsGaussianProcess

/-!
# Brownian motion

In this file we define two predicates over stochastic processes `X : ℝ≥0 → Ω → ℝ` given
a probability measure `P : Measure Ω`. `IsPreBrownianReal X P` means that
`X` is a pre-Brownian motion. It means that it has the law of the Brownian motion, namely that
its finite dimensional distributions are given by `projectiveFamily`. Then
`IsBrownianReal X P` means that `X` is a Brownian motion, which means that it is a pre-Brownian
motion with almost surely continuous paths.

We prove that a centered Gaussian process `X` with covariances given by `cov[X s, X t; P] = min s t`
is a pre-Brownian motion and provide basic invariance properties. We also prove the
weak Markov property: if `B` is a pre-Brownian motion and `t₀ : ℝ≥0`, then the process
`t ↦ B (t + t₀) - B t₀` is a pre-Brownian motion independent from `(B t | t ≤ t₀)`.

## Main definitions

* `IsPreBrownianReal X P`: A stochastic process is called pre-Brownian if its finite-dimensional
  laws are those of the Brownian motion, see `projectiveFamily`.
* `IsBrownianReal X P`: A stochastic process is called Brownian if its finite-dimensional laws
  are those of the Brownian motion, see `IsPreBrownianReal`,
  and if it has almost-surely continuous paths.

## Main statements

* `IsGaussianProcess.isPreBrownianReal_of_covariance`: A centered Gaussian process with the right
  covariance is a pre-Brownian motion.
* `HasIndepIncrements.isPreBrownianReal_of_hasLaw`: A stochastic process `X` with independent
  increments and such that for all `t`, `X t` has law `gaussianReal 0 t` is a pre-Brownian motion.
* `IsPreBrownianReal.indepFun_shift`: The weak Markov property: If `B` is a pre-Brownian motion,
  then `B (t₀ + t) - B t₀` is a pre-Brownian motion which is independent from `(B t, t ≤ t₀)`.

## Tags

pre-Brownian motion, Brownian motion, Markov property

-/

public section

open MeasureTheory ProbabilityTheory.BrownianReal
open scoped ENNReal NNReal Topology RealInnerProductSpace

variable {Ω : Type*} {mΩ : SigmaAlgebra Ω} {B X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

namespace ProbabilityTheory

section IsPreBrownianReal

/-! ### Pre-Brownian motion -/

/-- A stochastic process is called **pre-Brownian** if its finite-dimensional laws are those
of the Brownian motion, see `projectiveFamily`.

Note: we name the constructor `mk'` so as to define later `IsPreBrownianReal.mk`, which to
pre-Brownian motion will associate a continuous modification,
in a way similar to `AEMeasurable.mk`. -/
structure IsPreBrownianReal (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω := by volume_tac) : Prop where
  mk' ::
  hasLaw : ∀ I : Finset ℝ≥0, HasLaw (fun ω ↦ I.restrict (X · ω)) (projectiveFamily I) P

/-- A modification of a pre-Brownian process is pre-Brownian. -/
lemma IsPreBrownianReal.congr {C : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (h : ∀ t, B t =ᵐ[P] C t) :
    IsPreBrownianReal C P where
  hasLaw I := by
    refine (hB.hasLaw I).congr ?_
    have : ∀ᵐ ω ∂P, ∀ i : I, B i ω = C i ω := ae_all_iff.2 fun _ ↦ h _
    filter_upwards [this] with ω hω using funext fun i ↦ (hω i).symm

lemma IsPreBrownianReal.isGaussianProcess (hB : IsPreBrownianReal B P) : IsGaussianProcess B P where
  hasGaussianLaw I := (hB.hasLaw I).hasGaussianLaw

lemma IsPreBrownianReal.aemeasurable (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
    AEMeasurable (B t) P :=
  HasGaussianLaw.aemeasurable (hB.isGaussianProcess.hasGaussianLaw_eval t)

lemma IsPreBrownianReal.hasLaw_eval (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
    HasLaw (B t) (gaussianReal 0 t) P :=
  (measurePreserving_eval_projectiveFamily ⟨t, by simp⟩).hasLaw.comp (hB.hasLaw {t})

lemma IsPreBrownianReal.eval_zero_ae_eq_zero (hB : IsPreBrownianReal B P) :
    ∀ᵐ ω ∂P, B 0 ω = 0 := by
  have := hB.hasLaw_eval 0
  rw [gaussianReal_zero_var] at this
  exact this.ae_eq_of_dirac

lemma IsPreBrownianReal.hasLaw_sub (hB : IsPreBrownianReal B P) (s t : ℝ≥0) :
    HasLaw (B s - B t) (gaussianReal 0 (nndist s.1 t.1)) P :=
  (measurePreserving_eval_sub_eval_projectiveFamily
    {s, t} ⟨s, by simp⟩ ⟨t, by simp⟩).hasLaw.comp (hB.hasLaw _)

lemma IsPreBrownianReal.integrable_eval (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
    Integrable (B t) P := (hB.hasLaw_eval t).integrable integrable_id_gaussianReal

lemma IsPreBrownianReal.integral_eval (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
    integral P (B t) (hB.integrable_eval t).bochnerIntegralExists = 0 := by
  rw [(hB.hasLaw_eval t).integral_eq integrable_id_gaussianReal.bochnerIntegralExists,
    integral_id_gaussianReal]

lemma IsPreBrownianReal.varianceExists_eval (hB : IsPreBrownianReal B P) (t : ℝ≥0) :
    VarianceExists (B t) P := (hB.hasLaw_eval t).varianceExists varianceExists_id_gaussianReal

lemma IsPreBrownianReal.covarianceExists_eval (hB : IsPreBrownianReal B P) (s t : ℝ≥0) :
    CovarianceExists (B s) (B t) P :=
  (hB.varianceExists_eval s).covariance (hB.varianceExists_eval t)

lemma IsPreBrownianReal.covariance_eval (hB : IsPreBrownianReal B P) (s t : ℝ≥0) :
    covariance (B s) (B t) P (hB.covarianceExists_eval s t) = min s t := by
  let i : ({s, t} : Finset ℝ≥0) := ⟨s, by simp⟩
  let j : ({s, t} : Finset ℝ≥0) := ⟨t, by simp⟩
  exact ((hB.hasLaw {s, t}).covariance_fun_comp (f := fun x ↦ x i) (g := fun x ↦ x j)
    ((varianceExists_eval_projectiveFamily i).covariance
      (varianceExists_eval_projectiveFamily j))).trans (covariance_eval_projectiveFamily _ i j)

lemma IsPreBrownianReal.covariance_fun_eval (hB : IsPreBrownianReal B P) (s t : ℝ≥0) :
    covariance (fun ω ↦ B s ω) (fun ω ↦ B t ω) P (hB.covarianceExists_eval s t) = min s t :=
  hB.covariance_eval s t

/-- A centered Gaussian process with the right covariance is a pre-Brownian motion. -/
theorem IsGaussianProcess.isPreBrownianReal_of_covariance (h1 : IsGaussianProcess X P)
    (h2 : ∀ t, integral P (X t) (h1.hasGaussianLaw_eval t).integrable.bochnerIntegralExists = 0)
    (h3 : ∀ s t, s ≤ t → covariance (X s) (X t) P
      ((h1.hasGaussianLaw_eval s).varianceExists.covariance
        (h1.hasGaussianLaw_eval t).varianceExists) = s) :
    IsPreBrownianReal X P where
  hasLaw I := by
    refine ⟨.of_eval fun _ ↦ h1.aemeasurable _, ?_⟩
    apply (MeasurableEquiv.toLp 2 (_ → ℝ)).map_measurableEquiv_injective
    have hfun : ⇑(MeasurableEquiv.toLp 2 (I → ℝ)) =
        ⇑(PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℝ)).symm := by
      rw [MeasurableEquiv.coe_toLp, PiLp.coe_symm_continuousLinearEquiv]
    have hmap (ν : Measure (I → ℝ)) :
        ν.map ⇑(MeasurableEquiv.toLp 2 (I → ℝ)) =
          ν.map ⇑(PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℝ)).symm := by
      simpa using Measure.map_congr (ae_of_all ν fun x ↦ congrFun hfun x)
        (MeasurableEquiv.toLp 2 (I → ℝ)).measurable.aemeasurable
    let U := fun ω ↦ I.restrict (X · ω)
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I ↦ ℝ)).symm
    have hU : HasGaussianLaw U P := h1.hasGaussianLaw I
    calc
      _ = (P.map U hU.aemeasurable).map e := hmap _
      _ = (projectiveFamily I).map e := by
        have := hU.isGaussian_map
        have hzero : HasBochnerIntegral U 0 P := by
          have hi := hasBochnerIntegral_integral hU.integrable.bochnerIntegralExists
          apply (integral_eq_iff_hasBochnerIntegral hU.integrable.bochnerIntegralExists).mp
          ext i
          exact (hi.continuousLinearMap (ContinuousLinearMap.proj (R := ℝ) i)).unique
            ((integral_eq_iff_hasBochnerIntegral _).mp (h2 i))
        apply IsGaussian.ext
        · have hh := hzero.map (φ := U) (g := id) hU.aemeasurable aestronglyMeasurable_id
          have hr := (integral_eq_iff_hasBochnerIntegral _).mp (integral_id_projectiveFamily I)
          have h₁ := (hh.continuousLinearMap e.toContinuousLinearMap).map
            (φ := e) (g := id) (by fun_prop) aestronglyMeasurable_id
          have h₂ := (hr.continuousLinearMap e.toContinuousLinearMap).map
            (φ := e) (g := id) (by fun_prop) aestronglyMeasurable_id
          exact h₁.integral_eq.trans h₂.integral_eq.symm
        · rw [← ContinuousLinearMap.toBilinForm_inj]
          refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun I ℝ).toBasis
            fun i j ↦ ?_
          rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
            covarianceBilin_map_apply_eq_cov, covarianceBilin_map_apply_eq_cov]
          have hji := (IsGaussian.hasGaussianLaw_id (μ := P.map U hU.aemeasurable)).eval
          have hc := covariance_map_fun (Z := U) hU.aemeasurable
            ((hji i).varianceExists.covariance (hji j).varianceExists)
          have hm : covariance (X i) (X j) P
              ((h1.hasGaussianLaw_eval i).varianceExists.covariance
                (h1.hasGaussianLaw_eval j).varianceExists) = min i.1 j.1 := by
            rcases le_total i.1 j.1 with hij | hji
            · rw [min_eq_left hij]
              exact h3 i j hij
            rw [min_eq_right hji]
            exact (covariance_comm _ _ ((h1.hasGaussianLaw_eval i).varianceExists.covariance
              (h1.hasGaussianLaw_eval j).varianceExists)).trans (h3 j i hji)
          have he (k : I) : (fun ω ↦ ⟪(EuclideanSpace.basisFun I ℝ).toBasis k, e ω⟫) =
              (fun ω ↦ ω k) := by ext; simp [e, PiLp.inner_apply]
          simp only [he]
          exact (hc.trans hm).trans (covariance_eval_projectiveFamily I i j).symm
      _ = _ := (hmap _).symm

/-- A pre-Brownian motion has independent increments. -/
lemma IsPreBrownianReal.hasIndepIncrements (hB : IsPreBrownianReal B P) :
    HasIndepIncrements B P := by
  have : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  refine fun n t ht ↦ hB.isGaussianProcess.hasGaussianLaw_increments.iIndepFun_of_covariance_eq_zero
    fun i j hij ↦ ?_
  rw [covariance_fun_sub_fun_sub]
  · simp_rw [hB.covariance_fun_eval]
    wlog h : i < j generalizing i j
    · simp_rw [← this j i hij.symm (by grind), min_comm]
      grind
    have h1 : i.succ ≤ j.succ := Fin.strictMono_succ h |>.le
    have h2 : i.castSucc ≤ j.succ := Fin.le_of_lt h1
    have h3 : i.castSucc ≤ j.castSucc := Fin.le_castSucc_iff.mpr h1
    rw [min_eq_left (ht h1), min_eq_left (ht h), min_eq_left (ht h2), min_eq_left (ht h3)]
    simp
  all_goals exact (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two

/-- A stochastic process `X` with independent increments and such that for all `t`, `X t`
has law `gaussianReal 0 t` is a pre-Brownian motion. -/
theorem HasIndepIncrements.isPreBrownianReal_of_hasLaw
    (law : ∀ t, HasLaw (X t) (gaussianReal 0 t) P) (incr : HasIndepIncrements X P) :
    IsPreBrownianReal X P := by
  have h0 : ∀ᵐ ω ∂P, X 0 ω = 0 := by
      apply HasLaw.ae_eq_of_dirac
      rw [← gaussianReal_zero_var]
      exact law 0
  refine IsGaussianProcess.isPreBrownianReal_of_covariance ?_ (fun t ↦ ?_) (fun s t hst ↦ ?_)
  · exact incr.isGaussianProcess (fun t ↦ (law t).hasGaussianLaw) h0
  · rw [(law t).integral_eq integrable_id_gaussianReal.bochnerIntegralExists,
      integral_id_gaussianReal]
  have h1 := incr.indepFun_eval_sub zero_le hst h0
  have := (law 0).isProbabilityMeasure
  have hs := (law s).varianceExists varianceExists_id_gaussianReal
  have ht := (law t).varianceExists varianceExists_id_gaussianReal
  have hu := ht.sub hs
  have he : X t =ᵐ[P] X t - X s + X s := .of_forall fun _ ↦ by simp
  refine (covariance_congr Filter.EventuallyEq.rfl he (hs.covariance ht)).trans ?_
  rw [covariance_add_right hs.memLp hu.memLp hs.memLp,
    h1.covariance_eq_zero (hs.covariance hu), covariance_self hs,
    (law s).variance_eq varianceExists_id_gaussianReal, variance_id_gaussianReal, zero_add]

lemma IsPreBrownianReal.neg (hB : IsPreBrownianReal B P) : IsPreBrownianReal (-B) P := by
  refine HasIndepIncrements.isPreBrownianReal_of_hasLaw (fun t ↦ ?_) (fun n t ht ↦ ?_)
  · simpa using gaussianReal_neg (hB.hasLaw_eval t)
  convert (hB.hasIndepIncrements n t ht).comp (fun _ x ↦ -x) (by fun_prop)
  simp
  grind

/-- If `B` is a pre-Brownian motion and `c > 0`, then
`t ↦ (√c)⁻¹ B (c t)` is a pre-Brownian motion. -/
lemma IsPreBrownianReal.smul (hB : IsPreBrownianReal B P) {c : ℝ≥0} (hc : c ≠ 0) :
    IsPreBrownianReal (fun t ω ↦ (√c)⁻¹ * B (c * t) ω) P := by
  refine IsGaussianProcess.isPreBrownianReal_of_covariance ?_ (fun t ↦ ?_) (fun s t hst ↦ ?_)
  · have this t ω : (√c)⁻¹ * B (c * t) ω = (√c)⁻¹ • ((B ∘ (c * ·)) t ω) := rfl
    simp_rw [this]
    exact (hB.isGaussianProcess.comp_right _).smul _
  · rw [integral_const_mul _ _ (hB.integrable_eval _).bochnerIntegralExists,
      hB.integral_eval, mul_zero]
  · have hc' := hB.covarianceExists_eval (c * s) (c * t)
    rw [covariance_const_mul_left _ (hc'.symm.const_mul_left _).symm,
      covariance_const_mul_right _ hc', hB.covariance_eval, min_eq_left]
    · simp [field, mul_comm]
    · exact mul_le_mul_right hst c

/-- **Weak Markov property**: If `B` is a pre-Brownian motion, then
`t ↦ B (t₀ + t) - B t₀` is a pre-Brownian motion which is independent from `(B t, t ≤ t₀)`.
This is the proof that it is pre-Brownian,
see `IsPreBrownianReal.indepFun_shift` for independence. -/
lemma IsPreBrownianReal.shift (hB : IsPreBrownianReal B P) (t₀ : ℝ≥0) :
    IsPreBrownianReal (fun t ω ↦ B (t₀ + t) ω - B t₀ ω) P := by
  refine (hB.isGaussianProcess.shift t₀).isPreBrownianReal_of_covariance
    (fun t ↦ ?_) (fun s t hst ↦ ?_)
  · have hu := (integral_eq_iff_hasBochnerIntegral _).mp (hB.integral_eval (t₀ + t))
    have hv := (integral_eq_iff_hasBochnerIntegral _).mp (hB.integral_eval t₀)
    exact (hu.sub hv).integral_eq.trans (sub_zero _)
  · have := hB.isGaussianProcess.isProbabilityMeasure
    rw [covariance_fun_sub_fun_sub (hB.varianceExists_eval _).memLp
      (hB.varianceExists_eval _).memLp (hB.varianceExists_eval _).memLp
      (hB.varianceExists_eval _).memLp, hB.covariance_eval, hB.covariance_eval,
      hB.covariance_eval, hB.covariance_eval, ← add_min, min_eq_left hst,
      min_eq_right, min_eq_left, min_self]
    all_goals simp

/-- **Weak Markov property**: If `B` is a pre-Brownian motion, then
`B (t₀ + t) - B t₀` is a pre-Brownian motion which is independent from `(B t, t ≤ t₀)`.
This is the proof of independence, see `IsPreBrownianReal.shift` for the proof
that it is pre-Brownian. -/
lemma IsPreBrownianReal.indepFun_shift (hB : IsPreBrownianReal B P) (t₀ : ℝ≥0) :
    IndepFun (fun ω t ↦ B (t₀ + t) ω - B t₀ ω) (fun ω (t : Set.Iic t₀) ↦ B t ω) P := by
  have mX t := hB.aemeasurable t
  apply IsGaussianProcess.indepFun_of_covariance_eq_zero
  case hXY =>
    apply hB.isGaussianProcess.of_isGaussianProcess
    rintro (t | ⟨t, ht⟩)
    · exact ⟨{t₀, t₀ + t},
        { toFun x := x ⟨t₀ + t, by simp⟩ - x ⟨t₀, by simp⟩
          map_add' x y := by simp; abel
          map_smul' c x := by simp; ring }, by simp⟩
    · exact ⟨{t},
        { toFun x := x ⟨t, by simp⟩
          map_add' x y := by simp
          map_smul' c x := by simp }, by simp⟩
  any_goals fun_prop
  · rintro s ⟨t, ht : t ≤ t₀⟩
    have := hB.isGaussianProcess.isProbabilityMeasure
    rw [covariance_fun_sub_left, hB.covariance_eval, hB.covariance_eval, min_eq_right, min_eq_right,
      sub_self]
    · grind
    · simp [ht, le_add_right]
    all_goals exact (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two

/-- If `B` is a pre-Brownian motion, then `t ↦ t * B (1 / t)` for positive `t`, with value zero
at time zero, is a pre-Brownian motion. -/
lemma IsPreBrownianReal.inv (hB : IsPreBrownianReal B P) :
    IsPreBrownianReal (fun t ω ↦ if ht : t ≠ 0 then t * B (1 / t) ω else 0) P := by
  refine IsGaussianProcess.isPreBrownianReal_of_covariance ?_ (fun t ↦ ?_) (fun s t hst ↦ ?_)
  · apply hB.isGaussianProcess.of_isGaussianProcess
    intro t
    by_cases ht : t ≠ 0
    · let u : ℝ≥0 := 1 / t
      exact ⟨{u},
        { toFun x := t * x ⟨u, by simp⟩
          map_add' x y := by simp [mul_add]
          map_smul' c x := by simp [mul_left_comm] },
        fun ω ↦ by simp [ht, u, Finset.restrict_def]⟩
    · exact ⟨∅, 0, fun ω ↦ by simp [ht]⟩
  · by_cases ht : t ≠ 0
    · simp only [dite_eq_left ht]
      rw [integral_const_mul _ _ (hB.integrable_eval _).bochnerIntegralExists,
        hB.integral_eval, mul_zero]
    · simp [ht]
  · have := hB.isGaussianProcess.isProbabilityMeasure
    obtain rfl | hs := eq_or_ne s 0
    · by_cases ht : t ≠ 0
      · have hi := (hB.integrable_eval (1 / t)).const_mul (t : ℝ)
        simp only [dite_eq_left ht, ne_eq, not_true_eq_false, dite_false, NNReal.coe_zero]
        exact covariance_zero_left hi
      · simp [ht]
    have ht := ((pos_of_ne_zero hs).trans_le hst).ne'
    simp only [dite_eq_left hs, dite_eq_left ht]
    have hc := hB.covarianceExists_eval (1 / s) (1 / t)
    rw [covariance_const_mul_left _ (hc.symm.const_mul_left _).symm,
      covariance_const_mul_right _ hc, hB.covariance_eval, min_eq_right]
    · norm_cast
      field_simp
    exact one_div_le_one_div_of_le (pos_of_ne_zero hs) hst

end IsPreBrownianReal

section IsBrownianReal

/-! ### Brownian motion -/

variable {B X : ℝ≥0 → Ω → ℝ}

/-- A stochastic process is called **Brownian** if its finite-dimensional laws are those
of the Brownian motion, see `IsPreBrownianReal`, and if it has almost-surely continuous paths. -/
structure IsBrownianReal (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω := by volume_tac) : Prop
    extends IsPreBrownianReal X P where
  cont : ∀ᵐ ω ∂P, Continuous (X · ω)

lemma IsBrownianReal.neg (hB : IsBrownianReal B P) :
    IsBrownianReal (-B) P where
  toIsPreBrownianReal := hB.toIsPreBrownianReal.neg
  cont := hB.cont.mono (fun _ _ ↦ by simpa [← Pi.neg_def, continuous_neg_iff])

/-- If `B` is a Brownian motion and `c > 0`, then `t ↦ (√c)⁻¹ B (c t)` is a Brownian motion. -/
lemma IsBrownianReal.smul (hB : IsBrownianReal B P) {c : ℝ≥0} (hc : c ≠ 0) :
    IsBrownianReal (fun t ω ↦ (√c)⁻¹ * B (c * t) ω) P where
  toIsPreBrownianReal := hB.toIsPreBrownianReal.smul hc
  cont := by
    filter_upwards [hB.cont] with ω h
    fun_prop

lemma IsBrownianReal.shift (hB : IsBrownianReal B P) (t₀ : ℝ≥0) :
    IsBrownianReal (fun t ω ↦ B (t₀ + t) ω - B t₀ ω) P where
  toIsPreBrownianReal := hB.toIsPreBrownianReal.shift t₀
  cont := by
    filter_upwards [hB.cont] with ω h
    fun_prop

lemma IsBrownianReal.tendsto_nhds_zero (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, Filter.Tendsto (B · ω) (𝓝 0) (𝓝 0) := by
  filter_upwards [hB.cont, hB.eval_zero_ae_eq_zero] with ω h1 h2
  convert h1.tendsto 0
  exact h2.symm

end IsBrownianReal

end ProbabilityTheory
