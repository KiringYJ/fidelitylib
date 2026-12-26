/-
Copyright (c) 2025 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
module

public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
public import Mathlib.MeasureTheory.Integral.CircleAverage

/-!
# Representation of `log⁺` as a Circle Average

If `a` is any complex number, `circleAverage_log_norm_sub_const_eq_posLog` represents `log⁺ a` as
the circle average of `log ‖· - a‖` over the unit circle.
-/

public section

open Filter intervalIntegral MeasureTheory Metric Real

open scoped Interval

variable {a c : ℂ} {R : ℝ}

/-!
## Circle Integrability
-/

/--
If `a` is any complex number, the function `(log ‖· - a‖)` is circle integrable over every circle.
-/
@[fun_prop]
lemma circleIntegrable_log_norm_sub_const (r : ℝ) : CircleIntegrable (log ‖· - a‖) c r :=
  MeromorphicOn.circleIntegrable_log_norm (fun z hz ↦ by fun_prop)

/-!
## Computing `circleAverage (log ‖· - a‖) 0 1` in case where `‖a‖ < 1`.
-/

/--
If `a : ℂ` has norm smaller than one, then `circleAverage (log ‖· - a‖) 0 1` vanishes.
-/
@[simp]
theorem circleAverage_log_norm_sub_const₀ (h : ‖a‖ < 1) :
    circleAverage (log ‖· - a‖) 0 1 (circleIntegrable_log_norm_sub_const 1).circleAverageExists =
      0 := by
  let u (z : sphere (0 : ℂ) |(1 : ℝ)|) :=
    Checked.inv z.val (by
      simpa only [sub_zero] using isUnit_sub_center_of_mem_sphere (c := 0) (R := 1) isUnit_one z)
  have hh : InnerProductSpace.HarmonicOnNhd (fun x : ℂ ↦ log ‖1 - x * a‖)
      (closedBall 0 |(1 : ℝ)|) := by
    intro x hx
    have : ‖x * a‖ < 1 := by
      calc ‖x * a‖
      _ = ‖x‖ * ‖a‖ := by simp
      _ ≤ ‖a‖ := mul_le_of_le_one_left (norm_nonneg _) (by aesop)
      _ < 1 := h
    apply AnalyticAt.harmonicAt_log_norm (by fun_prop)
    rw [sub_ne_zero]
    by_contra! hCon
    rwa [← hCon, CStarRing.norm_of_mem_unitary (unitary ℂ).one_mem, lt_self_iff_false] at this
  have he : (fun z : sphere (0 : ℂ) |(1 : ℝ)| ↦ log ‖z.val - a‖) =
      fun z ↦ log ‖1 - u z * a‖ := by
    funext z
    congr 1
    have hz : ‖z.val‖ = 1 := by simpa only [abs_one, mem_sphere_iff_norm, sub_zero] using z.2
    have hu : IsUnit z.val := (norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)).isUnit
    calc ‖z.val - a‖
    _ = ‖u z * (z.val - a)‖ := by simp [u, hz]
    _ = ‖1 - u z * a‖ := by simp [u, mul_sub, inv_mul_cancel₀]
  have hi := (circleIntegrable_log_norm_sub_const (a := a) (c := 0) 1).circleAverageExists
  have h0 : HasCircleAverage (fun x : ℂ ↦ log ‖1 - x * a‖) 0 0 1 := by
    simpa using hh.hasCircleAverage
  exact (hi.hasCircleAverage.restrict.unique (he.symm ▸ h0.zero_one_inv))

/-!
## Computing `circleAverage (log ‖· - a‖) 0 1` in case where `‖a‖ = 1`.
-/

-- Integral computation used in `circleAverage_log_norm_id_sub_const₁`
private lemma hasIntervalIntegral_log_four_sin_sq :
    HasIntervalIntegral (fun x ↦ log (4 * sin x ^ 2)) 0 volume 0 π := by
  have hsin := (intervalIntegral_eq_iff_hasIntervalIntegral _).mp integral_log_sin_zero_pi
  have hc : HasIntervalIntegral (fun _ ↦ log 4) (π * log 4) volume 0 π := by
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
      hasIntervalIntegral_intervalIntegral (hasIntervalIntegral_const (μ := volume)
        (a := 0) (b := π) (log 4)).intervalIntegralExists
  have h0 := hc.add (hsin.smul (2 : ℝ))
  have hz : π * log 4 + (2 : ℝ) • (-log 2 * π) = 0 := by
    rw [smul_eq_mul, show (4 : ℝ) = 2 * 2 by norm_num, log_mul two_ne_zero two_ne_zero]
    ring
  rw [hz] at h0
  refine h0.congr_ae (EventuallyEq.symm ?_)
  apply ae_restrict_le_codiscreteWithin measurableSet_uIoc
  apply codiscreteWithin_mono (Set.subset_univ _)
  have h₀ : sin ⁻¹' {0}ᶜ ∈ Filter.codiscrete ℝ := by
    apply analyticOnNhd_sin.preimage_zero_mem_codiscrete (x := π / 2)
    simp
  filter_upwards [h₀] with a ha
  have hs : sin a ≠ 0 := ha
  simp only [Pi.add_apply, smul_eq_mul, log_mul (by norm_num : (4 : ℝ) ≠ 0)
    (pow_ne_zero 2 hs), log_pow, Nat.cast_ofNat]

private lemma circleAverage_log_norm_sub_const₁_integral :
    HasIntervalIntegral (fun x ↦ log (4 * sin (x / 2) ^ 2) / 2) 0 volume 0 (2 * π) := by
  have h : HasIntervalIntegral (fun x ↦ log (4 * sin x ^ 2)) 0 volume (0 / 2) (2 * π / 2) := by
    rw [zero_div, mul_div_cancel_left₀]
    exact hasIntervalIntegral_log_four_sin_sq
  have hc := HasIntervalIntegral.comp_div (f := fun x ↦ log (4 * sin x ^ 2))
    (a := 0) (b := 2 * π) (c := 2) (by norm_num) h
  have he := hc.smul ((2 : ℝ)⁻¹)
  rw [smul_zero, smul_zero] at he
  exact he.congr_ae (.of_forall fun x ↦ by simp only [smul_eq_mul, div_eq_inv_mul₀])

/--
If `a : ℂ` has norm one, then the circle average `circleAverage (log ‖· - a‖) 0 1` vanishes.
-/
theorem circleAverage_log_norm_sub_const₁ (h : ‖a‖ = 1) :
    circleAverage (log ‖· - a‖) 0 1 (circleIntegrable_log_norm_sub_const 1).circleAverageExists =
      0 := by
  -- Observing that the problem is rotation invariant, we rotate by an angle of `ζ = - arg a` and
  -- reduce the problem to the case where `a = 1`. The integral can then be evaluated by a direct
  -- computation.
  have ha : IsUnit a := (norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)).isUnit
  obtain ⟨ζ, hζ⟩ : ∃ ζ, a⁻¹ = circleMap 0 1 ζ := by simp [Set.exists_range_iff.1, h]
  have h₁ : HasCircleAverage (fun z ↦ log ‖z - (1 : ℂ)‖) 0 0 1 := by
    unfold HasCircleAverage
    rw [smul_zero]
    refine circleAverage_log_norm_sub_const₁_integral.congr_ae (.of_forall fun x ↦ ?_)
    symm
    dsimp only
    rw [Complex.norm_def, log_sqrt (circleMap 0 1 x - 1).normSq_nonneg]
    congr
    calc Complex.normSq (circleMap 0 1 x - 1)
    _ = (cos x - 1) * (cos x - 1) + sin x * sin x := by
      simp [circleMap, Complex.normSq_apply]
    _ = sin x ^ 2 + cos x ^ 2 + 1 - 2 * cos x := by
      ring
    _ = 2 - 2 * cos x := by
      rw [sin_sq_add_cos_sq]
      norm_num
    _ = 2 - 2 * cos (2 * (x / 2)) := by
      rw [← mul_div_assoc₀]
      simp
    _ = 4 - 4 * cos (x / 2) ^ 2 := by
      rw [cos_two_mul]
      ring
    _ = 4 * sin (x / 2) ^ 2 := by
      nth_rw 1 [← mul_one 4, ← sin_sq_add_cos_sq (x / 2)]
      ring
  apply HasCircleAverage.circleAverage_eq
  unfold HasCircleAverage
  refine (h₁.shift ζ).congr_ae (.of_forall fun x ↦ ?_)
  have he : circleMap 0 1 (x + ζ) - 1 = circleMap 0 1 ζ * (circleMap 0 1 x - a) := by
    rw [mul_sub, ← hζ, inv_mul_cancel₀, hζ]
    simp [circleMap, add_mul, Complex.exp_add]
    ring
  dsimp only
  rw [he, norm_mul]
  simp

/-!
## Computing `circleAverage (log ‖· - a‖) 0 1` in case where `1 < ‖a‖`.
-/

/--
If `a : ℂ` has norm greater than one, then `circleAverage (log ‖· - a‖) 0 1` equals `log ‖a‖`.
-/
@[simp]
theorem circleAverage_log_norm_sub_const₂ (h : 1 < ‖a‖) :
    circleAverage (log ‖· - a‖) 0 1 (circleIntegrable_log_norm_sub_const 1).circleAverageExists =
      log ‖a‖ := by
  have hh : InnerProductSpace.HarmonicOnNhd (log ‖· - a‖) (closedBall 0 |(1 : ℝ)|) := by
    intro x hx
    apply AnalyticAt.harmonicAt_log_norm (by fun_prop)
    rw [sub_ne_zero]
    by_contra!
    simp_all only [abs_one, Metric.mem_closedBall, dist_zero_right]
    linarith
  simpa only [zero_sub, norm_neg] using hh.circleAverage_eq

/-!
## Presentation of `log⁺` in Terms of Circle Averages
-/

/--
The `circleAverage (log ‖· - a‖) 0 1` equals `log⁺ ‖a‖`.
-/
@[simp]
theorem circleAverage_log_norm_sub_const_eq_posLog :
    circleAverage (log ‖· - a‖) 0 1 (circleIntegrable_log_norm_sub_const 1).circleAverageExists =
      log⁺ ‖a‖ := by
  rcases lt_trichotomy 1 ‖a‖ with h | h | h
  · rw [circleAverage_log_norm_sub_const₂ h]
    apply (posLog_eq_log _).symm
    simp_all [le_of_lt h]
  · rw [eq_comm, circleAverage_log_norm_sub_const₁ h.symm, posLog_eq_zero_iff]
    simp_all
  · rw [eq_comm, circleAverage_log_norm_sub_const₀ h, posLog_eq_zero_iff]
    simp_all [le_of_lt h]

theorem hasCircleAverage_log_norm_add_const_eq_posLog (a : ℂ) :
    HasCircleAverage (log ‖· + a‖) (log⁺ ‖a‖) 0 1 := by
  have h := (circleIntegrable_log_norm_sub_const (c := 0) (a := -a) 1).circleAverageExists
    |>.hasCircleAverage
  rw [circleAverage_log_norm_sub_const_eq_posLog] at h
  simpa only [sub_neg_eq_add, norm_neg] using h

/--
The `circleAverage (log ‖· + a‖) 0 1` equals `log⁺ ‖a‖`.
-/
@[simp]
theorem circleAverage_log_norm_add_const_eq_posLog :
    circleAverage (log ‖· + a‖) 0 1
      (hasCircleAverage_log_norm_add_const_eq_posLog a).circleAverageExists = log⁺ ‖a‖ :=
  (hasCircleAverage_log_norm_add_const_eq_posLog a).circleAverage_eq

/--
Generalization of `circleAverage_log_norm_sub_const_eq_posLog`: The
`circleAverage (log ‖· - a‖) c R` equals `log R + log⁺ (|R|⁻¹ * ‖c - a‖)`.
-/
theorem circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (hR : R ≠ 0) :
    circleAverage (log ‖· - a‖) c R (circleIntegrable_log_norm_sub_const R).circleAverageExists =
      log R + log⁺ (R⁻¹ * ‖c - a‖) := by
  have he : (fun z : ℂ ↦ log ‖R * z + c - a‖) =
      (fun z ↦ log ‖R * (z + R⁻¹ * (c - a))‖) := by
    funext z
    congr 2
    rw [Complex.ofReal_inv R]
    field [Complex.ofReal_ne_zero.mpr hR]
  have hx : (fun z : ℂ ↦ log ‖R * (z + R⁻¹ * (c - a))‖) =ᶠ[codiscreteWithin
      (sphere (0 : ℂ) |(1 : ℝ)|)] (fun z ↦ log ‖R‖ + log ‖z + R⁻¹ * (c - a)‖) := by
    have : {z | ‖z + ↑R⁻¹ * (c - a)‖ ≠ 0} ∈ codiscreteWithin (Metric.sphere (0 : ℂ) |1|) := by
      apply codiscreteWithin_iff_locallyFiniteComplementWithin.2
      intro z hz
      use Set.univ
      simp only [univ_mem, abs_one, Complex.ofReal_inv, ne_eq, norm_eq_zero, Set.univ_inter,
        true_and]
      apply Set.Subsingleton.finite
      intro z₁ hz₁ z₂ hz₂
      simp_all only [abs_one, mem_sphere_iff_norm, sub_zero, Set.mem_sdiff,
        Set.mem_ofPred_eq, Decidable.not_not]
      rw [add_eq_zero_iff_eq_neg.1 hz₁.2, add_eq_zero_iff_eq_neg.1 hz₂.2]
    filter_upwards [this] with z hz
    rw [norm_mul, log_mul (norm_ne_zero_iff.2 (Complex.ofReal_ne_zero.mpr hR)) hz]
    simp
  have h := (circleIntegrable_log_norm_sub_const (c := c) (a := a) R).circleAverageExists
    |>.hasCircleAverage
  have h' := h.zero_one
  rw [he] at h'
  have hu := (HasCircleAverage.const (log ‖R‖) 0 1).add
    (hasCircleAverage_log_norm_add_const_eq_posLog (↑R⁻¹ * (c - a)))
  refine ((h'.congr_codiscreteWithin hx one_ne_zero).unique hu).trans ?_
  simp only [norm_mul, Complex.norm_real, norm_inv, Real.norm_eq_abs, log_abs]
  congr 1
  rcases hR.lt_or_gt with h | h
  · simp [abs_of_neg h]
  · simp only [abs_of_pos h]

/--
Trivial corollary of
`circleAverage_log_norm_sub_const_eq_log_radius_add_posLog`: If `u : ℂ` lies within the closed ball
with center `c` and radius `R`, then the circle average
`circleAverage (log ‖· - u‖) c R` equals `log R`.
-/
lemma circleAverage_log_norm_sub_const_of_mem_closedBall (hu : a ∈ closedBall c |R|) :
    circleAverage (log ‖· - a‖) c R (circleIntegrable_log_norm_sub_const R).circleAverageExists =
      log R := by
  by_cases hR : R = 0
  · simp_all
  rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hR, add_eq_left,
    posLog_eq_zero_iff, abs_mul, abs_inv, abs_of_nonneg (norm_nonneg (c - a))]
  rw [mem_closedBall, dist_eq_norm'] at hu
  apply inv_mul_le_one_of_le₀ hu (abs_nonneg R)
