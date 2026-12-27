/-
Copyright (c) 2023 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Loeffler
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The Beta function, and further properties of the Gamma function

In this file we define the Beta integral, relate Beta and Gamma functions, and prove some
refined properties of the Gamma function using these relations.

## Results on the Beta function

* `Complex.betaIntegral`: the Beta function `Β(u, v)`, where `u`, `v` are complex with positive
  real part.
* `Complex.Gamma_mul_Gamma_eq_betaIntegral`: the formula
  `Γ(u) Γ(v) = Γ(u + v) Β(u, v)` when both arguments have positive real part.

## Results on the Gamma function

* `Complex.Gamma_ne_zero`: for all `s : ℂ` with `s ∉ {-n : n ∈ ℕ}` we have `Γ s ≠ 0`.
* `Complex.GammaSeq_tendsto_Gamma`: for `s` away from the nonpositive integers, the limit of
  `n ↦ n ^ s * n! / (s * (s + 1) * ... * (s + n))` through positive indices is `Γ(s)`.
* `Complex.Gamma_mul_Gamma_one_sub`: Euler's reflection formula
  `Γ(s) Γ(1 - s) = π / sin(π s)` for nonintegers,
  as in [DLMF (5.5.3)](https://dlmf.nist.gov/5.5.E3).
* `Complex.reciprocalGamma`: the entire reciprocal Gamma function, with zeros at the
  nonpositive integers.
* `Complex.differentiable_reciprocalGamma`: the reciprocal Gamma function is differentiable
  everywhere.
* `Complex.Gamma_mul_Gamma_add_half`: Legendre's duplication formula
  `Γ(s) Γ(s + 1/2) = Γ(2s) 2 ^ (1 - 2s) √π` when `2s` is regular.
* `Real.Gamma_ne_zero`, `Real.GammaSeq_tendsto_Gamma`,
  `Real.Gamma_mul_Gamma_one_sub`, `Real.Gamma_mul_Gamma_add_half`: real versions of the above.
-/

@[expose] public section


noncomputable section


open Filter intervalIntegral Set Real MeasureTheory

open scoped Nat Topology Real

section BetaIntegral

/-! ## The Beta function -/


namespace Complex

/-- Auxiliary lemma for `betaIntegral_convergent`, showing convergence at the left endpoint. -/
theorem betaIntegral_convergent_left {u : ℂ} (hu : 0 < re u) (v : ℂ) :
    IntervalIntegrable (fun x =>
      (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1) : ℝ → ℂ) volume 0 (1 / 2) := by
  apply IntervalIntegrable.mul_continuousOn
  · refine intervalIntegral.intervalIntegrable_cpow' ?_
    rwa [sub_re, one_re, ← zero_sub, sub_lt_sub_iff_right]
  · apply continuousOn_of_forall_continuousAt
    intro x hx
    rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ 1 / 2)] at hx
    apply ContinuousAt.cpow (by fun_prop) (by fun_prop)
    norm_cast
    exact ofReal_mem_slitPlane.2 <| by linarith only [hx.2]

/-- The Beta integral is convergent for all `u, v` of positive real part. -/
theorem betaIntegral_convergent {u v : ℂ} (hu : 0 < re u) (hv : 0 < re v) :
    IntervalIntegrable (fun x =>
      (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1) : ℝ → ℂ) volume 0 1 := by
  refine (betaIntegral_convergent_left hu v).trans ?_
  rw [IntervalIntegrable.iff_comp_neg]
  convert! ((betaIntegral_convergent_left hv u).comp_add_right 1).symm using 1
  · ext1 x
    conv_lhs => rw [mul_comm]
    congr 2 <;> · push_cast; ring
  · norm_num
  · simp

private theorem betaIntegral_convergent_left_necessary {u v : ℂ}
    (h : IntervalIntegrable (fun x : ℝ ↦ (x : ℂ) ^ (u - 1) *
      (1 - (x : ℂ)) ^ (v - 1)) volume 0 1) : 0 < u.re := by
  have h' := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp h
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le one_half_pos.le).mpr
    (IntegrableOn.mono_set h'.norm (Ioc_subset_Ioc_right one_half_lt_one.le))
  have hc : ContinuousOn (fun x : ℝ ↦ (1 - x) ^ (1 - v.re)) (uIcc 0 (1 / 2 : ℝ)) := by
    rw [uIcc_of_le one_half_pos.le]
    apply ContinuousOn.rpow_const (by fun_prop)
    intro x hx
    exact Or.inl (by linarith [hx.2])
  have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le one_half_pos.le).mp
    (hi.mul_continuousOn hc)
  have hp : IntegrableOn (fun x : ℝ ↦ x ^ (u.re - 1)) (Ioo 0 (1 / 2)) := by
    refine (hi'.mono_set Ioo_subset_Ioc_self).congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    have hx' : 0 < 1 - x := by linarith [hx.2]
    dsimp only
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx.1,
      show (1 : ℂ) - x = ((1 - x : ℝ) : ℂ) by simp,
      norm_cpow_eq_rpow_re_of_pos hx', sub_re, sub_re, one_re, mul_assoc, ← rpow_add hx',
      sub_add_sub_cancel, sub_self, rpow_zero, mul_one]
  have := (integrableOn_Ioo_rpow_iff one_half_pos).mp hp
  linarith

/-- Euler's beta integral converges exactly when both arguments have positive real part. -/
theorem betaIntegral_convergent_iff {u v : ℂ} :
    IntervalIntegrable (fun x : ℝ ↦ (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1)) volume 0 1 ↔
      0 < u.re ∧ 0 < v.re := by
  refine ⟨fun h ↦ ⟨betaIntegral_convergent_left_necessary h, ?_⟩,
    fun h ↦ betaIntegral_convergent h.1 h.2⟩
  apply betaIntegral_convergent_left_necessary (v := u)
  rw [IntervalIntegrable.iff_comp_neg]
  convert! (h.comp_add_right 1).symm using 1
  · ext1 x
    conv_lhs => rw [mul_comm]
    congr 2 <;> · push_cast; ring
  · norm_num
  · simp

/-- Euler's beta integral on its half-planes of convergence. -/
noncomputable def betaIntegral (u v : ℂ) (hu : 0 < u.re) (hv : 0 < v.re) : ℂ :=
  intervalIntegral (fun x : ℝ ↦ (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1))
    0 1 volume (betaIntegral_convergent hu hv).intervalIntegralExists

theorem hasIntervalIntegral_beta {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    HasIntervalIntegral (fun x : ℝ ↦ (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1))
      (betaIntegral u v hu hv) volume 0 1 :=
  hasIntervalIntegral_intervalIntegral (betaIntegral_convergent hu hv).intervalIntegralExists

theorem betaIntegral_symm (u v : ℂ) (hu : 0 < u.re) (hv : 0 < v.re) :
    betaIntegral v u hv hu = betaIntegral u v hu hv := by
  have h := hasIntervalIntegral_beta hu hv
  have h' := HasIntervalIntegral.comp_sub_left (a := 0) (b := 1) (d := 1)
    (f := fun x : ℝ ↦ (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1))
    (v := betaIntegral u v hu hv) (by simpa only [sub_self, sub_zero] using h)
  apply (hasIntervalIntegral_beta hv hu).unique
  refine h'.congr_ae (ae_of_all _ (fun x ↦ ?_))
  simp only [ofReal_sub, ofReal_one, sub_sub_cancel, mul_comm]

theorem betaIntegral_eval_one_right {u : ℂ} (hu : 0 < re u) :
    betaIntegral u 1 hu (by simp) = Checked.div (1 : ℂ) u (ne_zero_of_re_pos hu).isUnit := by
  simp_rw [betaIntegral, sub_self, cpow_zero, mul_one]
  have hu' : -1 < re (u - 1) := by rw [sub_re, one_re]; linarith
  have hden : u - 1 + 1 = u := sub_add_cancel _ _
  have hne : u - 1 + 1 ≠ 0 := by simpa only [hden] using ne_zero_of_re_pos hu
  rw [integral_cpow (Or.inl hu'), ofReal_zero, ofReal_one, one_cpow, zero_cpow hne, sub_zero]
  apply (eq_div_iff).mpr
  calc
    _ = 1 / (u - 1 + 1) * (u - 1 + 1) :=
      congrArg (fun z : ℂ ↦ Checked.div (1 : ℂ) (u - 1 + 1) hne.isUnit * z) hden.symm
    _ = 1 := div_mul_cancel₀ 1


theorem hasIntervalIntegral_beta_scaled {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re)
    {a : ℝ} (ha : 0 < a) :
    HasIntervalIntegral (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * ((a : ℂ) - x) ^ (t - 1))
      ((a : ℂ) ^ (s + t - 1) * betaIntegral s t hs ht) volume 0 a := by
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have h := hasIntervalIntegral_beta hs ht
  have h' := HasIntervalIntegral.comp_div (a := 0) (b := a)
    (f := fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (t - 1))
    (v := betaIntegral s t hs ht) ha.ne'.isUnit (by simpa only [zero_div, div_self] using h)
  have H := h'.smul ((a : ℂ) ^ (s - 1) * (a : ℂ) ^ (t - 1))
  have A : (a : ℂ) ^ (s + t - 1) = a * ((a : ℂ) ^ (s - 1) * (a : ℂ) ^ (t - 1)) := by
    rw [(by abel : s + t - 1 = 1 + (s - 1) + (t - 1)), cpow_add _ _ ha', cpow_add 1 _ ha', cpow_one,
      mul_assoc]
  rw [real_smul, smul_eq_mul, mul_left_comm, ← mul_assoc, ← A] at H
  refine H.congr_ae ?_
  rw [uIoc_of_le ha.le]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [smul_eq_mul, mul_mul_mul_comm]
  congr 1
  · rw [← mul_cpow_ofReal_nonneg ha.le (div_pos hx.1 ha).le, ofReal_div, mul_div_cancel₀]
  · rw [(by norm_cast : (1 : ℂ) - ↑(x / a) = ↑(1 - x / a)), ←
      mul_cpow_ofReal_nonneg ha.le (sub_nonneg.mpr <| (div_le_one ha).mpr hx.2)]
    push_cast
    rw [mul_sub, mul_one, mul_div_cancel₀]

theorem betaIntegral_scaled {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) {a : ℝ} (ha : 0 < a) :
    intervalIntegral (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * ((a : ℂ) - x) ^ (t - 1))
      0 a volume (hasIntervalIntegral_beta_scaled hs ht ha).intervalIntegralExists =
        (a : ℂ) ^ (s + t - 1) * betaIntegral s t hs ht :=
  (hasIntervalIntegral_beta_scaled hs ht ha).intervalIntegral_eq

/-- Relation between Beta integral and Gamma function. -/
theorem Gamma_mul_Gamma_eq_betaIntegral {s t : ℂ} (hs : 0 < re s) (ht : 0 < re t) :
    Gamma s (Gamma_regular_of_re_pos hs) * Gamma t (Gamma_regular_of_re_pos ht) =
      Gamma (s + t) (Gamma_regular_of_re_pos (by rw [add_re]; exact add_pos hs ht)) *
        betaIntegral s t hs ht := by
  have hst : 0 < re (s + t) := by rw [add_re]; exact add_pos hs ht
  have hg {z : ℂ} (hz : 0 < re z) :
      HasBochnerIntegral (fun x : ℝ ↦ ↑(-x).exp * (x : ℂ) ^ (z - 1))
        (Gamma z (Gamma_regular_of_re_pos hz)) (volume.restrict (Ioi 0)) := by
    rw [Gamma_eq_integral hz]
    exact hasBochnerIntegral_integral (GammaIntegral_convergent hz).bochnerIntegralExists
  have h := (hg hst).smul_of_comm (betaIntegral s t hs ht)
  rw [smul_eq_mul, mul_comm (betaIntegral _ _ _ _)] at h
  refine HasBochnerIntegral.unique
    (hasBochnerIntegral_posConvolution (L := ContinuousLinearMap.mul ℝ ℂ) (hg hs) (hg ht) ?_) h
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have he := (hasIntervalIntegral_beta_scaled hs ht hx).smul (↑(-x).exp : ℂ)
  rw [smul_eq_mul, ← mul_assoc, mul_comm _ (betaIntegral _ _ _ _)] at he
  refine ((hasIntervalIntegral_iff_of_le hx.le).mp he).congr ?_
  refine ae_of_all _ fun y ↦ ?_
  simp only [smul_eq_mul, ContinuousLinearMap.mul_apply']
  push_cast
  suffices Complex.exp (-x) = Complex.exp (-y) * Complex.exp (-(x - y)) by rw [this]; ring
  rw [← Complex.exp_add]
  congr 1
  abel

/-- Recurrence formula for the Beta function. -/
theorem betaIntegral_recurrence {u v : ℂ} (hu : 0 < re u) (hv : 0 < re v) :
    u * betaIntegral u (v + 1) hu (by rw [add_re, one_re]; positivity) =
      v * betaIntegral (u + 1) v (by rw [add_re, one_re]; positivity) hv := by
  -- NB: If we knew `Γ(u + v + 1) ≠ 0` this would be an easy consequence of
  -- `Gamma_mul_Gamma_eq_betaIntegral`; but we don't know that yet. We will prove it later, but
  -- this lemma is needed in the proof. So we give a (somewhat laborious) direct argument.
  let F : ℝ → ℂ := fun x => (x : ℂ) ^ u * (1 - (x : ℂ)) ^ v
  have hu' : 0 < re (u + 1) := by rw [add_re, one_re]; positivity
  have hv' : 0 < re (v + 1) := by rw [add_re, one_re]; positivity
  have hc : ContinuousOn F (Icc 0 1) := by
    refine (continuousOn_of_forall_continuousAt fun x hx => ?_).mul
        (continuousOn_of_forall_continuousAt fun x hx => ?_)
    · refine (continuousAt_cpow_const_of_re_pos (Or.inl ?_) hu).comp continuous_ofReal.continuousAt
      rw [ofReal_re]; exact hx.1
    · refine (continuousAt_cpow_const_of_re_pos (Or.inl ?_) hv).comp (by fun_prop)
      rw [sub_re, one_re, ofReal_re, sub_nonneg]
      exact hx.2
  have hder : ∀ x : ℝ, x ∈ Ioo (0 : ℝ) 1 →
      HasDerivAt F (u * ((x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ v) -
        v * ((x : ℂ) ^ u * (1 - (x : ℂ)) ^ (v - 1))) x := by
    intro x hx
    have U : HasDerivAt (fun y : ℂ => y ^ u) (u * (x : ℂ) ^ (u - 1)) ↑x := by
      have := @HasDerivAt.cpow_const _ _ _ u (hasDerivAt_id (x : ℂ)) (Or.inl ?_)
      · simp only [id_eq, mul_one] at this
        exact this
      · rw [id_eq, ofReal_re]; exact hx.1
    have V : HasDerivAt (fun y : ℂ => (1 - y) ^ v) (-v * (1 - (x : ℂ)) ^ (v - 1)) ↑x := by
      have A := @HasDerivAt.cpow_const _ _ _ v (hasDerivAt_id (1 - (x : ℂ))) (Or.inl ?_)
      swap; · rw [id, sub_re, one_re, ofReal_re, sub_pos]; exact hx.2
      simp_rw [id] at A
      have B : HasDerivAt (fun y : ℂ => 1 - y) (-1) ↑x := by
        apply HasDerivAt.const_sub; apply hasDerivAt_id
      convert! HasDerivAt.comp (↑x) A B using 1
      ring
    convert! (U.mul V).comp_ofReal using 1
    ring
  have h_int := ((betaIntegral_convergent hu hv').const_mul u).sub
    ((betaIntegral_convergent hu' hv).const_mul v)
  rw [add_sub_cancel_right, add_sub_cancel_right] at h_int
  have int_ev := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hder h_int
  have hF0 : F 0 = 0 := by
    simp only [F, mul_eq_zero, ofReal_zero, cpow_eq_zero_iff, Ne,
      true_and, sub_zero, one_cpow, one_ne_zero, or_false]
    contrapose! hu; rw [hu, zero_re]
  have hF1 : F 1 = 0 := by
    simp only [F, mul_eq_zero, ofReal_one, one_cpow, one_ne_zero, sub_self, cpow_eq_zero_iff,
      Ne, true_and, false_or]
    contrapose! hv; rw [hv, zero_re]
  have hi := (betaIntegral_convergent hu hv').intervalIntegralExists
  have hj := (betaIntegral_convergent hu' hv).intervalIntegralExists
  simp only [add_sub_cancel_right] at hi hj
  have hiu := hi.smul u
  have hjv := hj.smul v
  simp only [smul_eq_mul] at hiu hjv
  rw [intervalIntegral.integral_sub hiu hjv,
    intervalIntegral.integral_const_mul _ _ hi,
    intervalIntegral.integral_const_mul _ _ hj, hF0, hF1, sub_zero] at int_ev
  apply sub_eq_zero.mp
  simpa only [betaIntegral, add_sub_cancel_right] using int_ev

/-- Explicit formula for the Beta function when second argument is a positive integer. -/
theorem betaIntegral_eval_nat_add_one_right {u : ℂ} (hu : 0 < re u) (n : ℕ) :
    betaIntegral u (n + 1) hu (by rw [add_re, natCast_re, one_re]; positivity) =
      Checked.div (n ! : ℂ)
      (∏ j ∈ Finset.range (n + 1), (u + j))
      (Finset.prod_ne_zero_iff.mpr (fun j _ ↦
        ne_zero_of_re_pos (by simpa only [add_re, natCast_re] using
          add_pos_of_pos_of_nonneg hu (Nat.cast_nonneg j)))).isUnit := by
  induction n generalizing u with
  | zero =>
    apply (eq_div_iff).mpr
    simp only [Nat.cast_zero, zero_add, betaIntegral_eval_one_right hu, Finset.prod_range_one,
      add_zero, Nat.factorial_zero, Nat.cast_one, div_mul_cancel₀]
  | succ n ih =>
    have hu' : 0 < (u + 1).re := by rw [add_re, one_re]; positivity
    have hv : 0 < re (n.succ : ℂ) := by rw [natCast_re]; positivity
    have hstep := betaIntegral_recurrence hu hv
    simp only [Nat.cast_succ] at hstep
    rw [ih (u := u + 1) hu'] at hstep
    apply (eq_div_iff).mpr
    rw [Finset.prod_range_succ' (fun j : ℕ ↦ u + (j : ℂ)) n.succ,
      Nat.cast_zero, add_zero, mul_comm _ u, ← mul_assoc, mul_comm (betaIntegral _ _ _ _) u]
    simp only [Nat.cast_succ, hstep]
    have hprod : (∏ j ∈ Finset.range (n + 1), (u + ((j + 1 : ℕ) : ℂ))) =
        ∏ j ∈ Finset.range (n + 1), (u + 1 + (j : ℂ)) := by
      apply Finset.prod_congr rfl
      intro j _
      push_cast
      ring
    simp only [Nat.cast_succ] at hprod
    rw [hprod, mul_assoc, div_mul_cancel₀, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]

end Complex

end BetaIntegral

section LimitFormula

/-! ## The Euler limit formula -/


namespace Complex

/-- Euler's approximant `n ^ s * n! / (s * (s + 1) * ... * (s + n))`. A positive index
requires only that `s` avoid `0, -1, ..., -n`. At index zero the power extends continuously
from positive bases precisely when `0 < re s` among arguments with nonzero denominator. -/
noncomputable def GammaSeq (s : ℂ) (n : ℕ) (_hn : n ≠ 0 ∨ 0 < s.re)
    (hs : ∀ j ≤ n, s ≠ -j) : ℂ :=
  Checked.div ((n : ℂ) ^ s * n !) (∏ j ∈ Finset.range (n + 1), (s + j))
    (Finset.prod_ne_zero_iff.mpr fun j hj h ↦
      hs j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) (by linear_combination h)).isUnit

@[simp] theorem GammaSeq_zero {s : ℂ} (hs : 0 < re s) :
    GammaSeq s 0 (.inr hs) (fun j _ ↦ Gamma_regular_of_re_pos hs j) = 0 := by
  have h : s ≠ 0 := by simpa using Gamma_regular_of_re_pos hs 0
  rw [GammaSeq, Nat.cast_zero, zero_cpow h, zero_mul, zero_div]

theorem GammaSeq_eq_betaIntegral_of_re_pos {s : ℂ} (hs : 0 < re s) (n : ℕ) :
    GammaSeq s n (.inr hs) (fun j _ ↦ Gamma_regular_of_re_pos hs j) =
      (n : ℂ) ^ s * betaIntegral s (n + 1) hs
        (by rw [add_re, natCast_re, one_re]; positivity) := by
  rw [GammaSeq, betaIntegral_eval_nat_add_one_right hs n, ← mul_div_assoc₀]

theorem GammaSeq_add_one_left (s : ℂ) {n : ℕ} (hn : n ≠ 0)
    (hs : ∀ j ≤ n + 1, s ≠ -j) :
    Checked.div (GammaSeq (s + 1) n (.inl hn) (by
        intro j hj h
        apply hs (j + 1) (by omega)
        push_cast
        linear_combination h)) s (isUnit_iff_ne_zero.mpr (by simpa using hs 0 (by omega))) =
      Checked.div (n : ℂ) (n + 1 + s) (isUnit_iff_ne_zero.mpr (by
        have h := hs (n + 1) le_rfl
        contrapose! h
        push_cast
        linear_combination h)) * GammaSeq s n (.inl hn) (fun j hj ↦ hs j (by omega)) := by
  unfold GammaSeq
  field_simp
  have hprod : (∏ j ∈ Finset.range n, (s + 1 + (j : ℂ))) =
      ∏ j ∈ Finset.range n, (s + ((j + 1 : ℕ) : ℂ)) := by
    apply Finset.prod_congr rfl
    intro j _
    push_cast
    ring
  rw [Finset.prod_range_succ (fun j : ℕ ↦ s + 1 + (j : ℂ)) n,
    Finset.prod_range_succ' (fun j : ℕ ↦ s + (j : ℂ)) n, hprod, Nat.cast_zero, add_zero,
    cpow_add _ _ (Nat.cast_ne_zero.mpr hn), cpow_one]
  ring

/-- Each Euler approximant is the integral of a polynomial cutoff times the Mellin kernel. -/
theorem hasIntervalIntegral_approx_Gamma {s : ℂ} (hs : 0 < re s) {n : ℕ} (hn : n ≠ 0) :
    HasIntervalIntegral (fun x : ℝ ↦ ↑((1 - x / (n : ℝ)) ^ n) * (x : ℂ) ^ (s - 1))
      (GammaSeq s n (.inl hn) (fun j _ ↦ Gamma_regular_of_re_pos hs j)) volume 0 n := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hv : 0 < ((n : ℂ) + 1).re := by rw [add_re, natCast_re, one_re]; positivity
  have h := hasIntervalIntegral_beta hs hv
  have h' := HasIntervalIntegral.comp_div (a := 0) (b := n)
    (f := fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ ((n : ℂ) + 1 - 1))
    (v := betaIntegral s (n + 1) hs hv) hp.ne'.isUnit (by simpa only [zero_div, div_self] using h)
  have H := h'.smul ((n : ℂ) ^ (s - 1))
  have A : (n : ℂ) ^ s = (n : ℂ) ^ (s - 1) * n := by
    conv_lhs => rw [(by ring : s = s - 1 + 1), cpow_add _ _ hn']
    simp
  rw [GammaSeq_eq_betaIntegral_of_re_pos hs, A, mul_assoc]
  rw [real_smul, ofReal_natCast, smul_eq_mul] at H
  refine H.congr_ae ?_
  rw [uIoc_of_le hp.le]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [smul_eq_mul, ← mul_assoc, ← ofReal_natCast,
    ← mul_cpow_ofReal_nonneg hp.le (div_pos hx.1 hp).le, ← ofReal_mul,
    mul_div_cancel₀, add_sub_cancel_right, ofReal_pow, ofReal_sub, ofReal_one,
    ofReal_natCast, cpow_natCast, mul_comm]

theorem GammaSeq_eq_approx_Gamma_integral {s : ℂ} (hs : 0 < re s) {n : ℕ} (hn : n ≠ 0) :
    GammaSeq s n (.inl hn) (fun j _ ↦ Gamma_regular_of_re_pos hs j) =
      intervalIntegral (fun x : ℝ ↦ ↑((1 - x / (n : ℝ)) ^ n) * (x : ℂ) ^ (s - 1)) 0 n volume
        (hasIntervalIntegral_approx_Gamma hs hn).intervalIntegralExists :=
  (hasIntervalIntegral_approx_Gamma hs hn).intervalIntegral_eq.symm

/-- The main technical lemma for `GammaSeq_tendsto_Gamma`, expressing the integral defining the
Gamma function for `0 < re s` as the limit of a sequence of integrals over finite intervals. -/
theorem approx_Gamma_integral_tendsto_Gamma_integral {s : ℂ} (hs : 0 < re s) :
    Tendsto (fun n : {n : ℕ // n ≠ 0} =>
      intervalIntegral
        (fun x : ℝ ↦ ↑((1 - x / ((n : ℕ) : ℝ)) ^ (n : ℕ)) * (x : ℂ) ^ (s - 1))
        0 n.val volume (hasIntervalIntegral_approx_Gamma hs n.2).intervalIntegralExists)
      (comap Subtype.val atTop)
      (𝓝 <| Gamma s (Gamma_regular_of_re_pos hs)) := by
  rw [Gamma_eq_integral hs]
  -- We apply dominated convergence to the following function, which we will show is uniformly
  -- bounded above by the Gamma integrand `exp (-x) * x ^ (re s - 1)`.
  let f : {n : ℕ // n ≠ 0} → ℝ → ℂ := fun n =>
    indicator (Ioc 0 ((n : ℕ) : ℝ)) fun x : ℝ =>
      ((1 - x / ((n : ℕ) : ℝ)) ^ (n : ℕ) : ℝ) * (x : ℂ) ^ (s - 1)
  have hf (n : {n : ℕ // n ≠ 0}) : HasBochnerIntegral (f n)
      (intervalIntegral
        (fun x : ℝ ↦ ↑((1 - x / ((n : ℕ) : ℝ)) ^ (n : ℕ)) * (x : ℂ) ^ (s - 1))
        0 n.val volume (hasIntervalIntegral_approx_Gamma hs n.2).intervalIntegralExists)
      (volume.restrict (Ioi 0)) := by
    rw [← GammaSeq_eq_approx_Gamma_integral hs n.2]
    unfold f
    rw [hasBochnerIntegral_indicator_iff measurableSet_Ioc,
      Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]
    exact (hasIntervalIntegral_iff_of_le (Nat.cast_nonneg n.val)).mp
      (hasIntervalIntegral_approx_Gamma hs n.2)
  -- pointwise limit of f
  have f_tends : ∀ x : ℝ, x ∈ Ioi (0 : ℝ) →
      Tendsto (fun n => f n x) (comap Subtype.val atTop)
        (𝓝 <| ↑(Real.exp (-x)) * (x : ℂ) ^ (s - 1)) := by
    intro x hx
    apply Tendsto.congr'
    · change ∀ᶠ n : {n : ℕ // n ≠ 0} in comap Subtype.val atTop,
        ↑((1 - x / ((n : ℕ) : ℝ)) ^ (n : ℕ)) * (x : ℂ) ^ (s - 1) = f n x
      filter_upwards [preimage_mem_comap (eventually_ge_atTop ⌈x⌉₊)] with n hn
      change ⌈x⌉₊ ≤ n.val at hn
      rw [Nat.ceil_le] at hn
      dsimp only [f]
      rw [indicator_of_mem]
      exact ⟨hx, hn⟩
    · simp_rw [mul_comm]
      refine (Tendsto.comp (continuous_ofReal.tendsto _) ?_).const_mul _
      convert! Real.tendsto_one_add_div_pow_exp (-x) using 1
      ext1 n
      rw [neg_div₀, ← sub_eq_add_neg]
  have hbound (n : {n : ℕ // n ≠ 0}) :
      ∀ᵐ x : ℝ ∂volume.restrict (Ioi 0), ‖f n x‖ ≤ Real.exp (-x) * x ^ (s.re - 1) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    simp only [mem_Ioi, f] at hx ⊢
    rcases lt_or_ge ((n : ℕ) : ℝ) x with (hxn | hxn)
    · rw [indicator_of_notMem (notMem_Ioc_of_gt hxn), norm_zero,
        mul_nonneg_iff_right_nonneg_of_pos (exp_pos _)]
      positivity
    · rw [indicator_of_mem (mem_Ioc.mpr ⟨mem_Ioi.mp hx, hxn⟩), norm_mul, Complex.norm_of_nonneg
          (pow_nonneg (sub_nonneg.mpr <| div_le_one_of_le₀ hxn <| by positivity) _),
          norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re]
      gcongr
      exact one_sub_div_pow_le_exp_neg hxn
  exact tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ ↦ Real.exp (-x) * x ^ (s.re - 1))
    (Eventually.of_forall hf) (Eventually.of_forall hbound) (Real.GammaIntegral_convergent hs)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ f_tends))
    (hasBochnerIntegral_integral (GammaIntegral_convergent hs).bochnerIntegralExists)

private theorem tendsto_GammaSeq_ratio {s : ℂ} (hs : ∀ n : ℕ, (n : ℂ) + s ≠ 0) :
    Tendsto (fun n : {n : ℕ // n ≠ 0} ↦
      Checked.div (n.val : ℂ) (n.val + s) (hs n.val).isUnit)
      (comap Subtype.val atTop) (𝓝 1) := by
  let f : {n : ℕ // n ≠ 0} → {n : ℕ // (n : ℂ) + s ≠ 0} := fun n ↦ ⟨n, hs n⟩
  have hf : Tendsto f (comap Subtype.val atTop) (comap Subtype.val atTop) := by
    rw [tendsto_comap_iff]
    exact tendsto_comap
  simpa only [f, Function.comp_def] using (tendsto_natCast_div_add_atTop s).comp hf

/-- Euler's limit formula for the complex Gamma function along positive indices. -/
theorem GammaSeq_tendsto_Gamma (s : ℂ) (hregular : ∀ j : ℕ, s ≠ -j) :
    Tendsto (fun n : {n : ℕ // n ≠ 0} ↦ GammaSeq s n (.inl n.2) (fun j _ ↦ hregular j))
      (comap Subtype.val atTop) (𝓝 <| Gamma s hregular) := by
  suffices ∀ m : ℕ, ⌊1 - s.re⌋₊ = m →
      Tendsto (fun n : {n : ℕ // n ≠ 0} ↦ GammaSeq s n (.inl n.2) (fun j _ ↦ hregular j))
        (comap Subtype.val atTop) (𝓝 <| Gamma s hregular) by tauto
  intro m
  induction m generalizing s with intro hs
  | zero => -- Base case: `0 < re s`, so Gamma is given by the integral formula
    rw [Nat.floor_eq_zero, sub_lt_self_iff] at hs
    exact (approx_Gamma_integral_tendsto_Gamma_integral hs).congr fun n ↦
      (GammaSeq_eq_approx_Gamma_integral hs n.2).symm
  | succ m IH => -- Induction step: use recurrence formulae in `s` for Gamma and GammaSeq
    have hsne : s ≠ 0 := by simpa using hregular 0
    specialize IH (s + 1) (Gamma_regular_add_one hregular) ?_
    · rw [Nat.floor_eq_iff' (by lia)] at hs
      have : s.re ≤ -m := by grind
      rw [Nat.floor_eq_iff <| by simpa using (show s.re ≤ 0 by grind)]
      grind [add_re, one_re]
    rw [Gamma_add_one _ hregular] at IH
    have hden (n : ℕ) : (n : ℂ) + (1 + s) ≠ 0 := by
      have h := hregular (n + 1)
      contrapose! h
      push_cast
      linear_combination h
    have := (IH.div_const₀ s (hy := hsne.isUnit)).congr' <| by
      filter_upwards with n
      simpa only [add_assoc] using GammaSeq_add_one_left s n.2 (fun j _ ↦ hregular j)
    simp only [mul_comm _ (GammaSeq s _ _ _)] at this
    rwa [mul_div_cancel_left₀, ← mul_one (Gamma s hregular),
      tendsto_mul_iff_of_ne_zero _ (one_ne_zero' ℂ)] at this
    exact tendsto_GammaSeq_ratio hden

end Complex

end LimitFormula

section GammaReflection

/-! ## The reflection formula -/

private theorem gamma_regular_pair_iff {K : Type*} [CommRing K] {s : K} :
    (∀ n : ℕ, s ≠ -n) ∧ (∀ n : ℕ, 1 - s ≠ -n) ↔ ∀ k : ℤ, s ≠ k := by
  constructor
  · rintro ⟨h, h'⟩ k hk
    cases k with
    | ofNat n =>
      cases n with
      | zero => exact h 0 (by simpa using hk)
      | succ n =>
        apply h' n
        rw [hk]
        simp
    | negSucc n => exact h (n + 1) (by simpa using hk)
  · intro h
    constructor
    · intro n
      simpa using h (-(n : ℤ))
    · intro n hn
      apply h ((n : ℤ) + 1)
      push_cast
      linear_combination -hn


namespace Complex

theorem GammaSeq_mul (z : ℂ) {n : ℕ} (hn : n ≠ 0)
    (hz : ∀ j ≤ n, z ≠ -j) (hz' : ∀ j ≤ n, 1 - z ≠ -j) :
    GammaSeq z n (.inl hn) hz * GammaSeq (1 - z) n (.inl hn) hz' *
      (z * ∏ j ∈ Finset.range n, (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2)) * ((n : ℂ) + 1 - z) = n := by
  unfold GammaSeq
  rw [div_mul_div_comm₀, div_mul_eq_mul_div₀, div_mul_eq_mul_div₀, div_eq_iff]
  have hpow : (n : ℂ) ^ z * (n : ℂ) ^ (1 - z) = n := by
    rw [← cpow_add _ _ (Nat.cast_ne_zero.mpr hn), add_sub_cancel, cpow_one]
  have hfactor (j : ℕ) : (z + ((j + 1 : ℕ) : ℂ)) * (1 - z + j) =
      ((↑(j + 1) : ℂ) ^ 2) * (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2) := by
    have hj : (j : ℂ) + 1 ≠ 0 := by rw [← Nat.cast_succ, Nat.cast_ne_zero]; exact Nat.succ_ne_zero j
    push_cast
    field
  have hprod : (∏ j ∈ Finset.range n, (z + ((j + 1 : ℕ) : ℂ))) *
      (∏ j ∈ Finset.range n, (1 - z + (j : ℂ))) =
        ((n ! : ℕ) : ℂ) ^ 2 * ∏ j ∈ Finset.range n, (1 - z ^ 2 / ((j : ℂ) + 1) ^ 2) := by
    rw [← Finset.prod_mul_distrib]
    simp_rw [hfactor]
    rw [Finset.prod_mul_distrib, Finset.prod_pow, ← Nat.cast_prod,
      Finset.prod_range_add_one_eq_factorial]
  rw [mul_mul_mul_comm ((n : ℂ) ^ z) (↑n ! : ℂ) ((n : ℂ) ^ (1 - z)) (↑n ! : ℂ), hpow,
    Finset.prod_range_succ' (fun j : ℕ ↦ z + (j : ℂ)) n,
    Finset.prod_range_succ (fun j : ℕ ↦ 1 - z + (j : ℂ)) n, Nat.cast_zero, add_zero,
    mul_mul_mul_comm (∏ j ∈ Finset.range n, (z + ((j + 1 : ℕ) : ℂ))) z, hprod]
  ring

/-- Both arguments of Euler's reflection formula are regular exactly off the integers. -/
theorem Gamma_regular_and_one_sub_iff_not_int {z : ℂ} :
    (∀ n : ℕ, z ≠ -n) ∧ (∀ n : ℕ, 1 - z ≠ -n) ↔ ∀ k : ℤ, z ≠ k :=
  gamma_regular_pair_iff

theorem Gamma_regular_of_not_int {z : ℂ} (hz : ∀ k : ℤ, z ≠ k) : ∀ n : ℕ, z ≠ -n :=
  (Gamma_regular_and_one_sub_iff_not_int.mpr hz).1

theorem Gamma_regular_one_sub_of_not_int {z : ℂ} (hz : ∀ k : ℤ, z ≠ k) :
    ∀ n : ℕ, 1 - z ≠ -n :=
  (Gamma_regular_and_one_sub_iff_not_int.mpr hz).2

theorem sin_pi_mul_ne_zero_iff_not_int {z : ℂ} :
    sin (π * z) ≠ 0 ↔ ∀ k : ℤ, z ≠ k := by
  rw [sin_ne_zero_iff]
  constructor
  · intro h k hk
    exact h k (by rw [hk, mul_comm])
  · intro h k hk
    apply h k
    apply mul_left_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero)
    simpa only [mul_comm (k : ℂ)] using hk

/-- Nonintegrality supplies the denominator witness in Euler's reflection formula. -/
@[simp] theorem sin_pi_mul_ne_zero_of_not_int {z : ℂ} (hz : ∀ k : ℤ, z ≠ k) :
    sin (π * z) ≠ 0 :=
  sin_pi_mul_ne_zero_iff_not_int.mpr hz

/-- Euler's reflection formula for complex Gamma, [DLMF (5.5.3)](https://dlmf.nist.gov/5.5.E3).
The noninteger hypothesis is the joint domain of the two Gamma factors and the quotient. -/
theorem Gamma_mul_Gamma_one_sub (z : ℂ) (hz : ∀ k : ℤ, z ≠ k) :
    Gamma z (Gamma_regular_of_not_int hz) * Gamma (1 - z) (Gamma_regular_one_sub_of_not_int hz) =
      have hsin := (sin_pi_mul_ne_zero_of_not_int hz).isUnit
      Checked.div (π : ℂ) (sin (π * z)) hsin := by
  have pi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hs := sin_pi_mul_ne_zero_of_not_int hz
  obtain ⟨h₀, h₁⟩ := Gamma_regular_and_one_sub_iff_not_int.mpr hz
  have hden (n : ℕ) : (n : ℂ) + (1 - z) ≠ 0 :=
    fun h ↦ h₁ n (by linear_combination h)
  have hindex : Tendsto (Subtype.val : {n : ℕ // n ≠ 0} → ℕ) (comap Subtype.val atTop) atTop :=
    tendsto_comap
  have hprod := ((GammaSeq_tendsto_Gamma z h₀).mul (GammaSeq_tendsto_Gamma (1 - z) h₁)).mul
    (((tendsto_euler_sin_prod z).comp hindex).div_const₀ (π : ℂ) (hy := pi_ne.isUnit))
  have heq : Gamma z h₀ * Gamma (1 - z) h₁ * (sin (π * z) / (π : ℂ)) = 1 := by
    have : NeBot (comap (Subtype.val : {n : ℕ // n ≠ 0} → ℕ) atTop) := by
      refine NeBot.comap_of_range_mem inferInstance ?_
      filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
      exact ⟨⟨n, hn⟩, rfl⟩
    apply tendsto_nhds_unique hprod
    apply (tendsto_GammaSeq_ratio hden).congr
    intro n
    have h := GammaSeq_mul z n.2 (fun j _ ↦ h₀ j) (fun j _ ↦ h₁ j)
    simp only [Function.comp_apply]
    apply (div_eq_iff (hb := (hden n.val).isUnit)).mpr
    have hpi (w : ℂ) : π * z * w / (π : ℂ) = z * w := by field_simp
    simpa only [add_sub_assoc, hpi] using h.symm
  apply (eq_div_iff (hb := hs.isUnit)).mpr
  have := congrArg (fun x : ℂ ↦ x * π) heq
  simpa only [mul_assoc, div_mul_cancel₀, one_mul] using this

/-- The Gamma function has no zeros on its regular domain. -/
theorem Gamma_ne_zero {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) : Gamma s hs ≠ 0 := by
  by_cases h : ∀ k : ℤ, s ≠ k
  · have hsin := sin_pi_mul_ne_zero_of_not_int h
    have A := div_ne_zero (b := sin (π * s)) (hb := hsin.isUnit)
      (ofReal_ne_zero.mpr Real.pi_pos.ne')
    exact (mul_ne_zero_iff.mp ((Gamma_mul_Gamma_one_sub s h).trans_ne A)).1
  · have h' : ¬ ∀ n : ℕ, 1 - s ≠ -n :=
      fun h' ↦ h (Gamma_regular_and_one_sub_iff_not_int.mp ⟨hs, h'⟩)
    push Not at h'
    obtain ⟨n, hn⟩ := h'
    have he : s = (n : ℂ) + 1 := by linear_combination -hn
    have heval : Gamma s hs = n ! := (Gamma_congr he).trans (Gamma_nat_eq_factorial n)
    rw [heval]
    exact Nat.cast_ne_zero.mpr n.factorial_ne_zero

/-- A weaker, but easier-to-apply, version of `Complex.Gamma_ne_zero`. -/
theorem Gamma_ne_zero_of_re_pos {s : ℂ} (hs : 0 < re s) :
    Gamma s (Gamma_regular_of_re_pos hs) ≠ 0 :=
  Gamma_ne_zero (Gamma_regular_of_re_pos hs)

/-- The ascending Pochhammer symbol is given by the ratio of `Γ` functions. -/
theorem Gamma_add_nat_div_Gamma_eq {n : ℕ} (z : ℂ) (hz : ∀ k : ℕ, z ≠ -k) :
    Checked.div (Gamma (z + n) (Gamma_regular_add_nat hz n)) (Gamma z hz)
      (Gamma_ne_zero hz).isUnit =
      (ascPochhammer ℂ n).eval z := by
  induction n generalizing z with
  | zero =>
    rw [Gamma_congr (s := z + ((0 : ℕ) : ℂ)) (ht := hz) (by simp), div_self]
    simp
  | succ n ih =>
    have h := Gamma_regular_add_nat hz n
    rw [Gamma_congr (s := z + ((n + 1 : ℕ) : ℂ)) (ht := Gamma_regular_add_one h)
      (by rw [Nat.cast_succ, add_assoc]),
      Gamma_add_one _ h, mul_comm (z + n)]
    simp only [ascPochhammer_succ_right, Polynomial.eval_mul, ← ih z hz,
      div_mul_eq_mul_div₀, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]

end Complex

namespace Real

/-- Euler's real approximant `n ^ s * n! / (s * (s + 1) * ... * (s + n))` requires
nonzero denominator factors and, at index zero only, a positive exponent. -/
noncomputable def GammaSeq (s : ℝ) (n : ℕ) (_hn : n ≠ 0 ∨ 0 < s)
    (hs : ∀ j ≤ n, s ≠ -j) : ℝ :=
  Checked.div ((n : ℝ) ^ s * n !) (∏ j ∈ Finset.range (n + 1), (s + j))
    (Finset.prod_ne_zero_iff.mpr fun j hj h ↦
      hs j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) (by linear_combination h)).isUnit

@[simp] theorem GammaSeq_zero {s : ℝ} (hs : 0 < s) :
    GammaSeq s 0 (.inr hs) (fun j _ ↦ Gamma_regular_of_pos hs j) = 0 := by
  rw [GammaSeq, Nat.cast_zero, zero_rpow hs.ne', zero_mul, zero_div]

/-- Euler's limit formula for the real Gamma function along positive indices. -/
theorem GammaSeq_tendsto_Gamma (s : ℝ) (hs : ∀ j : ℕ, s ≠ -j) :
    Tendsto (fun n : {n : ℕ // n ≠ 0} ↦ GammaSeq s n (.inl n.2) (fun j _ ↦ hs j))
      (comap Subtype.val atTop) (𝓝 <| Gamma s hs) := by
  suffices Tendsto (fun n : {n : ℕ // n ≠ 0} ↦ (GammaSeq s n (.inl n.2) (fun j _ ↦ hs j) : ℂ))
      (comap Subtype.val atTop) (𝓝 <| Complex.Gamma s (Complex.Gamma_regular_ofReal hs)) by
    exact (Complex.continuous_re.tendsto _).comp this
  refine (Complex.GammaSeq_tendsto_Gamma s (Complex.Gamma_regular_ofReal hs)).congr fun n ↦ ?_
  dsimp only [GammaSeq, Function.comp_apply, Complex.GammaSeq]
  push_cast
  rw [Complex.ofReal_cpow n.val.cast_nonneg, Complex.ofReal_natCast]

/-- Both arguments of Euler's reflection formula are regular exactly off the integers. -/
theorem Gamma_regular_and_one_sub_iff_not_int {s : ℝ} :
    (∀ n : ℕ, s ≠ -n) ∧ (∀ n : ℕ, 1 - s ≠ -n) ↔ ∀ k : ℤ, s ≠ k :=
  gamma_regular_pair_iff

theorem Gamma_regular_of_not_int {s : ℝ} (hs : ∀ k : ℤ, s ≠ k) : ∀ n : ℕ, s ≠ -n :=
  (Gamma_regular_and_one_sub_iff_not_int.mpr hs).1

theorem Gamma_regular_one_sub_of_not_int {s : ℝ} (hs : ∀ k : ℤ, s ≠ k) :
    ∀ n : ℕ, 1 - s ≠ -n :=
  (Gamma_regular_and_one_sub_iff_not_int.mpr hs).2

theorem sin_pi_mul_ne_zero_iff_not_int {s : ℝ} :
    sin (π * s) ≠ 0 ↔ ∀ k : ℤ, s ≠ k := by
  rw [sin_ne_zero_iff]
  constructor
  · intro h k hk
    exact h k (by rw [hk, mul_comm])
  · intro h k hk
    apply h k
    exact mul_right_cancel₀ pi_ne_zero ((mul_comm _ _).trans hk.symm)

/-- Nonintegrality supplies the denominator witness in Euler's reflection formula. -/
@[simp] theorem sin_pi_mul_ne_zero_of_not_int {s : ℝ} (hs : ∀ k : ℤ, s ≠ k) :
    sin (π * s) ≠ 0 :=
  sin_pi_mul_ne_zero_iff_not_int.mpr hs

/-- Euler's reflection formula for real Gamma at noninteger arguments. -/
theorem Gamma_mul_Gamma_one_sub (s : ℝ) (hs : ∀ k : ℤ, s ≠ k) :
    Gamma s (Gamma_regular_of_not_int hs) * Gamma (1 - s) (Gamma_regular_one_sub_of_not_int hs) =
      have hsin := (sin_pi_mul_ne_zero_of_not_int hs).isUnit
      Checked.div π (sin (π * s)) hsin := by
  have hc : ∀ k : ℤ, (s : ℂ) ≠ k := fun k h ↦ hs k (by exact_mod_cast h)
  have hsub : ((1 - s : ℝ) : ℂ) = 1 - (s : ℂ) := by push_cast; rfl
  apply eq_div_iff.mpr
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_mul, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
    Complex.Gamma_congr (ht := Complex.Gamma_regular_one_sub_of_not_int hc) hsub,
    Complex.ofReal_sin, Complex.ofReal_mul]
  exact eq_div_iff.mp (Complex.Gamma_mul_Gamma_one_sub s hc)

end Real

end GammaReflection

section ReciprocalGamma

open scoped Real

namespace Complex

/-! ## The reciprocal Gamma function

The reciprocal Gamma function is the entire function agreeing with `1 / Γ(s)` away from the
nonpositive integers and vanishing at those integers. This is the convention of
[DLMF §5.2](https://dlmf.nist.gov/5.2), independently specified by the Weierstrass product
[DLMF (5.8.2)](https://dlmf.nist.gov/5.8.E2). Its definition does not evaluate Gamma or an
inverse at a pole. We prove the recurrence, entire differentiability, and the derivatives at
its zeros directly; the Weierstrass product itself is not proved here. -/

/-- The entire reciprocal Gamma function, with a simple zero at each nonpositive integer. -/
noncomputable def reciprocalGamma (s : ℂ) : ℂ := by
  classical
  exact if hs : ∀ n : ℕ, s ≠ -n then
    Checked.inv (Gamma s hs) (isUnit_iff_ne_zero.mpr (Gamma_ne_zero hs))
  else 0

theorem reciprocalGamma_eq_inv {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) :
    reciprocalGamma s = Checked.inv (Gamma s hs) (isUnit_iff_ne_zero.mpr (Gamma_ne_zero hs)) := by
  simp only [reciprocalGamma, dite_eq_left hs]

open scoped Classical in
/-- Every extension of regular Gamma yields the same reciprocal function when inverted on
the regular domain and assigned the specified zeros outside it. -/
theorem reciprocalGamma_eq_of_eq_on_regular (g : ℂ → ℂ)
    (hg : ∀ s hs, g s = Gamma s hs) (s : ℂ) :
    reciprocalGamma s = if hs : ∀ n : ℕ, s ≠ -n then
      Checked.inv (g s) (isUnit_iff_ne_zero.mpr (by rw [hg s hs]; exact Gamma_ne_zero hs))
    else 0 := by
  classical
  by_cases hs : ∀ n : ℕ, s ≠ -n
  · simp only [reciprocalGamma, dite_eq_left hs]
    exact inv_inj₀.mpr (hg s hs).symm
  · simp only [reciprocalGamma, dite_eq_right hs]

@[simp]
theorem reciprocalGamma_neg_nat (n : ℕ) : reciprocalGamma (-n) = 0 := by
  exact dite_eq_right (by intro h; exact h n rfl)

@[simp]
theorem reciprocalGamma_zero : reciprocalGamma 0 = 0 := by
  simpa only [Nat.cast_zero, neg_zero] using reciprocalGamma_neg_nat 0

@[simp]
theorem reciprocalGamma_one : reciprocalGamma 1 = 1 := by
  rw [reciprocalGamma_eq_inv (by intro n; exact_mod_cast (by omega : (1 : ℤ) ≠ -n))]
  simp only [Gamma_one, inv_one₀]

@[simp, grind =]
theorem reciprocalGamma_eq_zero_iff (s : ℂ) :
    reciprocalGamma s = 0 ↔ ∃ n : ℕ, s = -n := by
  by_cases hs : ∀ n : ℕ, s ≠ -n
  · rw [reciprocalGamma_eq_inv hs]
    simp only [inv_ne_zero, false_iff, not_exists]
    exact hs
  · push Not at hs
    obtain ⟨n, rfl⟩ := hs
    simp

theorem reciprocalGamma_ne_zero {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) :
    reciprocalGamma s ≠ 0 := by
  rw [reciprocalGamma_eq_inv hs]
  exact inv_ne_zero

theorem reciprocalGamma_mul_Gamma {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) :
    reciprocalGamma s * Gamma s hs = 1 := by
  rw [reciprocalGamma_eq_inv hs, inv_mul_cancel₀]

theorem Gamma_mul_reciprocalGamma {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) :
    Gamma s hs * reciprocalGamma s = 1 := by
  rw [mul_comm, reciprocalGamma_mul_Gamma hs]

/-- Euler's reflection formula for the entire reciprocal Gamma function. -/
theorem reciprocalGamma_mul_reciprocalGamma_one_sub (s : ℂ) :
    reciprocalGamma s * reciprocalGamma (1 - s) = sin (π * s) / (π : ℂ) := by
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
  by_cases hsin : sin (π * s) = 0
  · rw [hsin, zero_div, mul_eq_zero, reciprocalGamma_eq_zero_iff, reciprocalGamma_eq_zero_iff]
    have h : ¬ (∀ k : ℤ, s ≠ k) := fun h ↦ sin_pi_mul_ne_zero_iff_not_int.mpr h hsin
    have hg := not_and_or.mp (mt Gamma_regular_and_one_sub_iff_not_int.mp h)
    push Not at hg
    exact hg
  · have h := sin_pi_mul_ne_zero_iff_not_int.mp hsin
    obtain ⟨hs, hs'⟩ := Gamma_regular_and_one_sub_iff_not_int.mpr h
    apply mul_right_cancel₀ (mul_ne_zero (Gamma_ne_zero hs) (Gamma_ne_zero hs'))
    calc
      reciprocalGamma s * reciprocalGamma (1 - s) * (Gamma s hs * Gamma (1 - s) hs') = 1 := by
        rw [mul_mul_mul_comm, reciprocalGamma_mul_Gamma hs, reciprocalGamma_mul_Gamma hs', one_mul]
      _ = sin (π * s) / (π : ℂ) * (Gamma s hs * Gamma (1 - s) hs') := by
        rw [Gamma_mul_Gamma_one_sub s h]
        field_simp

/-- The reciprocal Gamma recurrence holds everywhere, including at its zeros. -/
theorem reciprocalGamma_eq_self_mul_reciprocalGamma_add_one (s : ℂ) :
    reciprocalGamma s = s * reciprocalGamma (s + 1) := by
  by_cases hs : ∀ n : ℕ, s ≠ -n
  · have hs1 := Gamma_regular_add_one hs
    apply mul_right_cancel₀ (Gamma_ne_zero hs)
    calc
      reciprocalGamma s * Gamma s hs = 1 := reciprocalGamma_mul_Gamma hs
      _ = reciprocalGamma (s + 1) * Gamma (s + 1) hs1 := (reciprocalGamma_mul_Gamma hs1).symm
      _ = _ := by rw [Gamma_add_one s hs]; ring
  · push Not at hs
    obtain ⟨n, rfl⟩ := hs
    cases n with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, zero_mul]
      exact reciprocalGamma_zero
    | succ n =>
      rw [reciprocalGamma_neg_nat,
        show -(↑(n + 1) : ℂ) + 1 = -n by push_cast; ring, reciprocalGamma_neg_nat, mul_zero]

theorem reciprocalGamma_add_one {s : ℂ} (hs : s ≠ 0) :
    reciprocalGamma (s + 1) = reciprocalGamma s / s := by
  rw [eq_div_iff, mul_comm, ← reciprocalGamma_eq_self_mul_reciprocalGamma_add_one]

/-- On the right half-plane, the checked inverse of Gamma gives the derivative of its
reciprocal. The proof transports the derivative from its actual domain and uses no pole values. -/
theorem differentiableAt_reciprocalGamma_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ reciprocalGamma s := by
  obtain ⟨g, hg⟩ := exists_Gamma_extension
  have hGamma := differentiableAt_Gamma_extension hg (Gamma_regular_of_re_pos hs)
  have hu : IsUnit (g s) := by
    rw [hg s (Gamma_regular_of_re_pos hs)]
    exact (Gamma_ne_zero_of_re_pos hs).isUnit
  have hinv (z : ℂ) (hz : 0 < z.re) (hu : IsUnit (g z)) :
      reciprocalGamma z = Checked.inv (g z) hu := by
    rw [reciprocalGamma_eq_of_eq_on_regular g hg, dite_eq_left (Gamma_regular_of_re_pos hz)]
  obtain ⟨d, hd⟩ := hGamma.inv hu
  have hdom : {z : ℂ | IsUnit (g z)} ∈ 𝓝 s :=
    hGamma.continuousAt.eventually (Units.isOpen.mem_nhds hu)
  have heq : ∀ᶠ z : {z : ℂ | IsUnit (g z)} in 𝓝 ⟨s, hu⟩,
      reciprocalGamma z = (↑z.property.unit⁻¹ : ℂ) := by
    filter_upwards [((continuous_re.comp continuous_subtype_val).tendsto ⟨s, hu⟩).eventually
      (eventually_gt_nhds hs)] with z hz
    exact hinv z hz z.property
  have hcenter : reciprocalGamma s = (↑hu.unit⁻¹ : ℂ) := hinv s hs hu
  have hrec : DifferentiableAt ℂ
      (fun z : {z : ℂ | IsUnit (g z)} ↦ reciprocalGamma z) ⟨s, hu⟩
      (fun z ↦ (z : ℂ)) := by
    refine ⟨d, HasFDerivAt.of_isLittleOTVS ?_⟩
    apply hd.isLittleOTVS.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [heq] with z hz
    simp only [hz, hcenter]
  exact DifferentiableAt.of_restrict (f := reciprocalGamma) (s := {z : ℂ | IsUnit (g z)})
    (x := ⟨s, hu⟩) (coord := id) hrec hdom

/-- The reciprocal Gamma function is differentiable everywhere, including at the poles of Gamma. -/
@[fun_prop]
theorem differentiable_reciprocalGamma : Differentiable ℂ reciprocalGamma := fun s ↦ by
  rcases exists_nat_gt (-s.re) with ⟨n, hs⟩
  induction n generalizing s with
  | zero =>
    rw [Nat.cast_zero, neg_lt_zero] at hs
    exact differentiableAt_reciprocalGamma_of_re_pos hs
  | succ n ihn =>
    rw [funext reciprocalGamma_eq_self_mul_reciprocalGamma_add_one]
    specialize ihn (s + 1) (by rwa [add_re, one_re, neg_add', sub_lt_iff_lt_add, ← Nat.cast_succ])
    exact differentiableAt_id.mul (ihn.comp s (f := fun s => s + 1) <|
      differentiableAt_id.add_const (1 : ℂ))

theorem analyticOnNhd_reciprocalGamma : AnalyticOnNhd ℂ reciprocalGamma univ :=
  differentiable_reciprocalGamma.differentiableOn.analyticOnNhd isOpen_univ

/-- The zeros of reciprocal Gamma are simple; the derivative at `-n` is `(-1)^n n!`. -/
theorem hasDerivAt_reciprocalGamma_neg_nat (n : ℕ) :
    HasDerivAt reciprocalGamma ((-1 : ℂ) ^ n * n !) (-n) := by
  induction n with
  | zero =>
    have hd : HasDerivAt (fun z : ℂ ↦ reciprocalGamma (z + 1)) (deriv reciprocalGamma 1) 0 :=
      HasDerivAt.comp_add_const 0 1
        (by simpa only [zero_add] using (differentiable_reciprocalGamma 1).hasDerivAt)
    rw [funext reciprocalGamma_eq_self_mul_reciprocalGamma_add_one]
    simpa only [Nat.cast_zero, neg_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, zero_add, reciprocalGamma_one, id_eq, zero_mul, add_zero] using
      (hasDerivAt_id (0 : ℂ)).fun_mul hd
  | succ n ih =>
    have hshift : -(↑(n + 1) : ℂ) + 1 = -n := by push_cast; ring
    have hprev : HasDerivAt reciprocalGamma ((-1 : ℂ) ^ n * n !) (-(↑(n + 1) : ℂ) + 1) :=
      hshift.symm ▸ ih
    have hd := (hasDerivAt_id (-(↑(n + 1) : ℂ))).fun_mul
      (HasDerivAt.comp_add_const _ 1 hprev)
    have hcoef : (-1 : ℂ) ^ (n + 1) * ((n + 1)! : ℕ) =
        -(↑(n + 1) : ℂ) * ((-1 : ℂ) ^ n * n !) := by
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      ring
    rw [funext reciprocalGamma_eq_self_mul_reciprocalGamma_add_one, hcoef]
    simpa only [hshift, reciprocalGamma_neg_nat, mul_zero, zero_add, id_eq] using hd

theorem deriv_reciprocalGamma_neg_nat (n : ℕ) :
    deriv reciprocalGamma (-n) = (-1 : ℂ) ^ n * n ! :=
  (hasDerivAt_reciprocalGamma_neg_nat n).deriv

theorem deriv_reciprocalGamma_neg_nat_ne_zero (n : ℕ) :
    deriv reciprocalGamma (-n) ≠ 0 := by
  rw [deriv_reciprocalGamma_neg_nat]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (Nat.cast_ne_zero.mpr n.factorial_ne_zero)

lemma betaIntegral_eq_Gamma_mul_div (u v : ℂ) (hu : 0 < u.re) (hv : 0 < v.re) :
    betaIntegral u v hu hv = Checked.div
      (Gamma u (Gamma_regular_of_re_pos hu) * Gamma v (Gamma_regular_of_re_pos hv))
      (Gamma (u + v) (Gamma_regular_of_re_pos (by rw [add_re]; exact add_pos hu hv)))
      (Gamma_ne_zero_of_re_pos (by simpa only [add_re] using add_pos hu hv)).isUnit := by
  rw [Gamma_mul_Gamma_eq_betaIntegral hu hv,
      mul_div_cancel_left₀]

end Complex

end ReciprocalGamma

section Doubling

/-!
## The doubling formula for Gamma

The reciprocal identity holds everywhere by analytic continuation from the positive
real axis. The scalar identity holds where `2s` is regular, as in
[DLMF (5.5.5)](https://dlmf.nist.gov/5.5.E5).
-/


namespace Real

theorem Gamma_regular_of_two_mul {s : ℝ} (hs : ∀ n : ℕ, 2 * s ≠ -n) (n : ℕ) :
    s ≠ -n := fun h ↦ hs (2 * n) (by push_cast; linear_combination 2 * h)

theorem Gamma_regular_add_half_of_two_mul {s : ℝ} (hs : ∀ n : ℕ, 2 * s ≠ -n) (n : ℕ) :
    s + 1 / 2 ≠ -n := fun h ↦ hs (2 * n + 1) (by push_cast; linear_combination 2 * h)

end Real

namespace Complex

theorem Gamma_regular_of_two_mul {s : ℂ} (hs : ∀ n : ℕ, 2 * s ≠ -n) (n : ℕ) :
    s ≠ -n := fun h ↦ hs (2 * n) (by push_cast; linear_combination 2 * h)

theorem Gamma_regular_add_half_of_two_mul {s : ℂ} (hs : ∀ n : ℕ, 2 * s ≠ -n) (n : ℕ) :
    s + 1 / 2 ≠ -n := fun h ↦ hs (2 * n + 1) (by push_cast; linear_combination 2 * h)

private theorem Gamma_duplication_ofReal_iff {s : ℝ} (hs : ∀ n : ℕ, 2 * s ≠ -n)
    (hc : ∀ n : ℕ, 2 * (s : ℂ) ≠ -n) :
    Real.Gamma s (Real.Gamma_regular_of_two_mul hs) *
        Real.Gamma (s + 1 / 2) (Real.Gamma_regular_add_half_of_two_mul hs) =
      Real.Gamma (2 * s) hs * (2 : ℝ) ^ (1 - 2 * s) * √π ↔
    Gamma s (Gamma_regular_of_two_mul hc) *
        Gamma ((s : ℂ) + 1 / 2) (Gamma_regular_add_half_of_two_mul hc) =
      Gamma (2 * (s : ℂ)) hc * (2 : ℂ) ^ (1 - 2 * (s : ℂ)) * ↑(√π) := by
  have hhalf : ((s + 1 / 2 : ℝ) : ℂ) = (s : ℂ) + 1 / 2 := by push_cast; rfl
  have htwo : ((2 * s : ℝ) : ℂ) = 2 * (s : ℂ) := by push_cast; rfl
  rw [← ofReal_inj, ofReal_mul, ofReal_mul, ofReal_mul, ← Gamma_ofReal, ← Gamma_ofReal,
    ← Gamma_ofReal, Gamma_congr (ht := Gamma_regular_add_half_of_two_mul hc) hhalf,
    Gamma_congr (ht := hc) htwo, ofReal_cpow zero_le_two, ofReal_sub, ofReal_one,
    htwo, ofReal_ofNat]

/-- Legendre's duplication formula for the entire reciprocal Gamma function. -/
theorem reciprocalGamma_mul_reciprocalGamma_add_half (s : ℂ) :
    reciprocalGamma s * reciprocalGamma (s + 1 / 2) =
      reciprocalGamma (2 * s) * (2 : ℂ) ^ (2 * s - 1) / ↑(√π) := by
  suffices (fun z => reciprocalGamma z * reciprocalGamma (z + 1 / 2)) =
      (fun z => reciprocalGamma (2 * z) * (2 : ℂ) ^ (2 * z - 1) / ↑(√π)) from
    congr_fun this s
  have h1 : AnalyticOnNhd ℂ
      (fun z : ℂ => reciprocalGamma z * reciprocalGamma (z + 1 / 2)) univ := by
    refine DifferentiableOn.analyticOnNhd ?_ isOpen_univ
    refine (differentiable_reciprocalGamma.mul ?_).differentiableOn
    exact differentiable_reciprocalGamma.comp (differentiable_id.add (differentiable_const _))
  have h2 : AnalyticOnNhd ℂ
      (fun z => reciprocalGamma (2 * z) * (2 : ℂ) ^ (2 * z - 1) / ↑(√π)) univ := by
    have hR : Differentiable ℂ (fun z : ℂ ↦ reciprocalGamma (2 * z)) :=
      differentiable_reciprocalGamma.comp (differentiable_id.const_mul _)
    have hpow : Differentiable ℂ (fun z : ℂ ↦ (2 : ℂ) ^ (2 * z - 1)) := fun t ↦
      ((differentiableAt_id (x := t)).const_mul 2 |>.sub_const 1).const_cpow (Or.inl two_ne_zero)
    have hsqrt : (↑(√π) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr pi_pos)
    exact ((hR.mul hpow).div_const _ (hd := hsqrt.isUnit)).differentiableOn.analyticOnNhd
      isOpen_univ
  have h3 : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 1) (𝓝[≠] 1) := by
    rw [tendsto_nhdsWithin_iff]; constructor
    · exact tendsto_nhdsWithin_of_tendsto_nhds continuous_ofReal.continuousAt
    · exact eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht => ofReal_ne_one.mpr ht)
  refine AnalyticOnNhd.eq_of_frequently_eq h1 h2 (h3.frequently ?_)
  refine ((Eventually.filter_mono nhdsWithin_le_nhds) ?_).frequently
  refine (eventually_gt_nhds zero_lt_one).mp (Eventually.of_forall fun t ht => ?_)
  have hreal := Real.Gamma_regular_of_pos (mul_pos two_pos ht)
  have httwo : ∀ n : ℕ, 2 * (t : ℂ) ≠ -n := fun n h ↦ hreal n (by exact_mod_cast h)
  have ht' := Gamma_regular_of_two_mul httwo
  have hthalf := Gamma_regular_add_half_of_two_mul httwo
  have hgamma := (Gamma_duplication_ofReal_iff hreal httwo).mp
    (Real.Gamma_mul_Gamma_add_half_of_pos ht)
  have hp : (2 : ℂ) ^ (2 * (t : ℂ) - 1) * (2 : ℂ) ^ (1 - 2 * (t : ℂ)) = 1 := by
    rw [← cpow_add _ _ two_ne_zero, show 2 * (t : ℂ) - 1 + (1 - 2 * t) = 0 by ring, cpow_zero]
  have hsqrt : (↑(√π) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr pi_pos)
  apply mul_right_cancel₀ (mul_ne_zero (Gamma_ne_zero ht') (Gamma_ne_zero hthalf))
  rw [mul_mul_mul_comm, reciprocalGamma_mul_Gamma ht', reciprocalGamma_mul_Gamma hthalf,
    one_mul, hgamma]
  calc
    1 = (reciprocalGamma (2 * (t : ℂ)) * Gamma (2 * (t : ℂ)) httwo) *
        ((2 : ℂ) ^ (2 * (t : ℂ) - 1) * (2 : ℂ) ^ (1 - 2 * (t : ℂ))) := by
      rw [reciprocalGamma_mul_Gamma httwo, hp, one_mul]
    _ = _ := by field_simp

/-- Legendre's duplication formula on the regular domain of the doubled argument. -/
theorem Gamma_mul_Gamma_add_half (s : ℂ) (hs : ∀ n : ℕ, 2 * s ≠ -n) :
    Gamma s (Gamma_regular_of_two_mul hs) *
      Gamma (s + 1 / 2) (Gamma_regular_add_half_of_two_mul hs) =
        Gamma (2 * s) hs * (2 : ℂ) ^ (1 - 2 * s) * ↑(√π) := by
  let p : ℂ := (2 : ℂ) ^ (2 * s - 1)
  let q : ℂ := (2 : ℂ) ^ (1 - 2 * s)
  let r : ℂ := ↑(√π)
  have hr : r ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr pi_pos)
  have hpq : p * q = 1 := by
    dsimp only [p, q]
    rw [← cpow_add _ _ two_ne_zero, show 2 * s - 1 + (1 - 2 * s) = 0 by ring, cpow_zero]
  have hrec := reciprocalGamma_mul_reciprocalGamma_add_half s
  change reciprocalGamma s * reciprocalGamma (s + 1 / 2) = reciprocalGamma (2 * s) * p / r at hrec
  have h₀ := Gamma_regular_of_two_mul hs
  have h₁ := Gamma_regular_add_half_of_two_mul hs
  apply mul_left_cancel₀ (mul_ne_zero (reciprocalGamma_ne_zero h₀) (reciprocalGamma_ne_zero h₁))
  calc
    reciprocalGamma s * reciprocalGamma (s + 1 / 2) * (Gamma s h₀ * Gamma (s + 1 / 2) h₁) = 1 := by
      rw [mul_mul_mul_comm, reciprocalGamma_mul_Gamma h₀, reciprocalGamma_mul_Gamma h₁, one_mul]
    _ = (reciprocalGamma (2 * s) * Gamma (2 * s) hs) * (p * q) := by
      rw [reciprocalGamma_mul_Gamma hs, hpq, one_mul]
    _ = (reciprocalGamma s * reciprocalGamma (s + 1 / 2)) * (Gamma (2 * s) hs * q * r) := by
      rw [hrec]
      symm
      calc
        _ = (reciprocalGamma (2 * s) * p / r * (Gamma (2 * s) hs * q)) * r :=
          (mul_assoc _ _ _).symm
        _ = (reciprocalGamma (2 * s) * p * (Gamma (2 * s) hs * q) / r) * r := by
          rw [div_mul_eq_mul_div₀]
        _ = _ := by rw [div_mul_cancel₀]; ring

end Complex

namespace Real

open Complex

/-- Legendre's duplication formula on the regular domain of the doubled argument. -/
theorem Gamma_mul_Gamma_add_half (s : ℝ) (hs : ∀ n : ℕ, 2 * s ≠ -n) :
    Gamma s (Gamma_regular_of_two_mul hs) *
      Gamma (s + 1 / 2) (Gamma_regular_add_half_of_two_mul hs) =
        Gamma (2 * s) hs * (2 : ℝ) ^ (1 - 2 * s) * √π := by
  have hc : ∀ n : ℕ, 2 * (s : ℂ) ≠ -n := fun n h ↦ hs n (by exact_mod_cast h)
  exact (Complex.Gamma_duplication_ofReal_iff hs hc).mpr (Complex.Gamma_mul_Gamma_add_half s hc)

end Real

end Doubling
