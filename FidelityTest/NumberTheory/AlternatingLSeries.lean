/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.PSeries

/-!
# An analytic germ without summable logarithmic coefficients

At zero the series supported on powers of two with coefficients `(-1)^k / k^2` converges
absolutely. Its derivative on the open right half-plane extends across zero by the logarithm
series. A local primitive supplies the germ even though the weighted series diverges at zero.
-/

noncomputable section

open Complex Filter Set Metric LSeries
open scoped Topology

namespace AlternatingLSeries

private def index (k : ℕ) := 2 ^ (k + 1)

private lemma injective_index : Function.Injective index :=
  (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective.comp Nat.succ_injective

private def coeff : ℕ → ℂ :=
  Function.extend index (fun k ↦ (-1 : ℂ) ^ (k + 1) / ((k : ℂ) + 1) ^ 2) 0

private lemma coeff_at (k : ℕ) :
    coeff (index k) = (-1 : ℂ) ^ (k + 1) / ((k : ℂ) + 1) ^ 2 :=
  injective_index.extend_apply _ _ k

private lemma outside (z : ℂ) (n : ℕ) (hn : n ∉ range index) :
    term coeff z n = 0 ∧ term (logMul coeff) z n = 0 := by
  have h : coeff n = 0 := Function.extend_apply' _ _ _ hn
  by_cases hn' : n = 0 <;> simp [hn', logMul, h]

private lemma term_at_zero (k : ℕ) :
    (term coeff 0 ∘ index) k = (-1 : ℂ) ^ (k + 1) / ((k : ℂ) + 1) ^ 2 := by
  have h : index k ≠ 0 := by simp [index]
  simp [h, coeff_at]

private lemma norm_succ (k : ℕ) : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
  simpa using Complex.norm_natCast (k + 1)

private lemma summable_zero : LSeriesSummable coeff 0 := by
  refine (injective_index.summable_iff (fun n hn ↦ (outside 0 n hn).1)).mp ?_
  rw [← summable_norm_iff]
  have h := Real.summable_one_div_nat_add_one_rpow.mpr (by norm_num : (1 : ℝ) < 2)
  refine h.congr fun k ↦ ?_
  simp only [term_at_zero, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    norm_succ, Real.rpow_two]

private def q (z : ℂ) := exp (log 2 * -z)

private lemma weighted_term (k : ℕ) (z : ℂ) :
    (term (logMul coeff) z ∘ index) k =
      -(log 2 * ((-1) ^ (k + 2) * q z ^ (k + 1) / ((k : ℂ) + 1))) := by
  have h : 0 < index k := by unfold index; positivity
  have hl : log (index k : ℂ) = ((k : ℂ) + 1) * log 2 := by
    rw [← natCast_log, index, Nat.cast_pow, Real.log_pow]
    simp [ofReal_log (by norm_num : (0 : ℝ) ≤ 2)]
  have hq : (index k : ℂ) ^ (-z) = q z ^ (k + 1) := by
    rw [index, Nat.cast_pow, ← natCast_cpow_natCast_mul, cpow_nat_mul]
    simp [q, cpow_def_of_ne_zero]
  change term (logMul coeff) z (index k) = _
  have ht : term (logMul coeff) z (index k) =
      logMul coeff (index k) * (index k : ℂ) ^ (-z) :=
    term_eq_mul_cpow_neg _ _ ⟨index k, h⟩
  rw [ht, logMul, coeff_at, hl, hq,
    pow_succ (-1 : ℂ) (k + 1)]
  field_simp
  ring

private lemma not_summable_weighted : ¬LSeriesSummable (logMul coeff) 0 := by
  intro hs
  have hm := (injective_index.summable_iff (fun n hn ↦ (outside 0 n hn).2)).mpr hs
  have hlog : log 2 ≠ 0 := by
    have : (0 : ℝ) < (log 2).re := by
      rw [log_re]
      simpa using Real.log_pos (by norm_num : (1 : ℝ) < 2)
    exact fun h ↦ by simp [h] at this
  have h : Summable (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) := by
    refine (summable_mul_left_iff (norm_ne_zero_iff.mpr hlog)).mp (hm.norm.congr fun k ↦ ?_)
    simp only [weighted_term, norm_neg, norm_mul, norm_div, norm_pow, norm_one, one_pow,
      norm_succ, q, neg_zero, mul_zero, exp_zero, one_mul]
  have h' := Real.summable_one_div_nat_add_one_rpow (p := 1)
  simp only [Real.rpow_one] at h'
  exact lt_irrefl _ (h'.mp h)

private lemma domain (z : ℂ) : LSeriesSummable coeff z ↔ 0 ≤ z.re := by
  refine ⟨fun hz ↦ le_of_not_gt fun h ↦ not_summable_weighted
    (LSeriesSummable_logMul_of_lt_re (hz.abscissaOfAbsConv_le.trans_lt ?_)),
    fun hz ↦ summable_zero.of_re_le_re hz⟩
  simpa using h

private def slope (z : ℂ) := log 2 * log (1 + q z)

private lemma weighted_sum {z : ℂ} (hz : 0 < z.re) :
    LSeriesHasSum (logMul coeff) z (-slope z) := by
  have hq : ‖q z‖ < 1 := by
    rw [q, norm_exp, Real.exp_lt_one_iff]
    have h : log 2 = (Real.log 2 : ℂ) := by
      simp
    rw [h, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, neg_re]
    exact mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) (neg_lt_zero.mpr hz)
  exact (injective_index.hasSum_iff (fun n hn ↦ (outside z n hn).2)).mp
    (((hasSum_taylorSeries_log hq).mul_left (log 2)).neg.congr_fun (fun k ↦ weighted_term k z))

private lemma germ :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ HasDerivAt F (log 2 ^ 2) 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), 0 ≤ z.re → LSeriesHasSum coeff z (F z) := by
  have hc : Continuous (fun z ↦ 1 + q z) := by unfold q; fun_prop
  have hslit : 1 + q 0 ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    norm_num [q]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_slitPlane.preimage hc) 0
    (show (0 : ℂ) ∈ (fun z ↦ 1 + q z) ⁻¹' slitPlane from hslit)
  have hs : DifferentiableOn ℂ slope (ball 0 r) := by
    intro z hz
    have h : DifferentiableAt ℂ (fun z ↦ 1 + q z) z := by unfold q; fun_prop
    exact ((h.clog (hball hz)).const_mul (log 2)).differentiableWithinAt
  obtain ⟨G, hG⟩ := hs.isExactOn_ball
  obtain ⟨F, hF⟩ := LSeries.exists_representative coeff
  let U := ball (0 : ℂ) r ∩ {z : ℂ | 0 < z.re}
  have hU : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const continuous_re)
  have hconv : Convex ℝ U := (convex_ball _ _).inter (convex_halfSpace_re_gt _)
  have hd (z : ℂ) (hz : z ∈ U) : HasDerivAt F (slope z) z := by
    have hz' : abscissaOfAbsConv coeff < z.re :=
      summable_zero.abscissaOfAbsConv_le.trans_lt (by
        simpa using (show 0 < z.re from hz.2))
    have h := LSeries_hasDerivAt hz' (F := F) (by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact hF w ((domain w).mpr hw.2.le))
    rwa [(weighted_sum hz.2).LSeries_eq, neg_neg] at h
  obtain ⟨c, heq⟩ := hU.exists_eq_add_of_deriv_eq hconv.isPreconnected
    (show DifferentiableOn ℂ F U from fun z hz ↦
      (hd z hz).differentiableAt.differentiableWithinAt)
    (show DifferentiableOn ℂ G U from fun z hz ↦
      (hG z hz.1).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hd z hz).deriv.trans (hG z hz.1).deriv.symm)
  have hGc : DifferentiableOn ℂ (fun z ↦ G z + c) (ball 0 r) :=
    fun z hz ↦ ((hG z hz).add_const c).differentiableAt.differentiableWithinAt
  refine ⟨fun z ↦ G z + c, hGc.analyticAt (ball_mem_nhds _ hr), ?_, ?_⟩
  · have h : slope 0 = log 2 ^ 2 := by simp [slope, q, sq, one_add_one_eq_two]
    rw [← h]
    exact (hG 0 (mem_ball_self hr)).add_const c
  · have hf : ContinuousOn F {z : ℂ | 0 ≤ z.re} :=
      continuousOn_tsum (f := fun n z ↦ term coeff z n)
        (fun n z _ ↦ (hasDerivAt_term coeff n z).continuousAt.continuousWithinAt)
        (summable_norm_iff.mpr summable_zero)
        (fun n z hz ↦ norm_term_le_of_re_le_re coeff hz n)
        (fun z hz ↦ hF z ((domain z).mpr hz))
    have hclosed : EqOn F (fun z ↦ G z + c) (ball 0 r ∩ {z : ℂ | 0 ≤ z.re}) :=
      heq.of_subset_closure (hf.mono inter_subset_right)
        (hGc.continuousOn.mono inter_subset_left) (fun z hz ↦ ⟨hz.1, (show 0 < z.re from hz.2).le⟩)
        (by rw [← closure_setOfPred_lt_re]; exact isOpen_ball.inter_closure)
    filter_upwards [ball_mem_nhds (0 : ℂ) hr] with z hz hzr
    have h : F z = G z + c := hclosed ⟨hz, hzr⟩
    rw [← h]
    exact hF z ((domain z).mpr hzr)

private lemma nonzero : LSeries coeff 0 summable_zero ≠ 0 := by
  let f : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) ^ 2
  have hf : Antitone f := by
    intro k l hkl
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  have h := (injective_index.hasSum_iff (fun n hn ↦ (outside 0 n hn).1)).mpr
    summable_zero.LSeriesHasSum
  have hs : HasSum (fun k ↦ (-1 : ℝ) ^ k * f k) (-(LSeries coeff 0 summable_zero).re) := by
    refine (Complex.hasSum_re h).neg.congr_fun fun k ↦ ?_
    have he : (term coeff 0 ∘ index) k = ↑(-((-1 : ℝ) ^ k * f k)) := by
      simp only [term_at_zero, f, ofReal_neg, ofReal_mul, ofReal_div, ofReal_pow, ofReal_one,
        ofReal_add, ofReal_natCast, pow_succ (-1 : ℂ) k]
      ring
    rw [he, ofReal_re, neg_neg]
  have hle := hf.alternating_series_le_tendsto hs.tendsto_sum_nat 1
  intro h0
  norm_num [h0, Finset.sum_range_succ, f] at hle

-- Existence of a genuine analytic germ does not control an arbitrary representative.
example : ∃ F : ℂ → ℂ, (∀ z, LSeriesSummable coeff z → LSeriesHasSum coeff z (F z)) ∧
    ¬ ContinuousAt F 0 := by
  classical
  let F (z : ℂ) := if h : LSeriesSummable coeff z then LSeries coeff z h else 0
  refine ⟨F, fun z hz ↦ ?_, fun hc ↦ ?_⟩
  · simpa only [F, dite_eq_left hz] using hz.LSeriesHasSum
  · have he : EqOn F (fun _ ↦ 0) {z : ℂ | z.re < 0} := by
      intro z hz
      exact dite_eq_right (mt (domain z).mp (not_le.mpr hz))
    have hcl : (0 : ℂ) ∈ closure {z : ℂ | z.re < 0} := by simp
    have : (𝓝[{z : ℂ | z.re < 0}] (0 : ℂ)).NeBot := mem_closure_iff_clusterPt.mp hcl
    have hz : F 0 = 0 := tendsto_nhds_unique_of_eventuallyEq
      (hc.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds
      (he.eventuallyEq_of_mem self_mem_nhdsWithin)
    exact nonzero (by simpa only [F, dite_eq_left summable_zero] using hz)

-- Even at a point of ordinary convergence with a holomorphic continuation, the derivative
-- of the continuation need not be the ordinary sum of the log-weighted coefficients.
example : LSeriesSummable coeff 0 ∧ ¬LSeriesSummable (logMul coeff) 0 ∧
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧ HasDerivAt F (log 2 ^ 2) 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), 0 ≤ z.re → LSeriesHasSum coeff z (F z) :=
  ⟨summable_zero, not_summable_weighted, germ⟩

end AlternatingLSeries
