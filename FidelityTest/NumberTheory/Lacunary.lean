/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.NumberTheory.LSeries.Positivity
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Lacunary Dirichlet series at the boundary of absolute convergence

The coefficients are supported on the powers `2^k` for positive integers `k`. Both `1/k` and
`1/k²` give abscissa zero. Only the latter converges there, and its right difference quotients
have unbounded magnitude. For `exp (-√k)` every logarithmic moment converges at the boundary.
A local Taylor argument rules out a holomorphic germ at zero in both convergent examples.
-/

open Complex Filter Topology LSeries
open scoped ComplexOrder

noncomputable section

/- A local Taylor argument needs just one term at a time. After deleting that term the
remaining coefficients are still nonnegative, so the reflected remainder has nonnegative Taylor
coefficients. Thus a germ would bound every term a fixed distance to the left of zero. -/
private theorem term_bound {a : ℕ → ℂ} (ha : 0 ≤ a) (h₀ : LSeriesSummable a 0)
    {r : ℝ} (hr : 0 < r) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 r))
    (hs : ∀ z ∈ Metric.ball (0 : ℂ) r, 0 < z.re → LSeriesHasSum a z (F z)) :
    ∃ x : ℝ, 0 < x ∧ ∀ k : ℕ, ‖term a (-x) k‖ ≤ ‖F (-x)‖ := by
  let x := r / 5
  have hx : 0 < x := by unfold x; positivity
  have hx' : 4 * x < r := by unfold x; linarith
  have hxnorm : ‖(x : ℂ)‖ = x := Complex.norm_of_nonneg hx.le
  refine ⟨x, hx, fun k ↦ ?_⟩
  let b : ℕ → ℂ := fun n ↦ if n = k then 0 else a n
  have hb : 0 ≤ b := by
    intro n
    change 0 ≤ if n = k then (0 : ℂ) else a n
    split <;> first | exact le_rfl | exact ha n
  let G : ℂ → ℂ := fun z ↦ F z - term a z k
  have hbx : abscissaOfAbsConv b < x := by
    have hba : b =ᶠ[atTop] a := by
      filter_upwards [eventually_gt_atTop k] with i hi using ite_eq_right hi.ne'
    rw [abscissaOfAbsConv_congr' hba]
    exact h₀.abscissaOfAbsConv_le.trans_lt (by simpa using hx)
  have hG : ∀ᶠ z in 𝓝 (x : ℂ), LSeriesHasSum b z (G z) := by
    have hxmem : (x : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, hxnorm]
      linarith
    filter_upwards [Metric.isOpen_ball.eventually_mem hxmem,
      continuous_re.continuousAt.eventually (eventually_gt_nhds (show 0 < (x : ℂ).re from hx))]
      with z hz hz'
    refine (HasSum.sub (hs z hz hz') (hasSum_ite_eq k (term a z k))).congr_fun fun n ↦ ?_
    by_cases hn : n = k
    · subst n
      simp [term_def, b]
    · simp [term_def, b, hn]
  have hd : DifferentiableOn ℂ (fun z ↦ G (-z)) (Metric.ball (-(x : ℂ)) (3 * x)) := by
    refine (hF.sub (show DifferentiableOn ℂ (fun z ↦ term a z k) _ from
      fun z _ ↦ (hasDerivAt_term a k z).differentiableAt.differentiableWithinAt)).comp
      differentiable_neg.differentiableOn ?_
    intro z hz
    change -z ∈ Metric.ball (0 : ℂ) r
    rw [Metric.mem_ball, dist_zero_right, norm_neg]
    have h := dist_triangle z (-(x : ℂ)) 0
    rw [dist_zero_right, dist_zero_right, norm_neg, hxnorm] at h
    rw [Metric.mem_ball] at hz
    linarith
  have horder : -(x : ℂ) ≤ x := neg_le_self (zero_le_real.mpr hx.le)
  have hmem : (x : ℂ) ∈ Metric.ball (-(x : ℂ)) (3 * x) := by
    rw [Metric.mem_ball, dist_eq, sub_neg_eq_add]
    exact (norm_add_le _ _).trans_lt (by rw [hxnorm]; linarith)
  have hpos := hd.nonneg_of_iteratedDeriv_nonneg (fun n ↦ by
    rw [iteratedDeriv_comp_neg, neg_neg, smul_eq_mul]
    exact iteratedDeriv_alternating hb hbx n hG) horder hmem
  have hle : term a (-x) k ≤ F (-x) := sub_nonneg.mp hpos
  have ht : 0 ≤ term a (-x) k := by
    simpa using term_nonneg (ha k) (-x)
  have hnorm := Complex.norm_of_nonneg (Complex.nonneg_iff.mp ht).1
  rw [← eq_re_of_ofReal_le ht] at hnorm
  exact hnorm.le.trans ((Complex.le_def.mp hle).1.trans (re_le_norm _))

private def idx (k : ℕ+) : ℕ := 2 ^ (k : ℕ)

private theorem idx_inj : Function.Injective idx :=
  (Nat.pow_right_injective (a := 2) le_rfl).comp Subtype.val_injective

private def lac (w : ℕ+ → ℝ) : ℕ → ℂ :=
  Function.extend idx (fun k ↦ (w k : ℂ)) 0

private theorem lac_nonneg {w : ℕ+ → ℝ} (hw : ∀ k, 0 ≤ w k) : 0 ≤ lac w := by
  intro n
  by_cases hn : n ∈ Set.range idx
  · obtain ⟨k, rfl⟩ := hn
    simpa [lac, idx_inj.extend_apply] using hw k
  · simp [lac, Function.extend_apply' _ _ _ hn]

private theorem idx_pos (k : ℕ+) : 0 < idx k := by unfold idx; positivity

private theorem lac_norm {w : ℕ+ → ℝ} (hw : ∀ k, 0 ≤ w k) (s : ℂ) (k : ℕ+) :
    ‖term (lac w) s (idx k)‖ =
      w k * Real.exp (-(Real.log 2 * s.re) * (k : ℕ)) := by
  rw [norm_term_eq, dite_eq_right (idx_pos k).ne', lac, idx_inj.extend_apply,
    Complex.norm_of_nonneg (hw k), div_eq_iff,
    Real.rpow_def_of_pos (Nat.cast_pos.mpr (idx_pos k)), mul_assoc, ← Real.exp_add]
  simp only [idx, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  rw [show -(Real.log 2 * s.re) * (k : ℕ) + (k : ℕ) * Real.log 2 * s.re = 0 by ring,
    Real.exp_zero, mul_one]

private theorem lac_iff {w : ℕ+ → ℝ} (hw : ∀ k, 0 ≤ w k) (s : ℂ) :
    LSeriesSummable (lac w) s ↔
      Summable (fun k : ℕ+ ↦ w k * Real.exp (-(Real.log 2 * s.re) * (k : ℕ))) := by
  rw [LSeriesSummable, ← idx_inj.summable_iff, ← summable_norm_iff]
  · simp only [Function.comp_apply, lac_norm hw]
  · intro n hn
    simp [term_def, lac, Function.extend_apply' _ _ _ hn]

private theorem lac_zero {w : ℕ+ → ℝ} (hw : ∀ k, 0 ≤ w k) :
    LSeriesSummable (lac w) 0 ↔ Summable w := by
  simpa using lac_iff hw 0

private theorem lac_pos {w : ℕ+ → ℝ} (hw : ∀ k, 0 ≤ w k) (hw' : ∀ k, w k ≤ 1)
    {s : ℂ} (hs : 0 < s.re) : LSeriesSummable (lac w) s := by
  rw [lac_iff hw]
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hl hs)))
  refine .of_nonneg_of_le (fun k ↦ mul_nonneg (hw k) (Real.exp_pos _).le) (fun k ↦ ?_)
    (h.comp_injective PNat.coe_injective)
  rw [Function.comp_apply, ← Real.exp_nat_mul, mul_comm (-(Real.log 2 * s.re))]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (hw' k)

private def Grows (w : ℕ+ → ℝ) : Prop :=
  ∀ b : ℝ, 0 < b →
    Tendsto (fun k : ℕ+ ↦ w k * Real.exp (b * (k : ℕ))) atTop atTop

private theorem lac_large {w : ℕ+ → ℝ} (hw : ∀ k, 0 ≤ w k) (hg : Grows w)
    {s : ℂ} (hs : s.re < 0) (C : ℝ) : ∃ n, C < ‖term (lac w) s n‖ := by
  have h : 0 < -(Real.log 2 * s.re) :=
    neg_pos.mpr (mul_neg_of_pos_of_neg (Real.log_pos (by norm_num)) hs)
  obtain ⟨k, hk⟩ := ((hg _ h).eventually (eventually_gt_atTop C)).exists
  exact ⟨idx k, by rwa [lac_norm hw]⟩

private theorem lac_nonneg_re {w : ℕ+ → ℝ} (hw : ∀ k, 0 ≤ w k) (hg : Grows w)
    {s : ℂ} (hs : LSeriesSummable (lac w) s) : 0 ≤ s.re := by
  by_contra! ht
  have h := hs.norm
  obtain ⟨n, hn⟩ := lac_large hw hg ht (tsum fun n ↦ ‖term (lac w) s n‖)
  exact hn.not_ge (h.le_tsum n fun _ _ ↦ norm_nonneg _)

private theorem lac_abscissa {w : ℕ+ → ℝ} (hw : ∀ k, 0 ≤ w k) (hw' : ∀ k, w k ≤ 1)
    (hg : Grows w) : abscissaOfAbsConv (lac w) = 0 := by
  rw [← EReal.coe_zero]
  refine le_antisymm (abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    (fun y hy ↦ lac_pos hw hw' hy)) (le_sInf ?_)
  rintro _ ⟨y, hy, rfl⟩
  exact EReal.coe_le_coe_iff.mpr (lac_nonneg_re hw hg hy)

private theorem lac_no_germ {w : ℕ+ → ℝ} (hw : ∀ k, 0 ≤ w k) (hg : Grows w)
    (hsum : Summable w) {r : ℝ} (hr : 0 < r) (F : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 r)) :
    ¬ ∀ z ∈ Metric.ball (0 : ℂ) r, 0 < z.re → LSeriesHasSum (lac w) z (F z) := by
  intro hs
  obtain ⟨x, hx, hb⟩ := term_bound (lac_nonneg hw) ((lac_zero hw).mpr hsum) hr hF hs
  obtain ⟨n, hn⟩ := lac_large hw hg (s := -(x : ℂ)) (by simpa using hx) ‖F (-x)‖
  exact hn.not_ge (hb n)

private theorem cast_top : Tendsto (fun k : ℕ+ ↦ ((k : ℕ) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop

private def recip (p : ℕ) (k : ℕ+) := (((k : ℕ) : ℝ) ^ p)⁻¹

private theorem recip_nonneg (p : ℕ) (k : ℕ+) : 0 ≤ recip p k := by
  unfold recip
  positivity

private theorem recip_le (p : ℕ) (k : ℕ+) : recip p k ≤ 1 := by
  have hk : 1 ≤ ((k : ℕ) : ℝ) := Nat.one_le_cast.mpr k.pos
  exact inv_le_one_of_one_le₀ (one_le_pow₀ hk)

private theorem grows_recip (p : ℕ) : Grows (recip p) := by
  intro b hb
  have hden : ∀ k : ℕ+, IsUnit (((k : ℕ) : ℝ) ^ (p : ℝ)) :=
    fun k ↦ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr k.pos) _).ne'.isUnit
  have h := tendsto_exp_mul_div_rpow_atTop (p : ℝ) b hb _ cast_top (hden := hden)
  simpa only [Real.rpow_natCast, div_eq_mul_inv₀, recip, mul_comm] using h

example : abscissaOfAbsConv (lac (recip 1)) = 0 :=
  lac_abscissa (recip_nonneg 1) (recip_le 1) (grows_recip 1)

example : abscissaOfAbsConv (lac (recip 2)) = 0 :=
  lac_abscissa (recip_nonneg 2) (recip_le 2) (grows_recip 2)

example : ¬ LSeriesSummable (lac (recip 1)) 0 := by
  rw [lac_zero (recip_nonneg 1)]
  exact mt Real.summable_nat_pow_inv.mp (lt_irrefl 1)

example : LSeriesSummable (lac (recip 2)) 0 :=
  (lac_zero (recip_nonneg 2)).mpr (Real.summable_nat_pow_inv.mpr (by norm_num))

example {r : ℝ} (hr : 0 < r) (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F (Metric.ball 0 r)) :
    ¬ ∀ z ∈ Metric.ball (0 : ℂ) r, 0 < z.re → LSeriesHasSum (lac (recip 2)) z (F z) :=
  lac_no_germ (recip_nonneg 2) (grows_recip 2)
    (Real.summable_nat_pow_inv.mpr (by norm_num)) hr F hF

private def slow (k : ℕ+) : ℝ := Real.exp (-Real.sqrt (k : ℕ))

private theorem slow_nonneg (k : ℕ+) : 0 ≤ slow k := (Real.exp_pos _).le

private theorem grows_slow : Grows slow := by
  intro b hb
  have hb' : 0 < b / 2 := by positivity
  refine tendsto_atTop_mono' atTop ?_
    (Real.tendsto_exp_atTop.comp (cast_top.const_mul_atTop hb'))
  filter_upwards [(Real.tendsto_sqrt_atTop.comp cast_top).eventually
    (eventually_ge_atTop (2 / b))] with k hk
  change 2 / b ≤ Real.sqrt (k : ℕ) at hk
  rw [div_le_iff₀ hb] at hk
  change Real.exp (b / 2 * (k : ℕ)) ≤ slow k * Real.exp _
  rw [slow, ← Real.exp_add, Real.exp_le_exp]
  have h := mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg (k : ℕ))
  rw [← mul_assoc, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)] at h
  linarith

private theorem slow_moment (m : ℕ) :
    Summable (fun k : ℕ+ ↦ ((k : ℕ) : ℝ) ^ m * slow k) := by
  refine Summable.of_norm_bounded_eventually
    ((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)) ?_
  have hcast : Tendsto (fun k : ℕ+ ↦ ((k : ℕ) : ℝ)) cofinite atTop :=
    tendsto_natCast_atTop_atTop.comp (Nat.cofinite_eq_atTop ▸ PNat.coe_injective.tendsto_cofinite)
  have hlim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * (m + 2))).comp
    (Real.tendsto_sqrt_atTop.comp hcast)
  filter_upwards [hlim.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))] with k hk
  simp only [Function.comp_apply, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _), pow_add] at hk
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (slow_nonneg k)),
    le_div_iff₀ (pow_pos (Nat.cast_pos.mpr k.pos) _), mul_right_comm]
  exact hk

private theorem slow_sum : Summable slow := by
  simpa using slow_moment 0

example (s : ℂ) : LSeriesSummable (lac slow) s ↔ 0 ≤ s.re :=
  ⟨lac_nonneg_re slow_nonneg grows_slow, fun hs ↦
    ((lac_zero slow_nonneg).mpr slow_sum).of_re_le_re (by simpa using hs)⟩

example {r : ℝ} (hr : 0 < r) (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F (Metric.ball 0 r)) :
    ¬ ∀ z ∈ Metric.ball (0 : ℂ) r, 0 < z.re → LSeriesHasSum (lac slow) z (F z) :=
  lac_no_germ slow_nonneg grows_slow slow_sum hr F hF

private theorem weight_eq (m : ℕ) (a : ℕ → ℂ) (n : ℕ) :
    logMul^[m] a n = Complex.log (n : ℂ) ^ m * a n := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', logMul, ih, pow_succ', mul_assoc]

private theorem slow_weight (m : ℕ) : LSeriesSummable (logMul^[m] (lac slow)) 0 := by
  rw [LSeriesSummable, ← idx_inj.summable_iff, ← summable_norm_iff]
  · refine ((slow_moment m).mul_right (Real.log 2 ^ m)).congr fun k ↦ ?_
    simp only [Function.comp_apply, term_of_ne_zero (idx_pos k).ne', cpow_zero, div_one₀]
    rw [weight_eq,
      norm_mul, norm_pow, ← Complex.natCast_log, Complex.norm_of_nonneg (Real.log_natCast_nonneg _),
      lac, idx_inj.extend_apply, Complex.norm_of_nonneg (slow_nonneg k)]
    simp only [idx, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_pow]
    ring
  · intro n hn
    simp [term_def, weight_eq, lac, Function.extend_apply' _ _ _ hn]

example (m : ℕ) {F : ℂ → ℂ}
    (hF : ∀ z : ℂ, 0 ≤ z.re → LSeriesHasSum (logMul^[m] (lac slow)) z (F z)) :
    TendstoUniformlyOn (fun t : Finset ℕ ↦ fun z ↦ ∑ n ∈ t, term (logMul^[m] (lac slow)) z n)
      F atTop {z : ℂ | 0 ≤ z.re} :=
  tendstoUniformlyOn_tsum (slow_weight m).norm
    (fun n _ hz ↦ norm_term_le_of_re_le_re _ hz n) hF

-- The log moments give continuous boundary limits of all interior derivatives.
example (m : ℕ) {F : ℂ → ℂ}
    (hF : ∀ z : ℂ, 0 < z.re → LSeriesHasSum (lac slow) z (F z)) :
    ∃ G : ℂ → ℂ, ContinuousOn G {z : ℂ | 0 ≤ z.re} ∧
      (∀ z : ℂ, 0 ≤ z.re → LSeriesHasSum (logMul^[m] (lac slow)) z (G z)) ∧
      ∀ z : ℂ, 0 < z.re → iteratedDeriv m F z = (-1) ^ m * G z := by
  obtain ⟨G, hG⟩ := LSeries.exists_representative (logMul^[m] (lac slow))
  have hs (z : ℂ) (hz : 0 ≤ z.re) := hG z ((slow_weight m).of_re_le_re hz)
  refine ⟨G, ?_, hs, fun z hz ↦ ?_⟩
  · exact continuousOn_tsum
      (fun n z _ ↦ (hasDerivAt_term _ n z).continuousAt.continuousWithinAt)
      (slow_weight m).norm (fun n _ ht ↦ norm_term_le_of_re_le_re _ ht n) hs
  · have ha : abscissaOfAbsConv (lac slow) < z.re :=
      ((lac_zero slow_nonneg).mpr slow_sum).abscissaOfAbsConv_le.trans_lt
        (EReal.coe_lt_coe_iff.mpr hz)
    have he : ∀ᶠ s in 𝓝 z, LSeriesHasSum (lac slow) s (F s) :=
      (continuous_re.continuousAt.eventually (eventually_gt_nhds hz)).mono hF
    rw [LSeries_iteratedDeriv m ha he, (hs z hz.le).LSeries_eq]

/- The first logarithmic moment diverges for the square reciprocal. Finite subsums of
the right difference quotient already give arbitrarily large lower bounds. -/
private def valAt (k : ℕ+) (t : ℝ) : ℝ :=
  recip 2 k * Real.exp (-(((k : ℕ) : ℝ) * Real.log 2) * t)

private theorem valAt_sum {t : ℝ} {z : ℂ}
    (h : LSeriesHasSum (lac (recip 2)) t z) :
    HasSum (fun k ↦ valAt k t) z.re := by
  have hc : HasSum (term (lac (recip 2)) t ∘ idx) z := by
    refine (idx_inj.hasSum_iff ?_).mpr h
    intro n hn
    simp [term_def, lac, Function.extend_apply' _ _ _ hn]
  refine (Complex.hasSum_re hc).congr_fun fun k ↦ ?_
  have ht := term_nonneg (lac_nonneg (recip_nonneg 2) (idx k)) t
  have hnorm := Complex.norm_of_nonneg (Complex.nonneg_iff.mp ht).1
  rw [← eq_re_of_ofReal_le ht, lac_norm (recip_nonneg 2), ofReal_re] at hnorm
  rw [Function.comp_apply, ← hnorm, valAt]
  congr 2
  ring

private def quotient (k : ℕ+) (t : Set.Ioi (0 : ℝ)) : ℝ :=
  (t : ℝ)⁻¹ * (valAt k 0 - valAt k t)

private theorem quotient_lim (k : ℕ+) :
    Tendsto (quotient k) (comap (↑) (𝓝 (0 : ℝ))) (𝓝 (Real.log 2 * recip 1 k)) := by
  have hd : HasDerivAt (fun t ↦ valAt k 0 - valAt k t) (Real.log 2 * recip 1 k) 0 := by
    have hk : 0 < ((k : ℕ) : ℝ) := Nat.cast_pos.mpr k.pos
    have h := (((hasDerivAt_id' (0 : ℝ)).const_mul (-(((k : ℕ) : ℝ) * Real.log 2))).exp.const_mul
      (recip 2 k)).const_sub (valAt k 0)
    convert h using 1
    · rfl
    simp only [recip, pow_one, mul_zero, Real.exp_zero, one_mul, mul_one]
    field_simp
    ring
  simpa only [zero_add, sub_self, sub_zero, smul_eq_mul] using!
    hd.tendsto_slope_zero_right

example {F : ℝ → ℂ} (hF : ∀ t : ℝ, 0 ≤ t → LSeriesHasSum (lac (recip 2)) t (F t)) :
    Tendsto (fun t : Set.Ioi (0 : ℝ) ↦ (t : ℝ)⁻¹ * ((F 0).re - (F t).re))
      (comap (↑) (𝓝 (0 : ℝ))) atTop := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine tendsto_atTop.mpr fun C ↦ ?_
  obtain ⟨u, hu⟩ : ∃ u : Finset ℕ+, C < ∑ k ∈ u, Real.log 2 * recip 1 k := by
    by_contra! h
    have hs : Summable (fun k ↦ Real.log 2 * recip 1 k) :=
      summable_of_sum_le (fun k ↦ mul_nonneg hl.le (recip_nonneg 1 k)) h
    exact (lt_irrefl 1) (Real.summable_nat_pow_inv.mp ((summable_mul_left_iff hl.ne').mp hs))
  filter_upwards [(tendsto_finsetSum u (fun k _ ↦ quotient_lim k)).eventually_const_le hu]
    with t ht
  have hq : HasSum (fun k ↦ quotient k t) ((t : ℝ)⁻¹ * ((F 0).re - (F t).re)) :=
    ((valAt_sum (hF 0 le_rfl)).sub (valAt_sum (hF t t.2.le))).mul_left _
  apply ht.trans
  rw [← hq.tsum_eq]
  refine hq.summable.sum_le_tsum _ fun k _ ↦ ?_
  refine mul_nonneg (inv_nonneg.mpr t.2.le) (sub_nonneg.mpr ?_)
  simp only [valAt, mul_zero, Real.exp_zero, mul_one]
  exact mul_le_of_le_one_right (recip_nonneg 2 k) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) hl.le))
      t.2.le))
