/-
Copyright (c) 2024 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.NumberTheory.LSeries.Convergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Complex.HalfPlane

/-!
# Differentiability and derivatives of L-series

## Main results

* We show that the `LSeries` of `f` is differentiable at `s` when `re s` is greater than
  the abscissa of absolute convergence of `f` (`LSeries_hasDerivAt`) and that its derivative
  there is the negative of the series with coefficients `log * f` (`LSeries_deriv`).

* We prove similar results for iterated derivatives (`LSeries_iteratedDeriv`).

* Every function agreeing with the series on the open half-plane of absolute convergence
  is holomorphic there (`LSeries_analyticOnNhd`). The derivative formulas need agreement
  only in a neighbourhood of the evaluation point.

## Implementation notes

We introduce `LSeries.logMul` as an abbreviation for the point-wise product `log * f`, to avoid
the problem that this expression does not type-check.
-/

public section

open Complex LSeries

/-!
### The derivative of an L-series
-/

/-- The (point-wise) product of `log : ℕ → ℂ` with `f`. -/
noncomputable abbrev LSeries.logMul (f : ℕ → ℂ) (n : ℕ) : ℂ := log n * f n

/-- The derivative of the terms of an L-series. -/
lemma LSeries.hasDerivAt_term (f : ℕ → ℂ) (n : ℕ) (s : ℂ) :
    HasDerivAt (fun z ↦ term f z n) (-(term (logMul f) s n)) s := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hasDerivAt_const]
  let p : ℕ+ := ⟨n, Nat.pos_of_ne_zero hn⟩
  have hf (z : ℂ) : term f z n = f n * (n : ℂ) ^ (-z) := term_eq_mul_cpow_neg f z p
  have hg : term (logMul f) s n = logMul f n * (n : ℂ) ^ (-s) :=
    term_eq_mul_cpow_neg (logMul f) s p
  simp_rw [hf, hg]
  have hd := (hasDerivAt_neg' s).const_cpow (c := (n : ℂ))
    (Or.inl (Nat.cast_ne_zero.mpr hn))
  convert HasDerivAt.const_mul (f n) hd using 1
  simp only [logMul]
  ring

open Filter Topology

/-- On a neighbourhood where `F` represents the series, termwise differentiation
gives the derivative of `F`. -/
private lemma LSeries.derivative_sum {f : ℕ → ℂ} {s : ℂ}
    (h : abscissaOfAbsConv f < s.re) {F : ℂ → ℂ}
    (hF : ∀ᶠ z in 𝓝 s, LSeriesHasSum f z (F z)) :
    DifferentiableAt ℂ F s ∧ LSeriesHasSum (logMul f) s (-deriv F s) := by
  -- The L-series of `f` is summable at some real `x < re s`.
  obtain ⟨x, hxs, hf⟩ := LSeriesSummable_lt_re_of_abscissaOfAbsConv_lt_re h
  obtain ⟨y, hxy, hys⟩ := exists_between hxs
  -- We work in the right half-plane `y < re z`, for some `y` such that `x < y < re s`, on which
  -- we have a uniform summable bound on `‖term f z ·‖`.
  obtain ⟨U, hU, hUo, hs⟩ := mem_nhds_iff.mp hF
  let S : Set ℂ := {z | y < z.re} ∩ U
  have h₀ : Summable (fun n ↦ ‖term f x n‖) := summable_norm_iff.mpr hf
  have h₁ (n) : DifferentiableOn ℂ (term f · n) S :=
    fun z _ ↦ (hasDerivAt_term f n _).differentiableAt.differentiableWithinAt
  have h₂ : IsOpen S := (isOpen_lt continuous_const continuous_re).inter hUo
  have h₃ (n z) (hz : z ∈ S) : ‖term f z n‖ ≤ ‖term f x n‖ :=
    norm_term_le_of_re_le_re f (by simpa using! (hxy.trans hz.1).le) n
  have h₄ (z) (hz : z ∈ S) : HasSum (fun n ↦ term f z n) (F z) := hU hz.2
  have hs' : s ∈ S := ⟨hys, hs⟩
  have H := hasSum_deriv_of_summable_norm h₀ h₁ h₂ h₃ h₄ hs'
  simp_rw [(hasDerivAt_term f _ _).deriv] at H
  refine ⟨(differentiableOn_tsum_of_summable_norm h₀ h₁ h₂ h₃ h₄).differentiableAt
    (h₂.mem_nhds hs'), ?_⟩
  simpa only [LSeriesHasSum, neg_neg] using! H.neg

/-- Multiplication of the coefficients by `log` preserves convergence in the open half-plane. -/
lemma LSeriesSummable_logMul_of_lt_re {f : ℕ → ℂ} {s : ℂ} (h : abscissaOfAbsConv f < s.re) :
    LSeriesSummable (logMul f) s := by
  obtain ⟨F, hF⟩ := LSeries.exists_representative f
  refine (derivative_sum h (F := F) ?_).2.LSeriesSummable
  filter_upwards [(isOpen_re_gt_EReal _).mem_nhds h] with z hz
  exact hF z (LSeriesSummable_of_abscissaOfAbsConv_lt_re hz)

/-- Differentiate any function represented locally by the L-series. -/
lemma LSeries_hasDerivAt {f : ℕ → ℂ} {s : ℂ} (h : abscissaOfAbsConv f < s.re)
    {F : ℂ → ℂ} (hF : ∀ᶠ z in 𝓝 s, LSeriesHasSum f z (F z)) :
    HasDerivAt F (-LSeries (logMul f) s (LSeriesSummable_logMul_of_lt_re h)) s := by
  obtain ⟨hd, he⟩ := derivative_sum h hF
  rw [he.LSeries_eq, neg_neg]
  exact hd.hasDerivAt

/-- A function on a subtype that agrees locally with the series has the same derivative
in the ambient coordinate. This applies to analytic continuations on their regular domains. -/
lemma LSeries_hasDerivAt_subtype {f : ℕ → ℂ} {D : Set ℂ} {s : D}
    (h : abscissaOfAbsConv f < s.val.re) {G : D → ℂ}
    (hG : ∀ᶠ z in 𝓝 s, LSeriesHasSum f z.val (G z)) :
    HasDerivAt G (-LSeries (logMul f) s (LSeriesSummable_logMul_of_lt_re h)) s Subtype.val := by
  obtain ⟨F, hF⟩ := LSeries.exists_representative f
  have hF' : ∀ᶠ z in 𝓝 s.val, LSeriesHasSum f z (F z) := by
    filter_upwards [(isOpen_re_gt_EReal _).mem_nhds h] with z hz
    exact hF z (LSeriesSummable_of_abscissaOfAbsConv_lt_re hz)
  have hd := LSeries_hasDerivAt h hF'
  have he : G =ᶠ[𝓝 s] (fun z ↦ F z.val) := by
    filter_upwards [hG] with z hz
    exact HasSum.unique hz (hF z hz.LSeriesSummable)
  have hsub : HasDerivAt (fun z : D ↦ F z)
      (-LSeries (logMul f) s (LSeriesSummable_logMul_of_lt_re h)) s Subtype.val :=
    hasDerivAt_iff_hasFDerivAt.mpr <| hd.hasFDerivAt.comp_tendsto Subtype.val
      ((continuous_subtype_val.tendsto s).prodMap (tendsto_pure_pure Subtype.val s))
  refine hasDerivAt_iff_hasFDerivAt.mpr <| HasFDerivAt.of_isLittleO ?_
  refine hsub.hasFDerivAt.isLittleO.congr' ?_ EventuallyEq.rfl
  filter_upwards [he] with z hz
  rw [hz, he.eq_of_nhds]

/-- The derivative is the negative of the L-series with coefficients multiplied by `log`. -/
lemma LSeries_deriv {f : ℕ → ℂ} {s : ℂ} (h : abscissaOfAbsConv f < s.re)
    {F : ℂ → ℂ} (hF : ∀ᶠ z in 𝓝 s, LSeriesHasSum f z (F z)) :
    deriv F s = -LSeries (logMul f) s (LSeriesSummable_logMul_of_lt_re h) :=
  (LSeries_hasDerivAt h hF).deriv

/-- Differentiating a representative on the half-plane gives the negative of any
representative of the logarithmically weighted series there. -/
lemma LSeries_deriv_eqOn {f : ℕ → ℂ} {F G : ℂ → ℂ}
    (hF : ∀ z : ℂ, abscissaOfAbsConv f < z.re → LSeriesHasSum f z (F z))
    (hG : ∀ z : ℂ, abscissaOfAbsConv f < z.re → LSeriesHasSum (logMul f) z (G z)) :
    {s | abscissaOfAbsConv f < s.re}.EqOn (deriv F) (-G) := by
  intro s hs
  have he := (isOpen_re_gt_EReal _).mem_nhds hs
  exact (LSeries_deriv hs (Eventually.mono he hF)).trans (congrArg Neg.neg (hG s hs).LSeries_eq)

/-- The abscissa of absolute convergence of the point-wise product of `log` and `f`
is the same as that of `f`. -/
@[simp]
lemma LSeries.abscissaOfAbsConv_logMul {f : ℕ → ℂ} :
    abscissaOfAbsConv (logMul f) = abscissaOfAbsConv f := by
  apply le_antisymm <;> refine abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun s hs ↦ ?_
  · exact LSeriesSummable_logMul_of_lt_re <| by simp [hs]
  · refine (LSeriesSummable_of_abscissaOfAbsConv_lt_re <| by simp [hs])
      |>.norm.of_norm_bounded_eventually_nat (g := fun n ↦ ‖term (logMul f) s n‖) ?_
    filter_upwards [Filter.eventually_ge_atTop <| max 1 (Nat.ceil (Real.exp 1))] with n hn
    have hn₀ : n ≠ 0 := by omega
    have hnorm : ‖term (logMul f) s n‖ = ‖log (n : ℂ)‖ * ‖term f s n‖ := by
      rw [term_of_ne_zero hn₀, term_of_ne_zero hn₀, logMul, mul_div_assoc₀, norm_mul]
    rw [hnorm]
    refine le_mul_of_one_le_left (norm_nonneg (term f s n)) ?_
    rw [← natCast_log, norm_real]
    refine le_trans ?_ (Real.le_norm_self _)
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (Nat.ceil_le.mp ((le_max_right _ _).trans hn))

/-!
### Higher derivatives of L-series
-/

/-- The abscissa of absolute convergence of the point-wise product of a power of `log` and `f`
is the same as that of `f`. -/
@[simp]
lemma LSeries.absicssaOfAbsConv_logPowMul {f : ℕ → ℂ} {m : ℕ} :
    abscissaOfAbsConv (logMul^[m] f) = abscissaOfAbsConv f := by
  induction m with
  | zero => simp
  | succ n ih => simp [ih, Function.iterate_succ', Function.comp_def,
      -Function.comp_apply, -Function.iterate_succ]

/-- If `re s` is greater than the abscissa of absolute convergence of `f`, then
the `m`th derivative of this L-series is `(-1)^m` times the L-series of `log^m * f`. -/
lemma LSeries_iteratedDeriv {f : ℕ → ℂ} (m : ℕ) {s : ℂ} (h : abscissaOfAbsConv f < s.re)
    {F : ℂ → ℂ} (hF : ∀ᶠ z in 𝓝 s, LSeriesHasSum f z (F z)) :
    iteratedDeriv m F s = (-1) ^ m * LSeries (logMul^[m] f) s
      (LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using h)) := by
  induction m generalizing s with
  | zero => simpa using hF.self_of_nhds.LSeries_eq.symm
  | succ m ih =>
    obtain ⟨G, hG⟩ := LSeries.exists_representative (logMul^[m] f)
    have he : iteratedDeriv m F =ᶠ[𝓝 s] fun z ↦ (-1 : ℂ) ^ m * G z := by
      filter_upwards [(isOpen_re_gt_EReal _).mem_nhds h, eventually_eventually_nhds.mpr hF]
        with z hz hz'
      rw [ih hz hz', (hG z (LSeriesSummable_of_abscissaOfAbsConv_lt_re
        (by simpa using hz))).LSeries_eq]
    have hm : abscissaOfAbsConv (logMul^[m] f) < s.re := by simpa using h
    have hg : ∀ᶠ z in 𝓝 s, LSeriesHasSum (logMul^[m] f) z (G z) := by
      filter_upwards [(isOpen_re_gt_EReal _).mem_nhds hm] with z hz
      exact hG z (LSeriesSummable_of_abscissaOfAbsConv_lt_re hz)
    rw [iteratedDeriv_succ]
    dsimp only
    rw [he.deriv_eq, deriv_const_mul_field, LSeries_deriv hm hg]
    simp [pow_succ, Function.iterate_succ', -Function.iterate_succ]

/-!
### The L-series is holomorphic
-/

variable {f : ℕ → ℂ} {F : ℂ → ℂ}

/-- Every representative is differentiable in the open half-plane of absolute convergence. -/
lemma LSeries_differentiableOn
    (hF : ∀ z : ℂ, abscissaOfAbsConv f < z.re → LSeriesHasSum f z (F z)) :
    DifferentiableOn ℂ F {s | abscissaOfAbsConv f < s.re} :=
  fun _ hz ↦ (LSeries_hasDerivAt hz (Eventually.mono ((isOpen_re_gt_EReal _).mem_nhds hz) hF))
    |>.differentiableAt.differentiableWithinAt

/-- Every representative is holomorphic in the open half-plane of absolute convergence. -/
lemma LSeries_analyticOnNhd
    (hF : ∀ z : ℂ, abscissaOfAbsConv f < z.re → LSeriesHasSum f z (F z)) :
    AnalyticOnNhd ℂ F {s | abscissaOfAbsConv f < s.re} :=
  (LSeries_differentiableOn hF).analyticOnNhd <| isOpen_re_gt_EReal _

lemma LSeries_analyticOn
    (hF : ∀ z : ℂ, abscissaOfAbsConv f < z.re → LSeriesHasSum f z (F z)) :
    AnalyticOn ℂ F {s | abscissaOfAbsConv f < s.re} :=
  (LSeries_analyticOnNhd hF).analyticOn
