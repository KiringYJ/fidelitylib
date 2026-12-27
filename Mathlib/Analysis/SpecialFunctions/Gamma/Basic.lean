/-
Copyright (c) 2022 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Loeffler
-/
module

public import Mathlib.Data.Nat.Monus.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# The Gamma function

This file defines the `Γ` function (of a real or complex variable `s`). We define this by Euler's
integral `Γ(s) = ∫ x in Ioi 0, exp (-x) * x ^ (s - 1)` in the range where this integral converges
(i.e., for `0 < s` in the real case, and `0 < re s` in the complex case).

The identity `Γ(s + 1) = s * Γ(s)` extends the integral uniquely to all arguments outside
the nonpositive integers. Both scalar functions take an explicit proof of regularity.
Use `GammaOn` for calculus on the open regular domain. The entire reciprocal function is
constructed in `Mathlib.Analysis.SpecialFunctions.Gamma.Beta`.

## Gamma function: main statements (complex case)

* `Complex.Gamma`: the `Γ` function (of a complex variable).
* `Complex.Gamma_eq_integral`: for `0 < re s`, `Γ(s)` agrees with Euler's integral.
* `Complex.Gamma_add_one`: for all regular `s : ℂ`, we have `Γ (s + 1) = s Γ(s)`.
* `Complex.Gamma_nat_eq_factorial`: for all `n : ℕ` we have `Γ (n + 1) = n!`.

## Gamma function: main statements (real case)

* `Real.Gamma`: the `Γ` function (of a real variable).
* Real counterparts of all the properties of the complex Gamma function listed above:
  `Real.Gamma_eq_integral`, `Real.Gamma_add_one`, `Real.Gamma_nat_eq_factorial`.

## Tags

Gamma
-/

public section


noncomputable section


open Filter intervalIntegral Set Real MeasureTheory Asymptotics

open scoped Nat Topology ComplexConjugate

namespace Real

/-- Asymptotic bound for the `Γ` function integrand. -/
theorem Gamma_integrand_isLittleO (s : ℝ) :
    (fun x : ℝ => exp (-x) * x ^ s) =o[atTop] fun x : ℝ => exp (-(1 / 2) * x) := by
  simpa only [neg_one_mul] using
    isLittleO_exp_mul_rpow_of_lt s (a := -1) (b := -(1 / 2)) (by norm_num)

/-- The Euler integral for the `Γ` function converges for positive real `s`. -/
theorem GammaIntegral_convergent {s : ℝ} (h : 0 < s) :
    IntegrableOn (fun x : ℝ => exp (-x) * x ^ (s - 1)) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (@zero_le_one ℝ _ _ _ _), integrableOn_union]
  constructor
  · rw [← integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      ((intervalIntegrable_rpow' (by linarith)).continuousOn_mul continuousOn_id.neg.rexp)
  · exact integrable_of_isBigO_exp_neg one_half_pos
      (continuousOn_id.neg.rexp.mul (continuousOn_id.rpow_const (by grind)))
      (Gamma_integrand_isLittleO _).isBigO

end Real

namespace Complex

/- Technical note: In defining the Gamma integrand exp (-x) * x ^ (s - 1) for s complex, we have to
make a choice between ↑(Real.exp (-x)), Complex.exp (↑(-x)), and Complex.exp (-↑x), all of which are
equal but not definitionally so. We use the first of these throughout. -/
/-- The integral defining the `Γ` function converges for complex `s` with `0 < re s`.

This is proved by reduction to the real case. -/
theorem GammaIntegral_convergent {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x => (-x).exp * x ^ (s - 1) : ℝ → ℂ) (Ioi 0) := by
  constructor
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    apply (continuous_ofReal.comp continuous_neg.rexp).continuousOn.mul
    apply continuousOn_of_forall_continuousAt
    intro x hx
    have : ContinuousAt (fun x : ℂ => x ^ (s - 1)) ↑x :=
      continuousAt_cpow_const <| ofReal_mem_slitPlane.2 hx
    exact ContinuousAt.comp this continuous_ofReal.continuousAt
  · rw [← hasFiniteIntegral_norm_iff]
    refine HasFiniteIntegral.congr (Real.GammaIntegral_convergent hs).2 ?_
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards with x hx
    rw [norm_mul, Complex.norm_of_nonneg <| le_of_lt <| exp_pos <| -x,
      norm_cpow_eq_rpow_re_of_pos hx _]
    simp

/-- The Euler integral converges exactly on the right half-plane. -/
theorem GammaIntegral_convergent_iff {s : ℂ} :
    IntegrableOn (fun x => (-x).exp * x ^ (s - 1) : ℝ → ℂ) (Ioi 0) ↔ 0 < s.re := by
  refine ⟨fun h ↦ ?_, GammaIntegral_convergent⟩
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (IntegrableOn.mono_set h.norm Ioc_subset_Ioi_self)
  have h₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (hi.continuousOn_mul Real.continuous_exp.continuousOn)
  have h₂ : IntegrableOn (fun x : ℝ ↦ x ^ (s.re - 1)) (Ioo 0 1) := by
    refine (h₁.mono_set Ioo_subset_Ioc_self).congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
      norm_cpow_eq_rpow_re_of_pos hx.1, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul, sub_re, one_re]
  have := (integrableOn_Ioo_rpow_iff zero_lt_one).mp h₂
  linarith

/-- Euler's integral for the `Γ` function (of a complex variable `s`), defined as
`∫ x in Ioi 0, exp (-x) * x ^ (s - 1)`.

See `Complex.GammaIntegral_convergent` for a proof of the convergence of the integral for
`0 < re s`. -/
@[expose] def GammaIntegral (s : ℂ) (hs : 0 < s.re) : ℂ :=
  integral (volume.restrict (Ioi 0)) (fun x : ℝ ↦ ↑(-x).exp * ↑x ^ (s - 1))
    (GammaIntegral_convergent hs).bochnerIntegralExists

theorem GammaIntegral_conj (s : ℂ) (hs : 0 < s.re) :
    GammaIntegral (conj s) hs = conj (GammaIntegral s hs) := by
  rw [GammaIntegral, GammaIntegral, ← integral_conj (GammaIntegral_convergent hs)]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    (GammaIntegral_convergent (s := conj s) hs).bochnerIntegralExists
  rw [map_mul, conj_ofReal, cpow_def_of_ne_zero (ofReal_ne_zero.mpr (ne_of_gt hx)),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr (ne_of_gt hx)), ← exp_conj, map_mul,
    ← ofReal_log (le_of_lt hx), conj_ofReal, map_sub, map_one]

theorem GammaIntegral_ofReal (s : ℝ) (hs : 0 < s) :
    GammaIntegral ↑s hs =
      ↑(integral (volume.restrict (Ioi 0)) (fun x : ℝ ↦ Real.exp (-x) * x ^ (s - 1))
        (Real.GammaIntegral_convergent hs).bochnerIntegralExists) := by
  have : ∀ r : ℝ, Complex.ofReal r = @RCLike.ofReal ℂ _ r := fun r => rfl
  rw [GammaIntegral]
  conv_rhs => rw [this, ← _root_.integral_ofReal (Real.GammaIntegral_convergent hs)]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
    (GammaIntegral_convergent (s := ↑s) hs).bochnerIntegralExists
  intro x hx; dsimp only
  conv_rhs => rw [← this]
  rw [ofReal_mul, ofReal_cpow (mem_Ioi.mp hx).le]
  simp

@[simp]
theorem GammaIntegral_one : GammaIntegral 1 (by simp) = 1 := by
  simpa only [← ofReal_one, GammaIntegral_ofReal, ofReal_inj, sub_self, rpow_zero,
    mul_one] using integral_exp_neg_Ioi_zero

end Complex

/-! Now we establish the recurrence relation `Γ(s + 1) = s * Γ(s)` using integration by parts. -/


namespace Complex

section GammaRecurrence

/-- The Euler integrand is integrable on every bounded interval for positive real part. -/
theorem Gamma_integrand_intervalIntegrable (s : ℂ) {X : ℝ} (hs : 0 < s.re) :
    IntervalIntegrable (fun x => (-x).exp * x ^ (s - 1) : ℝ → ℂ) volume 0 X :=
  (intervalIntegrable_cpow' (by rw [sub_re, one_re]; linarith)).continuousOn_mul
    (continuous_ofReal.comp continuous_neg.rexp).continuousOn

/-- The partial Euler integral, with convergence checked on the interval of integration. -/
@[expose] def partialGamma (s : ℂ) (X : ℝ)
    (h : IntervalIntegralExists (fun x : ℝ ↦ ↑(-x).exp * (x : ℂ) ^ (s - 1)) volume 0 X) : ℂ :=
  intervalIntegral (fun x : ℝ ↦ ↑(-x).exp * (x : ℂ) ^ (s - 1)) 0 X volume h

theorem tendsto_partialGamma {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun X : ℝ => partialGamma s X
      (Gamma_integrand_intervalIntegrable s hs).intervalIntegralExists) atTop
        (𝓝 <| GammaIntegral s hs) :=
  intervalIntegral_tendsto_integral_Ioi 0
    (hasBochnerIntegral_integral (GammaIntegral_convergent hs).bochnerIntegralExists) tendsto_id
    (Eventually.of_forall fun _ ↦ hasIntervalIntegral_intervalIntegral
      (Gamma_integrand_intervalIntegrable s hs).intervalIntegralExists)

/-- The recurrence relation for the indefinite version of the `Γ` function. -/
theorem partialGamma_add_one {s : ℂ} (hs : 0 < s.re) {X : ℝ} (hX : 0 ≤ X) :
    partialGamma (s + 1) X (Gamma_integrand_intervalIntegrable _ (by
      rw [add_re, one_re]; linarith)).intervalIntegralExists =
    s * partialGamma s X (Gamma_integrand_intervalIntegrable _ hs).intervalIntegralExists -
      (-X).exp * X ^ s := by
  have hI := Gamma_integrand_intervalIntegrable s hs (X := X)
  have hA : IntervalIntegrable (fun x : ℝ ↦ ↑(-x).exp * (x : ℂ) ^ s) volume 0 X := by
    simpa only [add_sub_cancel_right] using Gamma_integrand_intervalIntegrable (s + 1)
      (X := X) (by rw [add_re, one_re]; linarith)
  have hB : IntervalIntegrable (fun x : ℝ ↦
      ↑(-x).exp * (s * (x : ℂ) ^ (s - 1))) volume 0 X := by
    simpa only [mul_left_comm s] using hI.const_mul s
  simp only [partialGamma, add_sub_cancel_right]
  have F_der_I : ∀ x : ℝ, x ∈ Ioo 0 X → HasDerivAt (fun x => (-x).exp * x ^ s : ℝ → ℂ)
      (-((-x).exp * x ^ s) + (-x).exp * (s * x ^ (s - 1))) x := by
    intro x hx
    have d1 : HasDerivAt (fun y : ℝ => (-y).exp) (-(-x).exp) x := by
      simpa using! (hasDerivAt_neg x).exp
    have d2 : HasDerivAt (fun y : ℝ => (y : ℂ) ^ s) (s * x ^ (s - 1)) x := by
      have t := @HasDerivAt.cpow_const _ _ _ s (hasDerivAt_id ↑x) ?_
      · simpa only [mul_one] using! t.comp_ofReal
      · exact ofReal_mem_slitPlane.2 hx.1
    simpa only [ofReal_neg, neg_mul] using! d1.ofReal_comp.mul d2
  have cont := (continuous_ofReal.comp continuous_neg.rexp).mul (continuous_ofReal_cpow_const hs)
  have int_eval := integral_eq_sub_of_hasDerivAt_of_le hX cont.continuousOn F_der_I
    (hA.neg.add hB)
  apply_fun fun x : ℂ => -x at int_eval
  have hnA : IntervalIntegralExists (fun x : ℝ ↦ -(↑(-x).exp * (x : ℂ) ^ s)) volume 0 X :=
    hA.neg.intervalIntegralExists
  rw [intervalIntegral.integral_add hnA hB.intervalIntegralExists,
    intervalIntegral.integral_neg hA.intervalIntegralExists, neg_add, neg_neg] at int_eval
  rw [eq_sub_of_add_eq int_eval, sub_neg_eq_add, neg_sub, add_comm, add_sub]
  have hn : s ≠ 0 := by contrapose! hs; rw [hs, zero_re]
  simp only [Pi.mul_apply, Function.comp_apply, ofReal_zero, zero_cpow hn, mul_zero, add_zero,
    ← intervalIntegral.integral_const_mul s _ hI.intervalIntegralExists]
  congr with x
  ring

/-- The recurrence relation for Euler's integral. -/
theorem GammaIntegral_add_one {s : ℂ} (hs : 0 < s.re) :
    GammaIntegral (s + 1) (by rw [add_re, one_re]; linarith) = s * GammaIntegral s hs := by
  have h₁ : 0 < (s + 1).re := by rw [add_re, one_re]; linarith
  refine tendsto_nhds_unique (tendsto_partialGamma h₁) ?_
  have : (fun X : ℝ => s * partialGamma s X
      (Gamma_integrand_intervalIntegrable s hs).intervalIntegralExists -
      X ^ s * (-X).exp) =ᶠ[atTop] fun X ↦ partialGamma (s + 1) X
        (Gamma_integrand_intervalIntegrable _ h₁).intervalIntegralExists := by
    apply eventuallyEq_of_mem (Ici_mem_atTop (0 : ℝ))
    intro X hX
    dsimp only
    rw [partialGamma_add_one hs (mem_Ici.mp hX)]
    ring_nf
  refine Tendsto.congr' this ?_
  suffices Tendsto (fun X => -X ^ s * (-X).exp : ℝ → ℂ) atTop (𝓝 0) by
    simpa using! Tendsto.add (Tendsto.const_mul s (tendsto_partialGamma hs)) this
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have :
      (fun e : ℝ => ‖-(e : ℂ) ^ s * (-e).exp‖) =ᶠ[atTop] fun e : ℝ => e ^ s.re * (-1 * e).exp := by
    refine eventuallyEq_of_mem (Ioi_mem_atTop 0) ?_
    intro x hx; dsimp only
    rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hx,
      Complex.norm_of_nonneg (exp_pos (-x)).le, neg_mul, one_mul]
  exact (tendsto_congr' this).mpr (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ _ zero_lt_one)

end GammaRecurrence

/-! We continue Euler's integral by shifting a regular argument into the right half-plane. -/

section GammaDef

/-- The regular arguments of the Gamma function. -/
abbrev GammaDomain : Set ℂ := {s | ∀ n : ℕ, s ≠ -n}

theorem isOpen_GammaDomain : IsOpen GammaDomain := by
  have h : IsClosed (Set.range fun n : ℕ ↦ -(n : ℂ)) := by
    apply Topology.IsClosedEmbedding.isClosed_range
    refine Metric.isClosedEmbedding_of_pairwise_le_dist zero_lt_one ?_
    intro m n hmn
    simpa only [dist_neg_neg, ← ofReal_natCast, isometry_ofReal.dist_eq, Nat.dist_cast_real] using
      (Nat.pairwise_one_le_dist hmn)
  convert h.isOpen_compl using 1
  ext s
  simp [GammaDomain, eq_comm]

theorem Gamma_regular_add_one {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) (n : ℕ) : s + 1 ≠ -n := by
  intro h
  apply hs (n + 1)
  push_cast
  linear_combination h

theorem Gamma_regular_add_nat {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) (k n : ℕ) : s + k ≠ -n := by
  intro h
  apply hs (n + k)
  push_cast
  linear_combination h

/-- The right half-plane avoids every pole of Gamma. -/
theorem Gamma_regular_of_re_pos {s : ℂ} (hs : 0 < s.re) (n : ℕ) : s ≠ -n := by
  intro hn
  rw [hn, neg_re, natCast_re] at hs
  exact (not_lt_of_ge (neg_nonpos.mpr n.cast_nonneg)) hs

theorem Gamma_regular_conj {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) (n : ℕ) : conj s ≠ -n := by
  intro h
  exact hs n (by simpa using congrArg conj h)

private theorem GammaAux_bound (s : ℂ) (n : ℕ) (h : -s.re < ↑(n + 1)) :
    -(s + 1).re < ↑n := by
  rw [Nat.cast_succ] at h
  rw [add_re, one_re]
  linarith

/-- Shift a regular argument to Euler's integral. Every divisor here is nonzero. -/
private noncomputable def GammaAux :
    (n : ℕ) → (s : ℂ) → (∀ m : ℕ, s ≠ -m) → -s.re < ↑n → ℂ
  | 0, s, _, h => GammaIntegral s (by simpa using h)
  | n + 1, s, hs, h =>
    Checked.div (GammaAux n (s + 1) (Gamma_regular_add_one hs) (GammaAux_bound s n h)) s
      (show s ≠ 0 by simpa using hs 0).isUnit

private theorem GammaAux_succ (s : ℂ) (hs : ∀ m : ℕ, s ≠ -m) (n : ℕ) (h : -s.re < ↑n) :
    GammaAux n s hs h = GammaAux (n + 1) s hs
      (by rw [Nat.cast_succ]; linarith) := by
  induction n generalizing s with
  | zero =>
    have hp : 0 < s.re := by simpa using h
    simp only [GammaAux]
    rw [GammaIntegral_add_one hp, mul_comm, mul_div_cancel_right₀]
  | succ n ih =>
    have h' := ih (s + 1) (Gamma_regular_add_one hs) (GammaAux_bound s n h)
    rw [GammaAux, GammaAux, h']

private theorem GammaAux_floor (s : ℂ) : -s.re < ↑⌊1 - s.re⌋₊ := by
  simpa only [sub_sub_cancel_left] using Nat.sub_one_lt_floor (1 - s.re)

/-- The complex Gamma function, evaluated away from the nonpositive integers. -/
@[irreducible, pp_nodot] def Gamma (s : ℂ) (hs : ∀ n : ℕ, s ≠ -n) : ℂ :=
  GammaAux ⌊1 - s.re⌋₊ s hs (GammaAux_floor s)

/-- Gamma on its regular domain, in the inclusion coordinate. -/
abbrev GammaOn (s : GammaDomain) : ℂ := Gamma s s.property

theorem Gamma_congr {s t : ℂ} {hs : ∀ n : ℕ, s ≠ -n} {ht : ∀ n : ℕ, t ≠ -n}
    (h : s = t) : Gamma s hs = Gamma t ht := by subst t; rfl

/-- For results on ambient functions, a representative exists. Only its values on the
regular domain are specified. -/
theorem exists_Gamma_extension : ∃ g : ℂ → ℂ, ∀ z hz, g z = Gamma z hz := by
  refine ⟨Function.extend Subtype.val GammaOn 0, fun z hz ↦ ?_⟩
  exact Subtype.val_injective.extend_apply GammaOn 0 (⟨z, hz⟩ : GammaDomain)

private theorem Gamma_eq_GammaAux (s : ℂ) (hs : ∀ m : ℕ, s ≠ -m) (n : ℕ) (h : -s.re < ↑n) :
    Gamma s hs = GammaAux n s hs h := by
  have heq (m k : ℕ) (hm : -s.re < ↑m) :
      GammaAux m s hs hm = GammaAux (m + k) s hs
        (by rw [Nat.cast_add]; exact lt_add_of_lt_of_nonneg hm (Nat.cast_nonneg _)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [ih]
      exact GammaAux_succ _ _ _ _
  unfold Gamma
  rw [heq _ n, heq n ⌊1 - s.re⌋₊]
  congr 1
  exact Nat.add_comm _ _

/-- The recurrence holds at every regular argument. -/
@[grind =]
theorem Gamma_add_one (s : ℂ) (hs : ∀ m : ℕ, s ≠ -m) :
    Gamma (s + 1) (Gamma_regular_add_one hs) = s * Gamma s hs := by
  let n := ⌊1 - s.re⌋₊
  have t1 : -s.re < ↑(n + 1) := by
    rw [Nat.cast_succ]
    exact lt_add_of_lt_of_pos (GammaAux_floor s) one_pos
  rw [Gamma_eq_GammaAux s hs (n + 1) t1,
    Gamma_eq_GammaAux (s + 1) (Gamma_regular_add_one hs) n (GammaAux_bound s n t1),
    GammaAux, mul_div_cancel₀]

theorem Gamma_eq_integral {s : ℂ} (hs : 0 < s.re) :
    Gamma s (Gamma_regular_of_re_pos hs) = GammaIntegral s hs :=
  Gamma_eq_GammaAux s _ 0 (by norm_cast; linarith)

@[simp]
theorem Gamma_one : Gamma 1 (Gamma_regular_of_re_pos (by simp)) = 1 := by
  rw [Gamma_eq_integral (by simp), GammaIntegral_one]

theorem Gamma_nat_eq_factorial (n : ℕ) :
    Gamma (n + 1) (Gamma_regular_of_re_pos (by rw [add_re, natCast_re, one_re]; positivity)) =
      n ! := by
  induction n with
  | zero => simp
  | succ n hn =>
    rw [Gamma_add_one _ (Gamma_regular_of_re_pos (by rw [natCast_re]; positivity))]
    simp only [Nat.cast_succ, Nat.factorial_succ, Nat.cast_mul, hn]

@[simp]
theorem Gamma_ofNat_eq_factorial (n : ℕ) [(n + 1).AtLeastTwo] :
    Gamma (ofNat(n + 1) : ℂ) (by
      change ∀ k : ℕ, ((n + 1 : ℕ) : ℂ) ≠ -k
      apply Gamma_regular_of_re_pos
      rw [natCast_re]
      positivity) = n ! := by
  refine (Gamma_congr (t := (n : ℂ) + 1) ?_).trans (Gamma_nat_eq_factorial n)
  exact Nat.cast_succ _

theorem Gamma_conj (s : ℂ) (hreg : ∀ m : ℕ, s ≠ -m) :
    Gamma (conj s) (Gamma_regular_conj hreg) = conj (Gamma s hreg) := by
  have hc (n : ℕ) (s : ℂ) (hs : -s.re < ↑n) (hr : ∀ m : ℕ, s ≠ -m) :
      Gamma (conj s) (Gamma_regular_conj hr) = conj (Gamma s hr) := by
    induction n generalizing s with
    | zero =>
      have hp : 0 < s.re := by simpa using hs
      rw [Gamma_eq_integral (s := conj s) hp, Gamma_eq_integral hp, GammaIntegral_conj]
    | succ n ih =>
      have h : s ≠ 0 := by simpa using hr 0
      have h' := ih (s + 1) (GammaAux_bound s n hs) (Gamma_regular_add_one hr)
      have heq : conj (s + 1) = conj s + 1 := by rw [map_add, map_one]
      rw [Gamma_congr (ht := Gamma_regular_add_one (Gamma_regular_conj hr)) heq,
        Gamma_add_one _ (Gamma_regular_conj hr), Gamma_add_one _ hr, map_mul] at h'
      exact mul_left_cancel₀ ((map_ne_zero conj).mpr h) h'
  exact hc _ s (GammaAux_floor s) hreg

/-- Euler's integral after a positive scaling of its input. -/
lemma hasBochnerIntegral_cpow_mul_exp_neg_mul_Ioi {a : ℂ} {r : ℝ}
    (ha : 0 < a.re) (hr : 0 < r) :
    HasBochnerIntegral (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * exp (-(r * t)))
      ((1 / (r : ℂ)) ^ a * Gamma a (Gamma_regular_of_re_pos ha)) (volume.restrict (Ioi 0)) := by
  have aux : (1 / (r : ℂ)) ^ a = 1 / (r : ℂ) * (1 / (r : ℂ)) ^ (a - 1) := by
    nth_rewrite 2 [← cpow_one (1 / (r : ℂ))]
    rw [← cpow_add _ _ (one_div_ne_zero (ha := (ofReal_ne_zero.mpr hr.ne').isUnit)),
      add_sub_cancel]
  have h0 : HasBochnerIntegral (fun t : ℝ ↦ ↑(Real.exp (-t)) * (t : ℂ) ^ (a - 1))
      (Gamma a (Gamma_regular_of_re_pos ha)) (volume.restrict (Ioi (r * 0))) := by
    rw [mul_zero, Gamma_eq_integral ha]
    exact hasBochnerIntegral_integral (GammaIntegral_convergent ha).bochnerIntegralExists
  have h := (hasBochnerIntegral_comp_mul_left_Ioi _ _ hr h0).smul_of_comm
    ((1 / (r : ℂ)) ^ (a - 1))
  rw [aux, mul_assoc, mul_left_comm (1 / (r : ℂ))]
  have he : (1 / (r : ℂ)) * Gamma a (Gamma_regular_of_re_pos ha) =
      r⁻¹ • Gamma a (Gamma_regular_of_re_pos ha) := by
    rw [real_smul, ofReal_inv (hr := hr.ne'.isUnit), one_div₀]
  rw [he]
  refine h.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change (1 / (r : ℂ)) ^ (a - 1) * (↑(Real.exp (-(r * x))) *
    (↑(r * x) : ℂ) ^ (a - 1)) = _
  rw [mem_Ioi] at hx
  rw [ofReal_exp, ofReal_neg, ofReal_mul, mul_left_comm,
    mul_cpow_ofReal_nonneg hr.le hx.le, ← mul_assoc ((1 / (r : ℂ)) ^ (a - 1)), one_div₀,
    ← ofReal_inv (hr := hr.ne'.isUnit), ← mul_cpow_ofReal_nonneg (inv_pos.mpr hr).le hr.le,
    ← ofReal_mul r⁻¹, inv_mul_cancel₀, ofReal_one, one_cpow, one_mul, mul_comm]

/-- Expresses the integral over `Ioi 0` of `t ^ (a - 1) * exp (-(r * t))` in terms of the Gamma
function, for complex `a`. -/
lemma integral_cpow_mul_exp_neg_mul_Ioi {a : ℂ} {r : ℝ} (ha : 0 < a.re) (hr : 0 < r) :
    integral (volume.restrict (Ioi 0)) (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * exp (-(r * t)))
      (hasBochnerIntegral_cpow_mul_exp_neg_mul_Ioi ha hr).bochnerIntegralExists =
        (1 / (r : ℂ)) ^ a * Gamma a (Gamma_regular_of_re_pos ha) :=
  (hasBochnerIntegral_cpow_mul_exp_neg_mul_Ioi ha hr).integral_eq

end GammaDef

end Complex

namespace Real


/-- The regular arguments of the Gamma function. -/
abbrev GammaDomain : Set ℝ := {s | ∀ n : ℕ, s ≠ -n}

theorem isOpen_GammaDomain : IsOpen GammaDomain := by
  have h : IsClosed (Set.range fun n : ℕ ↦ -(n : ℝ)) := by
    apply Topology.IsClosedEmbedding.isClosed_range
    refine Metric.isClosedEmbedding_of_pairwise_le_dist zero_lt_one ?_
    intro m n hmn
    simpa only [dist_neg_neg, Nat.dist_cast_real] using
      (Nat.pairwise_one_le_dist hmn)
  convert h.isOpen_compl using 1
  ext s
  simp [GammaDomain, eq_comm]

theorem Gamma_regular_add_one {s : ℝ} (hs : ∀ n : ℕ, s ≠ -n) (n : ℕ) : s + 1 ≠ -n := by
  intro h
  apply hs (n + 1)
  push_cast
  linear_combination h

theorem Gamma_regular_add_nat {s : ℝ} (hs : ∀ n : ℕ, s ≠ -n) (k n : ℕ) : s + k ≠ -n := by
  intro h
  apply hs (n + k)
  push_cast
  linear_combination h

/-- Every positive argument is regular for the real Gamma function. -/
theorem Gamma_regular_of_pos {s : ℝ} (hs : 0 < s) (n : ℕ) : s ≠ -n :=
  ne_of_gt (lt_of_le_of_lt (neg_nonpos.mpr n.cast_nonneg) hs)

theorem _root_.Complex.Gamma_regular_ofReal {s : ℝ} (hs : ∀ n : ℕ, s ≠ -n)
    (n : ℕ) : (s : ℂ) ≠ -n := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Ne, Complex.ofReal_inj]
  exact hs n

/-- The real Gamma function, evaluated away from the nonpositive integers. -/
@[pp_nodot, expose] def Gamma (s : ℝ) (hs : ∀ n : ℕ, s ≠ -n) : ℝ :=
  (Complex.Gamma s (Complex.Gamma_regular_ofReal hs)).re

/-- Gamma on its regular domain, in the inclusion coordinate. -/
abbrev GammaOn (s : GammaDomain) : ℝ := Gamma s s.property

theorem Gamma_congr {s t : ℝ} {hs : ∀ n : ℕ, s ≠ -n} {ht : ∀ n : ℕ, t ≠ -n}
    (h : s = t) : Gamma s hs = Gamma t ht := by subst t; rfl

/-- For results on ambient functions, a representative exists. Only its values on the
regular domain are specified. -/
theorem exists_Gamma_extension : ∃ g : ℝ → ℝ, ∀ z hz, g z = Gamma z hz := by
  refine ⟨Function.extend Subtype.val GammaOn 0, fun z hz ↦ ?_⟩
  exact Subtype.val_injective.extend_apply GammaOn 0 (⟨z, hz⟩ : GammaDomain)

theorem Gamma_eq_integral {s : ℝ} (hs : 0 < s) :
    Gamma s (Gamma_regular_of_pos hs) = integral (volume.restrict (Ioi 0))
      (fun x : ℝ ↦ exp (-x) * x ^ (s - 1)) (GammaIntegral_convergent hs).bochnerIntegralExists := by
  rw [Gamma, Complex.Gamma_eq_integral (RCLike.ofReal_pos.mp hs), Complex.GammaIntegral_ofReal,
    Complex.ofReal_re]

theorem Gamma_add_one {s : ℝ} (hs : ∀ n : ℕ, s ≠ -n) :
    Gamma (s + 1) (Gamma_regular_add_one hs) = s * Gamma s hs := by
  have heq : (↑(s + 1) : ℂ) = (s : ℂ) + 1 := by simp
  rw [Gamma, Gamma,
    Complex.Gamma_congr (ht := Complex.Gamma_regular_add_one (Complex.Gamma_regular_ofReal hs)) heq,
    Complex.Gamma_add_one _ (Complex.Gamma_regular_ofReal hs), Complex.re_ofReal_mul]

@[simp]
theorem Gamma_one : Gamma 1 (Gamma_regular_of_pos zero_lt_one) = 1 := by
  rw [Gamma, Complex.Gamma_congr (ht := Complex.Gamma_regular_of_re_pos (by simp))
    Complex.ofReal_one, Complex.Gamma_one, Complex.one_re]

theorem _root_.Complex.Gamma_ofReal (s : ℝ) (hs : ∀ n : ℕ, s ≠ -n) :
    Complex.Gamma (s : ℂ) (Complex.Gamma_regular_ofReal hs) = Gamma s hs := by
  rw [Gamma, eq_comm, ← Complex.conj_eq_iff_re, ← Complex.Gamma_conj]
  exact Complex.Gamma_congr (Complex.conj_ofReal _)

theorem Gamma_nat_eq_factorial (n : ℕ) :
    Gamma (n + 1) (Gamma_regular_of_pos (by positivity)) = n ! := by
  rw [← Complex.ofReal_inj, ← Complex.Gamma_ofReal, Complex.ofReal_natCast]
  exact (Complex.Gamma_congr (by push_cast; rfl)).trans (Complex.Gamma_nat_eq_factorial n)

@[simp]
theorem Gamma_ofNat_eq_factorial (n : ℕ) [(n + 1).AtLeastTwo] :
    Gamma (ofNat(n + 1) : ℝ) (by
      change ∀ k : ℕ, ((n + 1 : ℕ) : ℝ) ≠ -k
      exact Gamma_regular_of_pos (by positivity)) = n ! := by
  refine (Gamma_congr (t := (n : ℝ) + 1) ?_).trans (Gamma_nat_eq_factorial n)
  exact Nat.cast_succ _

theorem Gamma_pos_of_pos {s : ℝ} (hs : 0 < s) : 0 < Gamma s (Gamma_regular_of_pos hs) := by
  rw [Gamma_eq_integral hs]
  have : (Function.support fun x : ℝ => exp (-x) * x ^ (s - 1)) ∩ Ioi 0 = Ioi 0 := by
    rw [inter_eq_right]
    intro x hx
    rw [Function.mem_support]
    exact mul_ne_zero (exp_pos _).ne' (rpow_pos_of_pos hx _).ne'
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ (GammaIntegral_convergent hs)]
  · rw [this, volume_Ioi, ← ENNReal.ofReal_zero]
    exact ENNReal.ofReal_lt_top
  · refine eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi) ?_
    exact fun x hx => (mul_pos (exp_pos _) (rpow_pos_of_pos hx _)).le

/-- On its regular domain, Gamma is positive at every nonnegative argument. -/
theorem Gamma_pos_of_nonneg {s : ℝ} (hs : 0 ≤ s) (hr : ∀ n : ℕ, s ≠ -n) :
    0 < Gamma s hr :=
  Gamma_pos_of_pos (lt_of_le_of_ne hs (Ne.symm (by simpa using hr 0 : s ≠ 0)))

open Complex in
/-- Euler's integral after a positive real scaling. -/
lemma hasBochnerIntegral_rpow_mul_exp_neg_mul_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    HasBochnerIntegral (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-(r * t)))
      ((1 / r) ^ a * Gamma a (Gamma_regular_of_pos ha)) (volume.restrict (Ioi 0)) := by
  have h := (hasBochnerIntegral_cpow_mul_exp_neg_mul_Ioi (a := ↑a) ha hr).continuousLinearMap
    reCLM
  have he : (1 / (r : ℂ)) ^ (a : ℂ) *
      Complex.Gamma a (Complex.Gamma_regular_ofReal (Gamma_regular_of_pos ha)) =
      ↑((1 / r) ^ a * Gamma a (Gamma_regular_of_pos ha)) := by
    rw [ofReal_mul, ofReal_cpow (by positivity), ofReal_div, ofReal_one,
      Gamma_ofReal a (Gamma_regular_of_pos ha)]
  rw [he, reCLM_apply, ofReal_re] at h
  refine h.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Function.comp_apply, reCLM_apply, ← ofReal_one, ← ofReal_sub, ← ofReal_cpow ht.le,
    ← ofReal_mul, ← ofReal_neg, ← ofReal_exp, ← ofReal_mul, ofReal_re]

open Complex in
/-- Expresses the integral over `Ioi 0` of `t ^ (a - 1) * exp (-(r * t))`, for positive real `r`,
in terms of the Gamma function. -/
lemma integral_rpow_mul_exp_neg_mul_Ioi {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    integral (volume.restrict (Ioi 0)) (fun t : ℝ ↦ t ^ (a - 1) * exp (-(r * t)))
      (hasBochnerIntegral_rpow_mul_exp_neg_mul_Ioi ha hr).bochnerIntegralExists =
        (1 / r) ^ a * Gamma a (Gamma_regular_of_pos ha) :=
  (hasBochnerIntegral_rpow_mul_exp_neg_mul_Ioi ha hr).integral_eq

open Lean.Meta Qq Mathlib.Meta.Positivity in
/-- The `positivity` extension which identifies expressions of the form `Gamma a`. -/
@[positivity Gamma (_ : ℝ) _]
meta def _root_.Mathlib.Meta.Positivity.evalGamma : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(Gamma $a $ha) =>
    match ← core q(inferInstance) (some q(inferInstance)) a with
    | .positive pa =>
      assertInstancesCommute
      pure (.positive q(Gamma_pos_of_pos $pa))
    | .nonnegative pa =>
      assertInstancesCommute
      pure (.positive q(Gamma_pos_of_nonneg $pa $ha))
    | _ => pure .none
  | _, _, _ => throwError "failed to match on Gamma application"

/-- The real Gamma function is nonzero at all regular points. -/
theorem Gamma_ne_zero {s : ℝ} (hs : ∀ m : ℕ, s ≠ -m) : Gamma s hs ≠ 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-s)
  induction n generalizing s with
  | zero =>
    have hp : 0 < s := by simpa using hn
    exact (Gamma_pos_of_pos hp).ne'
  | succ n ih =>
    have h := ih (Gamma_regular_add_one hs) (by rw [Nat.cast_succ] at hn; linarith)
    rw [Gamma_add_one hs, mul_ne_zero_iff] at h
    exact h.2

end Real
