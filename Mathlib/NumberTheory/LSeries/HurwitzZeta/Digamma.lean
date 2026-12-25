/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.DigammaSeries
public import Mathlib.NumberTheory.LSeries.HurwitzZeta.Meromorphic
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The finite part of Hurwitz zeta and the digamma function

For normalized shifts `0 < b, c ≤ 1`, the difference of the Hurwitz sections at one equals
`ψ(c) - ψ(b)`. Two independent sum witnesses identify this value. On the Hurwitz side,
Tannery's theorem passes to the limit in a series of paired differences. On the Gamma side,
`Complex.hasSum_digamma_sub` uses the log-convexity and recurrence of Gamma.

`tendsto_hurwitzZeta_sub_one_div` gives the full complex limit after subtracting `1 / (s - 1)`.
The constant Laurent coefficient is the derivative of `hurwitzZeta₁` at one. It equals
the value of `hurwitzZetaRegularPart` there plus the derivative of `reciprocalGammaℝ`.
Use `exists_representative_Ioc` for a circle shift. In particular the zero class uses
the representative one, where digamma is defined.
-/

@[expose] public noncomputable section

open Set Filter Topology Complex

namespace HurwitzZeta

variable {b c : ℝ}

-- A positive normalized shift has no omitted term. Reindex before subtracting series.
private theorem hasSum_real_shift (hb : b ∈ Ioc 0 1) {x : ℝ} (hx : 1 < x) :
    HasSum (fun n : ℕ ↦ (((b + n) ^ (-x) : ℝ) : ℂ))
      (hurwitzZeta b x (by exact_mod_cast hx.ne')) := by
  let e : ℕ ≃ {n : ℕ // (n : ℝ) + b ≠ 0} :=
    (Equiv.subtypeUnivEquiv fun n : ℕ ↦ (add_pos_of_nonneg_of_pos n.cast_nonneg hb.1).ne').symm
  have hs : 1 < (x : ℂ).re := by simpa using hx
  have h := (isHurwitzZeta_hurwitzZeta b).hasSum (b := b) ⟨hb.1.le, hb.2⟩ rfl
    ⟨x, by exact_mod_cast hx.ne'⟩ hs
  apply (e.hasSum_iff.mpr h).congr_fun
  intro n
  have hn : 0 < b + n := add_pos_of_pos_of_nonneg hb.1 n.cast_nonneg
  have hu : IsUnit (((b + n : ℝ) : ℂ) ^ (x : ℂ)) :=
    (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hn.ne'))).isUnit
  rw [ofReal_cpow hn.le, ofReal_neg, cpow_neg _ _ (hxy := hu)]
  simp only [ofReal_add, ofReal_natCast, add_comm (b : ℂ), Function.comp_apply,
    hurwitzZetaTerm, one_div₀]
  rfl

private theorem tendsto_real_shift (hb : 0 < b) (n : ℕ) :
    Tendsto (fun x : ℝ ↦ (((b + n) ^ (-x) : ℝ) : ℂ)) (𝓝 1) (𝓝 (digammaSeriesTerm b hb n)) := by
  have hn : 0 < b + n := add_pos_of_pos_of_nonneg hb n.cast_nonneg
  have h := (continuous_ofReal.comp ((Real.continuous_const_rpow hn.ne').comp
    continuous_neg)).tendsto (1 : ℝ)
  simpa only [Function.comp_def, Real.rpow_neg_one _ (hx := hn.ne'.isUnit),
    ofReal_inv, ofReal_add, ofReal_natCast, digammaSeriesTerm] using h

-- Bound the first term separately. On the remaining terms the derivative in the base
-- has absolute value at most `2 * n ^ (-2)`, uniformly for `1 < x ≤ 2`.
private theorem pair_bound {b c : ℝ} (hb : b ∈ Ioc 0 1) (hc : c ∈ Ioc 0 1) :
    ∃ B : ℕ → ℝ, Summable B ∧ ∀ x ∈ Ioc (1 : ℝ) 2, ∀ n : ℕ,
      |(b + n) ^ (-x) - (c + n) ^ (-x)| ≤ B n := by
  let B : ℕ → ℝ := fun n ↦
    if n = 0 then b ^ (-2 : ℝ) + c ^ (-2 : ℝ) else 2 * (n : ℝ) ^ (-2 : ℝ)
  refine ⟨B, ?_, ?_⟩
  · rw [← summable_nat_add_iff 1]
    have h := (Real.summable_one_div_nat_add_one_rpow.mpr (one_lt_two : (1 : ℝ) < 2)).mul_left 2
    refine h.congr fun n ↦ ?_
    simp only [B, Nat.succ_ne_zero, ite_false, Nat.cast_add, Nat.cast_one]
    rw [Real.rpow_neg (by positivity : 0 ≤ (n : ℝ) + 1), one_div₀]
  intro x hx n
  by_cases hn : n = 0
  · subst n
    simp only [B, ite_true, Nat.cast_zero, add_zero]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (Real.rpow_nonneg hb.1.le _), abs_of_nonneg (Real.rpow_nonneg hc.1.le _)]
    exact add_le_add (Real.rpow_le_rpow_of_exponent_ge hb.1 hb.2 (neg_le_neg hx.2))
      (Real.rpow_le_rpow_of_exponent_ge hc.1 hc.2 (neg_le_neg hx.2))
  have h₁ : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hn' : 0 < (n : ℝ) := zero_lt_one.trans_le h₁
  have hd (t : ℝ) (ht : t ∈ Ici (n : ℝ)) :
      DifferentiableAt ℝ (fun y : ℝ ↦ y ^ (-x)) t :=
    (Real.hasDerivAt_rpow_const (Or.inl (hn'.trans_le ht).ne')).differentiableAt
  have hbound (t : ℝ) (ht : t ∈ Ici (n : ℝ)) :
      ‖deriv (fun y : ℝ ↦ y ^ (-x)) t‖ ≤ B n := by
    rw [Real.deriv_rpow_const, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (zero_lt_one.trans hx.1), abs_of_nonneg (Real.rpow_nonneg (hn'.trans_le ht).le _)]
    dsimp [B]
    rw [ite_eq_right hn]
    exact mul_le_mul hx.2
      ((Real.rpow_le_rpow_of_nonpos hn' ht (by linarith [hx.1] : -x - 1 ≤ 0)).trans
        (Real.rpow_le_rpow_of_exponent_le h₁ (by linarith [hx.1])))
      (Real.rpow_nonneg (hn'.trans_le ht).le _) zero_le_two
  have h := (convex_Ici (n : ℝ)).norm_image_sub_le_of_norm_deriv_le hd hbound
    (show c + n ∈ Ici (n : ℝ) from le_add_of_nonneg_left hc.1.le)
    (show b + n ∈ Ici (n : ℝ) from le_add_of_nonneg_left hb.1.le)
  rw [Real.norm_eq_abs, add_sub_add_right_eq_sub, Real.norm_eq_abs] at h
  have hbc : |b - c| ≤ 1 := abs_le.mpr ⟨by linarith [hb.1, hc.2], by linarith [hc.1, hb.2]⟩
  have hB := (norm_nonneg _).trans (hbound n self_mem_Ici)
  exact h.trans (mul_le_of_le_one_right hB hbc)

/-- The absolutely convergent paired series evaluates the difference of the regular
parts at one. We approach along real exponents in `(1,2]`, subtracting before taking
the limit. Neither individual series converges at the endpoint. -/
theorem hasSum_hurwitzZetaRegularPart_sub (hb : b ∈ Ioc 0 1) (hc : c ∈ Ioc 0 1) :
    HasSum (fun n ↦ digammaSeriesTerm b hb.1 n - digammaSeriesTerm c hc.1 n)
      (hurwitzZetaRegularPart b 1 - hurwitzZetaRegularPart c 1) := by
  let l := comap (Subtype.val : Ioc (1 : ℝ) 2 → ℝ) (𝓝 1)
  have : NeBot l := mem_closure_iff_comap_neBot.mp (by
    rw [closure_Ioc one_lt_two.ne]
    exact ⟨le_rfl, one_le_two⟩)
  have hl : Tendsto (Subtype.val : Ioc (1 : ℝ) 2 → ℝ) l (𝓝 1) := tendsto_comap
  let f (x : Ioc (1 : ℝ) 2) (n : ℕ) : ℂ :=
    ((b + n) ^ (-x.val) : ℝ) - (((c + n) ^ (-x.val) : ℝ) : ℂ)
  let g (n : ℕ) := digammaSeriesTerm b hb.1 n - digammaSeriesTerm c hc.1 n
  have ht (n : ℕ) : Tendsto (fun x ↦ f x n) l (𝓝 (g n)) :=
    ((tendsto_real_shift hb.1 n).sub (tendsto_real_shift hc.1 n)).comp hl
  obtain ⟨B, hB, hbound⟩ := pair_bound hb hc
  have hle (x : Ioc (1 : ℝ) 2) (n : ℕ) : ‖f x n‖ ≤ B n := by
    dsimp only [f]
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs]
    exact hbound x x.property n
  have hg : Summable g :=
    hB.of_norm_bounded fun n ↦ le_of_tendsto (ht n).norm (.of_forall fun x ↦ hle x n)
  have he (x : Ioc (1 : ℝ) 2) :
      HasSum (f x) (hurwitzZetaRegularPart b x.val - hurwitzZetaRegularPart c x.val) := by
    have h := (hasSum_real_shift hb x.property.1).sub (hasSum_real_shift hc x.property.1)
    rw [← hurwitzZeta_sub_eq_regularPart_sub (by exact_mod_cast x.property.1.ne')]
    exact h
  have hlim := tendsto_tsum_of_dominated_convergence (f := f) (g := g) hB ht
    (.of_forall hle) (.of_forall he) hg.hasSum
  have hx : Tendsto (fun x : Ioc (1 : ℝ) 2 ↦ (x.val : ℂ)) l (𝓝 1) := by
    simpa only [ofReal_one, Function.comp_def] using (continuous_ofReal.tendsto 1).comp hl
  have hR := ((differentiable_hurwitzZetaRegularPart_sub b c).continuous.tendsto 1).comp hx
  exact (tendsto_nhds_unique hlim hR) ▸ hg.hasSum

/-- At one the common Gamma-weighted pole term cancels, leaving a difference of digamma
values in reverse order. The zero class is represented by one. -/
theorem hurwitzZetaRegularPart_sub_one_eq_digamma_sub (hb : b ∈ Ioc 0 1) (hc : c ∈ Ioc 0 1) :
    hurwitzZetaRegularPart b 1 - hurwitzZetaRegularPart c 1 =
      digamma c (Gamma_regular_of_re_pos (by simpa using hc.1)) -
      digamma b (Gamma_regular_of_re_pos (by simpa using hb.1)) :=
  (hasSum_hurwitzZetaRegularPart_sub hb hc).unique (hasSum_digamma_sub hb.1 hc.1)

/-- Evaluate the difference of Hurwitz sections at one after cancellation of their poles. -/
theorem eval_meromorphicHurwitzZeta_sub_one_eq_digamma_sub (hb : b ∈ Ioc 0 1)
    (hc : c ∈ Ioc 0 1) :
    (meromorphicHurwitzZeta b - meromorphicHurwitzZeta c).eval
      ⟨⟨1, mem_univ _⟩, mem_regularLocus_meromorphicHurwitzZeta_sub_one b c⟩ =
      digamma c (Gamma_regular_of_re_pos (by simpa using hc.1)) -
      digamma b (Gamma_regular_of_re_pos (by simpa using hb.1)) :=
  (eval_meromorphicHurwitzZeta_sub_one b c).trans
    (hurwitzZetaRegularPart_sub_one_eq_digamma_sub hb hc)

/-!
## The finite part at one
-/

/-- Removing the bare pole of Hurwitz zeta gives the limit `-ψ(b)` as the complex exponent
tends to one. The difference from Riemann zeta is continuous through the pole. -/
theorem tendsto_hurwitzZeta_sub_one_div (hb : b ∈ Ioc 0 1) :
    Tendsto (fun s : {s : ℂ // s ≠ 1} ↦
      hurwitzZeta b s (hs := s.2) - 1 / ((s : ℂ) - 1))
      (comap Subtype.val (𝓝 1))
      (𝓝 (-digamma b (Gamma_regular_of_re_pos (by simpa using hb.1)))) := by
  have hd := ((differentiable_hurwitzZetaRegularPart_sub b 0).continuous.tendsto 1).comp
    (tendsto_comap : Tendsto (Subtype.val : {s : ℂ // s ≠ 1} → ℂ) (comap Subtype.val (𝓝 1)) (𝓝 1))
  have ht := hd.add tendsto_riemannZeta_sub_one_div
  have h := hurwitzZetaRegularPart_sub_one_eq_digamma_sub hb (show (1 : ℝ) ∈ Ioc 0 1 by simp)
  simp only [AddCircle.coe_period, ofReal_one, digamma_one] at h
  have he : hurwitzZetaRegularPart b 1 - hurwitzZetaRegularPart 0 1 +
      (Real.eulerMascheroniConstant : ℂ) =
      -digamma b (Gamma_regular_of_re_pos (by simpa using hb.1)) := by rw [h]; abel
  rw [← he]
  apply ht.congr
  intro s
  simp only [Function.comp_apply, ← hurwitzZeta_sub_eq_regularPart_sub s.2,
    hurwitzZeta_zero _ (hs := s.2)]
  abel

/-- The derivative of the entire numerator is the constant Laurent coefficient at one. -/
theorem deriv_hurwitzZeta₁_one (hb : b ∈ Ioc 0 1) :
    deriv (hurwitzZeta₁ b) 1 =
      -digamma b (Gamma_regular_of_re_pos (by simpa using hb.1)) := by
  have : NeBot (comap (Subtype.val : {s : ℂ // s ≠ 1} → ℂ) (𝓝 1)) :=
    mem_closure_iff_comap_neBot.mp ((dense_compl_singleton (1 : ℂ)) 1)
  refine tendsto_nhds_unique ?_ (tendsto_hurwitzZeta_sub_one_div hb)
  apply ((differentiable_hurwitzZeta₁ b 1).hasDerivAt.tendsto_slope).congr
  intro s
  have hs : s.val ≠ 1 := s.property
  simp only [slope_fun_def_field, hurwitzZeta₁_one, hurwitzZeta₁_eq_mul _ hs]
  field_simp

/-- The regular part subtracts `reciprocalGammaℝ s / (s - 1)`. Its value at one therefore
requires the derivative of the weight to recover the finite part. -/
theorem deriv_hurwitzZeta₁_one_eq_regularPart_add (a : UnitAddCircle) :
    deriv (hurwitzZeta₁ a) 1 =
      hurwitzZetaRegularPart a 1 + deriv reciprocalGammaℝ 1 := by
  have h := (((hasDerivAt_id' (1 : ℂ)).sub_const 1).fun_mul
    (differentiable_hurwitzZetaRegularPart a 1).hasDerivAt).fun_add
    (differentiable_reciprocalGammaℝ 1).hasDerivAt
  exact h.deriv.trans (by simp)

/-- Correcting the regular part by the Gamma weight gives the negative digamma value. -/
theorem hurwitzZetaRegularPart_one_add_deriv_eq_neg_digamma (hb : b ∈ Ioc 0 1) :
    hurwitzZetaRegularPart b 1 + deriv reciprocalGammaℝ 1 =
      -digamma b (Gamma_regular_of_re_pos (by simpa using hb.1)) :=
  (deriv_hurwitzZeta₁_one_eq_regularPart_add b).symm.trans (deriv_hurwitzZeta₁_one hb)

end HurwitzZeta
