/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.HurwitzZeta.Digamma
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-! The ordinary, ordered and continued values of Dirichlet series. -/

open Complex DirichletCharacter Filter Finset HurwitzZeta
open scoped Topology Real

noncomputable section

-- The coefficient at zero can be arbitrary, even when the series has finite support.
example {f : ℕ → ℂ} (hf : Function.HasFiniteSupport f) (s : ℂ) :
    LSeriesSummable f s := by
  apply summable_of_hasFiniteSupport
  refine Set.Finite.subset hf ?_
  intro n hn
  simp only [Function.mem_support] at hn ⊢
  intro he
  exact hn (by by_cases h : n = 0 <;> simp [LSeries.term_def, h, he])

example (χ : DirichletCharacter ℂ 0) (s : ℂ) :
    ∃ h, LSeries (fun n : ℕ ↦ χ n) s h = 1 := by
  rw [← LSeriesHasSum_iff, modZero_eq_delta]
  exact LSeriesHasSum_delta s

example : ¬ LSeriesSummable 1 0 ∧ riemannZeta 0 = -1 / 2 :=
  ⟨by simp [LSeriesSummable_one_iff], riemannZeta_zero⟩

private def chi : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

private lemma chi_three : chi 3 = -1 := by
  rw [chi, MulChar.ringHomComp_apply, show ZMod.χ₄ 3 = -1 by decide, map_neg, map_one]

private lemma nonprincipal : chi ≠ 1 := by
  intro h
  have he := chi_three
  rw [h, MulChar.one_apply (by decide : IsUnit (3 : ZMod 4))] at he
  norm_num at he

private lemma even_term (k : ℕ) :
    LSeries.term (fun n : ℕ ↦ chi n) 1 (2 * k) = 0 := by
  have hz : chi ↑(2 * k : ℕ) = 0 := by
    rw [chi, MulChar.ringHomComp_apply, ZMod.χ₄_nat_eq_if_mod_four,
      ite_eq_left (by omega), map_zero]
  by_cases h : 2 * k = 0
  · rw [h, LSeries.term_zero]
  rw [LSeries.term_of_ne_zero h, hz, zero_div]

private lemma odd_term (k : ℕ) :
    LSeries.term (fun n : ℕ ↦ chi n) 1 (2 * k + 1) =
      ↑((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) := by
  have h : (2 * k + 1).euclideanDiv 2 = k :=
    Nat.euclideanDiv_eq_of_remainder (r := 1) (by decide) rfl (by decide)
  rw [LSeries.term_of_ne_zero (by omega), chi, MulChar.ringHomComp_apply,
    ZMod.χ₄_eq_neg_one_pow (by omega), h, map_pow, map_neg, map_one]
  simp only [cpow_one]
  push_cast
  rfl

private lemma partial_sum (n : ℕ) :
    ∑ i ∈ range n, LSeries.term (fun m : ℕ ↦ chi m) 1 i =
      ↑(∑ i ∈ range (n.euclideanDiv 2), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    rcases n.even_or_odd with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [← two_mul] at hk
      rw [hk, even_term, add_zero,
        Nat.euclideanDiv_eq_of_remainder (a := 2 * k) (b := 2) (r := 0) (q := k) (by decide) rfl
          (by decide),
        Nat.euclideanDiv_eq_of_remainder (r := 1) (q := k) (by decide) rfl (by decide)]
    · rw [hk, odd_term,
        Nat.euclideanDiv_eq_of_remainder (r := 1) (q := k) (by decide) rfl (by decide),
        Nat.euclideanDiv_eq_of_remainder (r := 0) (q := k + 1) (by decide) (by omega) (by decide),
        sum_range_succ, ofReal_add]

-- Natural partial sums converge although ordinary unconditional summability fails.
example :
    Tendsto (fun n ↦ ∑ i ∈ range n, LSeries.term (fun m : ℕ ↦ chi m) 1 i)
      atTop (𝓝 ↑(π / 4 : ℝ)) ∧ ¬ LSeriesSummable (fun m : ℕ ↦ chi m) 1 := by
  refine ⟨?_, not_LSeriesSummable_at_one (by decide : 4 ≠ 0) chi⟩
  have ht : Tendsto (fun n : ℕ ↦ n.euclideanDiv 2) atTop atTop := by
    refine tendsto_atTop.mpr fun k ↦ ?_
    filter_upwards [eventually_ge_atTop (2 * k)] with n hn
    exact (Nat.le_euclideanDiv_iff_mul_le (by decide : 2 ≠ 0)).mpr hn
  simp_rw [partial_sum]
  exact (continuous_ofReal.tendsto _).comp (Real.tendsto_sum_pi_div_four.comp ht)

private lemma quarter_difference :
    hurwitzZetaRegularPart ↑(1 / 4 : ℝ) 1 - hurwitzZetaRegularPart ↑(3 / 4 : ℝ) 1 = π := by
  have h := hurwitzZetaRegularPart_sub_one_eq_digamma_sub
    (b := 1 / 4) (c := 3 / 4) (by norm_num) (by norm_num)
  have hs : ∀ n : ℤ, ((1 / 4 : ℝ) : ℂ) ≠ n := by
    intro n hn
    have he := congrArg Complex.re hn
    simp only [ofReal_re, intCast_re] at he
    rcases le_or_gt n 0 with hn | hn
    · linarith [show (n : ℝ) ≤ 0 by exact_mod_cast hn]
    · linarith [show (1 : ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega)]
  have ht : ((3 / 4 : ℝ) : ℂ) = 1 - ((1 / 4 : ℝ) : ℂ) := by norm_num
  have he : (π : ℂ) * ↑(1 / 4 : ℝ) = ↑(π / 4 : ℝ) := by push_cast; ring
  have hc : cos ((π : ℂ) * ↑(1 / 4 : ℝ)) = sin ((π : ℂ) * ↑(1 / 4 : ℝ)) := by
    rw [he, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  refine h.trans ?_
  simp only [ht, digamma_one_sub hs, cot_eq_cos_div_sin, hc, div_self, mul_one,
    add_sub_cancel_left]

-- Continue by cancelling the two common pole terms before evaluation at one.
example : LFunction chi 1 (.inl nonprincipal) = ↑(π / 4 : ℝ) := by
  have hu : (univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  have h0 : chi 0 = 0 := by
    rw [chi, MulChar.ringHomComp_apply, show ZMod.χ₄ 0 = 0 by decide, map_zero]
  have h2 : chi 2 = 0 := by
    rw [chi, MulChar.ringHomComp_apply, show ZMod.χ₄ 2 = 0 by decide, map_zero]
  have h1 : ZMod.toAddCircle (1 : ZMod 4) = ↑(1 / 4 : ℝ) := by
    rw [ZMod.toAddCircle_apply, show (1 : ZMod 4).val = 1 by decide]
    norm_num
  have h3 : ZMod.toAddCircle (3 : ZMod 4) = ↑(3 / 4 : ℝ) := by
    rw [ZMod.toAddCircle_apply, show (3 : ZMod 4).val = 3 by decide]
    norm_num
  rw [LFunction, ZMod.LFunction_eq_regularPart_of_sum_zero (chi.sum_eq_zero_of_ne_one nonprincipal),
    ZMod.LFunctionRegularPart, hu, sum_insert (by decide), sum_insert (by decide),
    sum_pair (by decide), h0, h2, chi_three, map_one, zero_mul, zero_mul, zero_add, zero_add,
    one_mul, neg_one_mul, ← sub_eq_add_neg, h1, h3, quarter_difference, Nat.cast_ofNat,
    cpow_neg_one _ (hx := (by norm_num : (4 : ℂ) ≠ 0).isUnit)]
  push_cast
  ring

-- A zero sum after cancellation supplies no value for either divergent operand.
example : ¬ LSeriesSummable 1 0 ∧ LSeriesHasSum (1 - 1) 0 0 ∧
    LSeriesHasSum ((0 : ℂ) • (1 : ℕ → ℂ)) 0 0 := by
  have hz : LSeriesHasSum 0 0 0 := LSeriesHasSum_iff.mpr ⟨_, LSeries_zero 0⟩
  rw [sub_self, zero_smul]
  exact ⟨by simp [LSeriesSummable_one_iff], hz, hz⟩

-- Recover the unconditional sums from the checked comparisons on the common half-plane.
section
variable {N : ℕ} [NeZero N] {s : ℂ}

private lemma away (hs : 1 < s.re) : s ≠ 1 := by
  rintro rfl
  simp at hs

example (hs : 1 < s.re) :
    LSeriesHasSum 1 s (riemannZeta s (away hs)) :=
  LSeriesHasSum_iff.mpr ⟨_, LSeries_one_eq_riemannZeta hs⟩

example (Φ : ZMod N → ℂ) (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ ↦ Φ n) s
      (ZMod.LFunction Φ s (.inl (away hs))) :=
  LSeriesHasSum_iff.mpr ⟨_, (ZMod.LFunction_eq_LSeries Φ hs).symm⟩

example (χ : DirichletCharacter ℂ N) (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ ↦ χ n) s
      (χ.LFunction s (.inr (away hs))) :=
  LSeriesHasSum_iff.mpr ⟨_, (χ.LFunction_eq_LSeries hs).symm⟩

end
