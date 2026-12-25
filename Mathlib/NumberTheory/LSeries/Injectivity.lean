/-
Copyright (c) 2024 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.NumberTheory.LSeries.Convergence
public import Mathlib.NumberTheory.LSeries.Linearity
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A converging L-series determines its coefficients

We show that two functions `f` and `g : ℕ → ℂ` whose L-series agree and both converge somewhere
must agree on all nonzero arguments. See `LSeries_eq_iff_of_abscissaOfAbsConv_lt_top`
and `LSeries_injOn`.
-/

public section

open LSeries Complex

-- The following two lemmas need both `LSeries.Linearity` and `LSeries.Convergence`,
-- so cannot live in either of these files.

/-- The abscissa of absolute convergence of `f + g` is at most the maximum of those
of `f` and `g`. -/
lemma LSeries.abscissaOfAbsConv_add_le (f g : ℕ → ℂ) :
    abscissaOfAbsConv (f + g) ≤ max (abscissaOfAbsConv f) (abscissaOfAbsConv g) :=
  abscissaOfAbsConv_binop_le LSeriesSummable.add f g

/-- The abscissa of absolute convergence of `f - g` is at most the maximum of those
of `f` and `g`. -/
lemma LSeries.abscissaOfAbsConv_sub_le (f g : ℕ → ℂ) :
    abscissaOfAbsConv (f - g) ≤ max (abscissaOfAbsConv f) (abscissaOfAbsConv g) :=
  abscissaOfAbsConv_binop_le LSeriesSummable.sub f g

private lemma cpow_mul_term_eq_rpow_ratio {m n : ℕ} (hm : 0 < m) (f : ℕ → ℂ) (x : ℝ) :
    (n + 1) ^ (x : ℂ) * term f x m =
      f m * ↑((Checked.div (n + 1 : ℝ) m (Nat.cast_ne_zero.mpr hm.ne').isUnit) ^ x) := by
  have hunit : IsUnit (m : ℝ) := (Nat.cast_ne_zero.mpr hm.ne').isUnit
  have hnum : (0 : ℝ) ≤ n + 1 := by positivity
  have hden : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hratio : (0 : ℝ) ≤ Checked.div (n + 1 : ℝ) m hunit := div_nonneg hnum hden
  rw [ofReal_cpow hratio, ofReal_div, div_cpow_ofReal_nonneg hnum hden _ (hb₀ := hunit),
    term_of_ne_zero hm.ne']
  simp only [ofReal_add, ofReal_natCast, ofReal_one, ← mul_div_assoc₀]
  rw [mul_comm (f m)]

open Filter Real in
/-- If the coefficients `f m` of an L-series vanish for `1 ≤ m ≤ n` and the L-series converges
at some point, then `f (n+1)` is the limit of `(n+1)^x * LSeries f x` as `x → ∞`. -/
lemma LSeries.tendsto_cpow_mul_atTop {f : ℕ → ℂ} {n : ℕ}
    (h : ∀ m ≠ 0, m ≤ n → f m = 0) {G : ℝ → ℂ}
    (hG : ∀ᶠ x : ℝ in atTop, LSeriesHasSum f x (G x)) :
    Tendsto (fun x : ℝ ↦ (n + 1) ^ (x : ℂ) * G x) atTop (nhds (f (n + 1))) := by
  obtain ⟨x₀, hx₀⟩ := hG.exists
  have ha := hx₀.LSeriesSummable.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_top _)
  obtain ⟨y, hay, hyt⟩ := exists_between ha
  lift y to ℝ using ⟨hyt.ne, ((OrderBot.bot_le _).trans_lt hay).ne'⟩
  -- `F x m` is the `m`th term of `(n+1)^x * LSeries f x`, except that `F x (n+1) = 0`
  let F (x : ℝ) (m : ℕ) : ℂ := if hm : n + 1 < m then
    f m * ↑((Checked.div (n + 1 : ℝ) m
      (Nat.cast_ne_zero.mpr (n.zero_lt_succ.trans hm).ne').isUnit) ^ x) else 0
  have hF₀ (x : ℝ) {m : ℕ} (hm : m ≤ n + 1) : F x m = 0 := by simp [F, not_lt_of_ge hm]
  have hF (x : ℝ) {m : ℕ} (hm : m ≠ n + 1) : F x m = ((n + 1) ^ (x : ℂ)) * term f x m := by
    rcases lt_trichotomy m (n + 1) with H | rfl | H
    · rcases eq_or_ne m 0 with rfl | hm₀
      · simp [F]
      · simp [Nat.not_lt_of_gt H, term, h m hm₀ <| Nat.lt_succ_iff.mp H, F]
    · exact (hm rfl).elim
    · simpa only [F, dite_eq_left H] using
        (cpow_mul_term_eq_rpow_ratio (n := n) (n.zero_lt_succ.trans H) f x).symm
  have hs {x : ℝ} (hx : x ≥ y) : Summable fun m ↦ (n + 1) ^ (x : ℂ) * term f x m := by
    refine (summable_mul_left_iff <| natCast_add_one_cpow_ne_zero n _).mpr <|
       LSeriesSummable_of_abscissaOfAbsConv_lt_re ?_
    simpa only [ofReal_re] using hay.trans_le <| EReal.coe_le_coe_iff.mpr hx
  -- we can write `(n+1)^x * LSeries f x` as `f (n+1)` plus the series over `F x`
  have key : ∀ᶠ x : ℝ in atTop, HasSum (F x) ((n + 1) ^ (x : ℂ) * G x - f (n + 1)) := by
    filter_upwards [hG] with x hx
    have hmul := HasSum.mul_left ((n + 1 : ℂ) ^ (x : ℂ)) hx
    have ht := hmul.sub (hasSum_ite_eq (n + 1) (f (n + 1)))
    refine ht.congr_fun fun m ↦ ?_
    by_cases hm : m = n + 1
    · subst m
      rw [hF₀ x le_rfl, ite_eq_left rfl, pow_mul_term_eq, sub_self]
    · simp [hm, hF]
  suffices Tendsto (fun x : ℝ ↦ (n + 1) ^ (x : ℂ) * G x - f (n + 1)) atTop (nhds 0) from
    by simpa using this.add_const (f (n + 1))
  -- get the prerequisites for applying dominated convergence
  have hys : Summable (F y) := by
    refine ((hs le_rfl).indicator {m | n + 1 < m}).congr fun m ↦ ?_
    by_cases! hm : n + 1 < m
    · simp [hF, hm, hm.ne']
    · simp [hm, hF₀ _ hm]
  have hc (k : ℕ) : Tendsto (F · k) atTop (nhds 0) := by
    rcases lt_or_ge (n + 1) k with H | H
    · have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (n.zero_lt_succ.trans H)
      let r := Checked.div (n + 1 : ℝ) k hk.ne'.isUnit
      have hr₀ : 0 < r := div_pos (by positivity) hk
      have hr₁ : r < 1 := (div_lt_one hk).mpr (by exact_mod_cast H)
      simpa only [F, dite_eq_left H, ofReal_zero, mul_zero] using
        ((tendsto_rpow_atTop_of_base_lt_one r (neg_one_lt_zero.trans hr₀) hr₁).ofReal.const_mul
          (f k))
    · simp [hF₀ _ H]
  refine tendsto_tsum_of_dominated_convergence hys.norm hc ?_ key hasSum_zero
  filter_upwards [mem_atTop y] with y' hy' k
  -- it remains to show that `‖F y' k‖ ≤ ‖F y k‖` (for `y' ≥ y`)
  rcases lt_or_ge (n + 1) k with H | H
  · have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (n.zero_lt_succ.trans H)
    let r := Checked.div (n + 1 : ℝ) k hk.ne'.isUnit
    have hr₀ : 0 < r := div_pos (by positivity) hk
    have hr₁ : r ≤ 1 := (div_le_one hk).mpr (by exact_mod_cast H.le)
    simp only [F, dite_eq_left H]
    change ‖f k * ((r ^ y' : ℝ) : ℂ)‖ ≤ ‖f k * ((r ^ y : ℝ) : ℂ)‖
    simp only [norm_mul, Complex.norm_of_nonneg (Real.rpow_nonneg hr₀.le _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr₀ hr₁ hy') (norm_nonneg _)
  · simp [hF₀ _ H]

open Filter in
/-- If the L-series of `f` converges at some point, then `f 1` is the limit of `LSeries f x`
as `x → ∞`. -/
lemma LSeries.tendsto_atTop {f : ℕ → ℂ} {G : ℝ → ℂ}
    (hG : ∀ᶠ x : ℝ in atTop, LSeriesHasSum f x (G x)) :
    Tendsto G atTop (nhds (f 1)) := by
  simpa using LSeries.tendsto_cpow_mul_atTop (n := 0)
    (fun m hm hle ↦ (hm (Nat.le_zero.mp hle)).elim) hG

open Filter

/-- An L-series converges to zero for all large real arguments precisely when
all positive-index coefficients vanish. -/
lemma LSeries_eventually_eq_zero_iff' {f : ℕ → ℂ} :
    (∀ᶠ x : ℝ in atTop, LSeriesHasSum f x 0) ↔ ∀ n ≠ 0, f n = 0 := by
  constructor
  · intro H n
    induction n using Nat.strongRecOn with | ind n ih =>
    cases n with
    | zero => exact fun h ↦ (h rfl).elim
    | succ n =>
      intro _
      have hl := LSeries.tendsto_cpow_mul_atTop (G := fun _ ↦ 0) (n := n)
        (fun m hm hle ↦ ih m (Nat.lt_succ_of_le hle) hm) H
      simpa only [mul_zero, tendsto_const_nhds_iff, eq_comm] using hl
  · intro H
    exact Eventually.of_forall fun x ↦ (LSeriesHasSum_congr _ _ (g := 0)
      (fun {n} hn ↦ H n hn)).mpr (by
        rw [← LSeries_zero x]
        exact LSeriesSummable_zero.LSeriesHasSum)

/-- The series of a sequence vanishing at zero sums to zero everywhere exactly
when the sequence vanishes. -/
lemma LSeries_eq_zero_iff {f : ℕ → ℂ} (hf : f 0 = 0) :
    (∀ s, LSeriesHasSum f s 0) ↔ f = 0 := by
  constructor
  · intro H
    have h := LSeries_eventually_eq_zero_iff'.mp (Eventually.of_forall fun x ↦ H x)
    exact funext fun n ↦ if hn : n = 0 then hn.symm ▸ hf else h n hn
  · rintro rfl s
    rw [← LSeries_zero s]
    exact LSeriesSummable_zero.LSeriesHasSum

/-- The difference of two series with common sums on a real tail sums to zero there. -/
lemma LSeries_sub_eventuallyEq_zero_of_LSeries_eventually_eq {f g : ℕ → ℂ}
    (h : ∀ᶠ x : ℝ in atTop, ∃ a, LSeriesHasSum f x a ∧ LSeriesHasSum g x a) :
    ∀ᶠ x : ℝ in atTop, LSeriesHasSum (f - g) x 0 := by
  filter_upwards [h] with x hx
  obtain ⟨a, hf, hg⟩ := hx
  simpa only [sub_self] using hf.sub hg

/-- Agreement on a real tail determines every positive-index coefficient. -/
lemma LSeries.eq_of_LSeries_eventually_eq {f g : ℕ → ℂ}
    (h : ∀ᶠ x : ℝ in atTop, ∃ a, LSeriesHasSum f x a ∧ LSeriesHasSum g x a)
    {n : ℕ} (hn : n ≠ 0) : f n = g n :=
  sub_eq_zero.mp (LSeries_eventually_eq_zero_iff'.mp
    (LSeries_sub_eventuallyEq_zero_of_LSeries_eventually_eq h) n hn)

/-- Equality of the graphs of convergent L-series detects all positive-index coefficients. -/
lemma LSeries_eq_iff_of_abscissaOfAbsConv_lt_top {f g : ℕ → ℂ} (hf : abscissaOfAbsConv f < ⊤) :
    LSeriesHasSum f = LSeriesHasSum g ↔ ∀ n ≠ 0, f n = g n := by
  refine ⟨fun H n hn ↦ ?_, fun H ↦ funext fun s ↦ funext fun a ↦
    propext (LSeriesHasSum_congr s a fun {n} ↦ H n)⟩
  refine eq_of_LSeries_eventually_eq ?_ hn
  obtain ⟨y, hay, hyt⟩ := exists_between hf
  lift y to ℝ using ⟨hyt.ne, ((OrderBot.bot_le _).trans_lt hay).ne'⟩
  filter_upwards [eventually_ge_atTop y] with x hx
  have hs : LSeriesSummable f x := LSeriesSummable_of_abscissaOfAbsConv_lt_re
    (hay.trans_le (EReal.coe_le_coe_iff.mpr hx))
  exact ⟨_, hs.LSeriesHasSum, H ▸ hs.LSeriesHasSum⟩

/-- The graph of the series determines sequences with zero constant coefficient
and nonempty domain of convergence. -/
lemma LSeries_injOn : Set.InjOn LSeriesHasSum {f | f 0 = 0 ∧ abscissaOfAbsConv f < ⊤} := by
  intro f hf g hg h
  have e := (LSeries_eq_iff_of_abscissaOfAbsConv_lt_top hf.2).mp h
  ext1 n
  cases n with
  | zero => exact hf.1.trans hg.1.symm
  | succ n => exact e _ n.zero_ne_add_one.symm
