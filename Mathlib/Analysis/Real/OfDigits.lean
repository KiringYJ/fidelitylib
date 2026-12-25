/-
Copyright (c) 2025 Vasilii Nesterov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasilii Nesterov
-/
module

public import Mathlib.Data.Nat.Monus.Lemmas
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Rify
public import Mathlib.Tactic.Qify

/-!
# Representation of reals in positional system

This file defines `Real.ofDigits` and `Real.digits` functions which allows to work with the
representations of reals as sequences of digits in positional system.

## Main Definitions

* `ofDigits`: takes a sequence of digits `(d₀, d₁, ...)` (as an `ℕ → Fin b`),
  and returns the real number `0.d₀d₁d₂...`.
* `digits`: takes a real number in $[0,1)$ and returns the sequence of its digits.

## Main Statements

* `ofDigits_digits` states that `ofDigits (digits x b) = x`.
-/

@[expose] public section

namespace Real

/-- `ofDigits` takes a sequence of digits `(d₀, d₁, ...)` in base `b` and returns the
  real number `0.d₀d₁d₂... = ∑ᵢ(dᵢ/bⁱ⁺¹)`. This auxiliary definition `ofDigitsTerm` sends the
  sequence to the function sending `i` to `dᵢ/bⁱ⁺¹`. -/
noncomputable def ofDigitsTerm {b : ℕ} (digits : ℕ → Fin b) : ℕ → ℝ :=
  let hb : IsUnit (b : ℝ) := (Nat.cast_ne_zero.mpr (Fin.pos (digits 0)).ne').isUnit
  fun i ↦ (digits i) * Checked.inv ((b : ℝ) ^ (i + 1)) (hb.pow _)

theorem ofDigitsTerm_nonneg {b : ℕ} {digits : ℕ → Fin b} {n : ℕ} :
    0 ≤ ofDigitsTerm digits n := by
  simp only [ofDigitsTerm]
  positivity

private lemma b_pos {b : ℕ} (digits : ℕ → Fin b) : 0 < b := Fin.pos (digits 0)

theorem ofDigitsTerm_le {b : ℕ} {digits : ℕ → Fin b} {n : ℕ} :
    ofDigitsTerm digits n ≤ ((b : _root_.Real) - 1) * Checked.inv ((b : ℝ) ^ (n + 1))
      ((Nat.cast_ne_zero.mpr (Fin.pos (digits 0)).ne').isUnit.pow _) := by
  obtain ⟨c, rfl⟩ := Nat.exists_add_one_eq.mpr (b_pos digits)
  unfold ofDigitsTerm
  gcongr
  simp
  grind

theorem summable_ofDigitsTerm {b : ℕ} {digits : ℕ → Fin b} :
    Summable (ofDigitsTerm digits) := by
  have hb0 : 0 < (b : ℝ) := by exact_mod_cast b_pos digits
  refine Summable.of_nonneg_of_le (fun _ ↦ ofDigitsTerm_nonneg) (fun _ ↦ ofDigitsTerm_le) ?_
  obtain rfl | hb := (Nat.one_le_of_lt (b_pos digits)).eq_or_lt
  · simp
  simp_rw [← inv_pow₀ (ha := hb0.ne'.isUnit), pow_succ', ← mul_assoc]
  refine Summable.mul_left _ (summable_geometric_of_lt_one (by positivity) ?_)
  simp [inv_lt_one_iff₀, hb]

/-- `ofDigits d` is the real number `0.d₀d₁d₂...` in base `b`.
We allow repeating representations like `0.999...` here. -/
noncomputable def ofDigits {b : ℕ} (digits : ℕ → Fin b) : ℝ :=
  tsum (ofDigitsTerm digits) _ summable_ofDigitsTerm.hasUniqueSum

theorem ofDigits_nonneg {b : ℕ} (digits : ℕ → Fin b) : 0 ≤ ofDigits digits := by
  exact summable_ofDigitsTerm.hasSum.nonneg fun _ ↦ ofDigitsTerm_nonneg

theorem ofDigits_le_one {b : ℕ} (digits : ℕ → Fin b) : ofDigits digits ≤ 1 := by
  have hb0 : 0 < (b : ℝ) := by exact_mod_cast b_pos digits
  obtain rfl | hb := (Nat.one_le_of_lt (b_pos digits)).eq_or_lt
  · simp [ofDigits, ofDigitsTerm]
  rify at hb
  refine hasSum_le (fun _ ↦ ofDigitsTerm_le) summable_ofDigitsTerm.hasSum ?_
  simp_rw [← inv_pow₀ (ha := hb0.ne'.isUnit), pow_succ', ← mul_assoc]
  have hg := hasSum_geometric_of_lt_one (r := (b : ℝ)⁻¹) (by positivity)
    (by simp [inv_lt_one_iff₀, hb])
  convert! hg.mul_left (((b : ℝ) - 1) * (b : ℝ)⁻¹) using 1
  have := sub_pos.mpr hb
  field_simp

theorem ofDigits_eq_sum_add_ofDigits {b : ℕ} (a : ℕ → Fin b) (n : ℕ) :
    ofDigits a = (∑ i ∈ Finset.range n, ofDigitsTerm a i) +
      Checked.inv ((b : ℝ) ^ n) ((Nat.cast_ne_zero.mpr (Fin.pos (a 0)).ne').isUnit.pow _) *
        ofDigits (fun i ↦ a (i + n)) := by
  have ht := (summable_ofDigitsTerm (digits := fun i ↦ a (i + n))).hasSum.mul_left
    (Checked.inv ((b : ℝ) ^ n) ((Nat.cast_ne_zero.mpr (Fin.pos (a 0)).ne').isUnit.pow _))
  rw [add_comm]
  refine HasSum.tsum_eq ((hasSum_nat_add_iff n).mp (ht.congr_fun fun i ↦ ?_))
  have hb0 : 0 < (b : ℝ) := by exact_mod_cast b_pos a
  simp only [ofDigitsTerm, pow_succ, pow_add, mul_inv₀]
  ring

theorem abs_ofDigits_sub_ofDigits_le {b : ℕ} {x y : ℕ → Fin b} {n : ℕ}
    (hxy : ∀ i < n, x i = y i) :
    |ofDigits x - ofDigits y| ≤
      Checked.inv ((b : ℝ) ^ n) ((Nat.cast_ne_zero.mpr (Fin.pos (x 0)).ne').isUnit.pow _) := by
  rw [ofDigits_eq_sum_add_ofDigits x n, ofDigits_eq_sum_add_ofDigits y n]
  have : ∑ i ∈ Finset.range n, ofDigitsTerm x i = ∑ i ∈ Finset.range n, ofDigitsTerm y i :=
    Finset.sum_congr rfl fun i hi ↦ by simp [ofDigitsTerm, hxy i (Finset.mem_range.mp hi)]
  rw [this, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
  apply mul_le_of_le_one_right (by positivity)
  convert!
    abs_sub_le_of_le_of_le (ofDigits_nonneg _) (ofDigits_le_one _) (ofDigits_nonneg _)
      (ofDigits_le_one _)
  simp

/-- Converts a real number `x` from the interval `[0, 1)` into sequence of
its digits in base `b`. -/
noncomputable def digits (x : ℝ) (b : ℕ) [NeZero b] : ℕ → Fin b :=
  fun i ↦ Fin.ofNat _ <| ⌊x * b ^ (i + 1)⌋₊

theorem ofDigits_digits_sum_eq {x : ℝ} {b : ℕ} [NeZero b] (hx : x ∈ Set.Ico 0 1) (n : ℕ) :
    b ^ n * ∑ i ∈ Finset.range n, ofDigitsTerm (digits x b) i = ⌊b ^ n * x⌋₊ := by
  have := NeZero.ne b
  induction n with
  | zero => simp [Nat.floor_eq_zero.mpr hx.right]
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ', mul_assoc, ih, ofDigitsTerm]
    simp only [digits]
    rw [← pow_succ', mul_left_comm, mul_inv_cancel₀, mul_one, mul_comm x, pow_succ', mul_assoc]
    set y := (b : ℝ) ^ n * x
    norm_cast
    rw [← Nat.cast_mul_floor_div_cancel (a := y) (NeZero.ne b), Fin.val_ofNat,
      Nat.euclideanDiv_mul_add_mod]

theorem le_sum_ofDigitsTerm_digits {x : ℝ} {b : ℕ} [NeZero b]
    (hx : x ∈ Set.Ico 0 1) (n : ℕ) :
    x - (b⁻¹ : ℝ) ^ n ≤ ∑ i ∈ Finset.range n, ofDigitsTerm (digits x b) i := by
  have := NeZero.pos b
  have := ofDigits_digits_sum_eq (b := b) hx n
  have h_le := Nat.lt_floor_add_one (b ^ n * x)
  rw [← this] at h_le
  rw [← mul_le_mul_iff_right₀ (show 0 < (b : ℝ) ^ n by positivity),
    mul_sub, inv_pow₀, mul_inv_cancel₀]
  linarith

theorem sum_ofDigitsTerm_digits_le {x : ℝ} {b : ℕ} [NeZero b]
    (hx : x ∈ Set.Ico 0 1) (n : ℕ) :
    ∑ i ∈ Finset.range n, ofDigitsTerm (digits x b) i ≤ x := by
  have := ofDigits_digits_sum_eq (b := b) hx n
  have h_le := Nat.floor_le (a := b ^ n * x) (by have := hx.left; positivity)
  have hb := NeZero.ne b
  rw [← this, mul_le_mul_iff_of_pos_left (by positivity)] at h_le
  exact h_le

theorem hasSum_ofDigitsTerm_digits (x : ℝ) {b : ℕ} [NeZero b] (hb : 1 < b) (hx : x ∈ Set.Ico 0 1) :
    HasSum (ofDigitsTerm (digits x b)) x := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm (by exact summable_ofDigitsTerm.abs)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
    (le_sum_ofDigitsTerm_digits hx) (sum_ofDigitsTerm_digits_le hx)
  convert! tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_abs_lt_one _)
  · simp
  · simp [abs_of_nonneg, inv_lt_one_iff₀, hb]

theorem ofDigits_digits {b : ℕ} [NeZero b] {x : ℝ} (hb : 1 < b) (hx : x ∈ Set.Ico 0 1) :
    ofDigits (digits x b) = x := by
  exact (hasSum_ofDigitsTerm_digits x hb hx).tsum_eq

/-- A generalization of the identity `0.(9) = 1` to arbitrary positional numeral systems. -/
theorem ofDigits_const_last_eq_one (b : ℕ) [NeZero b] :
    ofDigits (fun _ ↦ Fin.last b) = 1 := by
  have hb : (1 : ℝ) < ((b + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_lt_succ (NeZero.pos b)
  have hu := (zero_lt_one.trans hb).ne'.isUnit
  let r : ℝ := Checked.inv ((b + 1 : ℕ) : ℝ) hu
  have hr0 : 0 ≤ r := inv_nonneg_of_nonneg (by positivity)
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hb
  have hg := (hasSum_geometric_of_lt_one hr0 hr1).mul_left ((b : ℝ) * r)
  have hs : HasSum (ofDigitsTerm (fun _ ↦ Fin.last b)) ((b : ℝ) * r * (1 - r)⁻¹) := by
    refine hg.congr_fun fun n ↦ ?_
    simp only [ofDigitsTerm, ← inv_pow₀ (ha := hu), Fin.val_last, r]
    rw [pow_succ', mul_assoc]
  rw [ofDigits, hs.tsum_eq]
  dsimp only [r]
  push_cast
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne b
  field_simp [hb0]
  ring

/-- A generalization of the identity `0.(9) = 1` to arbitrary positional numeral systems. -/
theorem ofDigits_const_last_eq_one' {b : ℕ} (hb : 1 < b) :
    ofDigits (fun _ ↦ (⟨b ∸ 1, Nat.monus_one_lt_of_lt hb⟩ : Fin b)) = 1 := by
  convert! ofDigits_const_last_eq_one (b ∸ 1)
  · grind
  · constructor
    grind

theorem ofDigits_SurjOn {b : ℕ} (hb : 1 < b) :
    Set.SurjOn (ofDigits (b := b)) Set.univ (Set.Icc 0 1) := by
  have : NeZero b := ⟨by grind⟩
  intro y hy
  by_cases hy' : y ∈ Set.Ico 0 1
  · use digits y b
    simp [ofDigits_digits hb hy']
  · simp only [Set.image_univ, show y = 1 by grind, Set.mem_range]
    exact ⟨_, ofDigits_const_last_eq_one' hb⟩

theorem continuous_ofDigits {b : ℕ} : Continuous (@ofDigits b) := by
  match b with
  | 0 => fun_prop
  | 1 => fun_prop
  | n + 2 =>
    have hb : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 < n + 2 by omega)
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ hb)
    refine continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff'.mpr fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := (h.eventually (gt_mem_nhds hε)).exists
    have hd (i : ℕ) : ∀ᶠ y in nhds x, y i = x i :=
      (continuous_apply i).continuousAt.eventually
        (isOpen_discrete ({x i} : Set (Fin (n + 2))) |>.eventually_mem (Set.mem_singleton _))
    filter_upwards [(Filter.eventually_all_finset (Finset.range k)).mpr fun i _ ↦ hd i] with y hy
    rw [Real.dist_eq]
    apply (abs_ofDigits_sub_ofDigits_le (n := k)
      (fun i hi ↦ hy i (Finset.mem_range.mpr hi))).trans_lt
    rwa [← inv_pow₀ (ha := (zero_lt_one.trans hb).ne'.isUnit)]

end Real
