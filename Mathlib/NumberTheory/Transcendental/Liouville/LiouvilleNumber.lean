/-
Copyright (c) 2020 Jujian Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Damiano Testa, Jujian Zhang
-/
module

public import Mathlib.NumberTheory.Transcendental.Liouville.Basic

/-!

# Liouville constants

This file contains a construction of a family of Liouville numbers, indexed by a natural number $m$.
The most important property is that they are examples of transcendental real numbers.
This fact is recorded in `transcendental_liouvilleNumber`.

More precisely, for a real number $m$, Liouville's constant is
$$
\sum_{i=0}^\infty\frac{1}{m^{i!}}.
$$
The series converges exactly when $1 < |m|$.

We prove that, for $m \in \mathbb{N}$ satisfying $2 \le m$, Liouville's constant associated to $m$
is a transcendental number. Classically, the Liouville number for $m = 2$ is the one called
"Liouville's constant".

## Implementation notes

The indexing $m$ is eventually a natural number satisfying $2 ≤ m$. However, we prove the first few
lemmas for $m \in \mathbb{R}$.
-/

@[expose] public section


noncomputable section

open scoped Nat

open Real Finset

/-- For a real number `m`, Liouville's constant is
$$
\sum_{i=0}^\infty\frac{1}{m^{i!}}.
$$
The series converges exactly for bases with absolute value greater than one.
-/
def liouvilleNumber (m : ℝ) {hm : IsUnit m}
    (h : Summable (fun i : ℕ ↦ 1 / m ^ i !)) : ℝ :=
  ∑' i : ℕ, 1 / m ^ i !

namespace LiouvilleNumber

/-- `LiouvilleNumber.partialSum` is the sum of the first `k + 1` terms of Liouville's constant,
i.e.
$$
\sum_{i=0}^k\frac{1}{m^{i!}}.
$$
-/
def partialSum (m : ℝ) {hm : IsUnit m} (k : ℕ) : ℝ :=
  ∑ i ∈ range (k + 1), 1 / m ^ i !

/-- `LiouvilleNumber.remainder` is the sum of the series of the terms in `liouvilleNumber m`
starting from `k+1`, i.e
$$
\sum_{i=k+1}^\infty\frac{1}{m^{i!}}.
$$
-/
def remainder (m : ℝ) {hm : IsUnit m} (k : ℕ)
    (h : Summable (fun i : ℕ ↦ 1 / m ^ (i + (k + 1))!)) : ℝ :=
  ∑' i, 1 / m ^ (i + (k + 1))!

/-!
We start with simple observations.
-/


protected theorem summable {m : ℝ} (hm : 1 < m) : Summable fun i : ℕ => 1 / m ^ i ! :=
  summable_one_div_pow_of_le hm Nat.self_le_factorial

theorem summable_iff {m : ℝ} (hm : IsUnit m) :
    Summable (fun i : ℕ ↦ 1 / m ^ i !) ↔ 1 < |m| := by
  constructor
  · intro h
    by_contra! hle
    obtain ⟨n, hn⟩ := (h.tendsto_atTop_zero.norm.eventually
      (gt_mem_nhds (by simp : ‖(0 : ℝ)‖ < 1))).exists
    simp only [norm_div, norm_pow, norm_one, Real.norm_eq_abs] at hn
    exact hn.not_ge ((le_div_iff₀ (pow_pos (abs_pos.mpr hm.ne_zero) _)).mpr
      (by rw [one_mul]; exact pow_le_one₀ (abs_nonneg _) hle))
  · intro h
    apply Summable.of_norm
    simpa only [norm_div, norm_pow, norm_one, Real.norm_eq_abs] using!
      LiouvilleNumber.summable h

theorem remainder_summable {m : ℝ} (hm : 1 < m) (k : ℕ) :
    Summable fun i : ℕ => 1 / m ^ (i + (k + 1))! := by
  convert! (summable_nat_add_iff (k + 1)).2 (LiouvilleNumber.summable hm)

theorem remainder_pos {m : ℝ} (hm : 1 < m) (k : ℕ) :
    0 < remainder m (hm := (zero_lt_one.trans hm).ne'.isUnit) k (remainder_summable hm k) :=
  (remainder_summable hm k).tsum_pos (fun _ => by positivity) 0 (by positivity)

theorem partialSum_succ (m : ℝ) {hm : IsUnit m} (n : ℕ) :
    partialSum m (hm := hm) (n + 1) = partialSum m (hm := hm) n + 1 / m ^ (n + 1)! :=
  sum_range_succ _ _

/-- Split the sum defining a Liouville number into the first `k` terms and the rest. -/
theorem partialSum_add_remainder {m : ℝ} (hm : 1 < m) (k : ℕ) :
    letI hm' := (zero_lt_one.trans hm).ne'.isUnit
    partialSum m (hm := hm') k + remainder m (hm := hm') k (remainder_summable hm k) =
      liouvilleNumber m (hm := hm') (LiouvilleNumber.summable hm) :=
  (LiouvilleNumber.summable hm).sum_add_tsum_nat_add _

/-! We now prove two useful inequalities, before collecting everything together. -/


/-- An upper estimate on the remainder. This estimate works with `m ∈ ℝ` satisfying `1 < m` and is
stronger than the estimate `LiouvilleNumber.remainder_lt` below. However, the latter estimate is
more useful for the proof. -/
theorem remainder_lt' (n : ℕ) {m : ℝ} (m1 : 1 < m) :
    letI hm := (zero_lt_one.trans m1).ne'.isUnit
    letI hi := (sub_pos.mpr ((div_lt_one (zero_lt_one.trans m1)).mpr m1)).ne'.isUnit
    remainder m (hm := hm) n (remainder_summable m1 n) <
      Checked.inv (1 - 1 / m) hi * (1 / m ^ (n + 1)!) :=
  -- two useful inequalities
  have m0 : 0 < m := zero_lt_one.trans m1
  have mi : 1 / m < 1 := (div_lt_one m0).mpr m1
  have hi : IsUnit (1 - 1 / m) := (sub_pos.mpr mi).ne'.isUnit
  have hgeo : HasSum (fun i : ℕ ↦ 1 / m ^ (i + (n + 1)!))
      (Checked.inv (1 - 1 / m) hi * (1 / m ^ (n + 1)!)) := by
    refine ((hasSum_geometric_of_lt_one (by positivity) mi).mul_right
      (1 / m ^ (n + 1)!)).congr_fun fun i ↦ ?_
    rw [div_pow₀, one_pow, div_mul_div_comm₀, one_mul]
    simp only [pow_add]
  hasSum_lt (i := 2)
    (f := fun i : ℕ ↦ 1 / m ^ (i + (n + 1))!)
    (g := fun i : ℕ ↦ 1 / m ^ (i + (n + 1)!))
    (fun b ↦ one_div_pow_le_one_div_pow_of_le m1.le (b.add_factorial_succ_le_factorial_add_succ n))
    (one_div_pow_strictAnti m1 (n.add_factorial_succ_lt_factorial_add_succ (i := 2) le_rfl))
    (remainder_summable m1 n).hasSum hgeo

theorem aux_calc (n : ℕ) {m : ℝ} (hm : 2 ≤ m) :
    letI hpos : 0 < m := (zero_lt_two : (0 : ℝ) < 2).trans_le hm
    letI hi := (sub_pos.mpr ((div_lt_one hpos).mpr (one_lt_two.trans_le hm))).ne'.isUnit
    Checked.inv (1 - 1 / m) hi * (1 / m ^ (n + 1)!) ≤ 1 / (m ^ n !) ^ n :=
  have hpos : 0 < m := (zero_lt_two : (0 : ℝ) < 2).trans_le hm
  have hi : IsUnit (1 - 1 / m) :=
    (sub_pos.mpr ((div_lt_one hpos).mpr (one_lt_two.trans_le hm))).ne'.isUnit
  calc
    (1 - 1 / m)⁻¹ * (1 / m ^ (n + 1)!) ≤ 2 * (1 / m ^ (n + 1)!) := by
      -- the second factors coincide (and are non-negative),
      -- the first factors satisfy the inequality `sub_one_div_inv_le_two`
      gcongr; exact sub_one_div_inv_le_two hm
    _ = 2 / m ^ (n + 1)! := mul_one_div₀ 2 _
    _ = 2 / m ^ (n ! * (n + 1)) := by simp only [Nat.factorial_succ, mul_comm (n + 1)]
    _ ≤ 1 / (m ^ n !) ^ n := by
      -- Clear denominators and massage*
      rw [div_le_div_iff₀, ← pow_mul, one_mul, mul_add_one, pow_add, mul_comm 2]
      · gcongr
        -- `2 ≤ m ^ n!` is a consequence of monotonicity of exponentiation at `2 ≤ m`.
        exact hm.trans <| le_self_pow₀ (one_le_two.trans hm) <| by positivity
      all_goals positivity

/-- An upper estimate on the remainder. This estimate works with `m ∈ ℝ` satisfying `2 ≤ m` and is
weaker than the estimate `LiouvilleNumber.remainder_lt'` above. However, this estimate is
more useful for the proof. -/
theorem remainder_lt (n : ℕ) {m : ℝ} (m2 : 2 ≤ m) :
    remainder m (hm := (zero_lt_two.trans_le m2).ne'.isUnit) n
      (remainder_summable (one_lt_two.trans_le m2) n) < 1 / (m ^ n !) ^ n :=
  (remainder_lt' n <| one_lt_two.trans_le m2).trans_le (aux_calc _ m2)

/-! Starting from here, we specialize to the case in which `m` is a natural number. -/


/-- The sum of the `k` initial terms of the Liouville number to base `m` is a ratio of natural
numbers where the denominator is `m ^ k!`. -/
theorem partialSum_eq_rat {m : ℕ} (hm : 0 < m) (k : ℕ) :
    ∃ p : ℕ, partialSum m (hm := (Nat.cast_pos.mpr hm : (0 : ℝ) < m).ne'.isUnit) k =
      (p : ℝ) / ((m ^ k ! : ℕ) : ℝ) := by
  induction k with
  | zero =>
    exact ⟨1, by simp only [partialSum, Nat.zero_add, range_one, sum_singleton, Nat.cast_one,
      Nat.factorial_zero, pow_one]⟩
  | succ k h =>
    rcases h with ⟨p_k, h_k⟩
    use p_k * m ^ ((k + 1)! ∸ k !) + 1
    rw [partialSum_succ, h_k, div_add_div, div_eq_div_iff, add_mul]
    · norm_cast
      rw [add_mul, one_mul, Nat.factorial_succ, add_mul, one_mul, Nat.add_monus_cancel_right,
        pow_add]
      simp [mul_assoc]

end LiouvilleNumber

open LiouvilleNumber

theorem liouville_liouvilleNumber {m : ℕ} (hm : 2 ≤ m) :
    Liouville (liouvilleNumber m (hm := (Nat.cast_pos.mpr (zero_lt_two.trans_le hm) :
      (0 : ℝ) < m).ne'.isUnit) (LiouvilleNumber.summable
        (by exact_mod_cast (show 1 < m from hm) : (1 : ℝ) < m))) := by
  -- two useful inequalities
  have mZ1 : 1 < (m : ℤ) := by norm_cast
  have m1 : 1 < (m : ℝ) := by norm_cast
  intro n
  -- the first `n` terms sum to `p / m ^ k!`
  rcases partialSum_eq_rat (zero_lt_two.trans_le hm) n with ⟨p, hp⟩
  refine ⟨p, m ^ n !, one_lt_pow₀ mZ1 n.factorial_ne_zero, ?_⟩
  push_cast
  simp only [Nat.cast_pow] at hp
  -- separate out the sum of the first `n` terms and the rest
  rw [← partialSum_add_remainder m1 n, ← hp]
  have hpos := remainder_pos m1 n
  simpa [abs_of_pos hpos, hpos.ne'] using @remainder_lt n m (by assumption_mod_cast)

theorem transcendental_liouvilleNumber {m : ℕ} (hm : 2 ≤ m) :
    Transcendental ℤ (liouvilleNumber m (hm := (Nat.cast_pos.mpr (zero_lt_two.trans_le hm) :
      (0 : ℝ) < m).ne'.isUnit) (LiouvilleNumber.summable
        (by exact_mod_cast (show 1 < m from hm) : (1 : ℝ) < m))) :=
  (liouville_liouvilleNumber hm).transcendental
