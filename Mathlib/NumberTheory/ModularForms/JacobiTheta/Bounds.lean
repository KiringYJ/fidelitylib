/-
Copyright (c) 2024 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Loeffler
-/
module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Asymptotic bounds for Jacobi theta functions

The goal of this file is to establish some technical lemmas about the asymptotics of the sums

`F_nat k a t = ∑' (n : ℕ), (n + a) ^ k * exp (-π * (n + a) ^ 2 * t)`

and

`F_int k a t = ∑' (n : ℤ), |n + a| ^ k * exp (-π * (n + a) ^ 2 * t).`

Here `k : ℕ` and `a : ℝ` (resp `a : UnitAddCircle`) are fixed, and we are interested in
asymptotics as `t → ∞`. These results are needed for the theory of Hurwitz zeta functions (and
hence Dirichlet L-functions, etc).

## Main results

* `HurwitzKernelBounds.isBigO_atTop_F_nat_zero_sub` : for `0 ≤ a`, the function
  `F_nat 0 a - (if a = 0 then 1 else 0)` decays exponentially at `∞` (i.e. it satisfies
  `=O[atTop] fun t ↦ exp (-p * t)` for some real `0 < p`).
* `HurwitzKernelBounds.isBigO_atTop_F_nat_one` : for `0 ≤ a`, the function `F_nat 1 a` decays
  exponentially at `∞`.
* `HurwitzKernelBounds.isBigO_atTop_F_int_zero_sub` : for any `a : UnitAddCircle`, the function
  `F_int 0 a - (if a = 0 then 1 else 0)` decays exponentially at `∞`.
* `HurwitzKernelBounds.isBigO_atTop_F_int_one`: the function `F_int 1 a` decays exponentially at
  `∞`.
-/

@[expose] public section

open Set Filter Topology Asymptotics Real

noncomputable section

namespace HurwitzKernelBounds

section lemmas

lemma isBigO_exp_neg_mul_of_le {c d : ℝ} (hcd : c ≤ d) :
    (fun t ↦ exp (-d * t)) =O[atTop] fun t ↦ exp (-c * t) := by
  apply Eventually.isBigO
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [norm_of_nonneg (exp_pos _).le]
  gcongr

private lemma exp_lt_aux {t : ℝ} (ht : 0 < t) : rexp (-π * t) < 1 := by
  simpa only [exp_lt_one_iff, neg_mul, neg_lt_zero] using mul_pos pi_pos ht

private lemma eventually_half_le_one_sub_exp :
    ∀ᶠ t : ℝ in atTop, 1 / 2 ≤ 1 - rexp (-π * t) := by
  have h : Tendsto (fun t : ℝ ↦ rexp (-π * t)) atTop (𝓝 0) := by
    simpa only [neg_mul, tendsto_exp_comp_nhds_zero, tendsto_neg_atBot_iff] using!
      tendsto_id.const_mul_atTop pi_pos
  filter_upwards [h.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with t ht
  linarith

private lemma div_le_two_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 1 / 2 ≤ b) :
    Checked.div a b (by exact (show 0 < b by linarith).ne'.isUnit) ≤ 2 * a := by
  apply (div_le_iff₀ (by linarith : 0 < b)).mpr
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hb)]

end lemmas


section nat

/-- Summand in the sum to be bounded (`ℕ` version). -/
def f_nat (k : ℕ) (a t : ℝ) (n : ℕ) : ℝ := (n + a) ^ k * exp (-π * (n + a) ^ 2 * t)

/-- An upper bound for the summand when `0 ≤ a`. -/
def g_nat (k : ℕ) (a t : ℝ) (n : ℕ) : ℝ := (n + a) ^ k * exp (-π * (n + a ^ 2) * t)

lemma f_le_g_nat (k : ℕ) {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (n : ℕ) :
    ‖f_nat k a t n‖ ≤ g_nat k a t n := by
  rw [f_nat, norm_of_nonneg (by positivity), g_nat]
  simp only [neg_mul, add_sq]
  gcongr
  have H₁ : (n : ℝ) ≤ n ^ 2 := mod_cast Nat.le_self_pow two_ne_zero n
  have H₂ : 0 ≤ 2 * n * a := by positivity
  linear_combination H₁ + H₂

lemma summable_f_nat (k : ℕ) (a : ℝ) {t : ℝ} (ht : 0 < t) : Summable (f_nat k a t) := by
  have : Summable fun n : ℕ ↦ n ^ k * exp (-π * (n + a) ^ 2 * t) := by
    refine (((summable_pow_mul_jacobiTheta₂_term_bound (|a| * t) ht k).mul_right
      (rexp (-π * a ^ 2 * t))).comp_injective Nat.cast_injective).of_norm_bounded (fun n ↦ ?_)
    simp_rw [mul_assoc, Function.comp_apply, ← Real.exp_add, norm_mul, norm_pow, Int.cast_abs,
      Int.cast_natCast, norm_eq_abs, Nat.abs_cast, abs_exp]
    gcongr
    rw [← sub_nonneg]
    rw [show -π * (t * n ^ 2 - 2 * (|a| * (t * n))) + -π * (a ^ 2 * t) - -π * ((n + a) ^ 2 * t)
         = π * t * n * (|a| + a) * 2 by ring]
    refine mul_nonneg (mul_nonneg (by positivity) ?_) two_pos.le
    rw [← neg_le_iff_add_nonneg]
    apply neg_le_abs
  apply (this.mul_left (2 ^ k)).of_norm_bounded_eventually_nat
  simp_rw [← mul_assoc, f_nat, norm_mul, norm_eq_abs, abs_exp,
    mul_le_mul_iff_of_pos_right (exp_pos _), ← mul_pow, abs_pow, two_mul]
  filter_upwards [eventually_ge_atTop (Nat.ceil |a|)] with n hn
  gcongr
  exact (abs_add_le ..).trans (add_le_add (Nat.abs_cast _).le (Nat.ceil_le.mp hn))

lemma summable_f_nat_iff (k : ℕ) (a t : ℝ) : Summable (f_nat k a t) ↔ 0 < t := by
  refine ⟨fun h ↦ ?_, summable_f_nat k a⟩
  by_contra! ht
  have hlim := h.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨n, hn, hn'⟩ := (hlim.and (eventually_ge_atTop (Nat.ceil (1 - a)))).exists
  have ha : 1 ≤ (n : ℝ) + a := sub_le_iff_le_add.mp (Nat.ceil_le.mp hn')
  have he : 1 ≤ exp (-π * (n + a) ^ 2 * t) :=
    Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pi_pos.le) (sq_nonneg _)) ht)
  exact hn.not_ge (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha) he)

/-- The sum to be bounded (`ℕ` version). -/
def F_nat (k : ℕ) (a t : ℝ) (ht : 0 < t) : ℝ :=
  tsum (fun n ↦ f_nat k a t n) (.unconditional ℕ) (summable_f_nat k a ht).hasUniqueSum

section k_eq_zero

/-!
## Sum over `ℕ` with `k = 0`

Here we use direct comparison with a geometric series.
-/

lemma F_nat_zero_le {a : ℝ} (ha : 0 ≤ a) {t : ℝ} (ht : 0 < t) :
    ‖F_nat 0 a t ht‖ ≤ Checked.div (rexp (-π * a ^ 2 * t)) (1 - rexp (-π * t))
      (by exact (sub_pos.mpr (exp_lt_aux ht)).ne'.isUnit) := by
  refine tsum_of_norm_bounded (hf := (summable_f_nat 0 a ht).hasUniqueSum) ?_
    (f_le_g_nat 0 ha ht)
  convert! (hasSum_geometric_of_lt_one (exp_pos _).le <| exp_lt_aux ht).mul_left _ using 1
  ext1 n
  simp only [g_nat]
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  ring_nf

lemma F_nat_zero_zero_sub_le {t : ℝ} (ht : 0 < t) :
    ‖F_nat 0 0 t ht - 1‖ ≤ Checked.div (rexp (-π * t)) (1 - rexp (-π * t))
      (by exact (sub_pos.mpr (exp_lt_aux ht)).ne'.isUnit) := by
  convert! F_nat_zero_le zero_le_one ht using 2
  · rw [F_nat, (summable_f_nat 0 0 ht).tsum_eq_zero_add, f_nat, Nat.cast_zero, add_zero, pow_zero,
      one_mul, pow_two, mul_zero, mul_zero, zero_mul, exp_zero, add_comm, add_sub_cancel_right]
    simp_rw [F_nat, f_nat, Nat.cast_add, Nat.cast_one, add_zero]
  · rw [one_pow, mul_one]

lemma isBigO_atTop_F_nat_zero_sub {a : ℝ} (ha : 0 ≤ a) {F : ℝ → ℝ}
    (hF : ∀ t, ∀ ht : 0 < t, F t = F_nat 0 a t ht) : ∃ p, 0 < p ∧
    (fun t ↦ F t - (if a = 0 then 1 else 0)) =O[atTop] fun t ↦ exp (-p * t) := by
  by_cases h : a = 0
  · subst a
    refine ⟨π, pi_pos, .of_bound 2 ?_⟩
    filter_upwards [eventually_gt_atTop 0, eventually_half_le_one_sub_exp] with t ht hb
    rw [hF t ht]
    simpa only [ite_true, norm_of_nonneg (exp_pos _).le] using
      (F_nat_zero_zero_sub_le ht).trans (div_le_two_mul (exp_pos _).le hb)
  · refine ⟨π * a ^ 2, mul_pos pi_pos (sq_pos_of_ne_zero h), .of_bound 2 ?_⟩
    filter_upwards [eventually_gt_atTop 0, eventually_half_le_one_sub_exp] with t ht hb
    rw [hF t ht]
    simpa only [ite_eq_right h, sub_zero, neg_mul, norm_of_nonneg (exp_pos _).le] using
      (F_nat_zero_le ha ht).trans (div_le_two_mul (exp_pos _).le hb)

end k_eq_zero

section k_eq_one

/-!
## Sum over `ℕ` with `k = 1`

Here we use comparison with the series `∑ n * r ^ n`, where `r = exp (-π * t)`.
-/

lemma F_nat_one_le {a : ℝ} (ha : 0 ≤ a) {t : ℝ} (ht : 0 < t) :
    ‖F_nat 1 a t ht‖ ≤ Checked.div (rexp (-π * (a ^ 2 + 1) * t)) ((1 - rexp (-π * t)) ^ 2)
      (by exact (pow_ne_zero _ (sub_pos.mpr (exp_lt_aux ht)).ne').isUnit) +
      Checked.div (a * rexp (-π * a ^ 2 * t)) (1 - rexp (-π * t))
        (by exact (sub_pos.mpr (exp_lt_aux ht)).ne'.isUnit) := by
  refine tsum_of_norm_bounded (hf := (summable_f_nat 1 a ht).hasUniqueSum) ?_
    (f_le_g_nat 1 ha ht)
  unfold g_nat
  simp_rw [pow_one, add_mul]
  apply HasSum.add
  · have h0' : ‖rexp (-π * t)‖ < 1 := by
      simpa only [norm_eq_abs, abs_exp] using exp_lt_aux ht
    convert! (hasSum_coe_mul_geometric_of_norm_lt_one h0').mul_left (exp (-π * a ^ 2 * t)) using 1
    · ext1 n
      rw [mul_comm (exp _), ← Real.exp_nat_mul, mul_assoc (n : ℝ), ← Real.exp_add]
      ring_nf
    · rw [mul_add, add_mul, mul_one, exp_add, mul_div_assoc₀]
      congr 1
      apply div_eq_iff.mpr
      exact (divp_mul_cancel _ ((Units.oneSub _ h0') ^ 2)).symm
  · convert! (hasSum_geometric_of_lt_one (exp_pos _).le <| exp_lt_aux ht).mul_left _ using 1
    ext1 n
    rw [← Real.exp_nat_mul, mul_assoc _ (exp _), ← Real.exp_add]
    ring_nf

lemma isBigO_atTop_F_nat_one {a : ℝ} (ha : 0 ≤ a) {F : ℝ → ℝ}
    (hF : ∀ t, ∀ ht : 0 < t, F t = F_nat 1 a t ht) : ∃ p, 0 < p ∧
    F =O[atTop] fun t ↦ exp (-p * t) := by
  let b := if a = 0 then 1 else a ^ 2
  have hb : 0 < b := by dsimp [b]; split_ifs with h <;> positivity
  refine ⟨π * b, mul_pos pi_pos hb, .of_bound (4 + 2 * a) ?_⟩
  filter_upwards [eventually_gt_atTop 0, eventually_half_le_one_sub_exp] with t ht hden
  rw [hF t ht]
  have hd : 0 < 1 - rexp (-π * t) := sub_pos.mpr (exp_lt_aux ht)
  have he : rexp (-π * (a ^ 2 + 1) * t) ≤ rexp (-(π * b) * t) := by
    apply exp_le_exp.mpr
    have hb' : b ≤ a ^ 2 + 1 := by dsimp [b]; split_ifs <;> nlinarith
    nlinarith [mul_nonneg (mul_pos pi_pos ht).le (sub_nonneg.mpr hb')]
  have hfirst : rexp (-π * (a ^ 2 + 1) * t) / (1 - rexp (-π * t)) ^ 2 ≤
      4 * rexp (-π * (a ^ 2 + 1) * t) := by
    apply (div_le_iff₀ (sq_pos_of_pos hd)).mpr
    have hs : 1 / 4 ≤ (1 - rexp (-π * t)) ^ 2 := by nlinarith [sq_nonneg (1 / 2 - rexp (-π * t))]
    nlinarith [mul_nonneg (exp_pos (-π * (a ^ 2 + 1) * t)).le (sub_nonneg.mpr hs)]
  have hsecond := div_le_two_mul (mul_nonneg ha (exp_pos (-π * a ^ 2 * t)).le) hden
  have hweight : a * rexp (-π * a ^ 2 * t) = a * rexp (-(π * b) * t) := by
    by_cases h : a = 0 <;> simp [b, h, neg_mul]
  rw [norm_of_nonneg (exp_pos _).le]
  calc
    _ ≤ _ := (F_nat_one_le ha ht).trans (add_le_add hfirst hsecond)
    _ ≤ _ := by rw [hweight]; nlinarith

end k_eq_one

end nat

section int

/-- Summand in the sum to be bounded (`ℤ` version). -/
def f_int (k : ℕ) (a t : ℝ) (n : ℤ) : ℝ := |n + a| ^ k * exp (-π * (n + a) ^ 2 * t)

lemma f_int_ofNat (k : ℕ) {a : ℝ} (ha : 0 ≤ a) (t : ℝ) (n : ℕ) :
    f_int k a t (Int.ofNat n) = f_nat k a t n := by
  rw [f_int, f_nat, Int.ofNat_eq_natCast, Int.cast_natCast, abs_of_nonneg (by positivity)]

lemma f_int_negSucc (k : ℕ) {a : ℝ} (ha : a ≤ 1) (t : ℝ) (n : ℕ) :
    f_int k a t (Int.negSucc n) = f_nat k (1 - a) t n := by
  have : (Int.negSucc n) + a = -(n + (1 - a)) := by { push_cast; ring }
  rw [f_int, f_nat, this, abs_neg, neg_sq, abs_of_nonneg (by linarith)]

lemma summable_f_int (k : ℕ) (a : ℝ) {t : ℝ} (ht : 0 < t) : Summable (f_int k a t) := by
  apply Summable.of_norm
  suffices ∀ n, ‖f_int k a t n‖ = ‖(Int.rec (f_nat k a t) (f_nat k (1 - a) t) : ℤ → ℝ) n‖ from
    funext this ▸ (HasSum.int_rec (summable_f_nat k a ht).hasSum
      (summable_f_nat k (1 - a) ht).hasSum).summable.norm
  intro n
  rcases n with - | m
  · simp only [f_int, f_nat, Int.ofNat_eq_natCast, Int.cast_natCast, norm_mul, norm_eq_abs, abs_pow,
      abs_abs]
  · simp only [f_int, f_nat, Int.cast_negSucc, norm_mul, norm_eq_abs, abs_pow, abs_abs,
      (by { push_cast; ring } : -↑(m + 1) + a = -(m + (1 - a))), abs_neg, neg_sq]

lemma summable_f_int_iff (k : ℕ) (a t : ℝ) : Summable (f_int k a t) ↔ 0 < t := by
  refine ⟨fun h ↦ (summable_f_nat_iff k a t).mp ?_, summable_f_int k a⟩
  apply Summable.of_norm
  refine (h.norm.comp_injective (Int.ofNat_injective)).congr fun n ↦ ?_
  simp only [Function.comp_apply, f_int, f_nat, Int.ofNat_eq_natCast, Int.cast_natCast,
    norm_mul, norm_pow, Real.norm_eq_abs, abs_abs]

/-- The sum to be bounded (`ℤ` version). -/
def F_int (k : ℕ) (a : UnitAddCircle) (t : ℝ) (ht : 0 < t) : ℝ :=
  (show Function.Periodic (fun b ↦ tsum (fun n : ℤ ↦ f_int k b t n) (.unconditional ℤ)
    (summable_f_int k b ht).hasUniqueSum) 1 by
    intro b
    simp_rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (f := fun n ↦ f_int k b t n)]
    simp only [f_int, ← add_assoc, add_comm, Equiv.coe_addRight, Int.cast_add, Int.cast_one]).lift a

lemma F_int_eq_of_mem_Icc (k : ℕ) {a : ℝ} (ha : a ∈ Icc 0 1) {t : ℝ} (ht : 0 < t) :
    F_int k a t ht = (F_nat k a t ht) + (F_nat k (1 - a) t ht) := by
  simp only [F_int, F_nat, Function.Periodic.lift_coe]
  convert!
    ((summable_f_nat k a ht).hasSum.int_rec (summable_f_nat k (1 - a) ht).hasSum).tsum_eq using
    3 with n
  cases n
  · rw [f_int_ofNat _ ha.1]
  · rw [f_int_negSucc _ ha.2]

lemma exists_F_nat (k : ℕ) (a : ℝ) :
    ∃ F : ℝ → ℝ, ∀ t, ∀ ht : 0 < t, F t = F_nat k a t ht := by
  refine Classical.axiomOfChoice
    (r := fun t : ℝ ↦ fun y ↦ ∀ ht : 0 < t, y = F_nat k a t ht) ?_
  intro t
  by_cases ht : 0 < t
  · exact ⟨F_nat k a t ht, fun _ ↦ rfl⟩
  · exact ⟨0, fun h ↦ (ht h).elim⟩

lemma exists_F_int (k : ℕ) (a : UnitAddCircle) :
    ∃ F : ℝ → ℝ, ∀ t, ∀ ht : 0 < t, F t = F_int k a t ht := by
  refine Classical.axiomOfChoice
    (r := fun t : ℝ ↦ fun y ↦ ∀ ht : 0 < t, y = F_int k a t ht) ?_
  intro t
  by_cases ht : 0 < t
  · exact ⟨F_int k a t ht, fun _ ↦ rfl⟩
  · exact ⟨0, fun h ↦ (ht h).elim⟩

lemma isBigO_atTop_F_int_zero_sub (a : UnitAddCircle) {F : ℝ → ℝ}
    (hF : ∀ t, ∀ ht : 0 < t, F t = F_int 0 a t ht) : ∃ p, 0 < p ∧
    (fun t ↦ F t - (if a = 0 then 1 else 0)) =O[atTop] fun t ↦ exp (-p * t) := by
  obtain ⟨a, ha, rfl⟩ := a.eq_coe_Ico
  obtain ⟨G, hG⟩ := exists_F_nat 0 a
  obtain ⟨H, hH⟩ := exists_F_nat 0 (1 - a)
  obtain ⟨p, hp, hp'⟩ := isBigO_atTop_F_nat_zero_sub ha.1 hG
  obtain ⟨q, hq, hq'⟩ := isBigO_atTop_F_nat_zero_sub (sub_nonneg.mpr ha.2.le) hH
  simp_rw [AddCircle.coe_eq_zero_iff_of_mem_Ico ha]
  simp_rw [eq_false_intro (by linarith [ha.2] : 1 - a ≠ 0), ite_false, sub_zero] at hq'
  refine ⟨_, lt_min hp hq, ?_⟩
  have : (fun t ↦ F t - (if a = 0 then 1 else 0)) =ᶠ[atTop]
      fun t ↦ (G t - (if a = 0 then 1 else 0)) + H t := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [hF t ht, hG t ht, hH t ht]
    rw [F_int_eq_of_mem_Icc 0 (Ico_subset_Icc_self ha) ht]
    ring
  refine this.isBigO.trans ((hp'.trans ?_).add (hq'.trans ?_)) <;>
  apply isBigO_exp_neg_mul_of_le
  exacts [min_le_left .., min_le_right ..]

lemma isBigO_atTop_F_int_one (a : UnitAddCircle) {F : ℝ → ℝ}
    (hF : ∀ t, ∀ ht : 0 < t, F t = F_int 1 a t ht) : ∃ p, 0 < p ∧
    F =O[atTop] fun t ↦ exp (-p * t) := by
  obtain ⟨a, ha, rfl⟩ := a.eq_coe_Ico
  obtain ⟨G, hG⟩ := exists_F_nat 1 a
  obtain ⟨H, hH⟩ := exists_F_nat 1 (1 - a)
  obtain ⟨p, hp, hp'⟩ := isBigO_atTop_F_nat_one ha.1 hG
  obtain ⟨q, hq, hq'⟩ := isBigO_atTop_F_nat_one (sub_nonneg.mpr ha.2.le) hH
  refine ⟨_, lt_min hp hq, ?_⟩
  have : F =ᶠ[atTop] fun t ↦ G t + H t := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [hF t ht, hG t ht, hH t ht]
    exact F_int_eq_of_mem_Icc 1 (Ico_subset_Icc_self ha) ht
  refine this.isBigO.trans ((hp'.trans ?_).add (hq'.trans ?_)) <;>
  apply isBigO_exp_neg_mul_of_le
  exacts [min_le_left .., min_le_right ..]

end int

end HurwitzKernelBounds
