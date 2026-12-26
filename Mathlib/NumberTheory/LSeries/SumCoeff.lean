/-
Copyright (c) 2025 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.NumberTheory.LSeries.Basic

/-!
# Partial sums of coefficients of L-series

We prove several results involving partial sums of coefficients (or norm of coefficients) of
L-series.

## Main results

* `LSeriesSummable_of_sum_norm_bigO`: for `f : ℕ → ℂ`, if the partial sums
  `∑ k ∈ Icc 1 n, ‖f k‖` are `O(n ^ r)` for some real `0 ≤ r`, then the L-series `LSeries f`
  converges at `s : ℂ` for all `s` such that `r < s.re`.

* `LSeries_eq_mul_integral` : for `f : ℕ → ℂ`, if the partial sums `∑ k ∈ Icc 1 n, f k` are
  `O(n ^ r)` for some real `0 ≤ r` and the L-series `LSeries f` converges at `s : ℂ` with
  `r < s.re`, then `LSeries f s = s * ∫ t in Set.Ioi 1, (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * t ^ (-(s + 1))`.

* `LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div` : assume that `f : ℕ → ℂ` satisfies that
  `(∑ k ∈ Icc 1 n, f k) / n` tends to some complex number `l` when `n → ∞` and that the L-series
  `LSeries f` converges for all `s : ℝ` such that `1 < s`. Then `(s - 1) * F s` tends
  to `l` when `s → 1` with `1 < s`.

-/

public section

open Finset Filter MeasureTheory Complex Asymptotics

open scoped Topology

private lemma term_eq_cpow_neg_mul_of_zero {f : ℕ → ℂ} (hf : f 0 = 0) (s : ℂ) (n : ℕ) :
    LSeries.term f s n = (n : ℂ) ^ (-s) * f n := by
  cases n with
  | zero => simp [hf]
  | succ n =>
    exact (LSeries.term_eq_mul_cpow_neg f s ⟨n + 1, Nat.succ_pos n⟩).trans (mul_comm _ _)

section summable

variable {f : ℕ → ℂ} {r : ℝ} {s : ℂ}

private theorem LSeriesSummable_of_sum_norm_bigO_aux (hf : f 0 = 0)
    (hO : (fun n ↦ ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] fun n ↦ (n : ℝ) ^ r)
    (hr : 0 ≤ r) (hs : r < s.re) :
    LSeriesSummable f s := by
  have h₁ : -s ≠ 0 := neg_ne_zero.mpr <| ne_zero_of_re_pos (hr.trans_lt hs)
  have h₂ : (-s).re + r ≤ 0 := by
    rw [neg_re, neg_add_nonpos_iff]
    exact hs.le
  have h₃ (t : ℝ) (ht : t ∈ Set.Ici 1) : DifferentiableAt ℝ (fun x : ℝ ↦ ‖(x : ℂ) ^ (-s)‖) t :=
    have ht' : t ≠ 0 := (zero_lt_one.trans_le ht).ne'
    (differentiableAt_id.ofReal_cpow_const ht' h₁).norm ℝ <|
      (cpow_ne_zero_iff_of_exponent_ne_zero h₁).mpr <| ofReal_ne_zero.mpr ht'
  have h₄ : (deriv fun t : ℝ ↦ ‖(t : ℂ) ^ (-s)‖) =ᶠ[atTop] fun t ↦ -s.re * t ^ (-(s.re + 1)) := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    simpa only [neg_re, neg_add'] using deriv_norm_ofReal_cpow (-s) ht
  simp_rw [LSeriesSummable, funext (term_eq_cpow_neg_mul_of_zero hf s)]
  refine summable_mul_of_bigO_atTop' (f := fun t ↦ (t : ℂ) ^ (-s))
    (g := fun t ↦ t ^ (-(s.re + 1) + r)) _ h₃ ?_ ?_ ?_ ?_
  · refine (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_Ioi_deriv_norm_ofReal_cpow zero_lt_one ?_)).locallyIntegrableOn
    exact neg_re _ ▸ neg_nonpos.mpr <| hr.trans hs.le
  · refine (IsBigO.mul_atTop_rpow_natCast_of_isBigO_rpow _ _ _ ?_ hO h₂).congr_right (by simp)
    exact (norm_ofReal_cpow_eventually_eq_atTop _).isBigO.natCast_atTop
  · refine h₄.isBigO.of_const_mul_right.mul_atTop_rpow_of_isBigO_rpow _ r _ ?_ le_rfl
    exact (hO.comp_tendsto tendsto_nat_floor_atTop).trans <|
      isEquivalent_nat_floor.isBigO.rpow hr (eventually_ge_atTop 0)
  · rwa [integrableAtFilter_rpow_atTop_iff, neg_add_lt_iff_lt_add, add_neg_cancel_right]

/-- If the partial sums `∑ k ∈ Icc 1 n, ‖f k‖` are `O(n ^ r)` for some real `0 ≤ r`, then the
L-series `LSeries f` converges at `s : ℂ` for all `s` such that `r < s.re`. -/
theorem LSeriesSummable_of_sum_norm_bigO
    (hO : (fun n ↦ ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] fun n ↦ (n : ℝ) ^ r)
    (hr : 0 ≤ r) (hs : r < s.re) :
    LSeriesSummable f s := by
  have h₁ : (fun n ↦ if n = 0 then 0 else f n) =ᶠ[atTop] f := by
    filter_upwards [eventually_ne_atTop 0] with n hn using by simp_rw [ite_eq_right hn]
  refine (LSeriesSummable_of_sum_norm_bigO_aux (ite_eq_left rfl) ?_ hr hs).congr' _ h₁
  refine hO.congr' (Eventually.of_forall fun _ ↦ Finset.sum_congr rfl fun _ h ↦ ?_) EventuallyEq.rfl
  rw [ite_eq_right (zero_lt_one.trans_le (mem_Icc.mp h).1).ne']

/-- If `f` takes nonnegative real values and the partial sums `∑ k ∈ Icc 1 n, f k` are `O(n ^ r)`
for some real `0 ≤ r`, then the L-series `LSeries f` converges at `s : ℂ` for all `s`
such that `r < s.re`. -/
theorem LSeriesSummable_of_sum_norm_bigO_and_nonneg
    {f : ℕ → ℝ} (hO : (fun n ↦ ∑ k ∈ Icc 1 n, f k) =O[atTop] fun n ↦ (n : ℝ) ^ r)
    (hf : ∀ n, 0 ≤ f n) (hr : 0 ≤ r) (hs : r < s.re) :
    LSeriesSummable (fun n ↦ f n) s :=
  LSeriesSummable_of_sum_norm_bigO (by simpa [abs_of_nonneg (hf _)]) hr hs

end summable

section integralrepresentation

/-- The integral representing an L-series converges under a growth bound
on the partial sums of its coefficients. -/
theorem integrableOn_Ioi_sum_mul_cpow (f : ℕ → ℂ) {r : ℝ} (hr : 0 ≤ r) {s : ℂ} (hs : r < s.re)
    (hO : (fun n ↦ ∑ k ∈ Icc 1 n, f k) =O[atTop] fun n ↦ (n : ℝ) ^ r) :
    IntegrableOn (fun t : ℝ ↦ (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * t ^ (-(s + 1))) (Set.Ioi 1) := by
  have h₁ : (fun t : ℝ ↦ ∑ k ∈ Icc 1 ⌊t⌋₊, f k) =O[atTop] fun t ↦ t ^ r :=
    (hO.comp_tendsto tendsto_nat_floor_atTop).trans
      (isEquivalent_nat_floor.isBigO.rpow hr (eventually_ge_atTop 0))
  simp_rw [mul_comm]
  refine integrableOn_mul_sum_Icc_of_isBigO f zero_le_one ?_ (g := fun t ↦
    t ^ ((-(s + 1)).re + r)) ?_ ?_
  · refine ContinuousOn.locallyIntegrableOn (fun t ht ↦ ?_) measurableSet_Ici
    exact (continuousAt_ofReal_cpow_const _ _ <|
      Or.inr (zero_lt_one.trans_le ht).ne').continuousWithinAt
  · refine IsBigO.mul_atTop_rpow_of_isBigO_rpow _ _ _ ?_ h₁ le_rfl
    exact (norm_ofReal_cpow_eventually_eq_atTop _).isBigO.of_norm_left
  · rw [integrableAtFilter_rpow_atTop_iff, neg_re, add_re, one_re]
    linarith

private theorem LSeries_eq_mul_integral_aux {f : ℕ → ℂ} (hf : f 0 = 0) {r : ℝ} (hr : 0 ≤ r) {s : ℂ}
    (hs : r < s.re) (hS : LSeriesSummable f s)
    (hO : (fun n ↦ ∑ k ∈ Icc 1 n, f k) =O[atTop] fun n ↦ (n : ℝ) ^ r) :
    LSeries f s hS = s * integral (volume.restrict (Set.Ioi (1 : ℝ)))
      (fun t ↦ (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * t ^ (-(s + 1)))
      (integrableOn_Ioi_sum_mul_cpow f hr hs hO).bochnerIntegralExists := by
  have h₁ : (-s - 1).re + r < -1 := by
    rwa [sub_re, one_re, neg_re, neg_sub_left, neg_add_lt_iff_lt_add, add_neg_cancel_comm]
  have h₂ : s ≠ 0 := ne_zero_of_re_pos (hr.trans_lt hs)
  have h₃ (t : ℝ) (ht : t ∈ Set.Ici 1) : DifferentiableAt ℝ (fun x : ℝ ↦ (x : ℂ) ^ (-s)) t :=
    differentiableAt_id.ofReal_cpow_const (zero_lt_one.trans_le ht).ne' (neg_ne_zero.mpr h₂)
  have h₄ : ∀ n, ∑ k ∈ Icc 0 n, f k = ∑ k ∈ Icc 1 n, f k := fun n ↦ by
    rw [← insert_Icc_add_one_left_eq_Icc n.zero_le, sum_insert (by aesop), hf, zero_add, zero_add]
  rw [← integral_const_mul s _ (integrableOn_Ioi_sum_mul_cpow f hr hs hO).bochnerIntegralExists]
  simp_rw [← h₄] at hO
  refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr hS.hasSum.tendsto_sum_nat) ?_
  simp_rw [Nat.range_succ_eq_Icc_zero, term_eq_cpow_neg_mul_of_zero hf]
  convert!
    tendsto_sum_mul_atTop_nhds_one_sub_integral₀ (f := fun x ↦ (x : ℂ) ^ (-s)) (l := 0) ?_ hf h₃ ?_
      ?_ ?_ (integrableAtFilter_rpow_atTop_iff.mpr h₁)
  · rw [zero_sub, ← integral_neg]
    apply integral_congr_ae
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    simp only [Pi.neg_apply]
    rw [deriv_ofReal_cpow_const (zero_lt_one.trans ht).ne', h₄]
    · ring_nf
    · exact neg_ne_zero.mpr <| ne_zero_of_re_pos (hr.trans_lt hs)
  · refine (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi <|
      integrableOn_Ioi_deriv_ofReal_cpow zero_lt_one
        (by simpa using! hr.trans_lt hs)).locallyIntegrableOn
  · have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(s.re - r))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by rwa [sub_pos])).comp tendsto_natCast_atTop_atTop
    refine (IsBigO.mul_atTop_rpow_natCast_of_isBigO_rpow (-s.re) _ _ ?_ hO ?_).trans_tendsto hlim
    · exact isBigO_norm_left.mp <| (norm_ofReal_cpow_eventually_eq_atTop _).isBigO.natCast_atTop
    · linarith
  · refine .mul_atTop_rpow_of_isBigO_rpow (-(s + 1).re) r _ ?_ ?_ (by rw [← neg_re, neg_add'])
    · simpa [-neg_add_rev, neg_add'] using! isBigO_deriv_ofReal_cpow_const_atTop _
    · exact (hO.comp_tendsto tendsto_nat_floor_atTop).trans <|
        isEquivalent_nat_floor.isBigO.rpow hr (eventually_ge_atTop 0)

/-- If the partial sums `∑ k ∈ Icc 1 n, f k` are `O(n ^ r)` for some real `0 ≤ r` and the
L-series `LSeries f` converges at `s : ℂ` with `r < s.re`, then
`LSeries f s = s * ∫ t in Set.Ioi 1, (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * t ^ (-(s + 1))`. -/
theorem LSeries_eq_mul_integral (f : ℕ → ℂ) {r : ℝ} (hr : 0 ≤ r) {s : ℂ} (hs : r < s.re)
    (hS : LSeriesSummable f s)
    (hO : (fun n ↦ ∑ k ∈ Icc 1 n, f k) =O[atTop] fun n ↦ (n : ℝ) ^ r) :
    LSeries f s hS = s * integral (volume.restrict (Set.Ioi (1 : ℝ)))
      (fun t ↦ (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * t ^ (-(s + 1)))
      (integrableOn_Ioi_sum_mul_cpow f hr hs hO).bochnerIntegralExists := by
  have hS' : LSeriesSummable (fun n ↦ if n = 0 then 0 else f n) s :=
    (LSeriesSummable_congr s (fun {n} hn ↦ ite_eq_right hn)).mpr hS
  have (n : _) : ∑ k ∈ Icc 1 n, (if k = 0 then 0 else f k) = ∑ k ∈ Icc 1 n, f k :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [ite_eq_right (zero_lt_one.trans_le (mem_Icc.mp hk).1).ne']
  have hO' : (fun n ↦ ∑ k ∈ Icc 1 n, (if k = 0 then 0 else f k)) =O[atTop]
      fun n ↦ (n : ℝ) ^ r := by simpa only [this]
  rw [← LSeries_congr (fun {n} hn ↦ ite_eq_right hn) s hS',
    LSeries_eq_mul_integral_aux (ite_eq_left rfl) hr hs hS' hO']
  congr 1
  apply integral_congr_ae
  exact .of_forall fun t ↦ by simp only [this]

/-- A version of `LSeries_eq_mul_integral` where we use the stronger condition that the partial sums
`∑ k ∈ Icc 1 n, ‖f k‖` are `O(n ^ r)` to deduce the integral representation. -/
theorem LSeries_eq_mul_integral' (f : ℕ → ℂ) {r : ℝ} (hr : 0 ≤ r) {s : ℂ} (hs : r < s.re)
    (hO : (fun n ↦ ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] fun n ↦ (n : ℝ) ^ r) :
    LSeries f s (LSeriesSummable_of_sum_norm_bigO hO hr hs) =
      s * integral (volume.restrict (Set.Ioi (1 : ℝ)))
        (fun t ↦ (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * t ^ (-(s + 1)))
        (integrableOn_Ioi_sum_mul_cpow f hr hs
          ((isBigO_of_le _ fun _ ↦ (norm_sum_le _ _).trans
            (Real.le_norm_self _)).trans hO)).bochnerIntegralExists :=
  LSeries_eq_mul_integral _ hr hs (LSeriesSummable_of_sum_norm_bigO hO hr hs) <|
    (isBigO_of_le _ fun _ ↦ (norm_sum_le _ _).trans <| Real.le_norm_self _).trans hO

/-- If `f` takes nonnegative real values and the partial sums `∑ k ∈ Icc 1 n, f k` are `O(n ^ r)`
for some real `0 ≤ r`, then for `s : ℂ` with `r < s.re`, we have
`LSeries f s = s * ∫ t in Set.Ioi 1, (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * t ^ (-(s + 1))`. -/
theorem LSeries_eq_mul_integral_of_nonneg (f : ℕ → ℝ) {r : ℝ} (hr : 0 ≤ r) {s : ℂ} (hs : r < s.re)
    (hO : (fun n ↦ ∑ k ∈ Icc 1 n, f k) =O[atTop] fun n ↦ (n : ℝ) ^ r) (hf : ∀ n, 0 ≤ f n) :
    LSeries (fun n ↦ f n) s (LSeriesSummable_of_sum_norm_bigO_and_nonneg hO hf hr hs) =
      s * integral (volume.restrict (Set.Ioi (1 : ℝ)))
        (fun t ↦ (∑ k ∈ Icc 1 ⌊t⌋₊, (f k : ℂ)) * t ^ (-(s + 1)))
        (integrableOn_Ioi_sum_mul_cpow (fun k ↦ f k) hr hs
          ((isBigO_of_le _ fun _ ↦ (norm_sum_le _ _).trans
            (Real.le_norm_self _)).trans
            (hO.congr_left fun _ ↦ by simp [abs_of_nonneg (hf _)]))).bochnerIntegralExists :=
  LSeries_eq_mul_integral' _ hr hs <| hO.congr_left fun _ ↦ by simp [abs_of_nonneg (hf _)]

end integralrepresentation

noncomputable section residue

variable {f : ℕ → ℂ} {l : ℂ}

section lemmas

private lemma isBigO_natCast_of_tendsto_div {𝕜 : Type*} [RCLike 𝕜] {g : ℕ → 𝕜} {b : 𝕜}
    (h : Tendsto (fun n : {n : ℕ // n ≠ 0} ↦
      Checked.div (g n) (n : 𝕜) (Nat.cast_ne_zero.mpr n.2).isUnit)
      (comap Subtype.val atTop) (𝓝 b)) : g =O[atTop] fun n ↦ (n : ℝ) ^ (1 : ℝ) := by
  apply isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (a := b)
  let φ (n : {n : ℕ // (n : ℝ) ^ (1 : ℝ) ≠ 0}) : {n : ℕ // n ≠ 0} :=
    ⟨n, by simpa only [Real.rpow_one, Nat.cast_ne_zero] using n.2⟩
  have hφ : Tendsto φ (comap Subtype.val atTop) (comap Subtype.val atTop) :=
    tendsto_comap_iff.mpr tendsto_comap
  apply (h.comp hφ).congr
  intro n
  simp only [Function.comp_apply, φ, Real.rpow_one, RCLike.ofReal_natCast]

private theorem lemma₁ (hlim : Tendsto (fun n : {n : ℕ // n ≠ 0} ↦
      Checked.div (∑ k ∈ Icc 1 (n : ℕ), f k) (n : ℕ)
        (Nat.cast_ne_zero.mpr n.2).isUnit) (comap Subtype.val atTop) (𝓝 l))
    {s : ℝ} (hs : 1 < s) :
    IntegrableOn (fun t : ℝ ↦ (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * (t : ℂ) ^ (-(s : ℂ) - 1)) (Set.Ici 1) := by
  refine Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi ?_
  simpa only [neg_add'] using integrableOn_Ioi_sum_mul_cpow f zero_le_one
    (s := (s : ℂ)) (by rwa [ofReal_re]) (isBigO_natCast_of_tendsto_div hlim)

private theorem lemma₂ {s T ε : ℝ} {S : ℝ → ℂ} (hs : 1 < s)
    (hS₁ : LocallyIntegrableOn (fun t ↦ S t) (Set.Ici 1)) (hS₂ : ∀ t ≥ T, ‖S t‖ ≤ ε * t) :
    IntegrableOn (fun t : ℝ ↦ ‖S t‖ * (t ^ (-s - 1))) (Set.Ici 1) := by
  have h : LocallyIntegrableOn (fun t : ℝ ↦ ‖S t‖ * (t ^ (-s - 1))) (Set.Ici 1) := by
    refine hS₁.norm.mul_continuousOn ?_ isLocallyClosed_Ici
    exact fun t ht ↦ (Real.continuousAt_rpow_const _ _
      <| Or.inl (zero_lt_one.trans_le ht).ne').continuousWithinAt
  refine h.integrableOn_of_isBigO_atTop (g := fun t ↦ t ^ (-s)) (isBigO_iff.mpr ⟨ε, ?_⟩) ?_
  · filter_upwards [eventually_ge_atTop T, eventually_gt_atTop 0] with t ht ht'
    simpa [abs_of_nonneg, Real.rpow_nonneg, ht'.le, Real.rpow_sub ht', mul_assoc, ht'.ne',
      mul_div_cancel₀] using mul_le_mul_of_nonneg_right (hS₂ t ht) (norm_nonneg <| t ^ (-s - 1))
  · exact integrableAtFilter_rpow_atTop_iff.mpr <| neg_lt_neg_iff.mpr hs

end lemmas

section proof
-- See `LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_aux₃` for the strategy of proof

private theorem LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_aux₁
    (hlim : Tendsto (fun n : {n : ℕ // n ≠ 0} ↦
      Checked.div (∑ k ∈ Icc 1 (n : ℕ), f k) (n : ℕ)
        (Nat.cast_ne_zero.mpr n.2).isUnit) (comap Subtype.val atTop) (𝓝 l)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ‖(∑ k ∈ Icc 1 ⌊t⌋₊, f k) - l * t‖ < ε * t := by
  let n : {t : ℝ // 1 ≤ t} → {n : ℕ // n ≠ 0} :=
    fun t ↦ ⟨⌊(t : ℝ)⌋₊, (Nat.floor_pos.mpr t.2).ne'⟩
  have hn : Tendsto n (comap Subtype.val atTop) (comap Subtype.val atTop) :=
    tendsto_comap_iff.mpr (tendsto_nat_floor_atTop.comp tendsto_comap)
  let u : {t : ℝ // 1 ≤ t} → {t : ℝ // t ≠ 0} :=
    fun t ↦ ⟨t, (zero_lt_one.trans_le t.2).ne'⟩
  have hu : Tendsto u (comap Subtype.val atTop) (comap Subtype.val atTop) :=
    tendsto_comap_iff.mpr tendsto_comap
  have h_lim' : Tendsto (fun t : {t : ℝ // 1 ≤ t} ↦
      Checked.div (∑ k ∈ Icc 1 ⌊(t : ℝ)⌋₊, f k) (t : ℝ)
        (ofReal_ne_zero.mpr (zero_lt_one.trans_le t.2).ne').isUnit)
      (comap Subtype.val atTop) (𝓝 l) := by
    have h := (hlim.comp hn).mul ((tendsto_nat_floor_div_atTop.comp hu).ofReal)
    simpa only [n, u, Function.comp_def, ofReal_div, ofReal_natCast,
      ofReal_one, mul_one, div_mul_div_cancel₀] using h
  have hmap : map (Subtype.val : {t : ℝ // 1 ≤ t} → ℝ)
      (comap Subtype.val atTop) = atTop :=
    map_comap_of_mem (by simpa only [Subtype.range_coe_subtype] using
      (show {t : ℝ | 1 ≤ t} ∈ atTop from eventually_ge_atTop 1))
  rw [← hmap, eventually_map]
  filter_upwards [Metric.tendsto_nhds.mp h_lim' ε hε] with t ht₂
  have ht₁ : 0 < (t : ℝ) := zero_lt_one.trans_le t.2
  rw [dist_eq_norm, div_sub', norm_div, div_lt_iff₀ (norm_pos_iff.mpr (ofReal_ne_zero.mpr ht₁.ne')),
    norm_real, Real.norm_of_nonneg ht₁.le] at ht₂
  simpa only [mul_comm] using ht₂

private theorem LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_aux₂ {s T ε : ℝ} {S : ℝ → ℂ}
    (hS : LocallyIntegrableOn (fun t ↦ S t - l * t) (Set.Ici 1)) (hε : 0 < ε)
    (hs : 1 < s) (hT₁ : 1 ≤ T) (hT : ∀ t ≥ T, ‖S t - l * t‖ ≤ ε * t) :
    (s - 1) * integral (volume.restrict (Set.Ioi T))
      (fun t ↦ ‖S t - l * t‖ * t ^ (-s - 1))
      ((lemma₂ hs hS hT).mono_set (Set.Ioi_subset_Ici_iff.mpr hT₁)).bochnerIntegralExists ≤ ε := by
  have hT₀ : 0 < T := zero_lt_one.trans_le hT₁
  have h {t : ℝ} (ht : 0 < t) : t ^ (-s) = t * t ^ (-s - 1) := by
    rw [← Real.rpow_one_add' ht.le (by linarith : 1 + (-s - 1) ≠ 0)]
    congr 1
    ring
  have hhi := integrableOn_Ioi_rpow_of_lt (neg_lt_neg_iff.mpr hs) hT₀
  have hhi' := integrableOn_Ioi_rpow_of_lt (neg_lt_neg_iff.mpr hs) zero_lt_one
  calc
    _ ≤ (s - 1) * integral (volume.restrict (Set.Ioi T)) (fun t ↦ ε * t ^ (-s))
        (hhi.const_mul ε).bochnerIntegralExists := by
      refine mul_le_mul_of_nonneg_left (setIntegral_mono_on ?_ ?_ measurableSet_Ioi fun t ht ↦ ?_)
        (sub_pos_of_lt hs).le
      · exact ((lemma₂ hs hS hT).mono_set (Set.Ioi_subset_Ici_iff.mpr hT₁)).bochnerIntegralExists
      · exact (hhi.const_mul ε).bochnerIntegralExists
      · have ht' : 0 < t := hT₀.trans ht
        rw [h ht', ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hT t ht.le) (Real.rpow_nonneg ht'.le _)
    _ ≤ ε * ((s - 1) * integral (volume.restrict (Set.Ioi (1 : ℝ))) (fun t ↦ t ^ (-s))
        hhi'.bochnerIntegralExists) := by
      rw [integral_const_mul _ _ hhi.bochnerIntegralExists, ← mul_assoc, ← mul_assoc,
        mul_comm ε]
      refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hhi'.bochnerIntegralExists ?_
        (Set.Ioi_subset_Ioi hT₁).eventuallySubset hhi.bochnerIntegralExists)
        (mul_nonneg (sub_pos_of_lt hs).le hε.le)
      exact (ae_restrict_iff' measurableSet_Ioi).mpr <| univ_mem' fun t ht ↦
        Real.rpow_nonneg (zero_le_one.trans ht.le) _
    _ = ε := by
      rw [integral_Ioi_rpow_of_lt (by rwa [neg_lt_neg_iff]) zero_lt_one, Real.one_rpow]
      field [show -s + 1 ≠ 0 by linarith]

private theorem LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_aux₃
    (hlim : Tendsto (fun n : {n : ℕ // n ≠ 0} ↦
      Checked.div (∑ k ∈ Icc 1 (n : ℕ), f k) (n : ℕ)
        (Nat.cast_ne_zero.mpr n.2).isUnit) (comap Subtype.val atTop) (𝓝 l))
    {F : ℝ → ℂ} (hfS : ∀ s : ℝ, 1 < s → LSeriesHasSum f s (F s)) {ε : ℝ} (hε : ε > 0) :
    ∃ C ≥ 0, (fun s : ℝ ↦ ‖(s - 1) * F s - s * l‖) ≤ᶠ[𝓝[>] 1]
      fun s ↦ (s - 1) * s * C + s * ε := by
  obtain ⟨T, hT₁, hT⟩ := (eventually_forall_ge_atTop.mpr
    (LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_aux₁
      hlim hε)).frequently.forall_exists_of_atTop 1
  let S : ℝ → ℂ := fun t ↦ ∑ k ∈ Icc 1 ⌊t⌋₊, f k
  have h₀ : LocallyIntegrableOn (fun t ↦ S t - l * t) (Set.Ici 1) := by
    refine .sub ?_ <| ContinuousOn.locallyIntegrableOn (by fun_prop) measurableSet_Ici
    simpa using locallyIntegrableOn_mul_sum_Icc f zero_le_one (locallyIntegrableOn_const 1)
  have h₂ : IntegrableOn (fun t : ℝ ↦ ‖S t - l * t‖ * (t ^ ((-1 : ℝ) - 1))) (Set.Ioc 1 T) := by
    refine ((h₀.norm.mul_continuousOn ?_ isLocallyClosed_Ici).integrableOn_compact_subset
      Set.Icc_subset_Ici_self isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
    exact fun t ht ↦ (Real.continuousAt_rpow_const _ _
      <| Or.inl (zero_lt_one.trans_le ht).ne').continuousWithinAt
  let C := integral (volume.restrict (Set.Ioc 1 T))
    (fun t ↦ ‖S t - l * t‖ * t ^ ((-1 : ℝ) - 1)) h₂.bochnerIntegralExists
  have hC : 0 ≤ C := by
    refine setIntegral_nonneg_ae measurableSet_Ioc (univ_mem' fun t ht ↦ ?_) h₂
    exact mul_nonneg (norm_nonneg _) <| Real.rpow_nonneg (zero_le_one.trans ht.1.le) _
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  rw [Set.mem_Ioi] at hs
  have hs' : 0 ≤ (s - 1) * s := mul_nonneg (sub_nonneg.mpr hs.le) (zero_le_one.trans hs.le)
  have h₁ : IntegrableOn (fun t ↦ ‖S t - l * t‖ * t ^ (-s - 1)) (Set.Ici 1) :=
    lemma₂ hs h₀ fun t ht ↦ (hT t ht).le
  have hcp := integrableOn_Ioi_cpow_of_lt
    (show (-(s : ℂ)).re < -1 by rwa [neg_re, ofReal_re, neg_lt_neg_iff]) zero_lt_one
  have h₃ : ((s : ℂ) - 1) * integral (volume.restrict (Set.Ioi (1 : ℝ)))
      (fun t ↦ (t : ℂ) ^ (-(s : ℂ))) hcp.bochnerIntegralExists = 1 := by
    rw [integral_Ioi_cpow_of_lt (by rwa [neg_re, ofReal_re, neg_lt_neg_iff]) zero_lt_one,
      ofReal_one, one_cpow]
    field
  have hleft := h₁.mono_set (show Set.Ioc 1 T ⊆ Set.Ici 1 from
    Set.Ioc_subset_Ioi_self.trans Set.Ioi_subset_Ici_self)
  have hright := h₁.mono_set (Set.Ioi_subset_Ici_iff.mpr hT₁)
  let Cs := integral (volume.restrict (Set.Ioc 1 T))
    (fun t ↦ ‖S t - l * t‖ * t ^ (-s - 1)) hleft.bochnerIntegralExists
  have h₄ : Cs ≤ C := by
    refine setIntegral_mono_on hleft.bochnerIntegralExists h₂.bochnerIntegralExists
      measurableSet_Ioc fun t ht ↦ ?_
    gcongr
    exact ht.1.le
  have hS := (lemma₁ hlim hs).mono_set Set.Ioi_subset_Ici_self
  have hsv : F s = s * integral (volume.restrict (Set.Ioi (1 : ℝ)))
      (fun t ↦ S t * (t : ℂ) ^ (-(s : ℂ) - 1)) hS.bochnerIntegralExists := by
    rw [← (hfS _ hs).LSeries_eq,
      LSeries_eq_mul_integral _ zero_le_one (by rwa [ofReal_re])
        (hfS _ hs).LSeriesSummable (isBigO_natCast_of_tendsto_div hlim)]
    congr 1
    apply integral_congr_ae
    exact .of_forall fun t ↦ by rw [neg_add']
  let R := fun t : ℝ ↦ (S t - l * t) * (t : ℂ) ^ (-(s : ℂ) - 1)
  have hR : HasBochnerIntegral R
      (integral _ _ hS.bochnerIntegralExists - l * integral _ _ hcp.bochnerIntegralExists)
      (volume.restrict (Set.Ioi 1)) := by
    refine ((hasBochnerIntegral_integral hS.bochnerIntegralExists).sub
      ((hasBochnerIntegral_integral hcp.bochnerIntegralExists).smul_of_comm l)).congr ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    have ht' : (t : ℂ) ≠ 0 := ne_zero_of_one_lt_re ht
    have hpow : (t : ℂ) ^ (-s : ℂ) = (t : ℂ) * (t : ℂ) ^ (-(s : ℂ) - 1) := by
      calc
        _ = (t : ℂ) ^ (1 + (-(s : ℂ) - 1)) := by congr 1; ring
        _ = _ := by rw [cpow_add _ _ ht', cpow_one]
    change S t * _ - l * (t : ℂ) ^ (-(s : ℂ)) = _
    rw [hpow]
    unfold R
    ring
  have hnorm : HasBochnerIntegral (fun t ↦ ‖R t‖)
      (Cs + integral (volume.restrict (Set.Ioi T))
        (fun t ↦ ‖S t - l * t‖ * t ^ (-s - 1)) hright.bochnerIntegralExists)
      (volume.restrict (Set.Ioi 1)) := by
    have h := (hasBochnerIntegral_integral hleft.bochnerIntegralExists).union
      (hasBochnerIntegral_integral hright.bochnerIntegralExists)
      Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
    rw [Set.Ioc_union_Ioi_eq_Ioi hT₁] at h
    refine h.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
    replace ht : 0 ≤ t := zero_le_one.trans ht.le
    simp only [R, norm_mul, show (-(s : ℂ) - 1) = (-s - 1 : ℝ) by simp,
      ← ofReal_cpow ht, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht _)]
  calc
    _ = ‖((s : ℂ) - 1) * s * integral _ R hR.bochnerIntegralExists‖ := by
      rw [hsv, hR.integral_eq]
      congr 1
      linear_combination (s : ℂ) * l * h₃
    _ ≤ (s - 1) * s * (Cs + integral (volume.restrict (Set.Ioi T))
        (fun t ↦ ‖S t - l * t‖ * t ^ (-s - 1)) hright.bochnerIntegralExists) := by
      rw [norm_mul, show ((s : ℂ) - 1) * s = ((s - 1) * s : ℝ) by simp, norm_real,
        Real.norm_of_nonneg hs']
      exact mul_le_mul_of_nonneg_left
        ((norm_integral_le_integral_norm R hR.bochnerIntegralExists).trans_eq hnorm.integral_eq) hs'
    _ ≤ (s - 1) * s * C + s * ((s - 1) * integral (volume.restrict (Set.Ioi T))
        (fun t ↦ ‖S t - l * t‖ * t ^ (-s - 1)) hright.bochnerIntegralExists) := by
      rw [mul_add, ← mul_assoc, mul_comm s]
      gcongr
    -- The second part is bounded using `LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_aux₂`
    -- since `‖S t - l t‖ ≤ ε * t` for all `t ≥ T`.
    _ ≤ (s - 1) * s * C + s * ε := by
      gcongr
      exact LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_aux₂ h₀ hε hs hT₁
        fun t ht ↦ (hT t ht.le).le

theorem LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div
    (hlim : Tendsto (fun n : {n : ℕ // n ≠ 0} ↦
      Checked.div (∑ k ∈ Icc 1 (n : ℕ), f k) (n : ℕ)
        (Nat.cast_ne_zero.mpr n.2).isUnit) (comap Subtype.val atTop) (𝓝 l))
    {F : ℝ → ℂ} (hfS : ∀ s : ℝ, 1 < s → LSeriesHasSum f s (F s)) :
    Tendsto (fun s : ℝ ↦ (s - 1) * F s) (𝓝[>] 1) (𝓝 l) := by
  have h₁ {C ε : ℝ} : Tendsto (fun s ↦ (s - 1) * s * C + s * ε) (𝓝[>] 1) (𝓝 ε) := by
    rw [show 𝓝 ε = 𝓝 ((1 - 1) * 1 * C + 1 * ε) by congr; ring]
    exact tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto (by fun_prop))
  have h₂ : IsBoundedUnder
      (fun x1 x2 ↦ x1 ≤ x2) (𝓝[>] 1) fun s : ℝ ↦ ‖(s - 1) * F s - s * l‖ := by
    obtain ⟨C, _, hC₂⟩ :=
      LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_aux₃ hlim hfS zero_lt_one
    exact h₁.isBoundedUnder_le.mono_le hC₂
  suffices Tendsto (fun s : ℝ ↦ (s - 1) * F s - s * l) (𝓝[>] 1) (𝓝 0) by
    rw [show 𝓝 l = 𝓝 (0 + 1 * l) by congr; ring]
    have h₃ : Tendsto (fun s : ℝ ↦ s * l) (𝓝[>] 1) (𝓝 (1 * l)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto (by fun_prop))
    exact (this.add h₃).congr fun _ ↦ by ring
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <| tendsto_of_le_liminf_of_limsup_le ?_ ?_ h₂ ?_
  · exact le_liminf_of_le h₂.isCoboundedUnder_ge (univ_mem' (fun _ ↦ norm_nonneg _))
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    obtain ⟨C, hC₁, hC₂⟩ := LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_aux₃ hlim hfS hε
    refine le_of_le_of_eq (limsup_le_limsup hC₂ ?_ h₁.isBoundedUnder_le) h₁.limsup_eq
    exact isCoboundedUnder_le_of_eventually_le _ (univ_mem' fun _ ↦ norm_nonneg _)
  · exact isBoundedUnder_of_eventually_ge (univ_mem' fun _ ↦ norm_nonneg _)

theorem LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg (f : ℕ → ℝ) {l : ℝ}
    (hf : Tendsto (fun n : {n : ℕ // n ≠ 0} ↦
      Checked.div (∑ k ∈ Icc 1 (n : ℕ), f k) (n : ℝ)
        (Nat.cast_ne_zero.mpr n.2).isUnit) (comap Subtype.val atTop) (𝓝 l))
    (hf' : ∀ n, 0 ≤ f n) {F : ℝ → ℂ}
    (hF : ∀ s : ℝ, 1 < s → ∀ h : LSeriesSummable (fun n ↦ f n) s,
      F s = LSeries (fun n ↦ f n) s h) :
    Tendsto (fun s : ℝ ↦ (s - 1) * F s) (𝓝[>] 1) (𝓝 l) := by
  refine LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div (f := fun n ↦ f n)
    (hf.ofReal.congr fun _ ↦ ?_) fun s hs ↦ ?_
  · simp
  · have h : LSeriesSummable (fun n ↦ f n) s :=
      LSeriesSummable_of_sum_norm_bigO_and_nonneg (isBigO_natCast_of_tendsto_div hf)
        hf' zero_le_one hs
    rw [hF s hs h]
    exact h.LSeriesHasSum

end proof

end residue
