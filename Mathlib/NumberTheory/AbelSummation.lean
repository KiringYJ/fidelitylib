/-
Copyright (c) 2024 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.Data.Nat.Monus.Lemmas
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Asymptotics
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Topology.Order.IsLocallyClosed

/-!
# Abel's summation formula

We prove several versions of Abel's summation formula.

## Results

* `sum_mul_eq_sub_sub_integral_mul`: general statement of the formula for a sum between two
  (nonnegative) reals `a` and `b`.

* `sum_mul_eq_sub_integral_mul`: a specialized version of `sum_mul_eq_sub_sub_integral_mul` for
  the case `a = 0`.

* `sum_mul_eq_sub_integral_mul₀`: a specialized version of `sum_mul_eq_sub_integral_mul` for
  when the first coefficient of the sequence is `0`. This is useful for `ArithmeticFunction`.

Primed versions of the three results above are also stated for when the endpoints are `Nat`.

* `tendsto_sum_mul_atTop_nhds_one_sub_integral`: limit version of `sum_mul_eq_sub_integral_mul`
  when `a` tends to `∞`.

* `tendsto_sum_mul_atTop_nhds_one_sub_integral₀`: limit version of `sum_mul_eq_sub_integral_mul₀`
  when `a` tends to `∞`.

* `summable_mul_of_bigO_atTop`: let `c : ℕ → 𝕜` and `f : ℝ → 𝕜` with `𝕜 = ℝ` or `ℂ`, prove the
  summability of `n ↦ (c n) * (f n)` using Abel's formula under some `bigO` assumptions at infinity.

## References

* <https://en.wikipedia.org/wiki/Abel%27s_summation_formula>

-/

public section

noncomputable section

open Finset MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜] (c : ℕ → 𝕜) {f : ℝ → 𝕜} {a b : ℝ}

namespace abelSummationProof

open intervalIntegral IntervalIntegrable

private theorem sumlocc {m : ℕ} (n : ℕ) :
    ∀ᵐ t, t ∈ Set.Icc (n : ℝ) (n + 1) → ∑ k ∈ Icc m ⌊t⌋₊, c k = ∑ k ∈ Icc m n, c k := by
  filter_upwards [Ico_ae_eq_Icc] with t h ht
  rw [Nat.floor_eq_on_Ico _ _ (h.mpr ht)]

open scoped Interval in
private theorem integralmulsum (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hf_int : IntegrableOn (deriv f) (Set.Icc a b)) (t₁ t₂ : ℝ) (n : ℕ) (h : t₁ ≤ t₂)
    (h₁ : n ≤ t₁) (h₂ : t₂ ≤ n + 1) (h₃ : a ≤ t₁) (h₄ : t₂ ≤ b) :
    HasIntervalIntegral (fun t ↦ deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k)
      ((f t₂ - f t₁) * ∑ k ∈ Icc 0 n, c k) volume t₁ t₂ := by
  have h_inc₁ : Ι t₁ t₂ ⊆ Set.Icc n (n + 1) :=
    Set.uIoc_of_le h ▸ Set.Ioc_subset_Icc_self.trans <| Set.Icc_subset_Icc h₁ h₂
  have h_inc₂ : Set.uIcc t₁ t₂ ⊆ Set.Icc a b := Set.uIcc_of_le h ▸ Set.Icc_subset_Icc h₃ h₄
  have hi : IntervalIntegrable (deriv f) volume t₁ t₂ :=
    (hf_int.mono_set h_inc₂).intervalIntegrable
  let T := (ContinuousLinearMap.toSpanSingleton 𝕜 (∑ k ∈ Icc 0 n, c k)).restrictScalars ℝ
  refine ((hasIntervalIntegral_deriv (fun t ht ↦ hf_diff t (h_inc₂ ht)) hi
    ).continuousLinearMap T).congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [sumlocc c n] with t he ht
  dsimp
  rw [he (h_inc₁ ht)]
  rfl

private theorem ineqofmemIco {k : ℕ} (hk : k ∈ Set.Ico (⌊a⌋₊ + 1) ⌊b⌋₊) :
    a ≤ k ∧ k + 1 ≤ b := by
  constructor
  · have := (Set.mem_Ico.mp hk).1
    exact le_of_lt <| (Nat.floor_lt' (by lia)).mp this
  · rw [← Nat.cast_add_one, ← Nat.le_floor_iff' (Nat.succ_ne_zero k)]
    exact (Set.mem_Ico.mp hk).2

private theorem ineqofmemIco' {k : ℕ} (hk : k ∈ Ico (⌊a⌋₊ + 1) ⌊b⌋₊) :
    a ≤ k ∧ k + 1 ≤ b :=
  ineqofmemIco (by rwa [← Finset.coe_Ico])

theorem _root_.integrableOn_mul_sum_Icc {m : ℕ} (ha : 0 ≤ a) {g : ℝ → 𝕜}
    (hg_int : IntegrableOn g (Set.Icc a b)) :
    IntegrableOn (fun t ↦ g t * ∑ k ∈ Icc m ⌊t⌋₊, c k) (Set.Icc a b) := by
  obtain hab | hab := le_or_gt a b
  · obtain hb | hb := eq_or_lt_of_le (Nat.floor_le_floor hab)
    · have : ∀ᵐ t, t ∈ Set.Icc a b → ∑ k ∈ Icc m ⌊a⌋₊, c k = ∑ k ∈ Icc m ⌊t⌋₊, c k := by
        filter_upwards [sumlocc c ⌊a⌋₊] with t ht₁ ht₂
        rw [ht₁ ⟨(Nat.floor_le ha).trans ht₂.1, hb ▸ ht₂.2.trans (Nat.lt_floor_add_one b).le⟩]
      rw [← ae_restrict_iff' measurableSet_Icc] at this
      exact IntegrableOn.congr_fun_ae
        (hg_int.mul_const _) ((Filter.EventuallyEq.refl _ g).mul this)
    · have h_locint {t₁ t₂ : ℝ} {n : ℕ} (h : t₁ ≤ t₂) (h₁ : n ≤ t₁) (h₂ : t₂ ≤ n + 1)
          (h₃ : a ≤ t₁) (h₄ : t₂ ≤ b) :
          IntervalIntegrable (fun t ↦ g t * ∑ k ∈ Icc m ⌊t⌋₊, c k) volume t₁ t₂ := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le h]
        exact (IntegrableOn.mono_set (hg_int.mul_const _) (Set.Icc_subset_Icc h₃ h₄)).congr
          <| ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc h₁ h₂)
            <| (ae_restrict_iff' measurableSet_Icc).mpr
              (by filter_upwards [sumlocc c n] with t h ht using by rw [h ht])
      have aux1 : 0 ≤ b := (Nat.pos_of_floor_pos <| (Nat.zero_le _).trans_lt hb).le
      have aux2 : ⌊a⌋₊ + 1 ≤ b := by rwa [← Nat.cast_add_one, ← Nat.le_floor_iff aux1]
      have aux3 : a ≤ ⌊a⌋₊ + 1 := (Nat.lt_floor_add_one _).le
      have aux4 : a ≤ ⌊b⌋₊ := le_of_lt (by rwa [← Nat.floor_lt ha])
      -- now break up into 3 subintervals
      rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (aux3.trans aux2)]
      have I1 : IntervalIntegrable _ volume a ↑(⌊a⌋₊ + 1) :=
        h_locint (mod_cast aux3) (Nat.floor_le ha) (mod_cast le_rfl) le_rfl (mod_cast aux2)
      have I2 : IntervalIntegrable _ volume ↑(⌊a⌋₊ + 1) ⌊b⌋₊ :=
        trans_iterate_Ico hb fun k hk ↦ h_locint (mod_cast k.le_succ)
          le_rfl (mod_cast le_rfl) (ineqofmemIco hk).1 (mod_cast (ineqofmemIco hk).2)
      have I3 : IntervalIntegrable _ volume ⌊b⌋₊ b :=
        h_locint (Nat.floor_le aux1) le_rfl (Nat.lt_floor_add_one _).le aux4 le_rfl
      exact (I1.trans I2).trans I3
  · rw [Set.Icc_eq_empty_of_lt hab]
    exact integrableOn_empty

theorem _root_.bochnerIntegralExists_mul_sum_Icc {m : ℕ} (ha : 0 ≤ a) {g : ℝ → 𝕜}
    (hg : IntegrableOn g (Set.Icc a b)) :
    BochnerIntegralExists (fun t ↦ g t * ∑ k ∈ Icc m ⌊t⌋₊, c k)
      (volume.restrict (Set.Ioc a b)) :=
  Integrable.bochnerIntegralExists
    ((integrableOn_mul_sum_Icc c ha hg).mono_set Set.Ioc_subset_Icc_self)

/-- Abel's summation formula. -/
theorem _root_.hasIntervalIntegral_mul_sum_Icc (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hf_int : IntegrableOn (deriv f) (Set.Icc a b)) :
    HasIntervalIntegral (fun t ↦ deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k)
      (f b * (∑ k ∈ Icc 0 ⌊b⌋₊, c k) - f a * (∑ k ∈ Icc 0 ⌊a⌋₊, c k) -
        ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k * c k) volume a b := by
  have aux1 : ⌊a⌋₊ ≤ a := Nat.floor_le ha
  have aux2 : b ≤ ⌊b⌋₊ + 1 := (Nat.lt_floor_add_one _).le
  -- We consider two cases depending on whether the sum is empty or not
  obtain hb | hb := eq_or_lt_of_le (Nat.floor_le_floor hab)
  · have h := integralmulsum c hf_diff hf_int _ _ ⌊b⌋₊ hab
      (hb ▸ aux1) aux2 le_rfl le_rfl
    rw [hb, Ioc_eq_empty_of_le le_rfl, sum_empty, ← sub_mul, sub_zero]
    exact h
  have aux3 : a ≤ ⌊a⌋₊ + 1 := (Nat.lt_floor_add_one _).le
  have aux4 : ⌊a⌋₊ + 1 ≤ b := by rwa [← Nat.cast_add_one, ← Nat.le_floor_iff (ha.trans hab)]
  have aux5 : ⌊b⌋₊ ≤ b := Nat.floor_le (ha.trans hab)
  have aux6 : a ≤ ⌊b⌋₊ := Nat.floor_lt ha |>.mp hb |>.le
  simp_rw [← smul_eq_mul, sum_Ioc_by_parts (fun k ↦ f k) _ hb, range_eq_Ico,
    Ico_add_one_right_eq_Icc, smul_eq_mul]
  let w := fun k : ℕ ↦ (f ↑(k + 1) - f k) * ∑ n ∈ Icc 0 k, c n
  have hsum := HasIntervalIntegral.sum_adjacent_Ico (x := fun n : ℕ ↦ (n : ℝ))
    (v := w) hb (fun k hk ↦ integralmulsum c hf_diff hf_int _ _ k (mod_cast k.le_succ)
      le_rfl (mod_cast le_rfl) (ineqofmemIco hk).1 (mod_cast (ineqofmemIco hk).2))
  rw [Nat.cast_add_one] at hsum
  have hl := integralmulsum c hf_diff hf_int _ _ _ aux3 aux1 le_rfl le_rfl aux4
  have hr := integralmulsum c hf_diff hf_int _ _ _ aux5 le_rfl aux2 aux6 le_rfl
  have ht := (hl.trans hsum).trans hr
  rw [← Ico_add_one_add_one_eq_Ioc, Nat.monus_add_cancel_of_le (by lia)]
  convert! ht using 1
  simp only [w, Nat.cast_add_one, sub_mul]
  abel

theorem _root_.sum_mul_eq_sub_sub_integral_mul (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hf_int : IntegrableOn (deriv f) (Set.Icc a b)) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k * c k =
      f b * (∑ k ∈ Icc 0 ⌊b⌋₊, c k) - f a * (∑ k ∈ Icc 0 ⌊a⌋₊, c k) -
        integral (volume.restrict (Set.Ioc a b)) (fun t ↦ deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k)
          (bochnerIntegralExists_mul_sum_Icc c ha hf_int) := by
  rw [((hasIntervalIntegral_iff_of_le hab).mp
    (hasIntervalIntegral_mul_sum_Icc c ha hab hf_diff hf_int)).integral_eq]
  abel

theorem _root_.sum_mul_eq_sub_sub_integral_mul' {n m : ℕ} (h : n ≤ m)
    (hf_diff : ∀ t ∈ Set.Icc (n : ℝ) m, DifferentiableAt ℝ f t)
    (hf_int : IntegrableOn (deriv f) (Set.Icc (n : ℝ) m)) :
    ∑ k ∈ Ioc n m, f k * c k =
      f m * (∑ k ∈ Icc 0 m, c k) - f n * (∑ k ∈ Icc 0 n, c k) -
        integral (volume.restrict (Set.Ioc (n : ℝ) m)) (fun t ↦ deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k)
          (bochnerIntegralExists_mul_sum_Icc c n.cast_nonneg hf_int) := by
  convert! sum_mul_eq_sub_sub_integral_mul c n.cast_nonneg (Nat.cast_le.mpr h) hf_diff hf_int
  all_goals rw [Nat.floor_natCast]

end abelSummationProof

section specialversions

/-- Specialized version of `sum_mul_eq_sub_sub_integral_mul` for the case `a = 0` -/
theorem sum_mul_eq_sub_integral_mul {b : ℝ} (hb : 0 ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc 0 b, DifferentiableAt ℝ f t)
    (hf_int : IntegrableOn (deriv f) (Set.Icc 0 b)) :
    ∑ k ∈ Icc 0 ⌊b⌋₊, f k * c k =
      f b * (∑ k ∈ Icc 0 ⌊b⌋₊, c k) -
        integral (volume.restrict (Set.Ioc 0 b)) (fun t ↦ deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k)
          (bochnerIntegralExists_mul_sum_Icc c le_rfl hf_int) := by
  nth_rewrite 1 [Icc_eq_cons_Ioc (Nat.zero_le _)]
  rw [sum_cons, ← Nat.floor_zero (R := ℝ), sum_mul_eq_sub_sub_integral_mul c le_rfl hb hf_diff
    hf_int, Nat.floor_zero, Nat.cast_zero, Icc_self, sum_singleton]
  ring

/-- A version of `sum_mul_eq_sub_integral_mul` where the endpoint is a `Nat`. -/
theorem sum_mul_eq_sub_integral_mul' (m : ℕ)
    (hf_diff : ∀ t ∈ Set.Icc (0 : ℝ) m, DifferentiableAt ℝ f t)
    (hf_int : IntegrableOn (deriv f) (Set.Icc (0 : ℝ) m)) :
    ∑ k ∈ Icc 0 m, f k * c k =
      f m * (∑ k ∈ Icc 0 m, c k) -
        integral (volume.restrict (Set.Ioc (0 : ℝ) m)) (fun t ↦ deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k)
          (bochnerIntegralExists_mul_sum_Icc c le_rfl hf_int) := by
  convert! sum_mul_eq_sub_integral_mul c m.cast_nonneg hf_diff hf_int
  all_goals rw [Nat.floor_natCast]

/-- Specialized version of `sum_mul_eq_sub_integral_mul` when the first coefficient of the sequence
`c` is equal to `0`. -/
theorem sum_mul_eq_sub_integral_mul₀ (hc : c 0 = 0) (b : ℝ)
    (hf_diff : ∀ t ∈ Set.Icc 1 b, DifferentiableAt ℝ f t)
    (hf_int : IntegrableOn (deriv f) (Set.Icc 1 b)) :
    ∑ k ∈ Icc 0 ⌊b⌋₊, f k * c k =
      f b * (∑ k ∈ Icc 0 ⌊b⌋₊, c k) -
        integral (volume.restrict (Set.Ioc 1 b)) (fun t ↦ deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k)
          (bochnerIntegralExists_mul_sum_Icc c zero_le_one hf_int) := by
  obtain hb | hb := le_or_gt 1 b
  · have : 1 ≤ ⌊b⌋₊ := (Nat.one_le_floor_iff _).mpr hb
    nth_rewrite 1 [Icc_eq_cons_Ioc (Nat.zero_le _), sum_cons, ← Icc_add_one_left_eq_Ioc,
      Icc_eq_cons_Ioc (by lia), sum_cons]
    rw [zero_add, ← Nat.floor_one (R := ℝ),
      sum_mul_eq_sub_sub_integral_mul c zero_le_one hb hf_diff hf_int, Nat.floor_one, Nat.cast_one,
      Icc_eq_cons_Ioc zero_le_one, sum_cons, show 1 = 0 + 1 by rfl, Nat.Ioc_succ_singleton,
      zero_add, sum_singleton, hc, mul_zero, zero_add]
    ring
  · simp_rw [Nat.floor_eq_zero.mpr hb, Icc_self, sum_singleton, Nat.cast_zero, hc, mul_zero,
      Set.Ioc_eq_empty_of_le hb.le, Measure.restrict_empty, integral_zero_measure, sub_self]

/-- A version of `sum_mul_eq_sub_integral_mul₀` where the endpoint is a `Nat`. -/
theorem sum_mul_eq_sub_integral_mul₀' (hc : c 0 = 0) (m : ℕ)
    (hf_diff : ∀ t ∈ Set.Icc (1 : ℝ) m, DifferentiableAt ℝ f t)
    (hf_int : IntegrableOn (deriv f) (Set.Icc (1 : ℝ) m)) :
    ∑ k ∈ Icc 0 m, f k * c k =
      f m * (∑ k ∈ Icc 0 m, c k) -
        integral (volume.restrict (Set.Ioc (1 : ℝ) m)) (fun t ↦ deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k)
          (bochnerIntegralExists_mul_sum_Icc c zero_le_one hf_int) := by
  convert! sum_mul_eq_sub_integral_mul₀ c hc m hf_diff hf_int
  all_goals rw [Nat.floor_natCast]

/-- Specialized version of `sum_mul_eq_sub_integral_mul` when `c 0 = c 1 = 0`. -/
theorem sum_mul_eq_sub_integral_mul₁ (hc : c 0 = 0) (hc1 : c 1 = 0) (b : ℝ)
    (hf_diff : ∀ t ∈ Set.Icc 2 b, DifferentiableAt ℝ f t)
    (hf_int : IntegrableOn (deriv f) (Set.Icc 2 b)) :
    ∑ k ∈ Icc 0 ⌊b⌋₊, f k * c k =
      f b * (∑ k ∈ Icc 0 ⌊b⌋₊, c k) -
        integral (volume.restrict (Set.Ioc 2 b)) (fun t ↦ deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k)
          (bochnerIntegralExists_mul_sum_Icc c zero_le_two hf_int) := by
  by_cases! hb : b < 2
  · -- Easy case, everything is 0
    have H₁ : ∀ n ∈ Icc 0 ⌊b⌋₊, c n = 0 := by grind [(Nat.floor_lt' two_ne_zero).mpr hb]
    have H₂ : ∀ n ∈ Icc 0 ⌊b⌋₊, f n * c n = 0 := by grind
    simp [sum_eq_zero H₁, sum_eq_zero H₂, Set.Ioc_eq_empty_of_le hb.le]
  -- Split off the first two terms of the sum
  have : 2 ≤ ⌊b⌋₊ := Nat.le_floor hb
  have H : ∑ k ∈ Icc 0 ⌊b⌋₊, f ↑k * c k = f (2 :) * c 2 + ∑ k ∈ Ioc 2 ⌊b⌋₊, f ↑k * c k := by
    rw [add_sum_Ioc_eq_sum_Icc (f := fun (k : ℕ) ↦ f k * c k) this,
      show Icc 0 ⌊b⌋₊ = {0, 1} ∪ Icc 2 ⌊b⌋₊ by grind]
    exact sum_union_eq_right fun k hk hk' ↦ by grind
  rw [H]
  -- Apply Abel summation to the remainder
  nth_rewrite 3 [show 2 = ⌊(2 : ℝ)⌋₊ by simp]
  rw [sum_mul_eq_sub_sub_integral_mul c zero_le_two hb hf_diff hf_int]
  simp [show Icc 0 2 = {0, 1, 2} by rfl, hc, hc1]
  grind

end specialversions

section limit

open Filter intervalIntegral

open scoped Topology

theorem locallyIntegrableOn_mul_sum_Icc {m : ℕ} (ha : 0 ≤ a) {g : ℝ → 𝕜}
    (hg : LocallyIntegrableOn g (Set.Ici a)) :
    LocallyIntegrableOn (fun t ↦ g t * ∑ k ∈ Icc m ⌊t⌋₊, c k) (Set.Ici a) := by
  refine (locallyIntegrableOn_iff isLocallyClosed_Ici).mpr fun K hK₁ hK₂ ↦ ?_
  by_cases hK₃ : K.Nonempty
  · have h_inf : a ≤ sInf K := (hK₁ (hK₂.sInf_mem hK₃))
    refine IntegrableOn.mono_set ?_ (Bornology.IsBounded.subset_Icc_sInf_sSup hK₂.isBounded)
    refine integrableOn_mul_sum_Icc _ (ha.trans h_inf) ?_
    refine hg.integrableOn_compact_subset ?_ isCompact_Icc
    exact (Set.Icc_subset_Ici_iff (Real.sInf_le_sSup _ hK₂.bddBelow hK₂.bddAbove)).mpr h_inf
  · rw [Set.not_nonempty_iff_eq_empty.mp hK₃]
    exact integrableOn_empty

theorem integrableOn_mul_sum_Icc_of_isBigO {E : Type*} [NormedAddCommGroup E]
    {m : ℕ} (ha : 0 ≤ a) {h : ℝ → 𝕜} (hh : LocallyIntegrableOn h (Set.Ici a))
    {g : ℝ → E} (hO : (fun t ↦ h t * ∑ k ∈ Icc m ⌊t⌋₊, c k) =O[atTop] g)
    (hg : IntegrableAtFilter g atTop) :
    IntegrableOn (fun t ↦ h t * ∑ k ∈ Icc m ⌊t⌋₊, c k) (Set.Ioi a) :=
  ((locallyIntegrableOn_mul_sum_Icc c ha hh).integrableOn_of_isBigO_atTop hO hg).mono_set
    Set.Ioi_subset_Ici_self

theorem tendsto_sum_mul_atTop_nhds_one_sub_integral
    (hf_diff : ∀ t ∈ Set.Ici 0, DifferentiableAt ℝ f t)
    (hf_int : LocallyIntegrableOn (deriv f) (Set.Ici 0)) {l : 𝕜}
    (h_lim : Tendsto (fun n : ℕ ↦ f n * ∑ k ∈ Icc 0 n, c k) atTop (𝓝 l))
    {g : ℝ → 𝕜} (hg_dom : (fun t ↦ deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k) =O[atTop] g)
    (hg_int : IntegrableAtFilter g atTop) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Icc 0 n, f k * c k) atTop
      (𝓝 (l - integral (volume.restrict (Set.Ioi 0))
        (fun t ↦ deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k)
        (Integrable.bochnerIntegralExists
          (integrableOn_mul_sum_Icc_of_isBigO c le_rfl hf_int hg_dom hg_int)))) := by
  have hi := integrableOn_mul_sum_Icc_of_isBigO c le_rfl hf_int hg_dom hg_int
  have h_lim' := intervalIntegral_tendsto_integral_Ioi 0
    (hasBochnerIntegral_integral (Integrable.bochnerIntegralExists hi))
    tendsto_natCast_atTop_atTop (V := fun n : ℕ ↦ f n * (∑ k ∈ Icc 0 n, c k) -
      ∑ k ∈ Icc 0 n, f k * c k) (by
      filter_upwards [eventually_ge_atTop 0] with n hn
      rw [sum_mul_eq_sub_integral_mul' c n (fun t ht ↦ hf_diff _ ht.1)
        (hf_int.integrableOn_compact_subset Set.Icc_subset_Ici_self isCompact_Icc),
        sub_sub_cancel]
      exact (hasIntervalIntegral_iff_of_le (Nat.cast_nonneg n)).mpr
        (hasBochnerIntegral_integral _))
  simpa only [sub_sub_cancel] using h_lim.sub h_lim'

theorem tendsto_sum_mul_atTop_nhds_one_sub_integral₀ (hc : c 0 = 0)
    (hf_diff : ∀ t ∈ Set.Ici 1, DifferentiableAt ℝ f t)
    (hf_int : LocallyIntegrableOn (deriv f) (Set.Ici 1)) {l : 𝕜}
    (h_lim : Tendsto (fun n : ℕ ↦ f n * ∑ k ∈ Icc 0 n, c k) atTop (𝓝 l))
    {g : ℝ → ℝ} (hg_dom : (fun t ↦ deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k) =O[atTop] g)
    (hg_int : IntegrableAtFilter g atTop) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Icc 0 n, f k * c k) atTop
      (𝓝 (l - integral (volume.restrict (Set.Ioi 1))
        (fun t ↦ deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k)
        (Integrable.bochnerIntegralExists
          (integrableOn_mul_sum_Icc_of_isBigO c zero_le_one hf_int hg_dom hg_int)))) := by
  have hi := integrableOn_mul_sum_Icc_of_isBigO c zero_le_one hf_int hg_dom hg_int
  have h_lim' := intervalIntegral_tendsto_integral_Ioi 1
    (hasBochnerIntegral_integral (Integrable.bochnerIntegralExists hi))
    tendsto_natCast_atTop_atTop (V := fun n : ℕ ↦ f n * (∑ k ∈ Icc 0 n, c k) -
      ∑ k ∈ Icc 0 n, f k * c k) (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [sum_mul_eq_sub_integral_mul₀' c hc n (fun t ht ↦ hf_diff _ ht.1)
        (hf_int.integrableOn_compact_subset Set.Icc_subset_Ici_self isCompact_Icc),
        sub_sub_cancel]
      exact (hasIntervalIntegral_iff_of_le (Nat.one_le_cast.mpr hn)).mpr
        (hasBochnerIntegral_integral _))
  simpa only [sub_sub_cancel] using h_lim.sub h_lim'

end limit

section summable

open Filter

private theorem summable_mul_of_bigO_atTop_aux (m : ℕ)
    (h_bdd : (fun n : ℕ ↦ ‖f n‖ * ∑ k ∈ Icc 0 n, ‖c k‖) =O[atTop] fun _ ↦ (1 : ℝ))
    (hf_int : LocallyIntegrableOn (deriv (fun t ↦ ‖f t‖)) (Set.Ici (m : ℝ)))
    (hf : ∀ n : ℕ, HasBochnerIntegral
      (fun t ↦ deriv (fun t ↦ ‖f t‖) t * ∑ k ∈ Icc 0 ⌊t⌋₊, ‖c k‖)
      (‖f n‖ * (∑ k ∈ Icc 0 n, ‖c k‖) - ∑ k ∈ Icc 0 n, ‖f k‖ * ‖c k‖)
      (volume.restrict (Set.Ioc (m : ℝ) n)))
    {g : ℝ → ℝ}
    (hg₁ : (fun t ↦ deriv (fun t ↦ ‖f t‖) t * ∑ k ∈ Icc 0 ⌊t⌋₊, ‖c k‖) =O[atTop] g)
    (hg₂ : IntegrableAtFilter g atTop) :
    Summable (fun n : ℕ ↦ f n * c n) := by
  obtain ⟨C₁, hC₁⟩ := Asymptotics.isBigO_one_nat_atTop_iff.mp h_bdd
  let F := fun t ↦ deriv (fun t ↦ ‖f t‖) t * ∑ k ∈ Icc 0 ⌊t⌋₊, ‖c k‖
  have hi : IntegrableOn F (Set.Ioi (m : ℝ)) :=
    integrableOn_mul_sum_Icc_of_isBigO (fun k ↦ ‖c k‖) m.cast_nonneg hf_int hg₁ hg₂
  let C₂ := integral (volume.restrict (Set.Ioi (m : ℝ))) (fun t ↦ ‖F t‖)
    (Integrable.norm hi).bochnerIntegralExists
  refine summable_of_sum_range_norm_le (c := max (C₁ + C₂) 1) fun n ↦ ?_
  cases n with
  | zero => simp only [range_zero, norm_mul, sum_empty, le_sup_iff, zero_le_one, or_true]
  | succ n =>
      rw [Nat.range_eq_Icc_zero_monus_one _ n.add_one_ne_zero, Nat.add_monus_cancel_right]
      have h₁ : ‖f n‖ * ∑ k ∈ Icc 0 n, ‖c k‖ ≤ C₁ := by
        refine le_of_eq_of_le (Real.norm_of_nonneg ?_).symm (hC₁ n)
        exact mul_nonneg (norm_nonneg _) (sum_nonneg fun _ _ ↦ norm_nonneg _)
      have h₂ := (norm_integral_le_integral_norm F (hf n).bochnerIntegralExists).trans
        (setIntegral_mono_set (Integrable.norm hi).bochnerIntegralExists
          (.of_forall fun _ ↦ norm_nonneg _) Set.Ioc_subset_Ioi_self.eventuallySubset
          (hf n).integrable.norm.bochnerIntegralExists)
      rw [(hf n).integral_eq, Real.norm_eq_abs] at h₂
      have h₃ := (abs_le.mp h₂).1
      simp_rw [norm_mul]
      refine le_trans ?_ (le_max_left (C₁ + C₂) 1)
      unfold C₂
      linarith

theorem summable_mul_of_bigO_atTop
    (hf_diff : ∀ t ∈ Set.Ici 0, DifferentiableAt ℝ (fun x ↦ ‖f x‖) t)
    (hf_int : LocallyIntegrableOn (deriv (fun t ↦ ‖f t‖)) (Set.Ici 0))
    (h_bdd : (fun n : ℕ ↦ ‖f n‖ * ∑ k ∈ Icc 0 n, ‖c k‖) =O[atTop] fun _ ↦ (1 : ℝ))
    {g : ℝ → ℝ} (hg₁ : (fun t ↦ deriv (fun t ↦ ‖f t‖) t * ∑ k ∈ Icc 0 ⌊t⌋₊, ‖c k‖) =O[atTop] g)
    (hg₂ : IntegrableAtFilter g atTop) :
    Summable (fun n : ℕ ↦ f n * c n) := by
  refine summable_mul_of_bigO_atTop_aux c 0 h_bdd (by rwa [Nat.cast_zero]) (fun n ↦ ?_) hg₁ hg₂
  rw [Nat.cast_zero, sum_mul_eq_sub_integral_mul' (fun k ↦ ‖c k‖) n
    (f := fun t ↦ ‖f t‖) (fun _ ht ↦ hf_diff _ ht.1)
    (hf_int.integrableOn_compact_subset Set.Icc_subset_Ici_self isCompact_Icc), sub_sub_cancel]
  exact hasBochnerIntegral_integral _

/-- A version of `summable_mul_of_bigO_atTop` that can be useful to avoid difficulties near zero. -/
theorem summable_mul_of_bigO_atTop'
    (hf_diff : ∀ t ∈ Set.Ici 1, DifferentiableAt ℝ (fun x ↦ ‖f x‖) t)
    (hf_int : LocallyIntegrableOn (deriv (fun t ↦ ‖f t‖)) (Set.Ici 1))
    (h_bdd : (fun n : ℕ ↦ ‖f n‖ * ∑ k ∈ Icc 1 n, ‖c k‖) =O[atTop] fun _ ↦ (1 : ℝ))
    {g : ℝ → ℝ} (hg₁ : (fun t ↦ deriv (fun t ↦ ‖f t‖) t * ∑ k ∈ Icc 1 ⌊t⌋₊, ‖c k‖) =O[atTop] g)
    (hg₂ : IntegrableAtFilter g atTop) :
    Summable (fun n : ℕ ↦ f n * c n) := by
  have h : ∀ n, ∑ k ∈ Icc 1 n, ‖c k‖ = ∑ k ∈ Icc 0 n, ‖(fun n ↦ if n = 0 then 0 else c n) k‖ := by
    intro n
    rw [Icc_eq_cons_Ioc n.zero_le, sum_cons, ← Icc_add_one_left_eq_Ioc, zero_add]
    simp_rw [ite_eq_left, norm_zero, zero_add]
    exact Finset.sum_congr rfl fun _ h ↦ by
      rw [ite_eq_right (zero_lt_one.trans_le (mem_Icc.mp h).1).ne']
  simp_rw [h] at h_bdd hg₁
  refine Summable.congr_atTop (summable_mul_of_bigO_atTop_aux (fun n ↦ if n = 0 then 0 else c n) 1
    h_bdd (by rwa [Nat.cast_one]) (fun n ↦ ?_) hg₁ hg₂) ?_
  · rw [Nat.cast_one, sum_mul_eq_sub_integral_mul₀' (fun k ↦ ‖if k = 0 then 0 else c k‖)
      (f := fun t ↦ ‖f t‖) (by simp) n (fun _ ht ↦ hf_diff _ ht.1)
      (hf_int.integrableOn_compact_subset Set.Icc_subset_Ici_self isCompact_Icc), sub_sub_cancel]
    exact hasBochnerIntegral_integral _
  · filter_upwards [eventually_ne_atTop 0] with k hk
    simp_rw [ite_eq_right hk]

end summable
