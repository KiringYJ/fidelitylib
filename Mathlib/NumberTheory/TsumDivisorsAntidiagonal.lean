/-
Copyright (c) 2025 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.NumberTheory.ArithmeticFunction.Misc


/-!
# Lemmas on infinite sums over the antidiagonal of the divisors function

This file contains lemmas about the antidiagonal of the divisors function. It defines the map from
`Nat.divisorsAntidiagonal n` to `ℕ+ × ℕ+` given by sending `n = a * b` to `(a, b)`.

We then prove some identities about the infinite sums over this antidiagonal, such as
`∑' n : ℕ+, n ^ k * r ^ n / (1 - r ^ n) = ∑' n : ℕ+, σ k n * r ^ n`
which are used for Eisenstein series and their q-expansions. This is also a special case of
Lambert series.

-/

@[expose] public section

open Filter ArithmeticFunction Nat

open scoped Topology

/-- The map from `Nat.divisorsAntidiagonal n` to `ℕ+ × ℕ+` given by sending `n = a * b`
to `(a, b)`. -/
def divisorsAntidiagonalFactors (n : ℕ+) : Nat.divisorsAntidiagonal n → ℕ+ × ℕ+ := fun x ↦
  ⟨⟨x.1.1, Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal x.2)⟩,
    (⟨x.1.2, Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal x.2)⟩ : ℕ+),
    Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal x.2)⟩

lemma divisorsAntidiagonalFactors_eq {n : ℕ+} (x : Nat.divisorsAntidiagonal n) :
    (divisorsAntidiagonalFactors n x).1.1 * (divisorsAntidiagonalFactors n x).2.1 = n := by
  simp [divisorsAntidiagonalFactors, (Nat.mem_divisorsAntidiagonal.mp x.2).1]

lemma divisorsAntidiagonalFactors_one (x : Nat.divisorsAntidiagonal 1) :
    (divisorsAntidiagonalFactors 1 x) = (1, 1) := by
  have h := Nat.mem_divisorsAntidiagonal.mp x.2
  simp only [mul_eq_one, ne_eq, one_ne_zero, not_false_eq_true, and_true] at h
  simp [divisorsAntidiagonalFactors, h.1, h.2]

set_option backward.isDefEq.respectTransparency false in
/-- The equivalence from the union over `n` of `Nat.divisorsAntidiagonal n` to `ℕ+ × ℕ+`
given by sending `n = a * b` to `(a, b)`. -/
def sigmaAntidiagonalEquivProd : (Σ n : ℕ+, Nat.divisorsAntidiagonal n) ≃ ℕ+ × ℕ+ where
  toFun x := divisorsAntidiagonalFactors x.1 x.2
  invFun x :=
    ⟨⟨x.1.val * x.2.val, mul_pos x.1.2 x.2.2⟩, ⟨x.1, x.2⟩, by simp [Nat.mem_divisorsAntidiagonal]⟩
  left_inv := by
    rintro ⟨n, ⟨k, l⟩, h⟩
    rw [Nat.mem_divisorsAntidiagonal] at h
    ext <;> simp [divisorsAntidiagonalFactors, ← PNat.coe_injective.eq_iff, h.1]
  right_inv _ := rfl

lemma sigmaAntidiagonalEquivProd_symm_apply_fst (x : ℕ+ × ℕ+) :
    (sigmaAntidiagonalEquivProd.symm x).1 = x.1.1 * x.2.1 := rfl

lemma sigmaAntidiagonalEquivProd_symm_apply_snd (x : ℕ+ × ℕ+) :
    (sigmaAntidiagonalEquivProd.symm x).2 = (x.1.1, x.2.1) := rfl

section tsum

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormSMulClass ℤ 𝕜]

omit [CompleteSpace 𝕜] [NormSMulClass ℤ 𝕜] in
lemma one_sub_pow_pnat_ne_zero_of_norm_lt_one {r : 𝕜} (hr : ‖r‖ < 1) (n : ℕ+) :
    1 - r ^ (n : ℕ) ≠ 0 := by
  intro h
  have heq : r ^ (n : ℕ) = 1 := (sub_eq_zero.mp h).symm
  have hnorm : ‖r ^ (n : ℕ)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hr n.2.ne'
  simp only [heq, norm_one, lt_self_iff_false] at hnorm

omit [NormSMulClass ℤ 𝕜] in
lemma summable_norm_pow_mul_geometric_div_one_sub (k : ℕ) {r : 𝕜} (hr : ‖r‖ < 1) :
    Summable fun n : ℕ+ ↦ Checked.div ((n : 𝕜) ^ k * r ^ (n : ℕ))
      (1 - r ^ (n : ℕ)) (one_sub_pow_pnat_ne_zero_of_norm_lt_one hr n).isUnit := by
  simp only [div_eq_mul_inv₀]
  refine Summable.mul_tendsto_const (c := (1 : 𝕜)) ?_ ?_
  · exact ((summable_norm_pow_mul_geometric_of_norm_lt_one k hr).comp_injective
      PNat.coe_injective).congr (fun _ ↦ rfl)
  have hpow : Tendsto (fun n : ℕ+ => r ^ (n : ℕ)) cofinite (𝓝 0) :=
    (show Tendsto (fun n : ℕ => r ^ n) cofinite (𝓝 0) by
      simpa only [Nat.cofinite_eq_atTop] using tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr).comp
        PNat.coe_injective.tendsto_cofinite
  have hden : Tendsto (fun n : ℕ+ => 1 - r ^ (n : ℕ)) cofinite (𝓝 (1 : 𝕜)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hpow
  simpa only [inv_one₀] using hden.inv₀
    (h0 := fun n => (one_sub_pow_pnat_ne_zero_of_norm_lt_one hr n).isUnit) (ha := isUnit_one)

private lemma mul_euclideanDiv_of_mem_divisors {n : ℕ} (d : n.divisors) :
    d.val * Nat.euclideanDiv n d.val (Nat.pos_of_mem_divisors d.property).ne' = n := by
  simpa only [Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_divisors d.property), Nat.add_zero] using
    Nat.euclideanDiv_mul_add_mod n d.val (Nat.pos_of_mem_divisors d.property).ne'

private lemma summable_divisorsAntidiagonal_aux (k : ℕ) {r : 𝕜} (hr : ‖r‖ < 1) :
    Summable fun c : (n : ℕ+) × {x // x ∈ (n : ℕ).divisorsAntidiagonal} ↦
    (c.2.1.2) ^ k * (r ^ (c.2.1.1 * c.2.1.2)) := by
  apply Summable.of_norm
  rw [summable_sigma_of_nonneg (fun a ↦ by positivity)]
  refine ⟨fun n ↦ (hasSum_fintype _).summable, ?_⟩
  · simp only [norm_mul, norm_pow, tsum_fintype, Finset.univ_eq_attach]
    apply Summable.of_nonneg_of_le (f := fun c : ℕ+ ↦ ‖(c : 𝕜) ^ (k + 1) * r ^ (c : ℕ)‖)
      (fun b ↦ Finset.sum_nonneg (fun _ _ ↦ mul_nonneg (by simp) (by simp))) (fun b ↦ ?_)
      (by apply (summable_norm_pow_mul_geometric_of_norm_lt_one (k + 1) hr).subtype)
    transitivity ∑ _ ∈ (b : ℕ).divisors, ‖(b : 𝕜)‖ ^ k * ‖r ^ (b : ℕ)‖
    · rw [(b : ℕ).divisorsAntidiagonal.sum_attach (fun x ↦ ‖(x.2 : 𝕜)‖ ^ _ * _ ^ (x.1 * x.2)),
          sum_divisorsAntidiagonal ((fun x y ↦ ‖(y : 𝕜)‖ ^ k * _ ^ (x * y)))]
      rw [← (b : ℕ).divisors.sum_attach (fun _ ↦ ‖(b : 𝕜)‖ ^ k * ‖r ^ (b : ℕ)‖)]
      gcongr with i
      · have hdiv : Nat.euclideanDiv (b : ℕ) i.val (Nat.pos_of_mem_divisors i.property).ne' ∣
            (b : ℕ) :=
          ⟨i.val, (mul_euclideanDiv_of_mem_divisors i).symm.trans (Nat.mul_comm _ _)⟩
        simpa using! Nat.le_of_dvd b.2 hdiv
      · rw [norm_pow, mul_euclideanDiv_of_mem_divisors i]
    · simp only [norm_pow, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, add_comm k 1, pow_add,
        pow_one, norm_mul]
      gcongr
      simpa using! Nat.card_divisors_le_self b

theorem summable_prod_mul_pow (k : ℕ) {r : 𝕜} (hr : ‖r‖ < 1) :
    Summable fun c : (ℕ+ × ℕ+) ↦ c.2 ^ k * (r ^ (c.1 * c.2 : ℕ)) := by
  simpa [sigmaAntidiagonalEquivProd.summable_iff.symm] using! summable_divisorsAntidiagonal_aux k hr

-- access notation `σ`
open scoped sigma

theorem hasSum_sigma_mul_pow (k : ℕ) {r : 𝕜} (hr : ‖r‖ < 1) :
    HasSum (fun e : ℕ+ ↦ σ k e * r ^ (e : ℕ))
      (tsum _ _ (summable_prod_mul_pow k hr).hasUniqueSum) := by
  have h := (summable_prod_mul_pow k hr).hasSum
  have he := sigmaAntidiagonalEquivProd.hasSum_iff.mpr h
  refine (he.sigma fun _ ↦ (hasSum_fintype _)).congr_fun fun n ↦ ?_
  simp only [Function.comp_apply, sigmaAntidiagonalEquivProd, divisorsAntidiagonalFactors,
    PNat.mk_coe, Equiv.coe_fn_mk, sigma_eq_sum_div, cast_sum, cast_pow]
  symm
  simpa [Finset.sum_mul,
    (n : ℕ).divisorsAntidiagonal.sum_attach fun x : ℕ × ℕ ↦ x.2 ^ k * r ^ (x.1 * x.2),
    sum_divisorsAntidiagonal fun x y ↦ y ^ k * r ^ (x * y)]
      using Finset.sum_congr rfl fun i _ ↦ by
        rw [mul_euclideanDiv_of_mem_divisors i]

theorem tsum_prod_pow_eq_tsum_sigma (k : ℕ) {r : 𝕜} (hr : ‖r‖ < 1) :
    tsum _ _ (summable_prod_mul_pow k hr).prod.hasUniqueSum =
      tsum _ _ (hasSum_sigma_mul_pow k hr).hasUniqueSum :=
  (summable_prod_mul_pow k hr).tsum_prod.symm.trans (hasSum_sigma_mul_pow k hr).tsum_eq.symm

lemma tsum_pow_div_one_sub_eq_tsum_sigma {r : 𝕜} (hr : ‖r‖ < 1) (k : ℕ) :
    tsum _ _ (summable_norm_pow_mul_geometric_div_one_sub k hr).hasUniqueSum =
      tsum _ _ (hasSum_sigma_mul_pow k hr).hasUniqueSum := by
  have h := summable_prod_mul_pow k hr
  have hswap := (Equiv.prodComm ℕ+ ℕ+).tsum_eq _ (hf := h.hasUniqueSum)
  refine Eq.trans ?_ (h.prod_symm.tsum_prod.symm.trans
    (hswap.trans (hasSum_sigma_mul_pow k hr).tsum_eq.symm))
  refine tsum_congr fun b ↦ ?_
  have hb : ‖r ^ (b : ℕ)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hr b.2.ne'
  have hg := (hasSum_geometric_of_norm_lt_one hb).mul_left ((b : 𝕜) ^ k * r ^ (b : ℕ))
  symm
  apply HasSum.tsum_eq
  rw [div_eq_mul_inv₀]
  refine (hasSum_pnat_iff_hasSum_succ (f := fun n : ℕ ↦ (b : 𝕜) ^ k * r ^ (n * b.val))).mpr ?_
  refine hg.congr_fun fun n ↦ ?_
  rw [mul_comm (n + 1) b.val, pow_mul, _root_.pow_succ', mul_assoc]

omit [CompleteSpace 𝕜] [NormSMulClass ℤ 𝕜] in
lemma hasSum_geometric_pnat {r : 𝕜} (hr : ‖r‖ < 1) (m : ℕ+) :
    HasSum (fun n : ℕ+ ↦ r ^ (n * m : ℕ))
      (Checked.inv (1 - r ^ (m : ℕ))
        (one_sub_pow_pnat_ne_zero_of_norm_lt_one hr m).isUnit - 1) := by
  have h : ‖r ^ (m : ℕ)‖ < 1 := by
    rwa [norm_pow, pow_lt_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne _)]
  simp_rw [Nat.mul_comm _ m.val, pow_mul]
  rw [hasSum_pnat_iff (f := fun n : ℕ ↦ (r ^ (m : ℕ)) ^ n), pow_zero, sub_add_cancel]
  exact hasSum_geometric_of_norm_lt_one h

omit [CompleteSpace 𝕜] [NormSMulClass ℤ 𝕜] in
lemma tendsto_zero_geometric_tsum_pnat {r : 𝕜} (hr : ‖r‖ < 1) :
    Tendsto (fun m : ℕ+ ↦ tsum _ _ (hasSum_geometric_pnat hr m).hasUniqueSum) atTop (𝓝 0) := by
  have hpow : Tendsto (fun m : ℕ+ ↦ r ^ (m : ℕ)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr).comp tendsto_PNat_val_atTop_atTop
  have hden : Tendsto (fun m : ℕ+ => 1 - r ^ (m : ℕ)) atTop (𝓝 (1 : 𝕜)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hpow
  have hinv := (hden.inv₀ (h0 := fun m => (one_sub_pow_pnat_ne_zero_of_norm_lt_one hr m).isUnit)
    (ha := isUnit_one)).sub_const 1
  have hlim : Tendsto (fun m : ℕ+ =>
      Checked.inv (1 - r ^ (m : ℕ)) (one_sub_pow_pnat_ne_zero_of_norm_lt_one hr m).isUnit - 1)
      atTop (𝓝 (0 : 𝕜)) := by simpa only [inv_one₀, sub_self] using hinv
  exact hlim.congr fun m => (hasSum_geometric_pnat hr m).tsum_eq.symm

end tsum
