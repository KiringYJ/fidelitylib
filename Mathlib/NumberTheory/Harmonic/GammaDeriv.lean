/-
Copyright (c) 2024 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Loeffler
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Derivative of Γ at positive integers

The Gamma function has a derivative on its open regular domain, in the coordinate given by
inclusion. At a positive integer, the derivative is `n ! * (-γ + harmonic n)`.
We obtain this formula from log-convexity on the positive half-line and transfer it to ℂ.

-/

public section

open Nat Set Filter Topology

local notation "γ" => Real.eulerMascheroniConstant

namespace Real

private lemma deriv_Gamma_extension_nat {G : ℝ → ℝ} (hG : ∀ x hx, G x = Gamma x hx)
    (n : ℕ) : deriv G (n + 1) = n ! * (-γ + harmonic n) := by
  /- This follows from two properties of the function `f n = log (Gamma n)`:
  firstly, the elementary computation that `deriv f (n + 1) = deriv f n + 1 / n`, so that
  `deriv f n = deriv f 1 + harmonic n`; secondly, the convexity of `f` (the Bohr-Mollerup theorem),
  which shows that `deriv f n` is `log n + o(1)` as `n → ∞`. -/
  have hg {x : ℝ} (hx : 0 < x) : 0 < G x := by
    rw [hG x (Gamma_regular_of_pos hx)]
    exact Gamma_pos_of_pos hx
  have hd {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ G x :=
    differentiableAt_Gamma_extension hG (Gamma_regular_of_pos hx)
  let f := log ∘ G
  suffices deriv (log ∘ G) (n + 1) = -γ + harmonic n by
    have hn : (0 : ℝ) < n + 1 := by positivity
    rwa [Function.comp_def, deriv.log (hd hn) (hx := (hg hn).ne'), div_eq_iff_mul_eq,
      hG _ (Gamma_regular_of_pos hn), Gamma_nat_eq_factorial, mul_comm, Eq.comm] at this
  have hc : ConvexOn ℝ (Ioi 0) f :=
    convexOn_log_Gamma fun x hx ↦ hG x (Gamma_regular_of_pos hx)
  have h_rec (x : ℝ) (hx : 0 < x) : f (x + 1) = f x + log x := by
    dsimp only [f, Function.comp_apply]
    rw [hG (x + 1) (Gamma_regular_of_pos (by positivity)), hG _ (Gamma_regular_of_pos hx),
      Gamma_add_one (Gamma_regular_of_pos hx), log_mul hx.ne' (Gamma_pos_of_pos hx).ne', add_comm]
  have hder {x : ℝ} (hx : 0 < x) : DifferentiableAt ℝ f x :=
    (hd hx).log (hg hx).ne'
  -- Express derivative at general `n` in terms of value at `1` using recurrence relation
  have hder_rec (x : ℝ) (hx : 0 < x) : deriv f (x + 1) = deriv f x + 1 / x := by
    rw [← deriv_comp_add_const, one_div₀, ← deriv_log (hx := hx.ne'.isUnit),
      ← deriv_add (hder <| by positivity) (differentiableAt_log hx.ne')]
    apply EventuallyEq.deriv_eq
    filter_upwards [eventually_gt_nhds hx] using h_rec
  have hder_nat (n : ℕ) : deriv f (n + 1) = deriv f 1 + harmonic n := by
    induction n with
    | zero => simp
    | succ n hn =>
      rw [cast_succ, hder_rec (n + 1) (by positivity), hn, harmonic_succ]
      push_cast
      ring
  suffices -deriv f 1 = γ by rw [hder_nat n, ← this, neg_neg]
  -- Use convexity to show derivative of `f` at `n + 1` is between `log n` and `log (n + 1)`
  have derivLB (n : ℕ) (hn : 0 < n) : log n ≤ deriv f (n + 1) := by
    refine (le_of_eq ?_).trans <| hc.slope_le_deriv (mem_Ioi.mpr <| Nat.cast_pos.mpr hn)
      (by positivity : _ < (_ : ℝ)) (by linarith) (hder <| by positivity)
    rw [slope_def_field]
    apply (eq_div_iff).mpr
    rw [show (n : ℝ) + 1 - (n : ℝ) = (1 : ℝ) by ring, mul_one, h_rec n (by positivity),
      add_sub_cancel_left]
  have derivUB (n : ℕ) : deriv f (n + 1) ≤ log (n + 1) := by
    refine (hc.deriv_le_slope (by positivity : (0 : ℝ) < n + 1) (by positivity : (0 : ℝ) < n + 2)
        (by linarith) (hder <| by positivity)).trans (le_of_eq ?_)
    rw [slope_def_field]
    apply (div_eq_iff).mpr
    rw [show (n : ℝ) + 2 - ((n : ℝ) + 1) = 1 by ring, mul_one,
      show n + 2 = (n + 1) + (1 : ℝ) by ring, h_rec (n + 1) (by positivity), add_sub_cancel_left]
  -- deduce `-deriv f 1` is bounded above + below by sequences which both tend to `γ`
  apply le_antisymm
  · apply ge_of_tendsto tendsto_harmonic_sub_log
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [le_sub_iff_add_le', ← sub_eq_add_neg, sub_le_iff_le_add', ← hder_nat]
    exact derivLB n hn
  · apply le_of_tendsto tendsto_harmonic_sub_log_add_one
    filter_upwards with n
    rw [sub_le_iff_le_add', ← sub_eq_add_neg, le_sub_iff_add_le', ← hder_nat]
    exact derivUB n

/-- Explicit formula for the derivative of the Gamma function at positive integers, in terms of
harmonic numbers and the Euler-Mascheroni constant `γ`. -/
lemma deriv_Gamma_nat (n : ℕ) :
    deriv GammaOn ⟨n + 1, Gamma_regular_of_pos (by positivity)⟩ Subtype.val =
      n ! * (-γ + harmonic n) := by
  obtain ⟨G, hG⟩ := exists_Gamma_extension
  rw [← deriv_Gamma_extension hG, deriv_Gamma_extension_nat hG]

lemma hasDerivAt_Gamma_nat (n : ℕ) :
    HasDerivAt GammaOn (n ! * (-γ + harmonic n)) ⟨n + 1, Gamma_regular_of_pos (by positivity)⟩
      Subtype.val := by
  obtain ⟨G, hG⟩ := exists_Gamma_extension
  rw [hasDerivAt_GammaOn_iff hG, ← deriv_Gamma_extension_nat hG n]
  exact (differentiableAt_Gamma_extension hG (Gamma_regular_of_pos (by positivity))).hasDerivAt

lemma hasDerivAt_Gamma_one :
    HasDerivAt GammaOn (-γ) ⟨1, Gamma_regular_of_pos one_pos⟩ Subtype.val := by
  simpa only [factorial_zero, cast_one, harmonic_zero, Rat.cast_zero, add_zero, mul_neg, one_mul,
    cast_zero, zero_add] using hasDerivAt_Gamma_nat 0

lemma eulerMascheroniConstant_eq_neg_deriv :
    γ = -deriv GammaOn ⟨1, Gamma_regular_of_pos one_pos⟩ Subtype.val := by
  rw [hasDerivAt_Gamma_one.deriv isOpen_GammaDomain.isOpenEmbedding_subtypeVal, neg_neg]

lemma hasDerivAt_Gamma_one_half :
    HasDerivAt GammaOn (-√π * (γ + 2 * log 2))
      ⟨1 / 2, Gamma_regular_of_pos one_half_pos⟩ Subtype.val := by
  obtain ⟨G, hG⟩ := exists_Gamma_extension
  rw [hasDerivAt_GammaOn_iff hG]
  have h1 : HasDerivAt G (-γ) 1 :=
    (hasDerivAt_GammaOn_iff hG _).mp hasDerivAt_Gamma_one
  have hg1 : G 1 = 1 := (hG _ (Gamma_regular_of_pos one_pos)).trans Gamma_one
  have hghalf : G (1 / 2) = √π :=
    (hG _ (Gamma_regular_of_pos one_half_pos)).trans Gamma_one_half_eq
  have h_diff {s : ℝ} (hs : 0 < s) : DifferentiableAt ℝ G s :=
    differentiableAt_Gamma_extension hG (Gamma_regular_of_pos hs)
  have h_diff' {s : ℝ} (hs : 0 < s) : DifferentiableAt ℝ (fun s ↦ G (2 * s)) s :=
    .comp (g := G) _ (h_diff <| mul_pos two_pos hs) (differentiableAt_id.const_mul _)
  refine (h_diff one_half_pos).hasDerivAt.congr_deriv ?_
  have hdup : (fun s ↦ G s * G (s + 1 / 2)) =ᶠ[𝓝 (1 / 2 : ℝ)]
      fun s ↦ G (2 * s) * 2 ^ (1 - 2 * s) * √π := by
    filter_upwards [eventually_gt_nhds one_half_pos] with s hs
    have h2 := Gamma_regular_of_pos (mul_pos two_pos hs)
    rw [hG _ (Gamma_regular_of_pos hs), hG (s + 1 / 2) (Gamma_regular_of_pos (by positivity)),
      hG _ h2, Gamma_mul_Gamma_add_half_of_pos hs]
  calc deriv G (1 / 2)
  _ = (deriv (fun s ↦ G s * G (s + 1 / 2)) (1 / 2)) + √π * γ := by
    rw [deriv_fun_mul, hghalf, add_assoc, ← mul_add, deriv_comp_add_const,
      (by norm_num : 1 / 2 + 1 / 2 = (1 : ℝ)), hg1, mul_one,
      h1.deriv, neg_add_cancel, mul_zero, add_zero]
    · apply h_diff; simp
    · exact ((h_diff (by simp)).hasDerivAt.comp_add_const).differentiableAt
  _ = (deriv (fun s ↦ G (2 * s) * 2 ^ (1 - 2 * s) * √π) (1 / 2)) + √π * γ := by
    rw [hdup.deriv_eq]
  _ = √π * (deriv (fun s ↦ G (2 * s) * 2 ^ (1 - 2 * s)) (1 / 2) + γ) := by
    rw [mul_comm √π, mul_comm √π, deriv_mul_const, add_mul]
    apply DifferentiableAt.mul
    · exact .comp (g := G) _ (by apply h_diff; simp) -- s = 1
        (differentiableAt_id.const_mul _)
    · exact (differentiableAt_const _).rpow (by fun_prop) two_ne_zero
    · exact continuousAt_id
  _ = √π * (deriv (fun s ↦ G (2 * s)) (1 / 2) +
              deriv (fun s : ℝ ↦ 2 ^ (1 - 2 * s)) (1 / 2) + γ) := by
    rw [deriv_fun_mul]
    · simp [hg1]
    · exact h_diff' one_half_pos
    · exact DifferentiableAt.rpow (by fun_prop) (by fun_prop) two_ne_zero
  _ = √π * (-2 * γ + deriv (fun s : ℝ ↦ 2 ^ (1 - 2 * s)) (1 / 2) + γ) := by
    congr 3
    change deriv (G ∘ fun s ↦ 2 * s) _ = _
    rw [deriv_comp, deriv_const_mul_id, mul_one_div₀, div_self]
    · rw [mul_comm, h1.deriv, mul_neg, neg_mul]
    · apply h_diff; simp -- s = 1
    · fun_prop
  _ = √π * (-2 * γ + -(2 * log 2) + γ) := by
    congr 3
    refine HasDerivAt.deriv ?_ Topology.IsOpenEmbedding.id
    have := HasDerivAt.rpow (hasDerivAt_const (1 / 2 : ℝ) (2 : ℝ))
      (?_ : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s) (-2) (1 / 2)) two_pos
    · simpa
    simp_rw [mul_comm (2 : ℝ) _]
    apply HasDerivAt.const_sub
    exact hasDerivAt_mul_const (2 : ℝ)
  _ = -√π * (γ + 2 * log 2) := by ring

end Real

namespace Complex

open scoped Real

/-- Derivatives of real and complex Gamma agree on regular real arguments. -/
lemma hasDerivAt_Gamma_ofReal {x d : ℝ} {hx : ∀ m : ℕ, x ≠ -m}
    (hd : HasDerivAt Real.GammaOn d ⟨x, hx⟩ Subtype.val) :
    HasDerivAt GammaOn (d : ℂ) ⟨x, Gamma_regular_ofReal hx⟩ Subtype.val := by
  obtain ⟨G, hG⟩ := exists_Gamma_extension
  obtain ⟨g, hg⟩ := Real.exists_Gamma_extension
  rw [hasDerivAt_GammaOn_iff hG]
  have hC := (differentiableAt_Gamma_extension hG (Gamma_regular_ofReal hx)).hasDerivAt
  have hR := (Real.hasDerivAt_GammaOn_iff hg hx).mp hd
  refine hC.congr_deriv (hC.comp_ofReal.unique (hR.ofReal_comp.congr_of_eventuallyEq ?_))
  filter_upwards [Real.isOpen_GammaDomain.mem_nhds (show x ∈ Real.GammaDomain from hx)] with y hy
  rw [hG y (Gamma_regular_ofReal hy), Gamma_ofReal y hy, hg y hy]

lemma differentiableAt_Gamma_nat_add_one (n : ℕ) :
    DifferentiableAt ℂ GammaOn
      ⟨n + 1, Gamma_regular_of_re_pos (by rw [add_re, one_re, natCast_re]; positivity)⟩
      Subtype.val :=
  differentiableAt_Gamma _ _

lemma hasDerivAt_Gamma_nat (n : ℕ) :
    HasDerivAt GammaOn (n ! * (-γ + harmonic n))
      ⟨n + 1, Gamma_regular_of_re_pos (by rw [add_re, one_re, natCast_re]; positivity)⟩
      Subtype.val := by
  simpa only [ofReal_add, ofReal_one, ofReal_mul, ofReal_neg, ofReal_natCast, ofReal_ratCast]
    using hasDerivAt_Gamma_ofReal (Real.hasDerivAt_Gamma_nat n)

/-- Explicit formula for the derivative of the complex Gamma function at positive integers, in
terms of harmonic numbers and the Euler-Mascheroni constant `γ`. -/
lemma deriv_Gamma_nat (n : ℕ) :
    deriv GammaOn
      ⟨n + 1, Gamma_regular_of_re_pos (by rw [add_re, one_re, natCast_re]; positivity)⟩
      Subtype.val = n ! * (-γ + harmonic n) :=
  (hasDerivAt_Gamma_nat n).deriv isOpen_GammaDomain.isOpenEmbedding_subtypeVal

lemma hasDerivAt_Gamma_one :
    HasDerivAt GammaOn (-γ) ⟨1, Gamma_regular_of_re_pos (by simp)⟩ Subtype.val := by
  simpa only [ofReal_neg, ofReal_one] using hasDerivAt_Gamma_ofReal Real.hasDerivAt_Gamma_one

lemma hasDerivAt_Gamma_one_half :
    HasDerivAt GammaOn (-√π * (γ + 2 * log 2))
      ⟨1 / 2, Gamma_regular_of_re_pos (by rw [div_ofNat_re, one_re]; positivity)⟩
      Subtype.val := by
  simpa only [neg_mul, one_div₀, ofReal_neg, ofReal_mul, ofReal_add, ofReal_ofNat, ofNat_log,
    ofReal_inv] using hasDerivAt_Gamma_ofReal Real.hasDerivAt_Gamma_one_half

private lemma hasDerivAt_on_domain {U : Set ℂ} {z : U} {F : U → ℂ} {g : ℂ → ℂ} {d : ℂ}
    (hg : HasDerivAt g d z.val) (he : ∀ x : U, F x = g x) :
    HasDerivAt F d z Subtype.val := by
  rw [show F = fun x ↦ g x.val from funext he]
  exact hasDerivAt_iff_hasFDerivAt.mpr <|
    hg.hasFDerivAt.comp_tendsto Subtype.val
      ((continuous_subtype_val.tendsto z).prodMap (tendsto_pure_pure Subtype.val z))

lemma hasDerivAt_Gammaℂ_one :
    HasDerivAt GammaℂOn (-(γ + log (2 * π)) / (π : ℂ))
      ⟨1, Gamma_regular_of_re_pos (by simp)⟩ Subtype.val := by
  obtain ⟨G, hG⟩ := exists_Gamma_extension
  have hp : IsUnit (2 * π : ℂ) :=
    (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)).isUnit
  have hf : HasDerivAt (fun s : ℂ ↦ 2 * (2 * π : ℂ) ^ (-s)) (-log (2 * π) / (π : ℂ)) 1 := by
    have := (hasDerivAt_neg' (1 : ℂ)).const_cpow (c := 2 * π)
      (Or.inl hp.ne_zero)
    refine (this.const_mul 2).congr_deriv ?_
    rw [mul_neg_one, mul_neg, cpow_neg_one _ (hx := hp), ← div_eq_inv_mul₀, ← mul_div_assoc₀,
      mul_div_mul_left _ _, neg_div₀]
  have hfactor : (2 : ℂ) * (2 * π : ℂ) ^ (-1 : ℂ) = 1 / (π : ℂ) := by
    simpa only [Gammaℂ_def, Gamma_one, mul_one] using Gammaℂ_one
  have h1 := (hasDerivAt_GammaOn_iff hG _).mp hasDerivAt_Gamma_one
  refine hasDerivAt_on_domain ((hf.mul h1).congr_deriv ?_) ?_
  · rw [hG 1 (Gamma_regular_of_re_pos (by simp))]
    simp only [Gamma_one, mul_one, hfactor, div_eq_mul_inv₀]
    ring
  · intro x
    change Gammaℂ x x.2 = 2 * (2 * π : ℂ) ^ (-x.val) * G x
    rw [hG _ x.2, Gammaℂ_def]

private lemma hasDerivAt_Gammaℝ_extension_one {G : ℂ → ℂ} (hG : ∀ z hz, G z = Gamma z hz) :
    HasDerivAt (fun s : ℂ ↦ π ^ (-s / 2) * G (s / 2)) (-(γ + log (4 * π)) / 2) 1 := by
  let f (s : ℂ) : ℂ := π ^ (-s / 2)
  let g (s : ℂ) : ℂ := G (s / 2)
  have aux : (π : ℂ) ^ (1 / 2 : ℂ) = ↑√π := by
    have hhalf : (↑(1 / 2 : ℝ) : ℂ) = 1 / 2 := by
      apply (eq_div_iff).mpr
      rw [← ofReal_ofNat 2, ← ofReal_mul]
      norm_num
    rw [Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le, hhalf]
  have aux2 : (√π : ℂ) ≠ 0 := by rw [ofReal_ne_zero]; positivity
  have hrec : f 1 = Checked.inv (↑√π : ℂ) aux2.isUnit := by
    have hp : IsUnit ((π : ℂ) ^ (1 / 2 : ℂ)) := by rw [aux]; exact aux2.isUnit
    change (π : ℂ) ^ (-1 / 2 : ℂ) = _
    rw [neg_div₀, cpow_neg _ _ (hxy := hp)]
    exact inv_inj₀.mpr aux
  have hf : HasDerivAt f (-log π / 2 / (√π : ℂ)) 1 := by
    have hd := ((hasDerivAt_neg (1 : ℂ)).div_const 2 (hd := two_ne_zero.isUnit)).const_cpow (c := π)
      (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))
    refine hd.congr_deriv ?_
    change f 1 * log π * (-1 / 2) = -log π / 2 / (√π : ℂ)
    rw [hrec]
    simp only [div_eq_mul_inv₀]
    ring
  have hg : HasDerivAt g (-√π * (γ + 2 * log 2) / 2) 1 := by
    have hhalf : HasDerivAt (fun s : ℂ ↦ s / 2) (1 / 2) (1 : ℂ) :=
      (hasDerivAt_id (1 : ℂ)).div_const 2
    have hd := (hasDerivAt_GammaOn_iff hG _).mp hasDerivAt_Gamma_one_half
    simpa only [g, Function.comp_def, mul_one_div₀] using
      hd.comp (h := fun z : ℂ ↦ z / 2) (coord' := id) (1 : ℂ) hhalf
  refine HasDerivAt.congr_deriv (hf.fun_mul hg) ?_
  change -log π / 2 / (√π : ℂ) * G (1 / 2) + f 1 * _ = _
  rw [hG (1 / 2) (Gamma_regular_of_re_pos (by rw [div_ofNat_re, one_re]; positivity)),
    Gamma_one_half_eq, aux, div_mul_cancel₀, hrec]
  have hterm : Checked.inv (↑√π : ℂ) aux2.isUnit * (-↑√π * (γ + 2 * log 2) / 2) =
      -(γ + 2 * log 2) / 2 := by
    rw [← mul_div_assoc₀, ← mul_assoc, mul_neg, inv_mul_cancel₀, neg_one_mul]
  have hlog : log ((4 : ℂ) * π) = log π + 2 * log 2 := by
    have hr : Real.log ((4 : ℝ) * π) = Real.log π + 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
        Real.log_mul (pow_ne_zero _ two_ne_zero) Real.pi_ne_zero, Real.log_pow, Nat.cast_ofNat,
        add_comm]
    simpa only [ofReal_log (by positivity : (0 : ℝ) ≤ 4 * π), ofReal_log Real.pi_pos.le,
      ofReal_log zero_le_two, ofReal_add, ofReal_mul, ofReal_ofNat] using
      congrArg (fun x : ℝ ↦ (x : ℂ)) hr
  rw [hterm, hlog]
  ring

lemma hasDerivAt_Gammaℝ_one :
    HasDerivAt GammaℝOn (-(γ + log (4 * π)) / 2)
      ⟨1, Gammaℝ_regular_of_re_pos (by simp)⟩ Subtype.val := by
  obtain ⟨G, hG⟩ := exists_Gamma_extension
  refine hasDerivAt_on_domain (hasDerivAt_Gammaℝ_extension_one hG) ?_
  intro x
  change Gammaℝ x x.2 = π ^ (-x.val / 2) * G (x.val / 2)
  rw [hG _ (Gamma_regular_half x.2), Gammaℝ_def]

/-- The derivative of the entire reciprocal Gamma function at one. -/
lemma hasDerivAt_reciprocalGamma_one : HasDerivAt reciprocalGamma γ 1 := by
  have hR := (differentiable_reciprocalGamma 1).hasDerivAt
  refine hR.congr_deriv ?_
  have hpos : ∀ᶠ z : ℂ in 𝓝 1, 0 < z.re :=
    (continuous_re.tendsto 1).eventually (eventually_gt_nhds (by norm_num))
  obtain ⟨G, hG⟩ := exists_Gamma_extension
  have heq : (fun z : ℂ ↦ reciprocalGamma z * G z) =ᶠ[𝓝 1] fun _ ↦ 1 := by
    filter_upwards [hpos] with z hz
    rw [hG _ (Gamma_regular_of_re_pos hz), reciprocalGamma_mul_Gamma]
  have h1 := (hasDerivAt_GammaOn_iff hG _).mp hasDerivAt_Gamma_one
  have hd := ((hR.fun_mul h1).congr_of_eventuallyEq heq.symm).unique
    (hasDerivAt_const (1 : ℂ) (1 : ℂ))
  rw [hG 1 (Gamma_regular_of_re_pos (by simp)), Gamma_one, reciprocalGamma_one, mul_one,
    one_mul] at hd
  linear_combination hd

/-- The derivative of the entire reciprocal real-place Gamma factor at one. -/
lemma hasDerivAt_reciprocalGammaℝ_one :
    HasDerivAt reciprocalGammaℝ ((γ + log (4 * π)) / 2) 1 := by
  have hR := (differentiable_reciprocalGammaℝ 1).hasDerivAt
  refine hR.congr_deriv ?_
  have hpos : ∀ᶠ z : ℂ in 𝓝 1, 0 < z.re :=
    (continuous_re.tendsto 1).eventually (eventually_gt_nhds (by norm_num))
  obtain ⟨G, hG⟩ := exists_Gamma_extension
  let F (s : ℂ) := π ^ (-s / 2) * G (s / 2)
  have he {z : ℂ} (hz : 0 < z.re) : F z = Gammaℝ z (Gammaℝ_regular_of_re_pos hz) := by
    rw [Gammaℝ_def, ← hG]
  have heq : (fun z : ℂ ↦ reciprocalGammaℝ z * F z) =ᶠ[𝓝 1] fun _ ↦ 1 := by
    filter_upwards [hpos] with z hz
    rw [he hz, reciprocalGammaℝ_mul_Gammaℝ]
  have h1 : HasDerivAt F (-(γ + log (4 * π)) / 2) 1 := hasDerivAt_Gammaℝ_extension_one hG
  have hd := ((hR.fun_mul h1).congr_of_eventuallyEq heq.symm).unique
    (hasDerivAt_const (1 : ℂ) (1 : ℂ))
  rw [he (z := 1) (by simp), Gammaℝ_one, reciprocalGammaℝ_one, mul_one, one_mul] at hd
  linear_combination hd

end Complex
