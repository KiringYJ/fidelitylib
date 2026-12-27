/-
Copyright (c) 2026 Thomas Browning. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning
-/
module

public import Mathlib.Analysis.Calculus.LogDeriv.Basic
public import Mathlib.Analysis.Meromorphic.Complex
public import Mathlib.NumberTheory.Harmonic.GammaDeriv


/-!
# The digamma function

This file defines the digamma function as the logarithmic derivative of the Gamma function and
proves some basic properties.

For an absolutely convergent series for a difference of digamma values on positive
real arguments, see `Mathlib.Analysis.SpecialFunctions.Gamma.DigammaSeries`.

## Main definitions

* `Complex.digamma`: The digamma function of a complex variable.

## Main statements

* `Complex.digamma_apply_add_one`: The digamma function satisfies the functional equation
  `digamma (s + 1) = digamma s + s⁻¹`.
* `Complex.digamma_apply_add_nat`: The iterated recurrence
  `digamma (s + n) = digamma s + ∑ k ∈ Finset.range n, (s + k)⁻¹`.
* `Complex.digamma_nat_add_one`: The digamma function at positive integers, in terms of harmonic
  numbers: `digamma (n + 1) = harmonic n - eulerMascheroniConstant`.
* `Complex.digamma_one_sub`: Euler's reflection formula
  `digamma (1 - s) = digamma s + π * cot (π * s)`.
* `Complex.digamma_two_mul`: The duplication formula
  `digamma (2 * s) = (1 / 2) * (digamma s + digamma (s + 1 / 2)) + log 2`.
* `Complex.meromorphicDigamma`: The meromorphic section represented by digamma.

## TODO

* Prove Gauss' integral representation of the digamma function.
-/

@[expose] public section

open scoped Real
open Filter Set Topology

namespace Complex

/-- The digamma function, defined as the logarithmic derivative of Gamma on its regular domain. -/
noncomputable def digamma (s : ℂ) (hs : ∀ n : ℕ, s ≠ -n := by assumption) : ℂ :=
  logDeriv GammaOn ⟨s, hs⟩ Subtype.val
    ((differentiableAt_Gamma s hs).existsUnique_hasDerivAt
      isOpen_GammaDomain.isOpenEmbedding_subtypeVal) (Gamma_ne_zero hs).isUnit

theorem digamma_def (s : ℂ) {hs : ∀ n : ℕ, s ≠ -n} :
    digamma s hs = logDeriv GammaOn ⟨s, hs⟩ Subtype.val
      ((differentiableAt_Gamma s hs).existsUnique_hasDerivAt
        isOpen_GammaDomain.isOpenEmbedding_subtypeVal) (Gamma_ne_zero hs).isUnit := rfl

/-- On the regular domain, any ambient representative gives the same logarithmic derivative. -/
theorem digamma_eq_div_of_extension {G : ℂ → ℂ} (hG : ∀ z hz, G z = Gamma z hz)
    {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) :
    digamma s hs = Checked.div (deriv G s) (G s)
      (Ne.isUnit (by rw [hG s hs]; exact Gamma_ne_zero hs)) := by
  rw [digamma_def, logDeriv_apply, div_eq_iff, ← deriv_Gamma_extension hG hs]
  change deriv G s = _ * Gamma s hs
  conv_rhs => rhs; rw [← hG s hs]
  rw [div_mul_cancel₀]

theorem digamma_one :
    digamma 1 (Gamma_regular_of_re_pos (by simp)) = - Real.eulerMascheroniConstant := by
  rw [digamma_def, logDeriv_eq hasDerivAt_Gamma_one, div_eq_iff]
  simp [GammaOn]

theorem digamma_one_half : digamma (1 / 2)
      (Gamma_regular_of_re_pos (by rw [div_ofNat_re, one_re]; positivity)) =
    - 2 * log 2 - Real.eulerMascheroniConstant := by
  rw [digamma_def, logDeriv_eq hasDerivAt_Gamma_one_half, div_eq_iff]
  have hh := Gamma_regular_of_re_pos (s := 1 / 2) (by rw [div_ofNat_re, one_re]; positivity)
  have hΓ : Gamma (1 / 2) hh = ↑√π := by
    have hhalf : (↑(1 / 2 : ℝ) : ℂ) = 1 / 2 := by
      apply eq_div_iff.mpr
      rw [← ofReal_ofNat 2, ← ofReal_mul]
      norm_num
    exact (Gamma_congr (hs := hh)
      (ht := Gamma_regular_ofReal (Real.Gamma_regular_of_pos one_half_pos)) hhalf.symm).trans
      ((Gamma_ofReal _ _).trans (congrArg ofReal Real.Gamma_one_half_eq))
  simp only [GammaOn, hΓ]
  ring

theorem digamma_apply_add_one (s : ℂ) (hs : ∀ m : ℕ, s ≠ -m) :
    digamma (s + 1) (Gamma_regular_add_one hs) =
      digamma s hs + Checked.inv s ((by simpa using hs 0 : s ≠ 0).isUnit) := by
  have hs0 : s ≠ 0 := by simpa using hs 0
  have hg : IsUnit (Gamma s hs) := (Gamma_ne_zero hs).isUnit
  rw [digamma_def, digamma_def, logDeriv_apply, logDeriv_apply, deriv_Gamma_add_one s hs,
    div_eq_iff]
  simp only [GammaOn, Gamma_add_one s hs]
  field

/-- **The iterated digamma recurrence** `ψ(s + n) = ψ(s) + ∑_{k < n} 1 / (s + k)`, for
`s ∉ {0, -1, -2, …}`. Proved by induction from `digamma_apply_add_one`. -/
theorem digamma_apply_add_nat {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) (n : ℕ) :
    digamma (s + n) (Gamma_regular_add_nat hs n) =
      digamma s hs + ∑ k ∈ Finset.range n, Checked.inv (s + k)
        (Ne.isUnit (fun h ↦ hs k (eq_neg_of_add_eq_zero_left h))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsn := Gamma_regular_add_nat hs n
    simp only [Nat.cast_succ, ← add_assoc, digamma_apply_add_one _ hsn, ih, Finset.sum_range_succ]

open scoped ComplexOrder in
/-- The digamma function at a positive integer, in terms of harmonic numbers. -/
theorem digamma_nat_add_one (n : ℕ) :
    digamma (n + 1) (Gamma_regular_of_re_pos (by rw [add_re, one_re, natCast_re]; positivity)) =
      harmonic n - Real.eulerMascheroniConstant := by
  simp only [add_comm _ (1 : ℂ),
    digamma_apply_add_nat (s := 1) (Gamma_regular_of_re_pos (by simp)) n,
    digamma_one, harmonic]
  push_cast [add_comm (1 : ℂ)]
  ring

/-- **Euler's reflection formula for the digamma function**:
`ψ (1 - s) = ψ s + π * cot (π * s)` for `s` not an integer. -/
theorem digamma_one_sub {s : ℂ} (hs : ∀ n : ℤ, s ≠ n) :
    digamma (1 - s) (Gamma_regular_one_sub_of_not_int hs) =
      digamma s (Gamma_regular_of_not_int hs) +
        π * cot (π * s) (sin_pi_mul_ne_zero_iff_not_int.mpr hs) := by
  obtain ⟨G, hG⟩ := exists_Gamma_extension
  have hsin := sin_pi_mul_ne_zero_iff_not_int.mpr hs
  have hreg := Gamma_regular_of_not_int hs
  have hreg' := Gamma_regular_one_sub_of_not_int hs
  have hg : G s ≠ 0 := by rw [hG _ hreg]; exact Gamma_ne_zero hreg
  have hg' : G (1 - s) ≠ 0 := by rw [hG _ hreg']; exact Gamma_ne_zero hreg'
  have heq : (fun z : ℂ ↦ G z * G (1 - z) * sin (π * z)) =ᶠ[𝓝 s] fun _ ↦ π := by
    filter_upwards [(isOpen_ne_fun (continuous_sin.comp (continuous_const.mul continuous_id))
      continuous_const).mem_nhds hsin] with z hz
    have hi : ∀ k : ℤ, z ≠ k := sin_pi_mul_ne_zero_iff_not_int.mp hz
    rw [hG _ (Gamma_regular_of_not_int hi), hG _ (Gamma_regular_one_sub_of_not_int hi),
      Gamma_mul_Gamma_one_sub z hi, div_mul_cancel₀]
  have hdg := (differentiableAt_Gamma_extension hG hreg).hasDerivAt
  have hdg' := (differentiableAt_Gamma_extension hG hreg').hasDerivAt.comp s
    ((hasDerivAt_id s).const_sub 1)
  have hds := (hasDerivAt_sin (π * s)).comp s ((hasDerivAt_id s).const_mul (π : ℂ))
  have hd := ((hdg.fun_mul hdg').fun_mul hds).congr_of_eventuallyEq heq.symm
  have h := hd.unique (hasDerivAt_const s (π : ℂ))
  simp only [Function.comp_apply, mul_one, mul_neg] at h
  rw [digamma_eq_div_of_extension hG hreg', digamma_eq_div_of_extension hG hreg,
    cot_eq_cos_div_sin]
  field_simp
  simp only [mul_comm s (π : ℂ)]
  linear_combination -h

/-- Chain rule for Gamma on the preimage of its regular locus. Differentiability of the
inner function at the point ensures that this preimage is a neighborhood there. -/
theorem _root_.HasDerivAt.Gamma_comp {g : ℂ → ℂ} {a s : ℂ} (hg : HasDerivAt g a s)
    (h : ∀ m : ℕ, g s ≠ -(m : ℂ)) :
    HasDerivAt (fun z : g ⁻¹' GammaDomain ↦ Gamma (g z) z.2)
      (deriv GammaOn ⟨g s, h⟩ Subtype.val * a) ⟨s, h⟩ Subtype.val := by
  obtain ⟨G, hG⟩ := exists_Gamma_extension
  have hd := (differentiableAt_Gamma_extension hG h).hasDerivAt.comp s hg
  rw [deriv_Gamma_extension hG h] at hd
  have he : (fun z : g ⁻¹' GammaDomain ↦ Gamma (g z) z.2) =
      fun z : g ⁻¹' GammaDomain ↦ (G ∘ g) z := funext fun z ↦ (hG (g z) z.2).symm
  rw [he]
  let x : g ⁻¹' GammaDomain := ⟨s, h⟩
  exact hasDerivAt_iff_hasFDerivAt.mpr <| hd.hasFDerivAt.comp_tendsto Subtype.val
    ((continuous_subtype_val.tendsto x).prodMap (tendsto_pure_pure Subtype.val x))

/-- The logarithmic derivative of Gamma composed with `g` is `g' * (digamma ∘ g)`
at every point where `g` is differentiable and its value is regular. -/
theorem _root_.HasDerivAt.logDeriv_Gamma {g : ℂ → ℂ} {a s : ℂ} (hg : HasDerivAt g a s)
    (h : ∀ m : ℕ, g s ≠ -(m : ℂ)) :
    logDeriv (fun z : g ⁻¹' GammaDomain ↦ Gamma (g z) z.2) ⟨s, h⟩ Subtype.val
      ((hg.Gamma_comp h).existsUnique_hasDerivAt_of_mem_nhds Topology.IsEmbedding.subtypeVal
        (by
          rw [Subtype.range_coe]
          exact hg.continuousAt.preimage_mem_nhds
            (isOpen_GammaDomain.mem_nhds (show g s ∈ GammaDomain from h))))
      (Gamma_ne_zero h).isUnit = a * digamma (g s) h := by
  rw [logDeriv_eq (hg.Gamma_comp h), digamma_def, logDeriv_apply]
  simp only [GammaOn, div_eq_mul_inv₀]
  ring

private theorem logDeriv_duplication {a b c da db dc w r l : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a * b = c * w * r) (hd : da * b + a * db = (dc * 2 * w + c * (-2 * l * w)) * r) :
    dc / c = (1 / 2) * (da / a + db / b) + l := by
  have he : da / a + db / b = 2 * (dc / c) - 2 * l := by
    apply mul_right_cancel₀ (mul_ne_zero ha hb)
    calc
      _ = da * b + a * db := by field_simp
      _ = (dc * 2 * w + c * (-2 * l * w)) * r := hd
      _ = _ := by rw [h]; field
  linear_combination (-1 / 2 : ℂ) * he

/-- **The digamma duplication formula** `ψ(2s) = ½(ψ(s) + ψ(s + ½)) + log 2`, for
`2s ∉ {0, -1, -2, …}`, which is equivalent to `s` and `s + ½` both avoiding the poles of `ψ`.
Proved from Legendre's duplication formula by taking logarithmic derivatives. -/
theorem digamma_two_mul {s : ℂ} (hs : ∀ m : ℕ, 2 * s ≠ -(m : ℂ)) :
    digamma (2 * s) hs =
      (1 / 2) * (digamma s (Gamma_regular_of_two_mul hs) +
        digamma (s + 1 / 2) (Gamma_regular_add_half_of_two_mul hs)) + log 2 := by
  obtain ⟨G, hG⟩ := exists_Gamma_extension
  have hs₀ := Gamma_regular_of_two_mul hs
  have hs₁ := Gamma_regular_add_half_of_two_mul hs
  have hg : G (2 * s) ≠ 0 := by rw [hG _ hs]; exact Gamma_ne_zero hs
  have hg₀ : G s ≠ 0 := by rw [hG _ hs₀]; exact Gamma_ne_zero hs₀
  have hg₁ : G (s + 1 / 2) ≠ 0 := by rw [hG _ hs₁]; exact Gamma_ne_zero hs₁
  have hA := (differentiableAt_Gamma_extension hG hs₀).hasDerivAt
  have hB := (differentiableAt_Gamma_extension hG hs₁).hasDerivAt.comp
    (coord' := id) s ((hasDerivAt_id s).add_const (1 / 2))
  have hC := (differentiableAt_Gamma_extension hG hs).hasDerivAt.comp
    (coord' := id) s ((hasDerivAt_id s).const_mul 2)
  let w (z : ℂ) := (2 : ℂ) ^ (1 - 2 * z)
  have hW : HasDerivAt w (-2 * log 2 * w s) s := by
    convert ((hasDerivAt_id' s).const_mul 2 |>.const_sub 1).const_cpow
      (c := 2) (Or.inl two_ne_zero) using 1
    simp [w]
    ring
  have hdup : (fun z ↦ G z * G (z + 1 / 2)) =ᶠ[𝓝 s]
      fun z ↦ G (2 * z) * w z * √π := by
    have h2 : ContinuousAt (fun z : ℂ ↦ 2 * z) s := by fun_prop
    filter_upwards [h2.preimage_mem_nhds (isOpen_GammaDomain.mem_nhds
      (show 2 * s ∈ GammaDomain from hs))] with z hz
    have hr : ∀ n : ℕ, 2 * z ≠ -n := hz
    rw [hG _ (Gamma_regular_of_two_mul hr), hG _ (Gamma_regular_add_half_of_two_mul hr),
      hG _ hr]
    exact Gamma_mul_Gamma_add_half z hr
  have hD := (hA.fun_mul hB).unique
    (((hC.fun_mul hW).mul_const (√π : ℂ)).congr_of_eventuallyEq hdup)
  simp only [Function.comp_apply, id_eq, mul_one] at hD
  rw [digamma_eq_div_of_extension hG hs₀, digamma_eq_div_of_extension hG hs₁,
    digamma_eq_div_of_extension hG hs]
  exact logDeriv_duplication hg₀ hg₁ hg hdup.eq_of_nhds hD

/-- The derivative of the reciprocal Gamma function is entire. -/
theorem analyticOnNhd_deriv_reciprocalGamma :
    AnalyticOnNhd ℂ (deriv reciprocalGamma) univ :=
  fun z hz ↦ (analyticOnNhd_reciprocalGamma z hz).deriv

open TopologicalSpace MeromorphicSection in
/-- The meromorphic digamma section, given by the negative logarithmic derivative of the entire
reciprocal Gamma function. -/
noncomputable def meromorphicDigamma : MeromorphicSection (⊤ : Opens ℂ) :=
  -(ofAnalyticOn (deriv reciprocalGamma) analyticOnNhd_deriv_reciprocalGamma * meromorphicGamma)

/-- The logarithmic derivative can be computed from the entire reciprocal. -/
theorem digamma_eq_neg_deriv_reciprocalGamma_mul_Gamma {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) :
    digamma s hs = -deriv reciprocalGamma s * Gamma s hs := by
  obtain ⟨G, hG⟩ := exists_Gamma_extension
  have hprod : (fun z ↦ reciprocalGamma z * G z) =ᶠ[𝓝 s] fun _ ↦ 1 := by
    filter_upwards [isOpen_GammaDomain.mem_nhds (show s ∈ GammaDomain from hs)] with z hz
    rw [hG _ hz, reciprocalGamma_mul_Gamma]
  have h := (((differentiable_reciprocalGamma s).hasDerivAt.fun_mul
    (differentiableAt_Gamma_extension hG hs).hasDerivAt).congr_of_eventuallyEq hprod.symm).unique
    (hasDerivAt_const s (1 : ℂ))
  rw [digamma_eq_div_of_extension hG hs, div_eq_iff, ← hG s hs]
  have hunit : G s * reciprocalGamma s = 1 := by
    rw [hG s hs, Gamma_mul_reciprocalGamma hs]
  calc
    _ = G s * (reciprocalGamma s * deriv G s) := by rw [← mul_assoc, hunit, one_mul]
    _ = _ := by rw [eq_neg_of_add_eq_zero_right h]; ring

open TopologicalSpace MeromorphicSection MeromorphicGerm AnalyticGerm in
private theorem germ_meromorphicDigamma_of_regular {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) :
    germ (⟨s, mem_univ s⟩ : (⊤ : Opens ℂ)) meromorphicDigamma =
      ofAnalytic (-(ofFun (deriv reciprocalGamma)
        (analyticOnNhd_deriv_reciprocalGamma s (mem_univ s)) * GammaGerm hs)) := by
  rw [meromorphicDigamma, map_neg, map_mul, germ_ofAnalyticOn, germ_meromorphicGamma_of_regular hs,
    map_neg, map_mul]

open TopologicalSpace MeromorphicSection in
/-- The digamma section is regular wherever the scalar digamma function is defined. -/
theorem mem_regularLocus_meromorphicDigamma {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) :
    (⟨s, mem_univ s⟩ : (⊤ : Opens ℂ)) ∈ regularLocus meromorphicDigamma :=
  ⟨_, (germ_meromorphicDigamma_of_regular hs).symm⟩

open TopologicalSpace MeromorphicSection MeromorphicGerm AnalyticGerm in
/-- The poles of the meromorphic digamma section are the nonpositive integers. -/
theorem mem_regularLocus_meromorphicDigamma_iff (s : ℂ) :
    (⟨s, mem_univ s⟩ : (⊤ : Opens ℂ)) ∈ regularLocus meromorphicDigamma ↔ ∀ n : ℕ, s ≠ -n := by
  refine ⟨?_, mem_regularLocus_meromorphicDigamma⟩
  intro hs n hn
  subst s
  let z := (⟨-(n : ℂ), mem_univ _⟩ : (⊤ : Opens ℂ))
  let a := ofFun (deriv reciprocalGamma)
    (analyticOnNhd_deriv_reciprocalGamma z (mem_univ _))
  have ha : IsUnit a := (AnalyticGerm.isUnit_iff_eval_ne_zero a).mpr
    (deriv_reciprocalGamma_neg_nat_ne_zero n)
  let u := ha.unit
  have hu : (↑u⁻¹ : AnalyticGerm (z : ℂ)) * a = 1 :=
    (congrArg ((↑u⁻¹ : AnalyticGerm (z : ℂ)) * ·) ha.unit_spec.symm).trans u.inv_val
  have hEq : ofAnalytic (↑u⁻¹ : AnalyticGerm (z : ℂ)) * -germ z meromorphicDigamma =
      germ z meromorphicGamma := by
    rw [meromorphicDigamma, map_neg, neg_neg, map_mul, germ_ofAnalyticOn, ← mul_assoc, ← map_mul]
    change ofAnalytic ((↑u⁻¹ : AnalyticGerm (z : ℂ)) * a) * _ = _
    rw [hu, map_one, one_mul]
  have hRegular : z ∈ regularLocus meromorphicGamma := by
    rw [regularLocus, mem_ofPred_eq, ← hEq]
    exact (regularSubring (z : ℂ)).mul_mem ⟨_, rfl⟩ ((regularSubring (z : ℂ)).neg_mem hs)
  exact (mem_regularLocus_meromorphicGamma_iff _).mp hRegular n rfl

open MeromorphicSection MeromorphicGerm AnalyticGerm in
@[simp] theorem eval_meromorphicDigamma {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) :
    MeromorphicSection.eval meromorphicDigamma
      ⟨⟨s, mem_univ s⟩, mem_regularLocus_meromorphicDigamma hs⟩ = digamma s hs := by
  rw [digamma_eq_neg_deriv_reciprocalGamma_mul_Gamma hs]
  let g := -(ofFun (deriv reciprocalGamma)
    (analyticOnNhd_deriv_reciprocalGamma s (mem_univ s)) * GammaGerm hs)
  trans AnalyticGerm.eval g
  · apply Eq.trans _ (eval_ofAnalytic g)
    exact congrArg MeromorphicGerm.eval (Subtype.ext (germ_meromorphicDigamma_of_regular hs))
  · simp only [g, map_neg, map_mul, eval_ofFun, eval_GammaGerm, neg_mul]

end Complex
