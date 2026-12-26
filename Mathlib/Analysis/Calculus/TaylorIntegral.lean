/-
Copyright (c) 2025 Moritz Doll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Doll
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Taylor's formula with an integral remainder in higher dimensions

In this file we prove Taylor's formula with the remainder term in integral form.

* `map_add_eq_sum_add_integral_iteratedFDeriv`: version for higher dimensions with `iteratedFDeriv`

TODO: add a version that assumes `ContDiffOn f (closedBall x (‖y‖))`

-/

public section

open Nat

variable {𝕜 E F : Type*}
variable [NormedAddCommGroup E] [NormedAddCommGroup F]

section NontriviallyNormedField

variable [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]

variable {f : E → F} {x y : E} {t : 𝕜} {n : ℕ}

theorem DifferentiableAt.deriv_comp_add_smul (hf : DifferentiableAt 𝕜 f (x + t • y)) :
    deriv (fun (s : 𝕜) ↦ f (x + s • y)) t = fderiv 𝕜 f (x + t • y) id y := by
  have hline : HasDerivAt (fun s : 𝕜 ↦ x + s • y) y t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const y).const_add x
  exact (hf.hasFDerivAt.comp_hasDerivAt t hline).deriv

theorem ContDiffAt.deriv_fderiv_add_smul (hf : ContDiffAt 𝕜 (n + 1) f (x + t • y)) :
    deriv (fun (s : 𝕜) ↦ iteratedFDeriv 𝕜 n f (x + s • y) (fun _ ↦ y)) t =
    iteratedFDeriv 𝕜 (n + 1) f (x + t • y) (fun _ ↦ y) := by
  have hf' : DifferentiableAt 𝕜 (iteratedFDeriv 𝕜 n f) (x + t • y) := by
    apply hf.differentiableAt_iteratedFDeriv
    norm_cast
    exact lt_add_one n
  convert (hf'.continuousMultilinear_apply_const _).deriv_comp_add_smul
  exact hf'.iteratedFDeriv_succ_apply_left'

end NontriviallyNormedField

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

variable {f : E → F} {x y : E} {n : ℕ}

open MeasureTheory

/-- The endpoint difference and Taylor polynomial specify the integral remainder in
the given normed space without a completeness hypothesis. -/
theorem hasIntervalIntegral_iteratedFDeriv (hf : ∀ t : ℝ, t ∈ Set.Icc 0 1 →
    ContDiffAt ℝ (n + 1) f (x + t • y)) :
    HasIntervalIntegral
      (fun t ↦ ((n ! : ℝ)⁻¹ * (1 - t) ^ n) •
        iteratedFDeriv ℝ (n + 1) f (x + t • y) (fun _ ↦ y))
      (f (x + y) - ∑ k ∈ Finset.range (n + 1),
        (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k f x (fun _ ↦ y)) volume 0 1 := by
  simp_rw [← Set.uIcc_of_le zero_le_one] at hf
  induction n with
  | zero =>
    -- The base case follows from the fundamental theorem of calculus
    have h_eq : Set.EqOn (fun t ↦ fderiv ℝ f (x + t • y) id y) (deriv fun (s : ℝ) ↦ f (x + s • y))
        (Set.uIcc 0 1) := by
      intro t ht
      exact ((hf t ht).differentiableAt (by simp)).deriv_comp_add_smul.symm
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, factorial_zero, cast_one, inv_one₀,
      iteratedFDeriv_zero_apply, one_smul, pow_zero, reduceAdd, iteratedFDeriv_one_apply]
    have hf' : ∀ (t : ℝ) (ht : t ∈ Set.uIcc 0 1), DifferentiableAt ℝ (fun s ↦ f (x + s • y)) t :=
      fun t ht ↦ ((hf t ht).differentiableAt (by simp)).comp t (by fun_prop)
    have hint : IntervalIntegrable (deriv (fun s ↦ f (x + s • y))) MeasureTheory.volume 0 1 := by
      have h₁ : ContinuousOn (fderiv ℝ f) ((fun t ↦ x + t • y) '' Set.uIcc (0 : ℝ) 1) := by
        intro z ⟨t, ht, hz⟩
        rw [← hz]
        exact (((hf t ht).fderiv_right (le_refl _)).continuousAt (n := 0)).continuousWithinAt
      have h₂ : ContinuousOn (fun x_1 ↦ fderiv ℝ f (x + x_1 • y)) (Set.uIcc (0 : ℝ) 1) := by
        apply h₁.comp (t := (fun t ↦ x + t • y) '' (Set.uIcc (0 : ℝ) 1)) (by fun_prop)
        intro t ht
        use t
      apply (ContinuousOn.congr _ h_eq.symm).intervalIntegrable
      fun_prop
    have h := intervalIntegral.hasIntervalIntegral_deriv hf' hint
    simpa only [one_mul, mul_one, one_smul, zero_smul, add_zero] using!
      h.congr_ae (ae_restrict_of_forall_mem measurableSet_uIoc
        fun t ht ↦ (h_eq (Set.uIoc_subset_uIcc ht)).symm)
  | succ n ih =>
    -- We use the inductive hypothesis to cancel all lower order terms
    specialize ih (fun t ht ↦ (hf t ht).of_le (by simp))
    rw [Finset.sum_range_succ]
    -- We define the functions u and v that we will integrate by parts
    set u := fun (k : ℕ) (t : ℝ) ↦ (k ! : ℝ)⁻¹ * (1 - t) ^ k
    have hu : ∀ (t : ℝ), HasDerivAt (u (n + 1)) (-u n t) t := by
      intro t
      unfold u
      have : (-((n ! : ℝ)⁻¹ * (1 - t) ^ n)) =
          ((n + 1) ! : ℝ)⁻¹ * ((n + 1) * (1 - t) ^ n * (-1)) := by
        have hfac : ((n + 1)! : ℝ) = ((n : ℝ) + 1) * (n ! : ℝ) := by
          simp [Nat.factorial_succ]
        have hn : (n ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
        have hcoef : ((n + 1)! : ℝ)⁻¹ * ((n : ℝ) + 1) = (n ! : ℝ)⁻¹ := by
          apply (mul_left_inj' hn).1
          calc
            _ = ((n + 1)! : ℝ)⁻¹ * (((n : ℝ) + 1) * (n ! : ℝ)) := by ring
            _ = 1 := by rw [← hfac, inv_mul_cancel₀]
            _ = _ := inv_mul_cancel₀.symm
        linear_combination (1 - t) ^ n * hcoef
      rw [this]
      apply HasDerivAt.const_mul
      convert ((hasDerivAt_id t).const_sub 1).pow (n + 1)
      all_goals norm_cast
    have hu' : Continuous (u n) := by fun_prop
    set v := fun (k : ℕ) (t : ℝ) ↦ iteratedFDeriv ℝ k f (x + t • y) (fun _ ↦ y)
    have hv : ∀ (t : ℝ) (ht : t ∈ Set.uIcc 0 1), HasDerivAt (v (n + 1)) (v (n + 1 + 1) t) t := by
      intro t ht
      unfold v
      rw [← (hf t ht).deriv_fderiv_add_smul]
      have h_diff : DifferentiableAt ℝ (iteratedFDeriv ℝ (n + 1) f) (x + t • y) := by
        apply (hf t ht).differentiableAt_iteratedFDeriv
        norm_cast
        grind
      refine DifferentiableAt.hasDerivAt ?_
      fun_prop
    have hv' : ContinuousOn (v (n + 1 + 1)) (Set.uIcc 0 1) := by
      intro t ht
      have h_cont : ContinuousAt (iteratedFDeriv ℝ (n + 1 + 1) f) (x + t • y) :=
        ((hf t ht).iteratedFDeriv_right (i := n + 1 + 1) (m := 0) (by simp)).continuousAt
      exact (h_cont.comp (x := t) (by fun_prop)).continuousWithinAt.eval_const _
    -- Now we apply integration by parts and simplify
    have hs := intervalIntegral.hasIntervalIntegral_deriv_smul_eq_sub_of_hasDeriv_right
      (u := u (n + 1)) (u' := fun t ↦ -u n t) (v := v (n + 1)) (v' := v (n + 1 + 1))
      (by unfold u; fun_prop) (HasDerivAt.continuousOn hv)
      (fun t _ ↦ (hu t).hasDerivWithinAt)
      (fun t ht ↦ (hv t (Set.mem_Icc_of_Ioo ht)).hasDerivWithinAt)
      (hu'.neg.intervalIntegrable _ _) hv'.intervalIntegrable
    have hprev : HasIntervalIntegral (fun t ↦ -u n t • v (n + 1) t)
        (-(f (x + y) - ∑ k ∈ Finset.range (n + 1),
          (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k f x (fun _ ↦ y))) volume 0 1 := by
      simpa only [u, v, neg_smul, Pi.neg_def] using! ih.neg
    have hnext := hs.of_add_left hprev
    simp only [u, v, sub_self, zero_pow (show n + 1 ≠ 0 by omega), mul_zero, zero_smul,
      sub_zero, one_pow, mul_one, zero_sub, sub_neg_eq_add, add_zero] at hnext
    rw [sub_add_eq_sub_sub]
    convert! hnext using 1
    abel

theorem hasIntervalIntegral_unscaled_iteratedFDeriv (hf : ∀ t : ℝ, t ∈ Set.Icc 0 1 →
    ContDiffAt ℝ (n + 1) f (x + t • y)) :
    HasIntervalIntegral
      (fun t ↦ (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) f (x + t • y) (fun _ ↦ y))
      ((n ! : ℝ) • (f (x + y) - ∑ k ∈ Finset.range (n + 1),
        (k ! : ℝ)⁻¹ • iteratedFDeriv ℝ k f x (fun _ ↦ y))) volume 0 1 := by
  simpa only [smul_smul, ← mul_assoc, mul_inv_cancel₀, one_mul] using
    (hasIntervalIntegral_iteratedFDeriv hf).smul (n ! : ℝ)

/-- *Taylor's theorem with remainder in integral form*. If `f` is `n + 1` times continuously
differentiable, then `f (x + y)` is given by
`∑ k in 0..n, D^k f(x; y,..,y) / k! + 1/n! ∫ t in 0..1, (1 - t) ^ n • D^{n+1}f (x + t • y; y,..,y)`,
where `D^k f` denotes the iterated derivative of `f`.

In the case that `n = 1`, this is a reformulation of the fundamental theorem of calculus, namely
`f (x + y) = f x + ∫ t in 0..1, D f(x + t • y; y)`. -/
theorem map_add_eq_sum_add_integral_iteratedFDeriv (hf : ∀ (t : ℝ) (_ht : t ∈ Set.Icc 0 1),
    ContDiffAt ℝ (n + 1) f (x + t • y)) :
    f (x + y) = ∑ k ∈ Finset.range (n + 1), (k ! : ℝ)⁻¹ • (iteratedFDeriv ℝ k f x (fun _ ↦ y)) +
    (n ! : ℝ)⁻¹ • intervalIntegral
      (fun t ↦ (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) f (x + t • y) (fun _ ↦ y))
      0 1 volume (hasIntervalIntegral_unscaled_iteratedFDeriv hf).intervalIntegralExists := by
  rw [(hasIntervalIntegral_unscaled_iteratedFDeriv hf).intervalIntegral_eq,
    inv_smul_smul₀, add_sub_cancel]
