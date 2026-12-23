/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A convergent series for differences of digamma values

On positive real arguments log-convexity of Gamma makes its logarithmic derivative
monotone. The recurrence then bounds a difference of two large translates by
a finite sum of reciprocals tending to zero.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace Complex

/-- A reciprocal in the digamma recurrence, with the nonzero denominator witnessed by
positivity of the initial shift. -/
abbrev digammaSeriesTerm (b : ℝ) (hb : 0 < b) (n : ℕ) : ℂ :=
  Checked.inv ((b : ℂ) + n) (Ne.isUnit (fun h ↦
    Gamma_regular_of_re_pos (s := (b : ℂ)) (by simpa using hb) n (eq_neg_of_add_eq_zero_left h)))

variable {b c : ℝ}

local notation "D" => deriv (Real.log ∘ Real.Gamma)

private theorem differentiableAt_real_Gamma (hb : 0 < b) :
    DifferentiableAt ℝ Real.Gamma b :=
  Real.differentiableAt_Gamma (fun n ↦ ne_of_gt (by linarith))

private theorem digamma_eq_real_deriv (hb : 0 < b) :
    digamma b (Gamma_regular_of_re_pos (by simpa using hb)) = (D b : ℂ) := by
  have h := (differentiableAt_Gamma (b : ℂ)
    (Gamma_regular_of_re_pos (by simpa using hb))).hasDerivAt.comp_ofReal
  have he : (fun x : ℝ ↦ Gamma x) = (fun x : ℝ ↦ (Real.Gamma x : ℂ)) := funext Gamma_ofReal
  have hg := (differentiableAt_real_Gamma hb).hasDerivAt.ofReal_comp
  rw [he] at h
  rw [digamma_def, logDeriv_apply, div_eq_iff, h.unique hg, Gamma_ofReal, ← ofReal_mul,
    ofReal_inj, Function.comp_def]
  dsimp only
  rw [deriv.log (differentiableAt_real_Gamma hb) (hx := (Real.Gamma_pos_of_pos hb).ne'),
    div_mul_cancel₀]

private theorem differentiableAt_log_Gamma (hb : 0 < b) :
    DifferentiableAt ℝ (Real.log ∘ Real.Gamma) b :=
  (differentiableAt_real_Gamma hb).log (Real.Gamma_pos_of_pos hb).ne'

private theorem deriv_log_Gamma_add_one (hb : 0 < b) :
    D (b + 1) = D b + Checked.inv b hb.ne'.isUnit := by
  dsimp only
  rw [← deriv_comp_add_const, ← Real.deriv_log (hx := hb.ne'.isUnit),
    ← deriv_add (differentiableAt_log_Gamma hb) (Real.differentiableAt_log hb.ne')]
  apply EventuallyEq.deriv_eq
  filter_upwards [eventually_gt_nhds hb] with x hx
  simp only [Pi.add_apply, Function.comp_apply, Real.Gamma_add_one hx.ne', Real.log_mul hx.ne'
    (Real.Gamma_pos_of_pos hx).ne', add_comm]

private abbrev recip (b : ℝ) (hb : 0 < b) (n : ℕ) : ℝ :=
  Checked.inv (b + n) (add_pos_of_pos_of_nonneg hb n.cast_nonneg).ne'.isUnit

private theorem sum_recip (hb : 0 < b) (n : ℕ) :
    ∑ k ∈ Finset.range n, recip b hb k = D (b + n) - D b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, ← add_assoc,
      deriv_log_Gamma_add_one (by positivity : 0 < b + n)]
    unfold recip
    abel

private theorem tendsto_deriv_log_Gamma_add_nat (hb : 0 < b) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ D (b + n + k) - D (b + n)) atTop (𝓝 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht : Tendsto (fun n : ℕ ↦ b + n + k) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_left _ _
        tendsto_natCast_atTop_atTop)
    have hi := ht.fun_inv_tendsto_atTop (h0 := fun n : ℕ ↦
      (by positivity : 0 < b + (n : ℝ) + k).ne'.isUnit)
    rw [← add_zero (0 : ℝ)]
    apply (ih.add hi).congr
    intro n
    rw [Nat.cast_succ, ← add_assoc, deriv_log_Gamma_add_one (by positivity : 0 < b + n + k)]
    abel

private theorem tendsto_deriv_log_Gamma_sub (hb : 0 < b) (hbc : b ≤ c) :
    Tendsto (fun n : ℕ ↦ D (c + n) - D (b + n)) atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := exists_nat_gt c
  have hm : MonotoneOn D (Ioi 0) :=
    Real.convexOn_log_Gamma.monotoneOn_deriv fun _ hx ↦ differentiableAt_log_Gamma hx
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_deriv_log_Gamma_add_nat hb k) ?_ ?_
  · intro n
    exact sub_nonneg.mpr (hm (by simp only [mem_Ioi]; positivity)
      (by simp only [mem_Ioi]; linarith) (by linarith))
  · intro n
    exact sub_le_sub_right (hm (by simp only [mem_Ioi]; linarith)
      (by simp only [mem_Ioi]; positivity) (by linarith)) _

private theorem hasSum_recip_sub_of_le (hb : 0 < b) (hc : 0 < c) (hbc : b ≤ c) :
    HasSum (fun n ↦ recip b hb n - recip c hc n) (D c - D b) := by
  have hpos (n : ℕ) : 0 ≤ recip b hb n - recip c hc n :=
    sub_nonneg.mpr (inv_anti₀ (by positivity : 0 < b + (n : ℝ)) (add_le_add_left hbc _))
  rw [hasSum_iff_tendsto_nat_of_nonneg hpos]
  have h := (tendsto_deriv_log_Gamma_sub hb hbc).const_sub (D c - D b)
  rw [sub_zero] at h
  apply h.congr
  intro n
  rw [Finset.sum_sub_distrib, sum_recip, sum_recip]
  abel

private theorem hasSum_recip_sub (hb : 0 < b) (hc : 0 < c) :
    HasSum (fun n ↦ recip b hb n - recip c hc n) (D c - D b) := by
  rcases le_total b c with h | h
  · exact hasSum_recip_sub_of_le hb hc h
  · simpa only [neg_sub] using (hasSum_recip_sub_of_le hc hb h).neg

private theorem ofReal_recip (hb : 0 < b) (n : ℕ) :
    (recip b hb n : ℂ) = digammaSeriesTerm b hb n := by
  rw [recip, ofReal_inv, digammaSeriesTerm]
  simp only [ofReal_add, ofReal_natCast]

/-- The paired reciprocal series converges to the difference of the two digamma values,
for any two positive real shifts. -/
theorem hasSum_digamma_sub (hb : 0 < b) (hc : 0 < c) :
    HasSum (fun n ↦ digammaSeriesTerm b hb n - digammaSeriesTerm c hc n)
      (digamma c (Gamma_regular_of_re_pos (by simpa using hc)) -
       digamma b (Gamma_regular_of_re_pos (by simpa using hb))) := by
  rw [digamma_eq_real_deriv hc, digamma_eq_real_deriv hb, ← ofReal_sub]
  simpa only [ofReal_sub, ofReal_recip] using hasSum_ofReal.mpr (hasSum_recip_sub hb hc)

/-- The paired digamma series is absolutely convergent. -/
theorem summable_norm_digamma_sub (hb : 0 < b) (hc : 0 < c) :
    Summable (fun n ↦ ‖digammaSeriesTerm b hb n - digammaSeriesTerm c hc n‖) :=
  (hasSum_digamma_sub hb hc).summable.norm

end Complex
