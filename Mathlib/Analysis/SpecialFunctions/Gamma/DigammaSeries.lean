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

private abbrev recip (b : ℝ) (hb : 0 < b) (n : ℕ) : ℝ :=
  Checked.inv (b + n) (add_pos_of_pos_of_nonneg hb n.cast_nonneg).ne'.isUnit

section
variable {G : ℝ → ℝ} (hG : ∀ x hx, G x = Real.Gamma x hx)
include hG

local notation "D" => deriv (Real.log ∘ G)

private theorem digamma_eq_real_deriv (hb : 0 < b) :
    digamma b (Gamma_regular_of_re_pos (by simpa using hb)) = (D b : ℂ) := by
  have hr := Real.Gamma_regular_of_pos hb
  have hd := Real.differentiableAt_Gamma_extension hG hr
  have h := hasDerivAt_Gamma_ofReal ((Real.hasDerivAt_GammaOn_iff hG hr).mpr hd.hasDerivAt)
  rw [digamma_def, logDeriv_eq h, div_eq_iff]
  have hp : 0 < G b := by rw [hG b hr]; exact Real.Gamma_pos_of_pos hb
  change ofReal (deriv G b) = ofReal (D b) * Gamma b (Gamma_regular_ofReal hr)
  rw [Gamma_ofReal _ hr, ← hG b hr, ← ofReal_mul, ofReal_inj, Function.comp_def]
  dsimp only
  rw [deriv.log hd (hx := hp.ne'), div_mul_cancel₀]

private theorem differentiableAt_log_Gamma (hb : 0 < b) :
    DifferentiableAt ℝ (Real.log ∘ G) b :=
  (Real.differentiableAt_Gamma_extension hG (Real.Gamma_regular_of_pos hb)).log
    (by rw [hG b (Real.Gamma_regular_of_pos hb)]; exact (Real.Gamma_pos_of_pos hb).ne')

private theorem deriv_log_Gamma_add_one (hb : 0 < b) :
    D (b + 1) = D b + Checked.inv b hb.ne'.isUnit := by
  dsimp only
  rw [← deriv_comp_add_const, ← Real.deriv_log (hx := hb.ne'.isUnit),
    ← deriv_add (differentiableAt_log_Gamma hG hb) (Real.differentiableAt_log hb.ne')]
  apply EventuallyEq.deriv_eq
  filter_upwards [eventually_gt_nhds hb] with x hx
  dsimp only [Pi.add_apply, Function.comp_apply]
  rw [hG (x + 1) (Real.Gamma_regular_of_pos (by positivity)),
    hG x (Real.Gamma_regular_of_pos hx), Real.Gamma_add_one (Real.Gamma_regular_of_pos hx),
    Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne', add_comm]

private theorem sum_recip (hb : 0 < b) (n : ℕ) :
    ∑ k ∈ Finset.range n, recip b hb k = D (b + n) - D b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, ← add_assoc,
      deriv_log_Gamma_add_one hG (by positivity : 0 < b + n)]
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
    rw [Nat.cast_succ, ← add_assoc, deriv_log_Gamma_add_one hG (by positivity : 0 < b + n + k)]
    abel

private theorem tendsto_deriv_log_Gamma_sub (hb : 0 < b) (hbc : b ≤ c) :
    Tendsto (fun n : ℕ ↦ D (c + n) - D (b + n)) atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := exists_nat_gt c
  have hm : MonotoneOn D (Ioi 0) :=
    (Real.convexOn_log_Gamma (g := G)
      (fun x hx ↦ hG x (Real.Gamma_regular_of_pos hx))).monotoneOn_deriv
      fun _ hx ↦ differentiableAt_log_Gamma hG hx
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_deriv_log_Gamma_add_nat hG hb k) ?_ ?_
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
  have h := (tendsto_deriv_log_Gamma_sub hG hb hbc).const_sub (D c - D b)
  rw [sub_zero] at h
  apply h.congr
  intro n
  rw [Finset.sum_sub_distrib, sum_recip hG, sum_recip hG]
  abel

private theorem hasSum_recip_sub (hb : 0 < b) (hc : 0 < c) :
    HasSum (fun n ↦ recip b hb n - recip c hc n) (D c - D b) := by
  rcases le_total b c with h | h
  · exact hasSum_recip_sub_of_le hG hb hc h
  · simpa only [neg_sub] using (hasSum_recip_sub_of_le hG hc hb h).neg

end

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
  obtain ⟨G, hG⟩ := Real.exists_Gamma_extension
  rw [digamma_eq_real_deriv hG hc, digamma_eq_real_deriv hG hb, ← ofReal_sub]
  simpa only [ofReal_sub, ofReal_recip] using hasSum_ofReal.mpr (hasSum_recip_sub hG hb hc)

/-- The paired digamma series is absolutely convergent. -/
theorem summable_norm_digamma_sub (hb : 0 < b) (hc : 0 < c) :
    Summable (fun n ↦ ‖digammaSeriesTerm b hb n - digammaSeriesTerm c hc n‖) :=
  (hasSum_digamma_sub hb hc).summable.norm

end Complex
