/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mihai Iancu, Stefan Kebekus, Sebastian Schleissinger
-/
module

public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Poisson Integral Formula

We present two versions of the **Poisson Integral Formula** for ℂ-differentiable functions on
arbitrary disks in the complex plane, formulated with the real part of the Herglotz–Riesz kernel of
integration and with the Poisson kernel, respectively.
-/

public section

open Complex MeasureTheory Metric Real Set Filter

open scoped Topology

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : ℂ → E} {R : ℝ} {w c : ℂ} {s : Set ℂ}

/-!
## Kernels of Integration

For convenience, this preliminary section discussed the kernels on integration that appear in the
various versions of the Poisson Formula.
-/

/--
The Herglotz-Riesz kernel of integration.
-/
noncomputable def herglotzRieszKernel (c w : ℂ) (z : ({w}ᶜ : Set ℂ)) : ℂ :=
  Checked.div (z.val - c + (w - c)) (z.val - w)
    (sub_ne_zero.mpr (mem_compl_singleton_iff.mp z.2)).isUnit

lemma herglotzRieszKernel_def (c w : ℂ) (z : ({w}ᶜ : Set ℂ)) :
    herglotzRieszKernel c w z = (z.val - c + (w - c)) / (z.val - w) := by rw [herglotzRieszKernel]

lemma herglotzRieszKernel_add_const (c w : ℂ) (z : ({w - c}ᶜ : Set ℂ)) :
    herglotzRieszKernel c w ⟨z.val + c, by
      exact mem_compl_singleton_iff.mpr fun h ↦ z.2 (eq_sub_iff_add_eq.mpr h)⟩ =
        herglotzRieszKernel 0 (w - c) z := by
  have hdiff : z.val + c - w = z.val - (w - c) := by abel
  simp only [herglotzRieszKernel_def, add_sub_cancel_right, sub_zero, hdiff]

/-- The Poisson kernel on the complement of its pole. -/
noncomputable def poissonKernel (c w : ℂ) (z : ({w}ᶜ : Set ℂ)) : ℝ :=
  Checked.div (‖z.val - c‖ ^ 2 - ‖w - c‖ ^ 2) (‖z.val - w‖ ^ 2)
    ((norm_ne_zero_iff.mpr (sub_ne_zero.mpr (mem_compl_singleton_iff.mp z.2))).isUnit.pow 2)

lemma poissonKernel_def (c w : ℂ) (z : ({w}ᶜ : Set ℂ)) :
    poissonKernel c w z = (‖z.val - c‖ ^ 2 - ‖w - c‖ ^ 2) / ‖z.val - w‖ ^ 2 := by rw [poissonKernel]

private lemma poissonKernel_eq_re_herglotzRieszKernel_aux {a b : ℂ} (hab : a ≠ b) :
    ((a + b) / (a - b)).re = (‖a‖ ^ 2 - ‖b‖ ^ 2) / ‖a - b‖ ^ 2 := by
  rw [div_re, ← add_div, add_re, sub_re, add_im, sub_im]
  simp only [normSq_eq_norm_sq]
  congr 1
  simp only [← normSq_eq_norm_sq, normSq_apply]
  ring

/-- The real part of the Herglotz–Riesz kernel is the Poisson kernel. -/
lemma poissonKernel_eq_re_herglotzRieszKernel {c w : ℂ} :
    poissonKernel c w = Complex.re ∘ herglotzRieszKernel c w := by
  funext z
  have hz : z.val - c ≠ w - c := fun h ↦ z.2 (sub_left_inj.mp h)
  have hdiff : z.val - c - (w - c) = z.val - w := by abel
  simpa only [poissonKernel_def, herglotzRieszKernel_def, Function.comp_apply, hdiff] using
    (poissonKernel_eq_re_herglotzRieszKernel_aux hz).symm

/-- Upper estimate for the real part of the Herglotz–Riesz kernel. -/
theorem re_herglotzRieszKernel_le {c z : ℂ} (hz : z ∈ sphere c R) (hw : w ∈ ball c R) :
    (herglotzRieszKernel c w ⟨z, sphere_disjoint_ball.ne_of_mem hz hw⟩).re ≤
      Checked.div (R + ‖w - c‖) (R - ‖w - c‖)
        (sub_pos.mpr (mem_ball_iff_norm.mp hw)).ne'.isUnit := by
  have hr : ‖w - c‖ < R := mem_ball_iff_norm.mp hw
  have hR : 0 < R := (norm_nonneg _).trans_lt hr
  have hzR := mem_sphere_iff_norm.mp hz
  have hsub : z - c - (w - c) = z - w := by abel
  have hlow : R - ‖w - c‖ ≤ ‖z - w‖ := by
    simpa only [hzR, hsub] using norm_sub_norm_le (z - c) (w - c)
  have hpos : 0 < R - ‖w - c‖ := sub_pos.mpr hr
  have hnorm : 0 < ‖z - w‖ := hpos.trans_le hlow
  have hn : 0 ≤ R ^ 2 - ‖w - c‖ ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hr.le 2)
  let z' : ({w}ᶜ : Set ℂ) := ⟨z, sphere_disjoint_ball.ne_of_mem hz hw⟩
  have hker : poissonKernel c w z' = (herglotzRieszKernel c w z').re :=
    congrFun poissonKernel_eq_re_herglotzRieszKernel z'
  rw [← hker, poissonKernel_def]
  simp only [z', hzR]
  calc
    _ ≤ (R ^ 2 - ‖w - c‖ ^ 2) / (R - ‖w - c‖) ^ 2 :=
      (div_le_div_iff₀ (pow_pos hnorm 2) (pow_pos hpos 2)).2
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le hlow 2) hn)
    _ = _ := by field_simp; ring

/-- Lower estimate for the real part of the Herglotz–Riesz kernel. -/
theorem le_re_herglotzRieszKernel {c z : ℂ} (hz : z ∈ sphere c R) (hw : w ∈ ball c R) :
    Checked.div (R - ‖w - c‖) (R + ‖w - c‖)
        (add_pos_of_pos_of_nonneg ((norm_nonneg _).trans_lt (mem_ball_iff_norm.mp hw))
          (norm_nonneg _)).ne'.isUnit ≤
      (herglotzRieszKernel c w ⟨z, sphere_disjoint_ball.ne_of_mem hz hw⟩).re := by
  have hr : ‖w - c‖ < R := mem_ball_iff_norm.mp hw
  have hR : 0 < R := (norm_nonneg _).trans_lt hr
  have hzR := mem_sphere_iff_norm.mp hz
  have hsub : z - c - (w - c) = z - w := by abel
  have hhigh : ‖z - w‖ ≤ R + ‖w - c‖ := by
    simpa only [hzR, hsub] using norm_sub_le (z - c) (w - c)
  have hpos : 0 < R + ‖w - c‖ := add_pos_of_pos_of_nonneg hR (norm_nonneg _)
  have hnorm : 0 < ‖z - w‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (sphere_disjoint_ball.ne_of_mem hz hw))
  have hn : 0 ≤ R ^ 2 - ‖w - c‖ ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hr.le 2)
  let z' : ({w}ᶜ : Set ℂ) := ⟨z, sphere_disjoint_ball.ne_of_mem hz hw⟩
  have hker : poissonKernel c w z' = (herglotzRieszKernel c w z').re :=
    congrFun poissonKernel_eq_re_herglotzRieszKernel z'
  rw [← hker, poissonKernel_def]
  simp only [z', hzR]
  calc
    _ = (R ^ 2 - ‖w - c‖ ^ 2) / (R + ‖w - c‖) ^ 2 := by field_simp; ring
    _ ≤ _ := (div_le_div_iff₀ (pow_pos hpos 2) (pow_pos hnorm 2)).2
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnorm.le hhigh 2) hn)

/-- The Herglotz–Riesz kernel is continuous away from its pole. -/
@[fun_prop]
lemma continuous_herglotzRieszKernel (c w : ℂ) : Continuous (herglotzRieszKernel c w) := by
  exact ((continuous_subtype_val.sub continuous_const).add continuous_const).div₀
    (continuous_subtype_val.sub continuous_const)
    (h₀ := fun z ↦ (sub_ne_zero.mpr (mem_compl_singleton_iff.mp z.2)).isUnit)

private theorem poisson_reflected_denominator {c w y : ℂ} {R : ℝ}
    (hw : w ∈ ball c R) (hy : y ∈ closedBall c R) :
    IsUnit ((R : ℂ) ^ 2 - (starRingEnd ℂ) (w - c) * (y - c)) := by
  have hω : ‖w - c‖ < R := mem_ball_iff_norm.mp hw
  have hR := (norm_nonneg _).trans_lt hω
  have hyR : ‖y - c‖ ≤ R := mem_closedBall_iff_norm.mp hy
  have hlt : ‖(starRingEnd ℂ) (w - c) * (y - c)‖ < ‖(R : ℂ) ^ 2‖ := by
    simp only [norm_mul, norm_conj, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hR]
    calc
      ‖w - c‖ * ‖y - c‖ ≤ ‖w - c‖ * R := mul_le_mul_of_nonneg_left hyR (norm_nonneg _)
      _ < R ^ 2 := by simpa only [pow_two] using mul_lt_mul_of_pos_right hω hR
  exact (sub_ne_zero.mpr (ne_of_apply_ne norm hlt.ne')).isUnit

private theorem coe_re_herglotzRiesz_eq {a b : ℂ} {R : ℝ} (ha : ‖a‖ = R) (hab : a ≠ b)
    (hq : IsUnit ((R : ℂ) ^ 2 - (starRingEnd ℂ) b * a)) :
    ((((a + b) / (a - b)).re : ℝ) : ℂ) =
      a / (a - b) + (starRingEnd ℂ) b * a / ((R : ℂ) ^ 2 - (starRingEnd ℂ) b * a) := by
  have hbase : IsUnit (a - b) := (sub_ne_zero.mpr hab).isUnit
  have hconj : IsUnit ((starRingEnd ℂ) a - (starRingEnd ℂ) b) := by
    simpa only [map_sub] using hbase.map (starRingEnd ℂ)
  have hstar (x : ℂ) : ((‖x‖ ^ 2 : ℝ) : ℂ) = x * (starRingEnd ℂ) x := by
    simpa only [ofReal_pow] using (Complex.mul_conj' x).symm
  have hR : a * (starRingEnd ℂ) a = (R : ℂ) ^ 2 := by
    rw [← hstar, ha, ofReal_pow]
  have hfac : (R : ℂ) ^ 2 - (starRingEnd ℂ) b * a =
      a * ((starRingEnd ℂ) a - (starRingEnd ℂ) b) := by
    rw [← hR, mul_sub, mul_comm a ((starRingEnd ℂ) b)]
  have hunit : IsUnit a := isUnit_of_mul_isUnit_left (hfac ▸ hq)
  rw [poissonKernel_eq_re_herglotzRieszKernel_aux hab, ofReal_div, ofReal_sub]
  simp only [hstar, map_sub, hfac]
  field_simp [hbase, hconj, hunit]
  ring

private lemma intervalIntegrable_smul_on_sphere {c : ℂ} {R : ℝ} (hf : CircleIntegrable f c |R|)
    {k : sphere c |R| → ℂ} (hk : Continuous k) :
    IntervalIntegrable (fun θ : ℝ ↦
      k ⟨circleMap c |R| θ, circleMap_mem_sphere c (abs_nonneg R) θ⟩ • f (circleMap c |R| θ))
      volume 0 (2 * π) :=
  ((circleIntegrable_def _ _ _).mp hf).continuousOn_smul
    (hk.comp ((continuous_circleMap c |R|).subtype_mk _)).continuousOn

/-- The Poisson integral formula for the real part of the Herglotz–Riesz kernel. -/
theorem DiffContOnCl.circleAverage_re_herglotzRieszKernel_smul {c : ℂ}
    (hf : DiffContOnCl ℂ f (ball c R)) (hw : w ∈ ball c R) :
    HasCircleAverageOn (fun z : sphere c |R| ↦
      (herglotzRieszKernel c w
        ⟨z.val, mem_compl_singleton_iff.mpr
          (sub_ne_zero.mp (isUnit_sub_of_mem_sphere_of_mem_ball hw z).ne_zero)⟩).re •
        f z.val) (f w) := by
  have hR : 0 < R := pos_of_mem_ball hw
  let q (z : ℂ) := (R : ℂ) ^ 2 - (starRingEnd ℂ) (w - c) * (z - c)
  let U : Set ℂ := {z | IsUnit (q z)}
  let u : ℂ → ℂ := Function.extend (Subtype.val : U → ℂ)
    (fun z : U ↦ Checked.inv (q z.val) z.2) 0
  have hu (z : ℂ) (hz : IsUnit (q z)) : u z = Checked.inv (q z) hz :=
    Subtype.val_injective.extend_apply _ _ (⟨z, hz⟩ : U)
  have hqd : Differentiable ℂ q := by
    dsimp only [q]
    fun_prop
  have hud (z : ℂ) (hz : IsUnit (q z)) : DifferentiableAt ℂ u z := by
    have hmem : U ∈ 𝓝 z :=
      (hqd.continuous.continuousAt.eventually_ne hz.ne_zero).mono fun _ hy ↦ hy.isUnit
    refine DifferentiableAt.of_restrict (s := U) (x := ⟨z, hz⟩) ?_ hmem
    have hfun : (fun x : U ↦ u x.val) = fun x : U ↦ Checked.inv (q x.val) x.2 :=
      funext fun x ↦ hu x.val x.2
    rw [hfun]
    exact (hqd z).inv hz
  let g (z : ℂ) := ((starRingEnd ℂ) (w - c) * u z) • f z
  have hgd : DiffContOnCl ℂ g (ball c R) := by
    have hcoef : DifferentiableOn ℂ (fun z ↦ (starRingEnd ℂ) (w - c) * u z) (closure (ball c R)) :=
      fun z hz ↦ by
        have hc : DifferentiableAt ℂ (fun _ : ℂ ↦ (starRingEnd ℂ) (w - c)) z := by fun_prop
        exact (hc.mul (hud z (poisson_reflected_denominator hw
          (closure_ball_subset_closedBall hz)))).differentiableWithinAt
    exact hcoef.diffContOnCl.smul hf
  let S := sphere c |R|
  let k (z : S) := Checked.div (z.val - c) (z.val - w)
    (isUnit_sub_of_mem_sphere_of_mem_ball hw z)
  let A (z : S) := k z • f z.val
  let B (z : S) := (z.val - c) • g z.val
  have hAcircle : HasCircleAverageOn A (f w) := by
    have hfAbs : DiffContOnCl ℂ f (ball c |R|) := by simpa only [abs_of_pos hR] using hf
    have hwAbs : w ∈ ball c |R| := by simpa only [abs_of_pos hR] using hw
    exact hfAbs.circleAverage_smul_div hwAbs
  have hBcircle : HasCircleAverageOn B 0 := by
    have hg : HasCircleIntegral g 0 c |R| := by
      rw [abs_of_pos hR]
      exact hgd.circleIntegral_eq_zero hR.le
    unfold HasCircleAverageOn
    rw [smul_zero]
    have h := HasIntervalIntegral.smul hg (-I)
    rw [smul_zero] at h
    refine h.congr_ae (.of_forall fun θ ↦ ?_)
    dsimp only [B]
    rw [deriv_circleMap, ← circleMap_sub_center c |R| θ, smul_smul, mul_comm (-I), mul_assoc,
      mul_neg, I_mul_I, neg_neg, mul_one]
  have hpoint (z : S) :
      (herglotzRieszKernel c w
        ⟨z.val, mem_compl_singleton_iff.mpr
          (sub_ne_zero.mp (isUnit_sub_of_mem_sphere_of_mem_ball hw z).ne_zero)⟩).re •
        f z.val = A z + B z := by
    have hz : z.val ∈ closedBall c R := sphere_subset_closedBall (by
      simpa only [S, abs_of_pos hR] using z.2)
    have hq : IsUnit (q z.val) := poisson_reflected_denominator hw hz
    have hne : z.val - c ≠ w - c := fun he ↦
      (isUnit_sub_of_mem_sphere_of_mem_ball hw z).ne_zero
        (sub_eq_zero.mpr (sub_left_inj.mp he))
    have hznorm : ‖z.val - c‖ = R := by
      simpa only [abs_of_pos hR] using mem_sphere_iff_norm.mp z.2
    have hdiff : z.val - c - (w - c) = z.val - w := by abel
    have halg := coe_re_herglotzRiesz_eq hznorm hne hq
    rw [← Complex.coe_smul]
    simp only [herglotzRieszKernel_def, hdiff] at halg ⊢
    rw [halg, add_smul]
    simp only [A, B, k, g, hu z.val hq, q, div_eq_mul_inv₀, smul_smul]
    congr 1
    rw [mul_assoc, mul_left_comm]
  simp_rw [hpoint]
  have h := HasIntervalIntegral.add hAcircle hBcircle
  rw [smul_zero, add_zero] at h
  exact h

/-- The Poisson integral formula with the Herglotz–Riesz kernel expanded. -/
theorem DiffContOnCl.circleAverage_re_herglotzRieszKernel_smul' {c : ℂ}
    (hf : DiffContOnCl ℂ f (ball c R)) (hw : w ∈ ball c R) :
    HasCircleAverageOn (fun z : sphere c |R| ↦
      (Checked.div (z.val - c + (w - c)) (z.val - w)
        (isUnit_sub_of_mem_sphere_of_mem_ball hw z)).re • f z.val) (f w) := by
  simpa only [herglotzRieszKernel_def] using hf.circleAverage_re_herglotzRieszKernel_smul hw

/-- The Poisson integral formula for complex differentiable functions. -/
theorem DiffContOnCl.circleAverage_poissonKernel_smul {c : ℂ}
    (hf : DiffContOnCl ℂ f (ball c R)) (hw : w ∈ ball c R) :
    HasCircleAverageOn (fun z : sphere c |R| ↦
      poissonKernel c w ⟨z.val, mem_compl_singleton_iff.mpr
          (sub_ne_zero.mp (isUnit_sub_of_mem_sphere_of_mem_ball hw z).ne_zero)⟩ •
        f z.val) (f w) := by
  simpa only [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply] using
    hf.circleAverage_re_herglotzRieszKernel_smul hw

/-- The Poisson integral formula with the Poisson kernel expanded. -/
theorem DiffContOnCl.circleAverage_poissonKernel_smul' {c : ℂ}
    (hf : DiffContOnCl ℂ f (ball c R)) (hw : w ∈ ball c R) :
    HasCircleAverageOn (fun z : sphere c |R| ↦ Checked.div
      (‖z.val - c‖ ^ 2 - ‖w - c‖ ^ 2) (‖z.val - w‖ ^ 2)
      ((norm_ne_zero_iff.mpr (isUnit_sub_of_mem_sphere_of_mem_ball hw z).ne_zero).isUnit.pow 2)
        • f z.val) (f w) := by
  simpa only [poissonKernel_def] using hf.circleAverage_poissonKernel_smul hw

/-- The angular integral for the Herglotz–Riesz average exists in a complete target. -/
theorem circleAverageOnExists_herglotzRieszKernel_smul [CompleteSpace E]
    (hf : CircleIntegrable f 0 |R|) (hw : w ∉ sphere 0 |R|) :
    CircleAverageOnExists (fun z : sphere (0 : ℂ) |R| ↦
      herglotzRieszKernel 0 w ⟨z.val,
        mem_compl_singleton_iff.mpr (ne_of_mem_of_not_mem z.2 hw)⟩ • f z.val) := by
  apply circleAverageOnExists_iff.mpr
  exact (intervalIntegrable_smul_on_sphere hf
    ((continuous_herglotzRieszKernel 0 w).comp
      (continuous_subtype_val.subtype_mk fun z ↦
        mem_compl_singleton_iff.mpr (ne_of_mem_of_not_mem z.2 hw)))).intervalIntegralExists

/-- Taking real parts commutes with the Herglotz–Riesz average of a real-valued function. -/
theorem re_circleAverage_herglotzRieszKernel_smul {g : ℂ → ℝ}
    (hw : w ∉ sphere 0 |R|) {v : ℂ}
    (hv : HasCircleAverageOn (fun z : sphere (0 : ℂ) |R| ↦
      herglotzRieszKernel 0 w ⟨z.val,
        mem_compl_singleton_iff.mpr (ne_of_mem_of_not_mem z.2 hw)⟩ • (g z.val : ℂ)) v) :
    HasCircleAverageOn (fun z : sphere (0 : ℂ) |R| ↦
      (herglotzRieszKernel 0 w ⟨z.val,
        mem_compl_singleton_iff.mpr (ne_of_mem_of_not_mem z.2 hw)⟩).re • g z.val) v.re := by
  have h := HasIntervalIntegral.continuousLinearMap hv Complex.reCLM
  rw [map_smul] at h
  refine h.congr_ae (.of_forall fun θ ↦ ?_)
  simp only [Function.comp_apply, Complex.reCLM_apply, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- The derivative in the pole parameter is the circle average with the squared denominator. -/
theorem hasDerivAt_circleAverage_herglotzRieszKernel_smul (hf : CircleIntegrable f 0 |R|)
    (hw : w ∉ sphere 0 |R|) {V : ((sphere (0 : ℂ) |R|)ᶜ : Set ℂ) → E} {v : E}
    (hV : ∀ᶠ x in 𝓝 (⟨w, hw⟩ : ((sphere (0 : ℂ) |R|)ᶜ : Set ℂ)),
      HasCircleAverageOn (fun z : sphere (0 : ℂ) |R| ↦
        herglotzRieszKernel 0 x.val ⟨z.val,
          mem_compl_singleton_iff.mpr (ne_of_mem_of_not_mem z.2 x.2)⟩ • f z.val) (V x))
    (hv : HasCircleAverageOn (fun z : sphere (0 : ℂ) |R| ↦ Checked.div
      (2 * z.val) ((z.val - w) ^ 2)
      ((sub_ne_zero.mpr (ne_of_mem_of_not_mem z.2 hw)).isUnit.pow 2) • f z.val) v) :
    HasDerivAt V v ⟨w, hw⟩ Subtype.val := by
  have hw' : w ∉ sphere 0 (abs |R|) := by simpa only [abs_abs] using hw
  obtain ⟨d, hd, hdist⟩ := exists_ball_forall_le_norm_circleMap_sub hw'
  let D : Set ℂ := (sphere (0 : ℂ) |R|)ᶜ
  let x₀ : D := ⟨w, hw⟩
  let z := circleMap 0 |R|
  let u (x : D) (θ : ℝ) : IsUnit (z θ - x.val) :=
    (sub_ne_zero.mpr (ne_of_mem_of_not_mem (circleMap_mem_sphere 0 (abs_nonneg R) θ) x.2)).isUnit
  let F (x : D) (θ : ℝ) := (2 * z θ) • Checked.inv (z θ - x.val) (u x θ) • f (z θ) - f (z θ)
  let F' (x : D) (θ : ℝ) := Checked.div (2 * z θ) ((z θ - x.val) ^ 2)
    ((u x θ).pow 2) • f (z θ)
  let M := Checked.div (2 * |R|) (d ^ 2) (pow_pos hd 2).ne'.isUnit
  have hfi : IntervalIntegrable (fun θ ↦ f (z θ)) volume 0 (2 * π) := hf
  have hV' : ∀ᶠ x in 𝓝 x₀, HasIntervalIntegral (F x) ((2 * π) • V x) volume 0 (2 * π) := by
    refine hV.mono fun x hx ↦ HasIntervalIntegral.congr_ae hx (.of_forall fun θ ↦ ?_)
    have he : herglotzRieszKernel 0 x.val
        ⟨z θ, mem_compl_singleton_iff.mpr (sub_ne_zero.mp (u x θ).ne_zero)⟩ =
        Checked.div (2 * z θ) (z θ - x.val) (u x θ) - 1 := by
      simp only [herglotzRieszKernel_def, sub_zero]
      field_simp [u x θ]
      ring
    dsimp only
    change herglotzRieszKernel 0 x.val ⟨z θ, _⟩ • f (z θ) = _
    rw [he, sub_smul, one_smul, div_eq_mul_inv₀, mul_smul]
  have hD : IsOpen D := isClosed_sphere.isOpen_compl
  have hder : HasDerivAt (fun x ↦ (2 * π) • V x) ((2 * π) • v) x₀ Subtype.val := by
    refine intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := F') (bound := fun θ ↦ M * ‖f (z θ)‖)
      (continuous_subtype_val.continuousAt.preimage_mem_nhds (ball_mem_nhds w hd))
      hV' hv ?_ (hfi.norm.const_mul M) ?_ hD.isOpenEmbedding_subtypeVal
    · filter_upwards with θ _ x hx
      have hle : d ≤ ‖z θ - x.val‖ := hdist x.val hx θ
      have hz : ‖z θ‖ = |R| := by simp [z]
      simp only [F', M, norm_smul, norm_div, norm_pow, norm_mul, Complex.norm_ofNat, hz]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hd.le hle 2)) (norm_nonneg _)
    · filter_upwards with θ _ x _
      let q (y : D) : {a : ℂ | IsUnit (z θ - a)} := ⟨y.val, u y θ⟩
      have hq : Continuous q := continuous_subtype_val.subtype_mk _
      have hp : HasFDerivAt (fun y : D ↦ Checked.inv (z θ - y.val) (u y θ))
          (ContinuousLinearMap.toSpanSingleton ℂ (Checked.inv (z θ - x.val) (u x θ) ^ 2))
          x Subtype.val := by
        have he := ((hasDerivAt_id x.val).const_sub (z θ)).inv (u x θ)
        simpa only [HasFDerivAt, q, Function.comp_def, neg_neg, one_mul] using!
          he.hasFDerivAt.comp_tendsto q
            (hq.continuousAt.tendsto.prodMap (tendsto_pure_pure ..))
      let A : ℂ →L[ℂ] E := (2 * z θ) • ContinuousLinearMap.toSpanSingleton ℂ (f (z θ))
      have hA := A.hasFDerivAt.comp x hp continuous_subtype_val.continuousAt Topology.IsEmbedding.id
      convert (hA.sub_const (f (z θ))).hasDerivAt using 1
      · rfl
      · simp only [F', A, ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.toSpanSingleton_apply, one_smul, div_eq_mul_inv₀, inv_pow₀, mul_smul]
  convert! (hder.hasFDerivAt.const_smul ((2 * π : ℝ)⁻¹)).hasDerivAt using 1
  · funext x
    rw [Pi.smul_apply, inv_smul_smul₀]
  · rw [smul_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul, inv_smul_smul₀]

/-- In a complete target the derivative kernel has a value at every off-circle point. -/
theorem circleAverageOnExists_herglotzRieszKernel_deriv_smul [CompleteSpace E]
    (hf : CircleIntegrable f 0 |R|) (hw : w ∉ sphere 0 |R|) :
    CircleAverageOnExists (fun z : sphere (0 : ℂ) |R| ↦ Checked.div (2 * z.val) ((z.val - w) ^ 2)
      ((sub_ne_zero.mpr (ne_of_mem_of_not_mem z.2 hw)).isUnit.pow 2) • f z.val) := by
  apply circleAverageOnExists_iff.mpr
  let k (z : sphere (0 : ℂ) |R|) := Checked.div (2 * z.val) ((z.val - w) ^ 2)
    ((sub_ne_zero.mpr (ne_of_mem_of_not_mem z.2 hw)).isUnit.pow 2)
  have hk : Continuous k := (continuous_const.mul continuous_subtype_val).div₀
    ((continuous_subtype_val.sub continuous_const).pow 2)
  exact (intervalIntegrable_smul_on_sphere hf hk).intervalIntegralExists

/-- The Herglotz–Riesz average is differentiable off the integration circle. -/
theorem differentiableOn_circleAverage_herglotzRieszKernel_smul (hf : CircleIntegrable f 0 |R|)
    {V : ((sphere (0 : ℂ) |R|)ᶜ : Set ℂ) → E}
    (hV : ∀ x, HasCircleAverageOn (fun z : sphere (0 : ℂ) |R| ↦
      herglotzRieszKernel 0 x.val ⟨z.val,
        mem_compl_singleton_iff.mpr (ne_of_mem_of_not_mem z.2 x.2)⟩ • f z.val) (V x))
    (hv : ∀ x : ((sphere (0 : ℂ) |R|)ᶜ : Set ℂ),
      CircleAverageOnExists (fun z : sphere (0 : ℂ) |R| ↦
        Checked.div (2 * z.val) ((z.val - x.val) ^ 2)
        ((sub_ne_zero.mpr (ne_of_mem_of_not_mem z.2 x.2)).isUnit.pow 2) • f z.val)) :
    DifferentiableOn ℂ V univ Subtype.val :=
  fun x _ ↦ (hasDerivAt_circleAverage_herglotzRieszKernel_smul hf x.2
    (.of_forall hV) (hv x).choose_spec).hasFDerivAt.hasFDerivWithinAt.differentiableWithinAt

/-- The Herglotz–Riesz average is analytic off the integration circle. -/
theorem analyticOnNhd_circleAverage_herglotzRieszKernel_smul [CompleteSpace E]
    (hf : CircleIntegrable f 0 |R|) :
    AnalyticOnNhd ℂ
      (fun x : ((sphere (0 : ℂ) |R|)ᶜ : Set ℂ) ↦
        Real.circleAverageOn (fun z : sphere (0 : ℂ) |R| ↦
          herglotzRieszKernel 0 x.val ⟨z.val,
            mem_compl_singleton_iff.mpr (ne_of_mem_of_not_mem z.2 x.2)⟩ • f z.val)
          (circleAverageOnExists_herglotzRieszKernel_smul hf x.2))
      univ Subtype.val := by
  let D : Set ℂ := (sphere (0 : ℂ) |R|)ᶜ
  let g (x : D) := Real.circleAverageOn (fun z : sphere (0 : ℂ) |R| ↦
    herglotzRieszKernel 0 x.val ⟨z.val,
      mem_compl_singleton_iff.mpr (ne_of_mem_of_not_mem z.2 x.2)⟩ • f z.val)
    (circleAverageOnExists_herglotzRieszKernel_smul hf x.2)
  let G : ℂ → E := Function.extend (Subtype.val : D → ℂ) g 0
  have heq : (fun x : D ↦ G x.val) = g :=
    funext fun x ↦ Subtype.val_injective.extend_apply _ _ x
  have hOpen : IsOpen D := isClosed_sphere.isOpen_compl
  have hG : DifferentiableOn ℂ G D := by
    intro x hx
    have h := (hasDerivAt_circleAverage_herglotzRieszKernel_smul (V := g) hf hx
      (.of_forall fun y ↦
        (circleAverageOnExists_herglotzRieszKernel_smul hf y.2).hasCircleAverageOn)
      (circleAverageOnExists_herglotzRieszKernel_deriv_smul hf hx).choose_spec).differentiableAt
    simpa only [heq, id_eq] using
      (DifferentiableAt.of_restrict (s := D) (x := (⟨x, hx⟩ : D)) (by rw [heq]; exact h)
        (hOpen.mem_nhds hx)).differentiableWithinAt
  intro x _
  change AnalyticAt ℂ g x Subtype.val
  rw [← heq]
  exact (hG.analyticAt (hOpen.mem_nhds x.2)).comp_domain (g := Subtype.val) (x := x)


end
