/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.LSeries.AbstractFuncEq

/-!
# A Mellin transform with a discrete evaluation domain

The finitely supported complex sequences inherit the ℓ² norm. The positive pieces of the
kernel accumulate at one. Each is paired with its double, with amplitude −1/2. At precisely
the exponents where these pairs cancel, the integral has finite support.
-/

noncomputable section

open MeasureTheory Set Filter Asymptotics
open scoped lp Topology Real

namespace MellinLattice

abbrev H := ℓ²(ℕ, ℂ)

def c00 : Submodule ℂ H where
  carrier := {x | Memℓp (⇑x) 0}
  zero_mem' := zero_memℓp
  add_mem' := fun hx hy ↦ Memℓp.add hx hy
  smul_mem' := fun c _ hx ↦ Memℓp.const_smul hx c

def e (n : ℕ) : c00 :=
  ⟨lp.single 2 n (1 : ℂ), lp.memℓp (lp.single (E := fun _ : ℕ ↦ ℂ) 0 n 1)⟩

lemma norm_e (n : ℕ) : ‖e n‖ = 1 := by
  change ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 n 1‖ = 1
  rw [lp.norm_single (by norm_num), norm_one]

def coord (n : ℕ) : H →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 n

lemma coord_e (i n : ℕ) : coord n (e i).val = if n = i then 1 else 0 := by
  change lp.single (E := fun _ : ℕ ↦ ℂ) 2 i 1 n = _
  by_cases h : n = i
  · subst n
    rw [lp.single_apply_self, ite_eq_left rfl]
  · rw [lp.single_apply_ne _ _ _ h, ite_eq_right h]

def a (n : ℕ) : ℝ := 1 + (1 / 2 : ℝ) ^ (n + 2)

/-- The interval indexed here by `n` carries coordinate `n + 1`. -/
def piece (n : ℕ) := Ico (a (n + 1)) (a n)

lemma a_anti : StrictAnti a := by
  apply strictAnti_nat_of_succ_lt
  intro n
  unfold a
  rw [show n + 1 + 2 = n + 2 + 1 by omega, pow_succ]
  have h : 0 < (1 / 2 : ℝ) ^ (n + 2) := by positivity
  linarith

lemma a_gt (n : ℕ) : 1 < a n := by
  unfold a
  exact lt_add_of_pos_right _ (by positivity)

lemma a_le (n : ℕ) : a n ≤ 5 / 4 := by
  apply (a_anti.antitone (Nat.zero_le n)).trans
  norm_num [a]

lemma piece_subset {x : ℝ} {n : ℕ} (hx : x ∈ piece n) : x ∈ Ioo (1 : ℝ) (5 / 4) :=
  ⟨(a_gt _).trans_le hx.1, hx.2.trans_le (a_le n)⟩

lemma piece_unique {x : ℝ} {i j : ℕ} (hi : x ∈ piece i) (hj : x ∈ piece j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (not_lt_of_ge ((a_anti.antitone h).trans hi.1) hj.2)
  · exact h
  · exact False.elim (not_lt_of_ge ((a_anti.antitone h).trans hj.1) hi.2)

open scoped Classical in
def tail (x : ℝ) : c00 :=
  if h : ∃ n, x ∈ piece n then e (h.choose + 1) else 0

lemma tail_on {x : ℝ} {n : ℕ} (h : x ∈ piece n) : tail x = e (n + 1) := by
  have hx : ∃ i, x ∈ piece i := ⟨n, h⟩
  rw [tail, dite_eq_left hx, piece_unique hx.choose_spec h]

lemma tail_off {x : ℝ} (h : ¬ ∃ n, x ∈ piece n) : tail x = 0 := by
  rw [tail, dite_eq_right h]

lemma tail_zero {x : ℝ} (h : x ∉ Ioo (1 : ℝ) (5 / 4)) : tail x = 0 :=
  tail_off fun ⟨_, hx⟩ ↦ h (piece_subset hx)

lemma tail_norm (x : ℝ) : ‖tail x‖ ≤ 1 := by
  by_cases h : ∃ n, x ∈ piece n
  · rw [tail_on h.choose_spec, norm_e]
  · rw [tail_off h, norm_zero]
    exact zero_le_one

lemma tail_measurable : StronglyMeasurable tail := by
  let f (i : ℕ) := (piece i).indicator fun _ ↦ e (i + 1)
  let u (N : ℕ) (x : ℝ) := ∑ i ∈ Finset.range N, f i x
  apply stronglyMeasurable_of_tendsto atTop (f := u)
  · intro N
    induction N with
    | zero => simpa only [u, Finset.range_zero, Finset.sum_empty] using
        (stronglyMeasurable_const (b := (0 : c00)) (α := ℝ))
    | succ N ih =>
      simp only [u, Finset.sum_range_succ]
      exact ih.add (stronglyMeasurable_const.indicator measurableSet_Ico)
  · rw [tendsto_pi_nhds]
    intro x
    apply tendsto_const_nhds.congr'
    by_cases h : ∃ n, x ∈ piece n
    · obtain ⟨n, hn⟩ := h
      filter_upwards [eventually_gt_atTop n] with N hN
      change tail x = ∑ i ∈ Finset.range N, f i x
      rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hN), tail_on hn]
      · exact (indicator_of_mem hn (fun _ ↦ e (n + 1))).symm
      · intro i _ hi
        exact indicator_of_notMem (fun h ↦ hi (piece_unique h hn)) _
    · refine Eventually.of_forall fun N ↦ ?_
      change tail x = ∑ i ∈ Finset.range N, f i x
      rw [tail_off h]
      exact (Finset.sum_eq_zero fun i _ ↦ indicator_of_notMem (fun hi ↦ h ⟨i, hi⟩) _).symm

def headTerm := (Icc (3 : ℝ) 4).indicator fun _ ↦ (1 : ℂ)

def kernel (x : ℝ) : c00 :=
  headTerm x • e 0 + tail x - (1 / 2 : ℂ) • tail ((1 / 2) * x)

def f : Ioi (0 : ℝ) → c00 := fun t ↦ kernel t.val

lemma head_measurable : StronglyMeasurable headTerm :=
  stronglyMeasurable_const.indicator measurableSet_Icc

lemma kernel_measurable : StronglyMeasurable kernel :=
  ((head_measurable.smul stronglyMeasurable_const).add tail_measurable).sub
    ((stronglyMeasurable_const (b := (1 / 2 : ℂ))).smul
      (tail_measurable.comp_measurable (show Measurable (fun x : ℝ ↦ 1 / 2 * x) by fun_prop)))

lemma f_measurable : StronglyMeasurable f :=
  kernel_measurable.comp_measurable measurable_subtype_coe

lemma kernel_on {n : ℕ} {x : ℝ} (hx : x ∈ piece n) : kernel x = e (n + 1) := by
  obtain ⟨h₁, h₂⟩ := piece_subset hx
  have h₃ : x ∉ Icc (3 : ℝ) 4 := fun h ↦ by linarith [h.1]
  have h₄ : 1 / 2 * x ∉ Ioo (1 : ℝ) (5 / 4) := fun h ↦ by linarith [h.1]
  rw [kernel, tail_zero h₄, tail_on hx]
  simp [headTerm, h₃]

lemma kernel_double {n : ℕ} {x : ℝ} (hx : x ∈ piece n) :
    kernel (2 * x) = -(1 / 2 : ℂ) • e (n + 1) := by
  obtain ⟨h₁, h₂⟩ := piece_subset hx
  have h₃ : 2 * x ∉ Icc (3 : ℝ) 4 := fun h ↦ by linarith [h.1]
  have h₄ : 2 * x ∉ Ioo (1 : ℝ) (5 / 4) := fun h ↦ by linarith [h.2]
  simp [kernel, headTerm, h₃, tail_zero h₄, ← mul_assoc, tail_on hx]
  exact (neg_smul _ _).symm

lemma kernel_head {x : ℝ} (hx : x ∈ Icc (3 : ℝ) 4) : kernel x = e 0 := by
  have h₁ : x ∉ Ioo (1 : ℝ) (5 / 4) := fun h ↦ by linarith [h.2, hx.1]
  have h₂ : 1 / 2 * x ∉ Ioo (1 : ℝ) (5 / 4) := fun h ↦ by linarith [h.2, hx.1]
  rw [kernel, tail_zero h₁, tail_zero h₂]
  simp [headTerm, hx]

lemma kernel_zero {x : ℝ} (hx : x ∉ Icc (1 : ℝ) 4) : kernel x = 0 := by
  have h₁ : x ∉ Icc (3 : ℝ) 4 := fun h ↦ hx ⟨by linarith [h.1], h.2⟩
  have h₂ : x ∉ Ioo (1 : ℝ) (5 / 4) := fun h ↦ hx ⟨h.1.le, by linarith [h.2]⟩
  have h₃ : 1 / 2 * x ∉ Ioo (1 : ℝ) (5 / 4) :=
    fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [kernel, tail_zero h₂, tail_zero h₃]
  simp [headTerm, h₁]

lemma kernel_norm (x : ℝ) : ‖kernel x‖ ≤ 3 := by
  have h : ‖headTerm x‖ ≤ 1 := by
    by_cases hx : x ∈ Icc (3 : ℝ) 4 <;> simp [headTerm, hx]
  have hr : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  unfold kernel
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add_left (norm_add_le _ _) _).trans ?_
  rw [norm_smul, norm_smul, norm_e, hr]
  linarith [tail_norm x, tail_norm ((1 / 2) * x)]

lemma compact_integrable {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} {C lo hi : ℝ}
    (hm : StronglyMeasurable g) (hb : ∀ x, ‖g x‖ ≤ C)
    (hz : ∀ x, x ∉ Icc lo hi → g x = 0) : Integrable g := by
  have hi' : Integrable ((Icc lo hi).indicator fun _ ↦ C) :=
    (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  refine hi'.mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ Icc lo hi
  · simpa only [indicator_of_mem hx] using hb x
  · simp [hx, hz x hx]

lemma kernel_integrable : Integrable kernel :=
  compact_integrable (lo := 1) (hi := 4) kernel_measurable kernel_norm (fun _ ↦ kernel_zero)

lemma tail_support (x : ℝ) (hx : x ∉ Icc (1 : ℝ) 4) : tail x = 0 :=
  tail_zero fun h ↦ hx ⟨h.1.le, by linarith [h.2]⟩

lemma tail_integrable : Integrable tail :=
  compact_integrable tail_measurable tail_norm tail_support

lemma head_integrable : Integrable headTerm :=
  (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc

section Compact

variable {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}

lemma top_decay (hz : ∀ x, x ∉ Icc (1 : ℝ) 4 → g x = 0) (b : ℝ) :
    g =O[atTop] (· ^ (-b)) := by
  apply IsBigO.of_bound'
  filter_upwards [eventually_gt_atTop (4 : ℝ)] with x hx
  rw [hz x (fun h ↦ hx.not_ge h.2), norm_zero]
  exact norm_nonneg _

lemma bottom_decay (hz : ∀ x, x ∉ Icc (1 : ℝ) 4 → g x = 0) (b : ℝ) :
    g =O[𝓝[>] 0] (· ^ (-b)) := by
  apply IsBigO.of_bound'
  have he : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 := (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  filter_upwards [he] with x hx
  rw [hz x (fun h ↦ hx.not_ge h.1), norm_zero]
  exact norm_nonneg _

variable [NormedSpace ℂ E]

lemma convergent (hg : Integrable g) (hz : ∀ x, x ∉ Icc (1 : ℝ) 4 → g x = 0) (s : ℂ) :
    MellinConvergent (fun t : Ioi (0 : ℝ) ↦ g t.val) s :=
  mellinConvergent_of_isBigO_rpow (hg.locallyIntegrable.locallyIntegrableOn _)
    (top_decay hz (s.re + 1)) (by linarith) (bottom_decay hz (s.re - 1)) (by linarith)

lemma differentiable [CompleteSpace E] (hg : Integrable g)
    (hz : ∀ x, x ∉ Icc (1 : ℝ) 4 → g x = 0) {U : ℂ → E}
    (h : ∀ s, HasMellin (fun t : Ioi (0 : ℝ) ↦ g t.val) s (U s)) (s : ℂ) :
    DifferentiableAt ℂ U s :=
  mellin_differentiableAt_of_isBigO_rpow (hg.locallyIntegrable.locallyIntegrableOn _)
    (top_decay hz (s.re + 1)) (by linarith) (bottom_decay hz (s.re - 1)) (by linarith)
    (Eventually.of_forall h)

end Compact

lemma f_convergent (s : ℂ) : MellinConvergent f s :=
  convergent kernel_integrable (fun _ ↦ kernel_zero) s

/-- The contribution of the interval [3,4]. -/
def first (s : ℂ) : ℂ :=
  mellin (fun t : Ioi (0 : ℝ) ↦ headTerm t.val) s
    (convergent head_integrable (fun x hx ↦ indicator_of_notMem
      (fun h ↦ hx ⟨by linarith [h.1], h.2⟩) _) s).mellinExists

lemma has_first (s : ℂ) :
    HasMellin (fun t : Ioi (0 : ℝ) ↦ headTerm t.val) s (first s) :=
  MellinExists.hasMellin _

def factor (s : ℂ) := 1 - (2 : ℂ) ^ (s - 1)

lemma scale_eq (s : ℂ) :
    (1 / 2 : ℂ) * (↑(1 / 2 : ℝ) : ℂ) ^ (-s) = (2 : ℂ) ^ (s - 1) := by
  have he : (↑(1 / 2 : ℝ) : ℂ) ^ (-s) = (2 : ℂ) ^ s := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by norm_num)),
      ← Complex.ofReal_log (by norm_num), one_div₀, Real.log_inv, Complex.ofReal_neg,
      neg_mul_neg, Complex.ofReal_log (by norm_num), Complex.ofReal_ofNat,
      Complex.cpow_def_of_ne_zero two_ne_zero]
  have hp := Complex.cpow_add (x := 2) (s - 1) 1 two_ne_zero
  rw [sub_add_cancel, Complex.cpow_one] at hp
  rw [he, hp]
  ring

section Image

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
  (T : c00 →L[ℂ] Y)

omit [CompleteSpace Y] in
lemma image_tail_zero (x : ℝ) (hx : x ∉ Icc (1 : ℝ) 4) : (T ∘ tail) x = 0 := by
  simp [tail_support x hx]

def tailValue (s : ℂ) : Y :=
  mellin (fun t : Ioi (0 : ℝ) ↦ T (tail t.val)) s
    (convergent (T.integrable_comp tail_integrable) (image_tail_zero T) s).mellinExists

lemma has_tailValue (s : ℂ) :
    HasMellin (fun t : Ioi (0 : ℝ) ↦ T (tail t.val)) s (tailValue T s) :=
  MellinExists.hasMellin _

lemma tailValue_diff (s : ℂ) : DifferentiableAt ℂ (tailValue T) s :=
  differentiable (T.integrable_comp tail_integrable) (image_tail_zero T) (has_tailValue T) s

/-- Change of variables on the paired intervals. -/
lemma has_image (s : ℂ) :
    HasMellin (fun t ↦ T (f t)) s (first s • T (e 0) + factor s • tailValue T s) := by
  have ht := ((has_tailValue T s).comp_mul_left (show 0 < (1 / 2 : ℝ) by norm_num)
    ).const_smul (1 / 2 : ℂ)
  rw [← mul_smul, scale_eq] at ht
  have h := (((has_first s).smul_const (T (e 0))).add (has_tailValue T s)).sub ht
  rw [factor, sub_smul, one_smul, ← add_sub_assoc]
  refine h.congr (.of_forall fun t ↦ ?_)
  simp only [f, kernel, map_sub, map_add, map_smul]

lemma has_image_of_factor_eq_zero {s : ℂ} (hs : factor s = 0) :
    HasMellin (fun t ↦ T (f t)) s (T (first s • e 0)) := by
  simpa only [hs, zero_smul, add_zero, map_smul] using has_image T s

end Image

def ambient (s : ℂ) : H := first s • (e 0).val + factor s • tailValue c00.subtypeL s

lemma has_ambient (s : ℂ) : HasMellin (fun t ↦ (f t).val) s (ambient s) :=
  has_image c00.subtypeL s

lemma ambient_diff (s : ℂ) : DifferentiableAt ℂ ambient s :=
  differentiable (c00.subtypeL.integrable_comp kernel_integrable)
    (fun x hx ↦ by rw [kernel_zero hx, map_zero]) has_ambient s

lemma has_value {s : ℂ} (hs : factor s = 0) : HasMellin f s (first s • e 0) := by
  apply (f_convergent s).hasMellin_iff_completion.mpr
  exact has_image_of_factor_eq_zero (Y := UniformSpace.Completion c00)
    UniformSpace.Completion.toComplL hs

def evalCoord (n : ℕ) : c00 →L[ℂ] ℂ := (coord n).comp c00.subtypeL

lemma map_mellin {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace ℂ X] [NormedSpace ℂ Y] {g : Ioi (0 : ℝ) → X} {s : ℂ} {v : X}
    (T : X →L[ℂ] Y) (h : HasMellin g s v) : HasMellin (fun t ↦ T (g t)) s (T v) := by
  unfold HasMellin at *
  refine (h.continuousSemilinearMap T).congr (ae_of_all _ fun t ↦ ?_)
  simp only [map_smul]

lemma eval_tail (n : ℕ) (x : ℝ) :
    evalCoord (n + 1) (tail x) = (piece n).indicator (fun _ ↦ (1 : ℂ)) x := by
  by_cases hn : x ∈ piece n
  · rw [tail_on hn, indicator_of_mem hn]
    exact (coord_e (n + 1) (n + 1)).trans (ite_eq_left rfl)
  rw [indicator_of_notMem hn]
  by_cases hx : ∃ i, x ∈ piece i
  · obtain ⟨i, hi⟩ := hx
    have h : n ≠ i := fun e ↦ hn (e.symm ▸ hi)
    rw [tail_on hi]
    exact (coord_e (i + 1) (n + 1)).trans (ite_eq_right (by omega))
  rw [tail_off hx, map_zero]

lemma eval_zero_tail (x : ℝ) : evalCoord 0 (tail x) = 0 := by
  by_cases hx : ∃ i, x ∈ piece i
  · obtain ⟨i, hi⟩ := hx
    rw [tail_on hi]
    exact (coord_e (i + 1) 0).trans (ite_eq_right (by omega))
  rw [tail_off hx, map_zero]

/-- The integral of the scalar weight on the undilated interval. -/
def J (n : ℕ) (s : ℂ) : ℂ := coord (n + 1) (tailValue c00.subtypeL s)

lemma has_J (n : ℕ) (s : ℂ) :
    HasBochnerIntegral (fun x : ℝ ↦ (x : ℂ) ^ (s - 1)) (J n s) (volume.restrict (piece n)) := by
  have h : HasMellin (fun t : Ioi (0 : ℝ) ↦ (piece n).indicator (fun _ ↦ (1 : ℂ)) t.val)
      s (J n s) :=
    (map_mellin (coord (n + 1)) (has_tailValue c00.subtypeL s)).congr
      (.of_forall fun t ↦ eval_tail n t.val)
  rw [hasMellin_iff_hasBochnerIntegral
    (F := (piece n).indicator (fun _ ↦ (1 : ℂ)))] at h
  have he : (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • (piece n).indicator (fun _ ↦ (1 : ℂ)) x) =
      (piece n).indicator (fun x : ℝ ↦ (x : ℂ) ^ (s - 1)) := by
    funext x
    by_cases hx : x ∈ piece n <;> simp [hx]
  have hsub : piece n ⊆ Ioi (0 : ℝ) :=
    fun _ hx ↦ zero_lt_one.trans (piece_subset hx).1
  rwa [he, hasBochnerIntegral_indicator_iff (show MeasurableSet (piece n) from measurableSet_Ico),
    Measure.restrict_restrict_of_subset hsub] at h

lemma ambient_coord (n : ℕ) (s : ℂ) :
    coord (n + 1) (ambient s) = factor s * J n s := by
  simp [ambient, J, map_smul, coord_e]

lemma ambient_zero_coord (s : ℂ) : coord 0 (ambient s) = first s := by
  have h : HasMellin (fun _ ↦ (0 : ℂ)) s (coord 0 (tailValue c00.subtypeL s)) :=
    (map_mellin (coord 0) (has_tailValue c00.subtypeL s)).congr
      (.of_forall fun t ↦ eval_zero_tail t.val)
  have hz : HasMellin (fun _ ↦ (0 : ℂ)) s 0 := by
    simp only [HasMellin, smul_zero]
    exact HasBochnerIntegral.zero
  simp [ambient, map_smul, coord_e, h.unique hz]

lemma a_tendsto : Tendsto a atTop (𝓝 1) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)).comp
      (tendsto_add_atTop_nat 2)
  unfold a
  simpa only [Function.comp_def, add_zero] using! h.const_add 1

/-- All sufficiently small pieces are in a neighborhood of one on which the real
part of the Mellin weight is strictly positive. -/
lemma eventually_J_ne_zero (s : ℂ) : ∀ᶠ n in atTop, J n s ≠ 0 := by
  let w := fun x : ℝ ↦ ((x : ℂ) ^ (s - 1)).re
  have hc : ContinuousAt w 1 := by
    unfold w
    exact Complex.continuous_re.continuousAt.comp
      (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const (by simp))
  have hw : ∀ᶠ x in 𝓝 (1 : ℝ), 0 < w x :=
    hc.eventually (lt_mem_nhds (by simp [w]))
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hw
  filter_upwards [a_tendsto.eventually (gt_mem_nhds (lt_add_of_pos_right 1 hε))] with n hn
  have hp (x : ℝ) (hx : x ∈ piece n) : 0 < w x := by
    apply hb
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr (piece_subset hx).1)]
    exact sub_lt_iff_lt_add'.mpr (hx.2.trans hn)
  have hR : HasBochnerIntegral w (J n s).re (volume.restrict (piece n)) :=
    (has_J n s).continuousLinearMap Complex.reCLM
  have hs : piece n ⊆ Function.support w := fun x hx ↦ (hp x hx).ne'
  have hr : 0 < (J n s).re := by
    rw [← hR.integral_eq]
    apply (integral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ico (fun x hx ↦ (hp x hx).le)) hR.integrable).mpr
    unfold piece at hs
    rw [Measure.restrict_apply' measurableSet_Ico, inter_eq_self_of_subset_right hs,
      Real.volume_Ico, ENNReal.ofReal_pos]
    exact sub_pos.mpr (a_anti n.lt_succ_self)
  exact fun h ↦ by simp [h] at hr

lemma log_two_ne : ((Real.log 2 : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.log_pos one_lt_two).ne'

/-- The vertical arithmetic progression 1 + 2πiℤ/log 2. -/
def lattice : Set ℂ :=
  {s | ∃ k : ℤ, s = 1 + Checked.div (k * (2 * (π : ℂ) * Complex.I))
    (Real.log 2 : ℂ) log_two_ne.isUnit}

lemma log_cast : Complex.log 2 = (Real.log 2 : ℂ) := by
  rw [Complex.ofReal_log (by norm_num), Complex.ofReal_ofNat]

lemma factor_zero (s : ℂ) : factor s = 0 ↔ s ∈ lattice := by
  rw [factor, sub_eq_zero, eq_comm, Complex.cpow_def_of_ne_zero two_ne_zero,
    Complex.exp_eq_one_iff, log_cast]
  apply exists_congr
  intro k
  rw [mul_comm, ← eq_div_iff_mul_eq (hc := log_two_ne.isUnit)]
  exact sub_eq_iff_eq_add'.trans Iff.rfl

lemma lattice_re {s : ℂ} (hs : s ∈ lattice) : s.re = 1 := by
  have h := (factor_zero s).mpr hs
  rw [factor, sub_eq_zero, eq_comm, Complex.cpow_def_of_ne_zero two_ne_zero,
    Complex.exp_eq_one_iff, log_cast] at h
  obtain ⟨k, hk⟩ := h
  have hR := congrArg Complex.re hk
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at hR
  simp at hR
  exact sub_eq_zero.mp (hR.resolve_left (by norm_num))

lemma lattice_one : (1 : ℂ) ∈ lattice := (factor_zero _).mp (by simp [factor])

lemma infinite_support {x : H} (h : ∀ᶠ n : ℕ in atTop, coord (n + 1) x ≠ 0) :
    (Function.support ⇑x).Infinite := by
  intro hs
  obtain ⟨N, hN⟩ := hs.bddAbove
  obtain ⟨n, hn, hv⟩ := ((eventually_ge_atTop N).and h).exists
  exact (not_le_of_gt (hn.trans_lt n.lt_succ_self)) (hN (show n + 1 ∈ Function.support ⇑x from hv))

lemma infinite_support_of_notMem {s : ℂ} (hs : s ∉ lattice) :
    (Function.support ⇑(ambient s)).Infinite := by
  apply infinite_support
  filter_upwards [eventually_J_ne_zero s] with n hn
  rw [ambient_coord]
  exact mul_ne_zero (mt (factor_zero s).mp hs) hn

theorem mellinExists_iff (s : ℂ) : MellinExists f s ↔ s ∈ lattice := by
  constructor
  · rintro ⟨v, hv⟩
    by_contra hs
    have he : v.val = ambient s := (map_mellin c00.subtypeL hv).unique (has_ambient s)
    have hinf := infinite_support_of_notMem hs
    rw [← he] at hinf
    exact hinf (memℓp_zero_iff.mp v.property)
  · exact fun hs ↦ (has_value ((factor_zero s).mpr hs)).mellinExists

example : ¬CompleteSpace c00 := by
  intro h
  have he := lattice_re ((mellinExists_iff 2).mp (f_convergent 2).mellinExists)
  norm_num at he

theorem mellin_value {s : ℂ} (hs : s ∈ lattice) :
    mellin f s ((mellinExists_iff s).mpr hs) = first s • e 0 :=
  (has_value ((factor_zero s).mpr hs)).mellin_eq

lemma has_first_integral (s : ℂ) :
    HasBochnerIntegral (fun x : ℝ ↦ (x : ℂ) ^ (s - 1)) (first s)
      (volume.restrict (Icc (3 : ℝ) 4)) := by
  have h := (hasMellin_iff_hasBochnerIntegral (F := headTerm)).mp (has_first s)
  have he : (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • headTerm x) =
      (Icc (3 : ℝ) 4).indicator (fun x : ℝ ↦ (x : ℂ) ^ (s - 1)) := by
    funext x
    by_cases hx : x ∈ Icc (3 : ℝ) 4 <;> simp [headTerm, hx]
  have hsub : Icc (3 : ℝ) 4 ⊆ Ioi (0 : ℝ) := fun _ hx ↦ lt_of_lt_of_le (by norm_num) hx.1
  rwa [he, hasBochnerIntegral_indicator_iff measurableSet_Icc,
    Measure.restrict_restrict_of_subset hsub] at h

lemma lattice_ne_zero {s : ℂ} (hs : s ∈ lattice) : s ≠ 0 := by
  intro h
  have he := lattice_re hs
  simp [h] at he

lemma first_formula {s : ℂ} (hs : s ∈ lattice) :
    first s = Checked.div ((4 : ℂ) ^ s - (3 : ℂ) ^ s) s (lattice_ne_zero hs).isUnit := by
  have hr : -1 < (s - 1).re := by rw [Complex.sub_re, lattice_re hs]; norm_num
  have h := (intervalIntegral_eq_iff_hasIntervalIntegral _).mp
    (integral_cpow (a := 3) (b := 4) (r := s - 1) (.inl hr))
  rw [hasIntervalIntegral_iff_of_le (by norm_num : (3 : ℝ) ≤ 4), restrict_Ioc_eq_restrict_Icc] at h
  simpa only [Complex.ofReal_ofNat, sub_add_cancel] using (has_first_integral s).unique h

lemma first_nonzero {s : ℂ} (hs : s ∈ lattice) : first s ≠ 0 := by
  have hn (x : ℝ) (hx : 0 < x) : ‖(x : ℂ) ^ s‖ = x := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, lattice_re hs, Real.rpow_one]
  have h₃ : ‖(3 : ℂ) ^ s‖ = 3 := by simpa only [Complex.ofReal_ofNat] using hn 3 (by norm_num)
  have h₄ : ‖(4 : ℂ) ^ s‖ = 4 := by simpa only [Complex.ofReal_ofNat] using hn 4 (by norm_num)
  rw [first_formula hs]
  apply div_ne_zero
  apply sub_ne_zero.mpr
  intro e
  rw [e, h₃] at h₄
  norm_num at h₄

lemma first_one : first 1 = 1 := by
  rw [first_formula lattice_one]
  norm_num

theorem mellin_one : mellin f 1 ((mellinExists_iff 1).mpr lattice_one) = e 0 := by
  rw [mellin_value lattice_one, first_one, one_smul]

theorem mellin_first_nonzero {s : ℂ} (hs : s ∈ lattice) :
    evalCoord 0 (mellin f s ((mellinExists_iff s).mpr hs)) ≠ 0 := by
  rw [mellin_value hs, map_smul]
  change first s * coord 0 (e 0).val ≠ 0
  rw [coord_e, ite_eq_left rfl, mul_one]
  exact first_nonzero hs

lemma J_diff (n : ℕ) (s : ℂ) : DifferentiableAt ℂ (J n) s :=
  (coord (n + 1)).differentiableAt.comp s (tailValue_diff c00.subtypeL s)

lemma factor_deriv {s : ℂ} (hs : s ∈ lattice) :
    HasDerivAt factor (-(Real.log 2 : ℂ)) s := by
  have hp : (2 : ℂ) ^ (s - 1) = 1 := (sub_eq_zero.mp ((factor_zero s).mpr hs)).symm
  have hd := ((hasDerivAt_id' s).sub_const 1).const_cpow (c := 2) (Or.inl two_ne_zero)
  simpa only [factor, hp, log_cast, one_mul, mul_one] using! hd.const_sub 1

theorem derivative_coord {s : ℂ} (hs : s ∈ lattice) (n : ℕ) :
    coord (n + 1) (deriv ambient s) = -(Real.log 2 : ℂ) * J n s := by
  have hd := (coord (n + 1)).hasFDerivAt.comp_hasDerivAt s (ambient_diff s).hasDerivAt
  have he : coord (n + 1) ∘ ambient = fun z ↦ factor z * J n z := funext (ambient_coord n)
  rw [he] at hd
  have hp := (factor_deriv hs).mul (J_diff n s).hasDerivAt
  rw [(factor_zero s).mpr hs, zero_mul, add_zero] at hp
  exact hd.unique hp

theorem derivative_infinite_support {s : ℂ} (hs : s ∈ lattice) :
    (Function.support ⇑(deriv ambient s)).Infinite := by
  apply infinite_support
  filter_upwards [eventually_J_ne_zero s] with n hn
  rw [derivative_coord hs]
  exact mul_ne_zero (neg_ne_zero.mpr log_two_ne) hn

theorem derivative_not_in_target {s : ℂ} (hs : s ∈ lattice) :
    deriv ambient s ∉ c00 :=
  fun h ↦ derivative_infinite_support hs (memℓp_zero_iff.mp h)

theorem isolated {s : ℂ} (hs : s ∈ lattice) :
    ∀ᶠ z in 𝓝[≠] s, ¬ MellinExists f z := by
  simp only [mellinExists_iff, ← factor_zero]
  exact (factor_deriv hs).eventually_ne (neg_ne_zero.mpr log_two_ne)

/-- At each accepted exponent every neighborhood also contains a rejected exponent. -/
theorem not_eventually_exists {s : ℂ} (hs : s ∈ lattice) :
    ¬ ∀ᶠ z in 𝓝 s, MellinExists f z := by
  intro h
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp h
  have ht : s + ((ε / 2 : ℝ) : ℂ) ∈ Metric.ball s ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
      Complex.norm_of_nonneg (by positivity)]
    linarith
  have hr := lattice_re ((mellinExists_iff _).mp (hb ht))
  rw [Complex.add_re, Complex.ofReal_re, lattice_re hs] at hr
  linarith

/-- The set where only the undilated tail is present. -/
def undilated : Set (Ioi (0 : ℝ)) := Subtype.val ⁻¹' (⋃ n, piece n)

lemma measurable_undilated : MeasurableSet undilated :=
  (MeasurableSet.iUnion (fun _ ↦ measurableSet_Ico)).preimage measurable_subtype_coe

lemma restrict_eq_tail : undilated.indicator f = fun t ↦ tail t.val := by
  funext t
  by_cases h : t ∈ undilated
  · rw [indicator_of_mem h]
    obtain ⟨n, hn⟩ := mem_iUnion.mp h
    rw [f, kernel_on hn, tail_on hn]
  · rw [indicator_of_notMem h]
    exact (tail_off (fun ⟨n, hn⟩ ↦ h (mem_iUnion.mpr ⟨n, hn⟩))).symm

theorem global_value :
    HasBochnerIntegral f (e 0) (volume.comap Subtype.val) := by
  have h := has_value ((factor_zero 1).mpr lattice_one)
  simpa only [HasMellin, sub_self, Complex.cpow_zero, first_one, one_smul] using! h

theorem no_undilated_value :
    ¬ BochnerIntegralExists f ((volume.comap Subtype.val).restrict undilated) := by
  rintro ⟨v, hv⟩
  rw [← hasBochnerIntegral_indicator_iff measurable_undilated, restrict_eq_tail] at hv
  have hm : HasMellin (fun t : Ioi (0 : ℝ) ↦ tail t.val) 1 v := by
    simpa only [HasMellin, sub_self, Complex.cpow_zero, one_smul] using! hv
  have he : v.val = tailValue c00.subtypeL 1 :=
    (map_mellin c00.subtypeL hm).unique (has_tailValue c00.subtypeL 1)
  have hfin : Set.Finite (Function.support ⇑v.val) := memℓp_zero_iff.mp v.property
  rw [he] at hfin
  exact infinite_support (x := tailValue c00.subtypeL 1) (eventually_J_ne_zero 1) hfin

/-! The reflected kernel is used on the positive ray. Both real-line functions
vanish outside compact subsets of that ray. -/

def reflected (x : ℝ) : c00 :=
  if h : 0 < x then
    Checked.inv x h.ne'.isUnit • kernel (Checked.inv x h.ne'.isUnit)
  else 0

def g : Ioi (0 : ℝ) → c00 := fun t ↦ reflected t.val

lemma reflected_pos {x : ℝ} (hx : 0 < x) :
    reflected x = Checked.inv x hx.ne'.isUnit • kernel (Checked.inv x hx.ne'.isUnit) := by
  rw [reflected, dite_eq_left hx]

lemma reflected_measurable : StronglyMeasurable reflected := by
  apply stronglyMeasurable_of_restrict_of_restrict_compl
    (s := Ioi (0 : ℝ)) measurableSet_Ioi
  · let r := fun x : Ioi (0 : ℝ) ↦ Checked.inv x.val x.2.ne'.isUnit
    have hr : Continuous r := continuous_subtype_val.fun_inv₀ (h0 := fun t ↦ t.2.ne'.isUnit)
    have he : (Ioi (0 : ℝ)).domRestrict reflected = fun x ↦ r x • kernel (r x) :=
      funext fun x ↦ reflected_pos x.2
    rw [he]
    exact hr.stronglyMeasurable.smul (kernel_measurable.comp_measurable hr.measurable)
  · have he : ((Ioi (0 : ℝ))ᶜ).domRestrict reflected = fun _ ↦ 0 := by
      funext x
      exact dite_eq_right (show ¬0 < x.val from x.2)
    rw [he]
    exact stronglyMeasurable_const

lemma g_measurable : StronglyMeasurable g :=
  reflected_measurable.comp_measurable measurable_subtype_coe

lemma reflected_zero {x : ℝ} (hx : x ∉ Icc (1 / 4 : ℝ) 1) : reflected x = 0 := by
  by_cases h : 0 < x
  · rw [reflected_pos h]
    have hn : Checked.inv x h.ne'.isUnit ∉ Icc (1 : ℝ) 4 := by
      intro hs
      apply hx
      constructor
      · linarith [(inv_le_iff_one_le_mul₀ h).mp hs.2]
      · exact le_of_not_gt fun hh ↦ (inv_lt_one₀ h |>.mpr hh).not_ge hs.1
    rw [kernel_zero hn, smul_zero]
  · rw [reflected, dite_eq_right h]

lemma reflected_norm (x : ℝ) : ‖reflected x‖ ≤ 12 := by
  by_cases hx : x ∈ Icc (1 / 4 : ℝ) 1
  · have h : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
    have hinv : Checked.inv x h.ne'.isUnit ≤ 4 :=
      (inv_le_iff_one_le_mul₀ h).mpr (by linarith [hx.1])
    rw [reflected_pos h, norm_smul, Real.norm_of_nonneg (inv_pos.mpr h).le]
    exact (mul_le_mul hinv (kernel_norm _) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  · rw [reflected_zero hx, norm_zero]
    norm_num

lemma reflected_integrable : Integrable reflected :=
  compact_integrable (lo := 1 / 4) (hi := 1) reflected_measurable reflected_norm
    (fun _ ↦ reflected_zero)

private lemma compact_on_ray {u : Ioi (0 : ℝ) → c00} {lo hi : ℝ} (hlo : 0 < lo)
    (hz : ∀ t : Ioi (0 : ℝ), t.val ∉ Icc lo hi → u t = 0) : HasCompactSupport u := by
  have hsub : Icc lo hi ⊆ range (Subtype.val : Ioi (0 : ℝ) → ℝ) :=
    fun x hx ↦ ⟨⟨x, hlo.trans_le hx.1⟩, rfl⟩
  have hc : IsCompact ((Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' Icc lo hi) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_of_subset hsub]
    exact isCompact_Icc
  exact HasCompactSupport.intro' hc hc.isClosed hz

lemma compact_support_f : HasCompactSupport f :=
  compact_on_ray (lo := 1) (hi := 4) zero_lt_one fun _ hx ↦ kernel_zero hx

lemma compact_support_g : HasCompactSupport g :=
  compact_on_ray (lo := 1 / 4) (hi := 1) (by norm_num) fun _ hx ↦ reflected_zero hx

def pair : WeakFEPair c00 where
  f := f
  g := g
  k := 1
  ε := 1
  f₀ := 0
  g₀ := 0
  hf_int := (locallyIntegrable_comap (f := kernel) measurableSet_Ioi).mpr
    (kernel_integrable.locallyIntegrable.locallyIntegrableOn _)
  hg_int := (locallyIntegrable_comap (f := reflected) measurableSet_Ioi).mpr
    (reflected_integrable.locallyIntegrable.locallyIntegrableOn _)
  hk := zero_lt_one
  hε := one_ne_zero
  h_feq := by
    intro x
    rw [f, g, one_mul, Real.rpow_one, Complex.coe_smul, reflected_pos x.property]
    exact (smul_inv_smul₀ (a := x.val) (ha := x.property.ne'.isUnit)
      (kernel (Checked.inv x.val x.property.ne'.isUnit))).symm
  hf_top := by
    intro r
    apply IsBigO.of_bound'
    filter_upwards [eventually_gt_atTop (⟨4, by norm_num⟩ : Ioi (0 : ℝ))] with x hx
    change 4 < x.val at hx
    rw [f, kernel_zero (fun h ↦ hx.not_ge h.2), sub_zero, norm_zero]
    exact norm_nonneg _
  hg_top := by
    intro r
    apply IsBigO.of_bound'
    filter_upwards [eventually_gt_atTop (⟨1, mem_Ioi.mpr zero_lt_one⟩ : Ioi (0 : ℝ))] with x hx
    change 1 < x.val at hx
    rw [g, reflected_zero (fun h ↦ hx.not_ge h.2), sub_zero, norm_zero]
    exact norm_nonneg _

lemma strong : IsStrongFEPair pair := ⟨rfl, rfl⟩

theorem g_convergent (s : ℂ) : MellinConvergent g s :=
  strong.symm.mellinConvergent s

theorem continued_domain (s : ℂ) : pair.HasMellinValue s ↔ s ∈ lattice :=
  (strong.hasMellinValue_iff s).trans (mellinExists_iff s)

theorem continued_one : pair.Λ₀ 1 ((continued_domain _).mpr lattice_one) = e 0 :=
  (strong.hasMellin_Λ₀ 1 ((continued_domain _).mpr lattice_one)).unique
    (by simpa only [first_one, one_smul] using! has_value ((factor_zero 1).mpr lattice_one))

lemma reflected_domain (s : ℂ) : MellinExists g s ↔ 1 - s ∈ lattice := by
  constructor
  · intro h
    have h' := pair.symm_hasMellinValue ((strong.symm.hasMellinValue_iff s).mpr h)
    rw [show (pair.k : ℂ) = 1 from Complex.ofReal_one] at h'
    exact (continued_domain _).mp h'
  · intro h
    have H := (mellinExists_iff (1 - s)).mpr h
    have h' := pair.symm.symm_hasMellinValue ((strong.symm.symm.hasMellinValue_iff _).mpr H)
    rw [show (pair.symm.k : ℂ) = 1 from Complex.ofReal_one, sub_sub_cancel] at h'
    exact (strong.symm.hasMellinValue_iff _).mp h'

-- The reflected strong pair is norm integrable at one but has no target-valued integral there.
example : MellinConvergent pair.symm.f 1 ∧ ¬ pair.symm.HasMellinValue 1 := by
  refine ⟨strong.symm.mellinConvergent 1, fun h ↦ ?_⟩
  have hz := lattice_re ((reflected_domain 1).mp ((strong.symm.hasMellinValue_iff 1).mp h))
  norm_num at hz

/-- The logarithmically weighted integral giving the ambient derivative fails
to descend even when the original integral descends. -/
theorem no_log_value {s : ℂ} (hs : s ∈ lattice) :
    ¬ MellinExists (fun t ↦ Real.log t.val • f t) s := by
  rintro ⟨v, hv⟩
  have hz (x : ℝ) (hx : x ∉ Icc (1 : ℝ) 4) : (c00.subtypeL ∘ kernel) x = 0 := by
    simp [kernel_zero hx]
  obtain ⟨D, hD, hd⟩ := mellin_hasDerivAt_of_isBigO_rpow
    ((c00.subtypeL.integrable_comp kernel_integrable).locallyIntegrable.locallyIntegrableOn _)
    (top_decay hz (s.re + 1)) (by linarith : s.re < s.re + 1)
    (bottom_decay hz (s.re - 1)) (by linarith)
    (M := ambient) (Eventually.of_forall has_ambient)
  have he : D = v.val := hD.unique (map_mellin c00.subtypeL hv)
  apply derivative_not_in_target hs
  rw [hd.deriv, he]
  exact v.property

end MellinLattice
