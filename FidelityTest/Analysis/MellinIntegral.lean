/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.NumberTheory.LSeries.AbstractFuncEq

/-! The positive-ray Mellin transform can have a nonzero value without a complete target. -/

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem hasMellin_interval (v : E) :
    HasMellin (fun t : Ioi (0 : ℝ) ↦ (Icc (1 : ℝ) 2).indicator (fun _ ↦ v) t.val) 1 v := by
  have h : HasMellin (fun t : Ioi (0 : ℝ) ↦
      (Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℂ)) t.val) 1 1 := by
    rw [hasMellin_iff_hasBochnerIntegral (F := (Icc (1 : ℝ) 2).indicator (fun _ ↦ (1 : ℂ)))]
    simp only [sub_self, Complex.cpow_zero, one_smul,
      hasBochnerIntegral_indicator_iff measurableSet_Icc,
      Measure.restrict_restrict_of_subset
        ((Icc_subset_Ioi_iff (by norm_num : (1 : ℝ) ≤ 2)).mpr zero_lt_one)]
    have h := hasBochnerIntegral_const_restrict (μ := volume) (s := Icc (1 : ℝ) 2)
      (1 : ℂ) measure_Icc_lt_top.ne
    norm_num [Real.volume_real_Icc] at h
    exact h
  have hm := h.smul_const v
  rw [one_smul] at hm
  refine hm.congr (.of_forall fun t ↦ ?_)
  by_cases ht : t.val ∈ Icc (1 : ℝ) 2 <;> simp [ht]

example (v : E) (hv : v ≠ 0) :
    ¬HasMellin (fun t : Ioi (0 : ℝ) ↦ (Icc (1 : ℝ) 2).indicator (fun _ ↦ v) t.val) 1 0 :=
  fun h ↦ hv ((hasMellin_interval v).unique h)

example {P : WeakFEPair E} (hP : IsStrongFEPair P) (v : E)
    (hf : ∀ t : Ioi (0 : ℝ), P.f t.val = (Icc (1 : ℝ) 2).indicator (fun _ ↦ v) t.val) :
    ∃ h : P.HasMellinValue 1, P.Λ₀ 1 h = v := by
  have hv := (hasMellin_interval v).congr
    (g := fun t : Ioi (0 : ℝ) ↦ P.f t.val) (.of_forall fun t ↦ (hf t).symm)
  have h := (hP.hasMellinValue_iff 1).mpr ⟨v, hv⟩
  exact ⟨h, ((P.hasMellin_Λ₀ 1 h).congr hP.f_modif_ae_eq).unique hv⟩

example {P : WeakFEPair E} (hP : IsStrongFEPair P) (s : ℂ)
    (h : ¬∃ v, HasMellin (fun t : Ioi (0 : ℝ) ↦ P.f t.val) s v) :
    MellinConvergent (fun t : Ioi (0 : ℝ) ↦ P.f t.val) s ∧ ¬ P.HasMellinValue s :=
  ⟨hP.mellinConvergent s, mt (hP.hasMellinValue_iff s).mp h⟩

/--
error: the modified Mellin integral needs a target-valued witness at this exponent
-/
#guard_msgs (substring := true) in
noncomputable example (P : WeakFEPair E) (s : ℂ) : E := P.Λ₀ s

example (P : WeakFEPair E) (s : ℂ) (h : P.symm.HasMellinValue s) :
    P.Λ₀ (P.k - s) (P.symm_hasMellinValue h) = P.ε • P.symm.Λ₀ s :=
  P.functional_equation₀ s h

example (v : E) :
    mellin (fun t : Ioi (0 : ℝ) ↦ (Icc (1 : ℝ) 2).indicator (fun _ ↦ v) t.val) 1
      (hasMellin_interval v).mellinExists = v :=
  (hasMellin_interval v).mellin_eq

example {f : Ioi (0 : ℝ) → ℂ} {s : ℂ} (h : MellinConvergent f s) :
    HasMellin f s (mellin f s) :=
  h.mellinExists.hasMellin

/--
error: the Mellin transform needs a target-valued integral at this exponent
-/
#guard_msgs (substring := true) in
noncomputable example {f : Ioi (0 : ℝ) → E} {s : ℂ} (_ : MellinConvergent f s) : E :=
  mellin f s

/--
error: the inverse Mellin transform needs a target-valued integral on this vertical line
-/
#guard_msgs (substring := true) in
noncomputable example {F : ℂ → E} {σ : ℝ} (x : Ioi (0 : ℝ))
    (_ : Complex.VerticalIntegrable F σ) : E := mellinInv σ F x

noncomputable example {F : ℂ → ℂ} {σ : ℝ} (x : Ioi (0 : ℝ))
    (h : Complex.VerticalIntegrable F σ) : ℂ :=
  mellinInv σ F x

example : ¬MellinExists (fun _ : Ioi (0 : ℝ) ↦ (1 : ℂ)) 1 := by
  intro h
  have hc := (mellinConvergent_iff_integrableOn (f := fun _ ↦ (1 : ℂ))).mp h.mellinConvergent
  simp [integrableOn_const_iff] at hc

example : ¬MellinInvExists 0 (fun _ ↦ (1 : ℂ)) ⟨1, mem_Ioi.mpr zero_lt_one⟩ := by
  intro h
  have hi : Integrable (fun _ : ℝ ↦ (1 : ℂ)) volume := by
    simpa using h.choose_spec.integrable
  let _ := (integrable_const_iff_isFiniteMeasure one_ne_zero).mp hi
  exact measure_ne_top (volume : Measure ℝ) univ (by simp)

example {F : ℂ → E} {σ : ℝ} {x : Ioi (0 : ℝ)} {v : E} (h : HasMellinInv σ F x v) :
    mellinInv σ F x = v :=
  h.mellinInv_eq

open Filter Asymptotics

-- The factor on the reciprocal interval is continuous there. Extending it by a bounded
-- function on the left avoids evaluating a reciprocal at zero.
private noncomputable def compactPair (v : E) : WeakFEPair E where
  f := (Icc 1 2).indicator (fun _ ↦ v)
  g := (Icc (1 / 2) 1).indicator
    (fun x : ℝ ↦ Checked.inv (max (1 / 2 : ℝ) x)
      (show 0 < max (1 / 2 : ℝ) x by positivity).ne'.isUnit • v)
  k := 1
  ε := 1
  f₀ := 0
  g₀ := 0
  hf_int := by
    apply LocallyIntegrable.locallyIntegrableOn
    apply Integrable.locallyIntegrable
    rw [integrable_indicator_iff measurableSet_Icc]
    exact continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  hg_int := by
    have hpos (x : ℝ) : 0 < max (1 / 2 : ℝ) x := by positivity
    have hc : Continuous (fun x : ℝ ↦ Checked.inv (max (1 / 2 : ℝ) x) (hpos x).ne'.isUnit • v) :=
      ((continuous_const.max continuous_id').fun_inv₀
        (h0 := fun x ↦ (hpos x).ne'.isUnit)).smul continuous_const
    apply LocallyIntegrable.locallyIntegrableOn
    apply Integrable.locallyIntegrable
    rw [integrable_indicator_iff measurableSet_Icc]
    exact hc.continuousOn.integrableOn_compact isCompact_Icc
  hk := zero_lt_one
  hε := one_ne_zero
  h_feq x hx := by
    have hmem : 1 / x ∈ Icc (1 : ℝ) 2 ↔ x ∈ Icc (1 / 2 : ℝ) 1 := by
      rw [mem_Icc, mem_Icc, le_div_iff₀ hx, div_le_iff₀ hx, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith
    by_cases h : x ∈ Icc (1 / 2 : ℝ) 1
    · rw [indicator_of_mem (hmem.mpr h), indicator_of_mem h]
      simp only [Real.rpow_one, one_mul, Complex.coe_smul, max_eq_right h.1]
      exact (smul_inv_smul₀ (ha := hx.ne'.isUnit) v).symm
    · rw [indicator_of_notMem (mt hmem.mp h), indicator_of_notMem h, smul_zero]
  hf_top r := by
    rw [isBigO_iff]
    refine ⟨0, ?_⟩
    filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
    simp [indicator_of_notMem (show x ∉ Icc (1 : ℝ) 2 from fun h ↦ hx.not_ge h.2)]
  hg_top r := by
    rw [isBigO_iff]
    refine ⟨0, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    simp [hx.not_ge]

example (v : E) (hv : v ≠ 0) :
    ∃ P : WeakFEPair E, IsStrongFEPair P ∧ ∃ h : P.HasMellinValue 1, P.Λ₀ 1 h ≠ 0 := by
  let P := compactPair v
  have hP : IsStrongFEPair P := ⟨rfl, rfl⟩
  have hm : HasMellin (fun t : Ioi (0 : ℝ) ↦ P.f t.val) 1 v := hasMellin_interval v
  have h := (hP.hasMellinValue_iff 1).mpr ⟨v, hm⟩
  exact ⟨P, hP, h, (((P.hasMellin_Λ₀ 1 h).congr hP.f_modif_ae_eq).unique hm).trans_ne hv⟩
