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
    (hf : ∀ t, P.f t = (Icc (1 : ℝ) 2).indicator (fun _ ↦ v) t.val) :
    ∃ h : P.HasMellinValue 1, P.Λ₀ 1 h = v := by
  have hv := (hasMellin_interval v).congr (g := P.f) (.of_forall fun t ↦ (hf t).symm)
  have h := (hP.hasMellinValue_iff 1).mpr ⟨v, hv⟩
  exact ⟨h, ((P.hasMellin_Λ₀ 1 h).congr hP.f_modif_ae_eq).unique hv⟩

example {P : WeakFEPair E} (hP : IsStrongFEPair P) (s : ℂ)
    (h : ¬∃ v, HasMellin P.f s v) :
    MellinConvergent P.f s ∧ ¬ P.HasMellinValue s :=
  ⟨hP.mellinConvergent s, mt (hP.hasMellinValue_iff s).mp h⟩

/--
error: the modified Mellin integral needs a target-valued witness at this exponent
-/
#guard_msgs (substring := true) in
noncomputable example (P : WeakFEPair E) (s : ℂ) : E := P.Λ₀ s

-- Pointwise witnesses give values at every exponent, even in an incomplete target.
example (P : WeakFEPair E) (h : ∀ s, P.HasMellinValue s) :
    ∀ s, HasMellin P.f_modif s (P.Λ₀ s (h s)) :=
  fun s ↦ P.hasMellin_Λ₀ s (h s)

/--
error: failed to synthesize instance of type class
  CompleteSpace E

Hint: Type class instance resolution failures can be inspected with the
`set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example (P : WeakFEPair E) (h : ∀ s, P.HasMellinValue s) :
    DifferentiableAt ℂ (fun s ↦ P.Λ₀ s (h s)) 1 :=
  P.differentiable_Λ₀ 1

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

/--
error: Application type mismatch: The argument
  0
has type
  ℝ
but is expected to have type
  ↑(Ioi 0)
in the application
  P.f 0
-/
#guard_msgs in
example (P : WeakFEPair E) : E := P.f (0 : ℝ)

/--
error: Application type mismatch: The argument
  -1
has type
  ℝ
but is expected to have type
  ↑(Ioi 0)
in the application
  P.g (-1)
-/
#guard_msgs in
example (P : WeakFEPair E) : E := P.g (-1 : ℝ)

example (P : WeakFEPair E) :
    P.f_modif ⟨1, mem_Ioi.mpr zero_lt_one⟩ = 0 ∧ P.g_modif ⟨1, mem_Ioi.mpr zero_lt_one⟩ = 0 :=
  ⟨P.f_modif_one, P.g_modif_one⟩

example (P : WeakFEPair E) (s : ℂ) (h : P.HasMellinValue s) (w : E) :
    HasMellin (fun t ↦ if t.val = 1 then w else P.f_modif t) s (P.Λ₀ s h) :=
  WeakFEPair.hasMellin_of_eq_on_compl_one (fun _ ht ↦ (ite_eq_right ht).symm)
    (P.hasMellin_Λ₀ s h)

-- The reciprocal factor is continuous on the positive ray.
private noncomputable def compactPair (v : E) : WeakFEPair E where
  f := fun t ↦ (Icc (1 : ℝ) 2).indicator (fun _ ↦ v) t.val
  g := (Subtype.val ⁻¹' Icc (1 / 2 : ℝ) 1).indicator
    (fun x ↦ Checked.inv x.val x.property.ne'.isUnit • v)
  k := 1
  ε := 1
  f₀ := 0
  g₀ := 0
  hf_int := by
    refine (locallyIntegrable_comap (f := (Icc (1 : ℝ) 2).indicator (fun _ ↦ v))
      measurableSet_Ioi).mpr ?_
    apply LocallyIntegrable.locallyIntegrableOn
    apply Integrable.locallyIntegrable
    rw [integrable_indicator_iff measurableSet_Icc]
    exact continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  hg_int := by
    have hc : Continuous (fun x : Ioi (0 : ℝ) ↦ Checked.inv x.val x.property.ne'.isUnit • v) :=
      (continuous_subtype_val.fun_inv₀ (h0 := fun x ↦ x.property.ne'.isUnit)).smul continuous_const
    exact hc.locallyIntegrable_Ioi.indicator (measurableSet_Icc.preimage measurable_subtype_coe)
  hk := zero_lt_one
  hε := one_ne_zero
  h_feq t := by
    obtain ⟨x, hx⟩ := t
    change 0 < x at hx
    have hmem : 1 / x ∈ Icc (1 : ℝ) 2 ↔ x ∈ Icc (1 / 2 : ℝ) 1 := by
      rw [mem_Icc, mem_Icc, le_div_iff₀ hx, div_le_iff₀ hx, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith
    rw [one_div₀] at hmem
    by_cases h : (⟨x, hx⟩ : Ioi (0 : ℝ)) ∈ Subtype.val ⁻¹' Icc (1 / 2 : ℝ) 1
    · rw [indicator_of_mem (hmem.mpr h), indicator_of_mem h]
      simp only [Real.rpow_one, one_mul, Complex.coe_smul]
      exact (smul_inv_smul₀ (ha := hx.ne'.isUnit) v).symm
    · rw [indicator_of_notMem (mt hmem.mp h), indicator_of_notMem h, smul_zero]
  hf_top r := by
    rw [isBigO_iff]
    refine ⟨0, ?_⟩
    filter_upwards [eventually_gt_atTop (⟨2, by norm_num⟩ : Ioi (0 : ℝ))] with x hx
    change 2 < x.val at hx
    simp [hx.not_ge]
  hg_top r := by
    rw [isBigO_iff]
    refine ⟨0, ?_⟩
    filter_upwards [eventually_gt_atTop (⟨1, mem_Ioi.mpr zero_lt_one⟩ : Ioi (0 : ℝ))] with x hx
    change 1 < x.val at hx
    simp [hx.not_ge]

example (v : E) (hv : v ≠ 0) :
    (compactPair v).f ⟨1, mem_Ioi.mpr zero_lt_one⟩ ≠
      (compactPair v).f_modif ⟨1, mem_Ioi.mpr zero_lt_one⟩ := by
  rw [WeakFEPair.f_modif_one]
  simpa [compactPair] using hv

example (v : E) (hv : v ≠ 0) :
    ∃ P : WeakFEPair E, IsStrongFEPair P ∧ ∃ h : P.HasMellinValue 1, P.Λ₀ 1 h ≠ 0 := by
  let P := compactPair v
  have hP : IsStrongFEPair P := ⟨rfl, rfl⟩
  have hm : HasMellin P.f 1 v := hasMellin_interval v
  have h := (hP.hasMellinValue_iff 1).mpr ⟨v, hm⟩
  exact ⟨P, hP, h, (((P.hasMellin_Λ₀ 1 h).congr hP.f_modif_ae_eq).unique hm).trans_ne hv⟩
