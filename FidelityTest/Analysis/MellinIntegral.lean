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
    rw [hasMellin_iff, mellin_eq_integral, mellinConvergent_iff_integrableOn]
    simp only [sub_self, Complex.cpow_zero, one_smul, IntegrableOn,
      integrable_indicator_iff measurableSet_Icc, integral_indicator measurableSet_Icc,
      Measure.restrict_restrict_of_subset
        ((Icc_subset_Ioi_iff (by norm_num : (1 : ℝ) ≤ 2)).mpr zero_lt_one)]
    refine ⟨integrableOn_const (measure_Icc_lt_top.ne), ?_⟩
    rw [setIntegral_const, Real.volume_real_Icc]
    norm_num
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
