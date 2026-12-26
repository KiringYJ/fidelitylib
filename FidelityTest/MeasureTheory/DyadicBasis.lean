/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Dyadic

/-! The unit vectors of finitely supported sequences with the ℓ¹ norm. -/

@[expose] public noncomputable section

open MeasureTheory Set UniformSpace
open scoped lp

namespace FidelityTest.DyadicBasis

def finiteSequences : Submodule ℝ ℓ¹(ℕ, ℝ) where
  carrier := {x | Memℓp (⇑x) 0}
  zero_mem' := zero_memℓp
  add_mem' := fun hx hy ↦ Memℓp.add hx hy
  smul_mem' := fun c _ hx ↦ Memℓp.const_smul hx c

def basisVector (n : ℕ) : finiteSequences :=
  ⟨lp.single 1 n (1 : ℝ), lp.memℓp (lp.single (E := fun _ : ℕ ↦ ℝ) 0 n 1)⟩

lemma norm_basisVector (n : ℕ) : ‖basisVector n‖ = 1 := by
  change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 1 n 1‖ = 1
  rw [lp.norm_single zero_lt_one, norm_one]

def coordinate (k : ℕ) : finiteSequences →L[ℝ] ℝ :=
  (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 k).comp finiteSequences.subtypeL

lemma coordinate_basisVector (k n : ℕ) : coordinate k (basisVector n) =
    if n = k then 1 else 0 := by
  change lp.single (E := fun _ : ℕ ↦ ℝ) 1 n 1 k = _
  by_cases hn : n = k
  · subst n
    rw [lp.single_apply_self, ite_eq_left rfl]
  · rw [lp.single_apply_ne _ _ _ (Ne.symm hn), ite_eq_right hn]

lemma not_summable_basisVector :
    ¬ Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) • basisVector n) := by
  rintro ⟨v, hs⟩
  have hfinite : Set.Finite {n | v.val n ≠ 0} := memℓp_zero_iff.mp v.property
  obtain ⟨k, hk⟩ := hfinite.exists_notMem
  have hcoord : coordinate k v = (1 / 2 : ℝ) ^ (k + 1) := by
    apply (hs.mapL (coordinate k)).unique
    refine (hasSum_ite_eq k _).congr_fun fun n ↦ ?_
    simp only [map_smul, coordinate_basisVector, smul_eq_mul]
    by_cases h : n = k
    · subst n
      simp
    · simp [h]
  apply hk
  change coordinate k v ≠ 0
  rw [hcoord]
  positivity

/-- Every coordinate of the completed sum is nonzero. -/
lemma coordinate_completed_sum {v : Completion finiteSequences}
    (hs : HasSum (fun n ↦ (1 / 2 : ℝ) ^ (n + 1) • (basisVector n : Completion finiteSequences)) v)
    (k : ℕ) :
    (coordinate k).completion v = ↑((1 / 2 : ℝ) ^ (k + 1)) := by
  apply (hs.mapL (coordinate k).completion).unique
  refine (hasSum_ite_eq k _).congr_fun fun n ↦ ?_
  simp only [map_smul, ContinuousLinearMap.completion_apply_coe, coordinate_basisVector,
    ← Completion.coe_smul, smul_eq_mul]
  by_cases h : n = k
  · subst n
    simp
  · simp [h]

end FidelityTest.DyadicBasis
