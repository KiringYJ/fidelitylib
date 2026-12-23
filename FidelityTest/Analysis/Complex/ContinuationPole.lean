/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.Analysis.Complex.AnalyticContinuation

/-! A pole obstructs holomorphic extension, and a single point does not determine one. -/

open Set

noncomputable section

private def reciprocal (z : {z : ℂ // z ≠ 0}) : ℂ := Checked.inv z.val z.property.isUnit

example : AnalyticOnNhd ℂ reciprocal univ Subtype.val := by
  intro z _
  exact (analyticAt_inv (𝕜 := ℂ) z.property.isUnit.unit).comp_domain
    (g := fun w : {w : ℂ // w ≠ 0} ↦ w.property.isUnit.unit) (x := z)

/--
error: a nonzero denominator proof is required
⊢ 0 ≠ 0
-/
#guard_msgs in
example : ℂ := reciprocal ⟨0, by checked_nonzero⟩

private theorem analyticVal :
    AnalyticOnNhd ℂ (Subtype.val : ↥(univ : Set ℂ) → ℂ) univ Subtype.val :=
  fun z _ ↦ analyticAt_id.comp_domain (g := Subtype.val) (x := z)

-- A holomorphic extension F would give z * F(z) = 1 even at zero.
example : ¬ ∃ F, IsAnalyticContinuation (subset_univ {z : ℂ | z ≠ 0}) reciprocal F := by
  rintro ⟨F, hF⟩
  have hOne : AnalyticOnNhd ℂ (fun _ : (univ : Set ℂ) ↦ (1 : ℂ)) univ Subtype.val :=
    fun z _ ↦ analyticAt_const.comp_domain (g := Subtype.val) (x := z)
  have hMul := analyticVal.mul hF.analyticOnNhd Topology.IsEmbedding.subtypeVal
  have he := hMul.eq_of_preconnected_subtype hOne (subset_univ {z : ℂ | z ≠ 0})
    isClosed_singleton.isOpen_compl isOpen_univ isPreconnected_univ ⟨1, one_ne_zero⟩ (by
      intro z
      rw [Pi.mul_apply, hF.eqOn z]
      exact mul_inv_cancel₀)
  exact zero_ne_one ((zero_mul _).symm.trans (congrFun he ⟨0, mem_univ _⟩))

-- Agreement on the singleton {0} does not replace agreement on a nonempty open set.
example :
    ∃ F G : ↥(univ : Set ℂ) → ℂ, AnalyticOnNhd ℂ F univ Subtype.val ∧
      AnalyticOnNhd ℂ G univ Subtype.val ∧ F ⟨0, trivial⟩ = G ⟨0, trivial⟩ ∧ F ≠ G := by
  refine ⟨Subtype.val, fun _ ↦ 0, analyticVal, ?_, rfl, ?_⟩
  · exact fun z _ ↦ analyticAt_const.comp_domain (g := Subtype.val) (x := z)
  · exact fun h ↦ one_ne_zero (congrFun h ⟨1, mem_univ _⟩)
