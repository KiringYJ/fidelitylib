/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral

/-!
# Weighted interval integrals and the target of Frullani's formula
-/

open Filter Frullani MeasureTheory Set
open scoped Interval Topology

noncomputable section

/--
error: Type mismatch
  integralInvSMul f 0 1
has type
  IntegralInvSMulExists f 0 1 → ℝ
-/
#guard_msgs (substring := true) in
example (f : ℝ → ℝ) : ℝ := integralInvSMul f 0 1

-- Deleting the singular point does not turn a divergent integral into a finite integral.
example : ¬ IntegralInvSMulExists (fun _ ↦ (1 : ℝ)) 0 1 := by
  intro h
  rw [IntegralInvSMulExists] at h
  let s : Set ℝ := [[0, 1]] ∩ {0}ᶜ
  have hs : MeasurableSet s := measurableSet_uIcc.inter (measurableSet_singleton _).compl
  have hi : IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) s := by
    rw [integrableOn_iff_comap_subtypeVal hs]
    refine (BochnerIntegralExists.integrable h).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Function.comp_apply, smul_eq_mul, mul_one,
      Real.rpow_neg_one x.val (hx := (Ne.isUnit x.2.2))]
  have hsub : Ioo (0 : ℝ) 1 ⊆ s := by
    intro x hx
    exact ⟨Icc_subset_uIcc ⟨hx.1.le, hx.2.le⟩, hx.1.ne'⟩
  exact (lt_irrefl (-1 : ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff
    zero_lt_one).mp (hi.mono_set hsub))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}

example : integralInvSMul f 0 0 (integralInvSMulExists_same f 0) = 0 :=
  integralInvSMul_same f 0

example (a b : ℝ) (h : IntegralInvSMulExists f (-1 * a) (-1 * b)) :
    integralInvSMul (fun x ↦ f (-1 * x)) a b (h.comp_mul (by norm_num)) =
      integralInvSMul f (-1 * a) (-1 * b) h :=
  integral_comp_mul_inv_smul (by norm_num) h

example {L R : E} {a b : ℝ} (hf : LocallyIntegrableOn f (Ioi 0)) (ha : 0 < a) (hb : 0 < b)
    (hL : Tendsto f (𝓝[>] 0) (𝓝 L)) (hR : Tendsto f atTop (𝓝 R))
    (hi : Integrable (fun x : Ioi (0 : ℝ) ↦
      Checked.inv x.val x.2.ne'.isUnit • (f (a * x.val) - f (b * x.val)))
      (volume.comap Subtype.val)) :
    HasBochnerIntegral (fun x : Ioi (0 : ℝ) ↦
      Checked.inv x.val x.2.ne'.isUnit • (f (a * x.val) - f (b * x.val)))
      (Real.log (b / a) • (L - R)) (volume.comap Subtype.val) :=
  hasBochnerIntegral_Ioi hf ha hb hL hR hi
