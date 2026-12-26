/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.MeanValue
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.MeasureTheory.Integral.Pi

/-! Checks for the relation between improper limits, restrictions and target integrals. -/

open Filter Set MeasureTheory MeasureTheory.Measure
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
  {V : ℕ → E} {v : E} {μ : Measure ℝ}

-- An initial exceptional index does not affect either direction.
example {s : ℕ → Set ℝ} (hs : AECover μ atTop s) (hf : Integrable f μ)
    (hV : ∀ᶠ n in atTop, HasBochnerIntegral f (V n) (μ.restrict (s n))) :
    HasBochnerIntegral f v μ ↔ Tendsto V atTop (𝓝 v) :=
  ⟨fun h ↦ hs.integral_tendsto_of_countably_generated h hV,
    hs.hasBochnerIntegral_of_tendsto hf hV⟩

example (h : ∀ᶠ n in atTop, HasBochnerIntegral f (V n) (μ.restrict (Ioi (n : ℝ)))) :
    Tendsto V atTop (𝓝 0) :=
  tendsto_integral_Ioi_zero tendsto_natCast_atTop_atTop h

example (F : ℝ → E) (h : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (f x) x)
    (hi : IntegrableOn f (Ioi 0) volume) (ht : Tendsto F atTop (𝓝 v)) :
    HasBochnerIntegral f (v - F 0) (volume.restrict (Ioi 0)) :=
  hasBochnerIntegral_Ioi_of_hasDerivAt_of_tendsto' h hi ht

example (h : HasBochnerIntegral f v (volume.restrict (Ioi 0))) :
    HasBochnerIntegral (fun x ↦ Real.exp x • f (Real.exp x)) v volume :=
  (hasBochnerIntegral_comp_exp_iff f).mpr h

example {α : Type*} [SigmaAlgebra α] {ν : Measure α} [IsProbabilityMeasure ν]
    {u : α → E} (hu : BochnerIntegralExists u ν) :
    BochnerIntegralExists (fun x : Fin 2 → α ↦ u (x 1)) (Measure.pi (fun _ ↦ ν)) :=
  (hu.choose_spec.comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin 2 ↦ ν) 1)).bochnerIntegralExists

-- A whole-space value alone cannot discharge a target-valued restriction.
/-- error: expected a proof of BochnerIntegralExists for this function and measure -/
#guard_msgs (substring := true) in
noncomputable example (h : BochnerIntegralExists f μ) : E := ∫ x in Ioi (0 : ℝ), f x ∂μ
