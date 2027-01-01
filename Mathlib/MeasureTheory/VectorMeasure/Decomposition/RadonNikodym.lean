/-
Copyright (c) 2021 Kexing Ying. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kexing Ying, Thomas Zhu
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Lebesgue

/-!
# Radon-Nikodym derivatives of vector measures

For a measurable density `d` in a Lebesgue decomposition of `μ` relative to `ν`, absolute
continuity gives `μ = ν.withDensity d`. If `μ` is σ-finite then `d` is finite `ν`-almost everywhere.
Multiplying a Bochner density by the real value of `d` on this conull set preserves its vector
measure. For signed measures, see `MeasureTheory.SignedMeasure.IsRNDeriv.withDensityᵥ_eq`.
-/

public section

namespace MeasureTheory

variable {α : Type*} {m : SigmaAlgebra α}

open scoped ENNReal

theorem HasBochnerDensity.rnDeriv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ ν : Measure α} [SigmaFinite μ] {d : α → ℝ≥0∞} {f : α → E}
    (hf : HasBochnerDensity f μ) (hd : μ.IsRNDeriv ν d) (hμν : μ ≪ ν) :
    HasBochnerDensity (fun x ↦ (d x).toReal • f x) ν :=
  fun s hs ↦ ((hasBochnerIntegral_restrict_rnDeriv_smul_iff hd hμν hs).mpr
    (hf s hs).choose_spec).bochnerIntegralExists

theorem withDensityᵥ_rnDeriv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ ν : Measure α} [SigmaFinite μ] {d : α → ℝ≥0∞} {f : α → E}
    (hd : μ.IsRNDeriv ν d) (hμν : μ ≪ ν) (hf : HasBochnerDensity f μ) :
    ν.withDensityᵥ (fun x ↦ (d x).toReal • f x) (hf.rnDeriv_smul hd hμν) =
      μ.withDensityᵥ f hf := by
  ext s hs
  rw [withDensityᵥ_apply _ hs, withDensityᵥ_apply hf hs]
  exact setIntegral_rnDeriv_smul hd hμν hs (hf s hs)

end MeasureTheory
