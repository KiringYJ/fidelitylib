/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Radon-Nikodym derivatives and conditional expectations

We express the Radon-Nikodym derivative of the pushforward of measures in terms of the conditional
expectation of the Radon-Nikodym derivative of the original measures.

## Main statements

The statements apply to any measurable versions of the indicated derivatives when `μ ≪ ν`.
The Bochner statements assume that `μ` is finite.

* `isCondLExp_rnDeriv_map`: the Radon-Nikodym derivative `∂(μ.map g)/∂(ν.map g)` of the pushforward
  of measures by a function `g : 𝓧 → 𝓨`, evaluated at `g x`, is a conditional expectation of
  `∂μ/∂ν` given the comap by `g` of the σ-algebra on `𝓨`.
* `isCondLExp_rnDeriv_trim`: the Radon-Nikodym derivative `∂(μ.trim hm)/∂(ν.trim hm)` of the
  trimmed measures (for `hm : m ≤ m0` stating that `m` is a sub-σ-algebra of `m0`) is a conditional
  expectation of `∂μ/∂ν` given the σ-algebra `m`.

Each statement has a version for the conditional expectation `condLExp` built from the Lebesgue
integral, and one for the conversions of the derivatives to `ℝ` by `ENNReal.toReal` and the
conditional expectation `condExp` built from the Bochner integral. The Radon-Nikodym derivatives on
the coarser σ-algebra are measurable for it, so they are versions of the conditional expectations
that are measurable, not only almost everywhere measurable, for the coarser σ-algebra.

-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {𝓧 𝓨 : Type*} {m m𝓧 : SigmaAlgebra 𝓧} {m𝓨 : SigmaAlgebra 𝓨} {μ ν : Measure 𝓧}
  {d : 𝓧 → ℝ≥0∞} {u : 𝓨 → ℝ≥0∞} {v : 𝓧 → ℝ≥0∞}

/-- The Radon-Nikodym derivative `∂(μ.map g)/∂(ν.map g)` of the pushforward of measures by
a function `g : 𝓧 → 𝓨`, evaluated at `g x`, is a conditional (Lebesgue) expectation of `∂μ/∂ν`
given the comap by `g` of the σ-algebra on `𝓨`. -/
lemma isCondLExp_rnDeriv_map (hμν : μ ≪ ν) {g : 𝓧 → 𝓨} (hg : Measurable g)
    (hd : μ.IsRNDeriv ν d)
    (hu : (μ.map g hg.aemeasurable).IsRNDeriv (ν.map g hg.aemeasurable) u) :
    IsCondLExp (m𝓨.comap g) ν d fun a ↦ u (g a) := by
  refine ⟨(hu.measurable.comp (comap_measurable g)).stronglyMeasurable.aestronglyMeasurable, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [← setLIntegral_map ht hu.measurable hg,
    hu.setLIntegral_eq_of_measurable (hμν.map hg) ht,
    hd.setLIntegral_eq_of_measurable hμν (hg ht), Measure.map_apply ht hg.aemeasurable]

/-- The Radon-Nikodym derivative `∂(μ.map g)/∂(ν.map g)` of the pushforward of measures by a
function `g : 𝓧 → 𝓨`, evaluated at `g x` and converted to `ℝ` by `ENNReal.toReal`, is a
conditional expectation of `∂μ/∂ν` converted to `ℝ` given the comap by `g` of the σ-algebra on
`𝓨`. -/
lemma isCondExp_toReal_rnDeriv_map [IsFiniteMeasure μ] (hμν : μ ≪ ν)
    {g : 𝓧 → 𝓨} (hg : Measurable g) (hd : μ.IsRNDeriv ν d)
    (hu : (μ.map g hg.aemeasurable).IsRNDeriv (ν.map g hg.aemeasurable) u) :
    IsCondExp (m𝓨.comap g) ν (fun a ↦ (d a).toReal) fun a ↦ (u (g a)).toReal :=
  (isCondLExp_rnDeriv_map hμν hg hd hu).toReal hg.comap_le
    hd.measurable.aemeasurable hd.lintegral_lt_top.ne

/-- The Radon-Nikodym derivative `∂(μ.trim hm)/∂(ν.trim hm)` of the trimmed measures (for
`hm : m ≤ m0` stating that `m` is a sub-σ-algebra of `m0`) is a conditional (Lebesgue) expectation
of `∂μ/∂ν` given the σ-algebra `m`. -/
lemma isCondLExp_rnDeriv_trim (hm : m ≤ m𝓧) (hμν : μ ≪ ν)
    (hd : μ.IsRNDeriv ν d) (hv : (μ.trim hm).IsRNDeriv (ν.trim hm) v) :
    IsCondLExp m ν d v := by
  refine ⟨hv.measurable.stronglyMeasurable.aestronglyMeasurable, fun s hs ↦ ?_⟩
  rw [← setLIntegral_trim hm hv.measurable hs,
    hv.setLIntegral_eq_of_measurable (hμν.trim hm) hs, trim_measurableSet_eq hm hs,
    hd.setLIntegral_eq_of_measurable hμν (hm hs)]

/-- The Radon-Nikodym derivative `∂(μ.trim hm)/∂(ν.trim hm)` of the trimmed measures (for
`hm : m ≤ m0` stating that `m` is a sub-σ-algebra of `m0`), converted to `ℝ` by `ENNReal.toReal`,
is a conditional expectation of `∂μ/∂ν` converted to `ℝ` given the σ-algebra `m`. -/
lemma isCondExp_toReal_rnDeriv_trim (hm : m ≤ m𝓧) [IsFiniteMeasure μ]
    (hμν : μ ≪ ν) (hd : μ.IsRNDeriv ν d) (hv : (μ.trim hm).IsRNDeriv (ν.trim hm) v) :
    IsCondExp m ν (fun x ↦ (d x).toReal) fun x ↦ (v x).toReal :=
  (isCondLExp_rnDeriv_trim hm hμν hd hv).toReal hm hd.measurable.aemeasurable hd.lintegral_lt_top.ne

end MeasureTheory
