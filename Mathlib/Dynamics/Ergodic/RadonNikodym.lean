/-
Copyright (c) 2025 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Topology.Order.CountableSeparating

/-!
# Radon-Nikodym derivative of invariant measures

Given two finite invariant measures of a self-map,
we prove that their singular parts, their absolutely continuous parts,
and their Radon-Nikodym derivatives are invariant too.

For the first two theorems, we only assume that one of the measures is finite
and the other is σ-finite.

## TODO

It isn't clear if the finiteness assumptions are optimal in this file.
We should either weaken them, or describe an example showing that it's impossible.
-/

public section

open MeasureTheory Measure Set
open scoped ENNReal

variable {X : Type*} {m : SigmaAlgebra X} {μ ν : Measure X} [IsFiniteMeasure μ]

namespace MeasureTheory.MeasurePreserving

/-- The singular part of a finite invariant measure of a self-map
with respect to a σ-finite invariant measure is an invariant measure. -/
protected theorem singularPart [SigmaFinite ν] {f : X → X}
    (hfμ : MeasurePreserving f μ μ) (hfν : MeasurePreserving f ν ν) :
    MeasurePreserving f (μ.singularPart ν) (μ.singularPart ν) := by
  rcases (μ.mutuallySingular_singularPart ν).symm with ⟨s, hsm, hνs, hμs⟩
  convert! hfμ.restrict_preimage hsm using 1
  · refine singularPart_eq_restrict ?_ (hfν.preimage_null hνs)
    rw [← mem_ae_iff, ← Filter.eventuallyEqSet_univ,
      ae_eq_univ_iff_measure_eq (MeasurableSet.nullMeasurableSet (hfμ.measurable hsm))]
    calc
      μ.singularPart ν (f ⁻¹' s) = (μ.acPart ν + μ.singularPart ν) (f ⁻¹' s) := by
        rw [← hfν.measure_preimage hsm.nullMeasurableSet] at hνs
        rw [add_apply, absolutelyContinuous_acPart μ ν hνs, zero_add]
      _ = (μ.acPart ν + μ.singularPart ν) s := by
        rw [acPart_add_singularPart, hfμ.measure_preimage hsm.nullMeasurableSet]
      _ = μ.singularPart ν s := by
        rw [add_apply, absolutelyContinuous_acPart μ ν hνs, zero_add]
      _ = μ.singularPart ν univ := by
        rw [← measure_add_measure_compl hsm, hμs, add_zero]
  · exact singularPart_eq_restrict hμs hνs

/-- The absolutely continuous part of a finite invariant measure of a self-map
with respect to a σ-finite invariant measure is an invariant measure. -/
protected theorem acPart [SigmaFinite ν] {f : X → X}
    (hfμ : MeasurePreserving f μ μ) (hfν : MeasurePreserving f ν ν) :
    MeasurePreserving f (μ.acPart ν) (μ.acPart ν) := by
  use hfμ.measurable
  ext s hs
  rw [← ENNReal.add_left_inj (measure_ne_top (μ.singularPart ν) s),
    map_apply hs hfμ.measurable.aemeasurable,
    ← add_apply, acPart_add_singularPart,
    ← (hfμ.singularPart hfν).measure_preimage hs.nullMeasurableSet, ← add_apply,
    acPart_add_singularPart, hfμ.measure_preimage hs.nullMeasurableSet]

private theorem rnDeriv_comp_aeEq_of_ac [IsFiniteMeasure ν] {f : X → X}
    (hfμ : MeasurePreserving f μ μ) (hfν : MeasurePreserving f ν ν)
    {d : X → ℝ≥0∞} (hd : μ.IsRNDeriv ν d) (hμν : μ ≪ ν) :
    d ∘ f =ᵐ[ν] d := by
  refine .of_forall_eventually_lt_iff fun c ↦ ?_
  set s := {a | d a < c}
  have hsm : MeasurableSet s := hd.measurable measurableSet_Iio
  have hμ_sdiff : μ (f ⁻¹' s \ s) = μ (s \ f ⁻¹' s) :=
    measure_sdiff_symm (MeasurableSet.nullMeasurableSet (hfμ.measurable hsm)) hsm.nullMeasurableSet
      (hfμ.measure_preimage hsm.nullMeasurableSet) (by finiteness)
  have hν_sdiff : ν (f ⁻¹' s \ s) = ν (s \ f ⁻¹' s) :=
    measure_sdiff_symm (MeasurableSet.nullMeasurableSet (hfν.measurable hsm)) hsm.nullMeasurableSet
      (hfν.measure_preimage hsm.nullMeasurableSet) (by finiteness)
  suffices f ⁻¹' s =ᵐ[ν] s from this.mem_iff
  suffices ν (f ⁻¹' s \ s) = 0 from (ae_le_set.mpr this).antisymm (ae_le_set.mpr <| hν_sdiff ▸ this)
  contrapose! hμ_sdiff with h₀
  apply ne_of_gt
  calc
    μ (s \ f ⁻¹' s) = ∫⁻ a in s \ f ⁻¹' s, d a ∂ν := (hd.setLIntegral_eq hμν _).symm
    _ < ∫⁻ _ in s \ f ⁻¹' s, c ∂ν := by
      apply setLIntegral_strict_mono (hsm.diff (hfμ.measurable hsm)) (hν_sdiff ▸ h₀)
        measurable_const
      · rw [hd.setLIntegral_eq hμν]
        finiteness
      · exact .of_forall fun x hx ↦ hx.1
    _ = ∫⁻ _ in f ⁻¹' s \ s, c ∂ν := by simp [hν_sdiff]
    _ ≤ ∫⁻ a in f ⁻¹' s \ s, d a ∂ν :=
      setLIntegral_mono hd.measurable (fun x hx ↦ not_lt.mp hx.2)
    _ = μ (f ⁻¹' s \ s) := hd.setLIntegral_eq hμν _

/-- Every measurable version of the Radon-Nikodym derivative of one finite invariant
measure with respect to another is almost everywhere invariant. -/
theorem rnDeriv_comp_aeEq [IsFiniteMeasure ν] {f : X → X}
    (hfμ : MeasurePreserving f μ μ) (hfν : MeasurePreserving f ν ν)
    {d : X → ℝ≥0∞} (hd : μ.IsRNDeriv ν d) :
    d ∘ f =ᵐ[ν] d := by
  have h := IsRNDeriv.of_withDensity ν hd.measurable
  rw [hd.withDensity_eq] at h
  exact rnDeriv_comp_aeEq_of_ac (hfμ.acPart hfν) hfν h (absolutelyContinuous_acPart μ ν)

end MeasureTheory.MeasurePreserving
