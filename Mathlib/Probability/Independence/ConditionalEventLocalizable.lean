/-
Copyright (c) 2027 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteCutRecovery
public import Mathlib.MeasureTheory.Measure.Localizable
public import Mathlib.Probability.Independence.ConditionalEvent

/-!
# Conditional event probabilities for a localizable trim

The law of an event on the conditioning σ-algebra is the trim of its restriction.
Localizability glues the densities on finite cuts. The resulting function represents
the event on *all* conditioning sets precisely when the cuts recover that law.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {m : SigmaAlgebra Ω} {mΩ : SigmaAlgebra Ω}
  {μ : Measure Ω} {s : Set Ω} {g : Ω → ℝ}

/-- A conditional event version represents the entire restricted law on the conditioning
σ-algebra by a measurable density. -/
theorem IsCondEventProb.exists_withDensity_eq (hg : IsCondEventProb m μ s g)
    (hm : m ≤ mΩ) :
    ∃ f : Ω → ℝ≥0∞, Measurable[m] f ∧
      (μ.trim hm).withDensity f = (μ.restrict s).trim hm := by
  obtain ⟨g', hg', he⟩ := hg.aestronglyMeasurable
  refine ⟨fun x ↦ ENNReal.ofReal (g' x), hg'.measurable.ennreal_ofReal, ?_⟩
  refine @Measure.ext Ω m _ _ fun t ht ↦ ?_
  rw [withDensity_apply _ ht, setLIntegral_trim hm hg'.measurable.ennreal_ofReal ht,
    trim_measurableSet_eq hm ht, Measure.restrict_apply (hm ht), ← hg.setLIntegral_eq t ht]
  exact lintegral_congr_ae (ae_restrict_of_ae (he.symm.fun_comp ENNReal.ofReal))

/-- A bounded density on the trim yields a conditional probability. Semifiniteness ensures
uniqueness, without a countable cover by finite-measure sets. -/
theorem HasCondEventProb.of_withDensity_eq (hm : m ≤ mΩ) [Semifinite (μ.trim hm)]
    (hs : NullMeasurableSet s μ) {f : Ω → ℝ≥0∞} (hf : Measurable[m] f)
    (hb : ∀ x, f x ≤ 1) (he : (μ.trim hm).withDensity f = (μ.restrict s).trim hm) :
    HasCondEventProb m μ s := by
  refine ⟨hm, ⟨fun x ↦ (f x).toReal, hs, hf.ennreal_toReal.stronglyMeasurable.aestronglyMeasurable,
    ?_, ?_⟩, fun _ _ h h' ↦ h.ae_eq h' hm⟩
  · refine ae_of_all _ fun x ↦ ⟨ENNReal.toReal_nonneg, ?_⟩
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hb x)
  · intro t ht
    have hr (x : Ω) := ENNReal.ofReal_toReal ((hb x).trans_lt ENNReal.one_lt_top).ne
    simp_rw [hr]
    rw [← setLIntegral_trim hm hf ht, ← withDensity_apply _ ht, he, trim_measurableSet_eq hm ht,
      Measure.restrict_apply (hm ht)]

/-- On a semifinite trim, finite cuts recover the event law whenever a version exists. -/
theorem IsCondEventProb.recoveredByFiniteCuts (hg : IsCondEventProb m μ s g)
    (hm : m ≤ mΩ) [Semifinite (μ.trim hm)] :
    @Measure.RecoveredByFiniteCuts Ω m ((μ.restrict s).trim hm) (μ.trim hm) := by
  obtain ⟨f, hf, he⟩ := hg.exists_withDensity_eq hm
  rw [← he]
  exact @recoveredByFiniteCuts_withDensity Ω m _ _ _ hf

/-- Localizability supplies measurable gluing. Recovery from finite cuts is the exact
remaining condition on the event, including when its measure is infinite. -/
theorem hasCondEventProb_iff_recoveredByFiniteCuts (hm : m ≤ mΩ)
    (hl : @Localizable Ω m (μ.trim hm)) (hs : NullMeasurableSet s μ) :
    HasCondEventProb m μ s ↔
      @Measure.RecoveredByFiniteCuts Ω m ((μ.restrict s).trim hm) (μ.trim hm) := by
  have : Semifinite (μ.trim hm) := @Localizable.toSemifinite Ω m _ hl
  constructor
  · intro h
    obtain ⟨g, hg⟩ := h.exists_version
    exact hg.recoveredByFiniteCuts hm
  · intro h
    have hle : (μ.restrict s).trim hm ≤ μ.trim hm := by
      refine (@Measure.le_iff Ω m _ _).mpr fun t ht ↦ ?_
      rw [trim_measurableSet_eq hm ht, trim_measurableSet_eq hm ht]
      exact Measure.restrict_le_self _
    obtain ⟨f, hf, hb, he⟩ := @Localizable.exists_density_of_finiteCuts Ω m _ _ hl hle
    refine HasCondEventProb.of_withDensity_eq hm hs hf hb ?_
    have hr := @recoveredByFiniteCuts_withDensity Ω m (μ.trim hm) _ _ hf
    refine @Measure.RecoveredByFiniteCuts.eq_of_forall Ω m _ _ hr _ h fun t ht hfin ↦ ?_
    rw [withDensity_apply _ ht, he t ht hfin]

end ProbabilityTheory
