/-
Copyright (c) 2027 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The infinite strip of an s-finite marginal

For a density with respect to a σ-finite reference, its infinite locus represents
the complement of the maximal σ-finite part of the weighted measure. Thus a jointly
measurable density gives a jointly measurable strip, while the condition on the joint
law is independent of this choice of representative.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {β Ω : Type*} [SigmaAlgebra β] [SigmaAlgebra Ω]

/-- A measurable set with only zero or infinite mass on its measurable subsets
is null on every σ-finite restriction. -/
lemma inter_null_of_zero_or_top {μ : Measure β} {s t : Set β} (hs : MeasurableSet s)
    [SigmaFinite (μ.restrict s)] (ht : MeasurableSet t)
    (h : ∀ u : Set β, MeasurableSet u → u ⊆ t → μ u = 0 ∨ μ u = ∞) :
    μ (t ∩ s) = 0 := by
  rw [← restrict_apply' hs, ← Measure.iSup_restrict_spanningSets]
  simp_rw [Measure.restrict_apply' (measurableSet_spanningSets _ _), ENNReal.iSup_eq_zero]
  intro n
  have hfin : μ.restrict s (t ∩ spanningSets (μ.restrict s) n) < ∞ :=
    (measure_mono Set.inter_subset_right).trans_lt (measure_spanningSets_lt_top _ _)
  rw [restrict_apply' hs] at hfin ⊢
  exact (h _ ((ht.inter (measurableSet_spanningSets _ _)).inter hs)
    (inter_subset_left.trans inter_subset_left)).resolve_right hfin.ne

/-- The infinite locus of a density represents the maximal zero-or-infinite part of the
weighted measure, without requiring a positive density on the reference space. -/
lemma ae_eq_compl_sigmaFiniteSet_of_withDensity {μ ν : Measure β} [SFinite μ] [SigmaFinite ν]
    {g : β → ℝ≥0∞} (hg : Measurable g) (hd : ν.withDensity g = μ) :
    {b | g b = ∞} =ᵐ[μ] μ.sigmaFiniteSetᶜ := by
  let T := {b | g b = ∞}
  have hT : MeasurableSet T := hg (measurableSet_singleton _)
  have hzero : μ (T ∩ μ.sigmaFiniteSet) = 0 := by
    refine inter_null_of_zero_or_top measurableSet_sigmaFiniteSet hT fun u hu hsub ↦ ?_
    rw [← hd, withDensity_apply _ hu,
      setLIntegral_congr_fun (f := g) (g := fun _ ↦ ∞) hu fun _ ha ↦ hsub ha,
      setLIntegral_const]
    by_cases hn : ν u = 0
    · exact .inl (by rw [hn, mul_zero])
    · exact .inr (ENNReal.top_mul hn)
  have : SigmaFinite (μ.restrict Tᶜ) := by
    rw [← hd, restrict_withDensity hT.compl]
    exact SigmaFinite.withDensity_of_ne_top (ae_restrict_mem hT.compl)
  have hone : μ (μ.sigmaFiniteSetᶜ ∩ Tᶜ) = 0 :=
    inter_null_of_zero_or_top hT.compl measurableSet_sigmaFiniteSet.compl
      fun _ _ hu ↦ measure_eq_zero_or_top_of_subset_compl_sigmaFiniteSet hu
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hzero, measure_eq_zero_iff_ae_notMem.1 hone]
    with b hb hb'
  change (b ∈ T) = (b ∈ μ.sigmaFiniteSetᶜ)
  exact propext ⟨fun h h' ↦ hb ⟨h, h'⟩, fun h ↦ Classical.byContradiction fun h' ↦ hb' ⟨h, h'⟩⟩

/-- Lift the marginal almost-everywhere identity to arbitrary measurable tests of the joint
law. In particular the strip condition covers sets whose sections depend on the base point. -/
lemma zero_or_top_of_subset_infinite_strip {ρ : Measure (β × Ω)} {ν : Measure β}
    [SFinite ρ.fst] [SigmaFinite ν] {g : β → ℝ≥0∞}
    (hg : Measurable g) (hd : ν.withDensity g = ρ.fst)
    (h : ∀ s : Set (β × Ω), MeasurableSet s → s ⊆ Prod.fst ⁻¹' ρ.fst.sigmaFiniteSetᶜ →
      ρ s = 0 ∨ ρ s = ∞) {s : Set (β × Ω)} (hs : MeasurableSet s)
    (hsub : s ⊆ Prod.fst ⁻¹' {b | g b = ∞}) : ρ s = 0 ∨ ρ s = ∞ := by
  have he := ae_eq_compl_sigmaFiniteSet_of_withDensity hg hd
  have hc : s =ᵐ[ρ] s ∩ Prod.fst ⁻¹' ρ.fst.sigmaFiniteSetᶜ := by
    filter_upwards [ae_of_ae_map (μ := ρ) measurable_fst.aemeasurable he] with p hp
    exact propext ⟨fun hps ↦ ⟨hps, Eq.mp hp (hsub hps)⟩, fun hps ↦ hps.1⟩
  rw [measure_congr hc]
  exact h _ (hs.inter (measurable_fst measurableSet_sigmaFiniteSet.compl)) inter_subset_right

/-- Recover the original law after dividing by `1 + g` and adding a reference on the
infinite strip. On that strip reweighting the reference detects precisely its non-null
sets, which have infinite original mass by hypothesis. -/
lemma recover_infinite_strip {ρ L : Measure (β × Ω)} {g : β → ℝ≥0∞} (hg : Measurable g)
    (hρL : ρ ≪ L) (hLρ : L ≪ ρ)
    (h : ∀ s : Set (β × Ω), MeasurableSet s → s ⊆ Prod.fst ⁻¹' {b | g b = ∞} →
      ρ s = 0 ∨ ρ s = ∞) :
    (ρ.withDensity (fun p ↦ (1 + g p.1)⁻¹) + L.restrict (Prod.fst ⁻¹' {b | g b = ∞})).withDensity
      (fun p ↦ 1 + g p.1) = ρ := by
  let T : Set (β × Ω) := Prod.fst ⁻¹' {b | g b = ∞}
  have hT : MeasurableSet T := measurable_fst (hg (measurableSet_singleton _))
  let w : β × Ω → ℝ≥0∞ := fun p ↦ 1 + g p.1
  have hw : Measurable w := measurable_const.add (hg.comp measurable_fst)
  have hoff : (fun p ↦ (w p)⁻¹) * w = Tᶜ.indicator 1 := by
    funext p
    by_cases hp : g p.1 = ∞
    · simp [w, T, hp]
    · rw [Pi.mul_apply, indicator_of_mem (show p ∈ Tᶜ from hp), Pi.one_apply]
      exact ENNReal.inv_mul_cancel (by simp [w]) (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hp⟩)
  have hon : (L.restrict T).withDensity w = ρ.restrict T := by
    have he : w =ᵐ[L.restrict T] fun _ ↦ ∞ := by
      filter_upwards [ae_restrict_mem hT] with p hp
      change g p.1 = ∞ at hp
      simp [w, hp]
    rw [withDensity_congr_ae he, withDensity_const]
    ext s hs
    rw [Measure.smul_apply, smul_eq_mul, restrict_apply hs, restrict_apply hs]
    by_cases hL : L (s ∩ T) = 0
    · rw [hL, mul_zero, hρL hL]
    · rw [ENNReal.top_mul hL]
      exact ((h _ (hs.inter hT) inter_subset_right).resolve_left (mt (fun h0 ↦ hLρ h0) hL)).symm
  rw [withDensity_add_measure, ← withDensity_mul ρ hw.fun_inv hw, hoff,
    withDensity_indicator_one hT.compl, hon, restrict_compl_add_restrict hT]

end MeasureTheory.Measure
