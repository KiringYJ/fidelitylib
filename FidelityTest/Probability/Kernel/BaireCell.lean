/-
Copyright (c) 2027 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.Probability.Kernel.BinaryCondExp
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.Lemmas

/-!
# A pure infinite cell with the countable chain condition but no probability row

On the Borel unit interval, assign zero to meagre sets and infinity to every other event.
Modulo null sets the countable chain condition holds, yet the only finite measure absolutely
continuous with respect to this cell is zero. In particular the cell is not s-finite.
-/

open MeasureTheory Set Filter Function
open scoped ENNReal Topology unitInterval

noncomputable section

namespace BaireCell

open Classical in
private def η : Measure I :=
  Measure.ofMeasurable (fun s _ ↦ if IsMeagre s then 0 else ∞)
    (by simp [IsMeagre.empty]) (by
      intro f _ _
      by_cases h : ∀ n, IsMeagre (f n)
      · simp [h, isMeagre_iUnion h]
      push Not at h
      obtain ⟨n, hn⟩ := h
      have hu : ¬ IsMeagre (⋃ i, f i) := fun hm ↦ hn (hm.mono (subset_iUnion f n))
      rw [ite_eq_right hu]
      exact (ENNReal.tsum_eq_top_of_eq_top ⟨n, ite_eq_right hn⟩).symm)

open Classical in
private lemma value {s : Set I} (hs : MeasurableSet s) :
    η s = if IsMeagre s then 0 else ∞ :=
  Measure.ofMeasurable_apply _ hs

private lemma null_iff {s : Set I} (hs : MeasurableSet s) : η s = 0 ↔ IsMeagre s := by
  rw [value hs]
  split <;> simp_all

private lemma infinite : η univ = ∞ := by
  rw [value .univ, ite_eq_right (not_isMeagre_of_isOpen isOpen_univ univ_nonempty)]

example (s : Set I) (hs : MeasurableSet s) : η s = 0 ∨ η s = ∞ := by
  rw [value hs]
  split <;> simp

example {ι : Type*} (s : ι → Set I) (hs : ∀ i, MeasurableSet (s i))
    (hp : ∀ i, η (s i) ≠ 0) (hd : Pairwise fun i j ↦ η (s i ∩ s j) = 0) :
    Countable ι := by
  choose u hu he using fun i ↦ (hs i).residualEq_isOpen
  have hn : ∀ i, (u i).Nonempty := by
    intro i
    by_contra! h
    apply hp i
    apply (null_iff (hs i)).2
    change (s i)ᶜ ∈ residual I
    filter_upwards [he i] with x hx
    change x ∉ s i
    rw [hx, h]
    simp
  refine Pairwise.countable_of_isOpen_disjoint (s := u) ?_ hu hn
  intro i j hij
  apply disjoint_iff_inter_eq_empty.mpr
  by_contra hne
  apply not_isMeagre_of_isOpen ((hu i).inter (hu j)) (nonempty_iff_ne_empty.mpr hne)
  have hm := (null_iff ((hs i).inter (hs j))).mp (hd hij)
  change (u i ∩ u j)ᶜ ∈ residual I
  filter_upwards [he i, he j, show (s i ∩ s j)ᶜ ∈ residual I from hm] with x hi hj hx
  exact fun h ↦ hx ⟨hi.mpr h.1, hj.mpr h.2⟩

private lemma finite_eq_zero (P : Measure I) [IsFiniteMeasure P] (h : P ≪ η) : P = 0 := by
  obtain ⟨D, hD, hd⟩ := TopologicalSpace.exists_countable_dense I
  have hm : IsMeagre D := by
    have hs : ∀ x : I, IsMeagre ({x} : Set I) :=
      fun x ↦ residual_of_dense_open isOpen_compl_singleton (dense_compl_singleton x)
    simpa using isMeagre_biUnion (f := fun x ↦ {x}) hD (fun x _ ↦ hs x)
  have hz := h ((null_iff hD.measurableSet).mpr hm)
  by_contra hp
  have hlt : P D < P univ := hz ▸ pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr hp)
  obtain ⟨U, hDU, ho, hu⟩ := D.exists_isOpen_lt_of_lt _ hlt
  have hc : IsMeagre Uᶜ := by
    rw [IsMeagre, compl_compl]
    exact residual_of_dense_open ho (hd.mono hDU)
  exact hu.ne (measure_of_measure_compl_eq_zero (h ((null_iff ho.measurableSet.compl).mpr hc)))

private lemma not_sfinite : ¬ SFinite η := by
  intro h
  obtain ⟨P, hP, hηP, hPη⟩ := exists_isFiniteMeasure_absolutelyContinuous η
  have hz : P univ = 0 := Measure.measure_univ_eq_zero.mpr (finite_eq_zero P hPη)
  exact ENNReal.top_ne_zero (infinite.symm.trans (hηP hz))

example (P : Measure I) [IsProbabilityMeasure P] : η ≠ (∞ : ℝ≥0∞) • P := by
  intro h
  have hp : P ≪ η := h.symm ▸ Measure.absolutelyContinuous_smul ENNReal.top_ne_zero
  have hz := Measure.measure_univ_eq_zero.mpr (finite_eq_zero P hp)
  simp at hz

/- Add a second cell consisting of one isolated point with mass one. -/
private abbrev X := I ⊕ Unit

private def cell : Set X := range Sum.inl

private def μ : Measure X :=
  η.map Sum.inl measurable_inl.aemeasurable + Measure.dirac (Sum.inr ())

private lemma cell_restrict : μ.restrict cell = η.map Sum.inl measurable_inl.aemeasurable := by
  ext t ht
  unfold cell
  rw [Measure.restrict_apply ht, μ, Measure.add_apply,
    Measure.map_apply (ht.inter measurableSet_range_inl) measurable_inl.aemeasurable,
    Measure.dirac_apply' _ (ht.inter measurableSet_range_inl),
    Measure.map_apply ht measurable_inl.aemeasurable]
  simp [Set.indicator]

example : μ cellᶜ = 1 := by
  unfold cell
  rw [μ, Measure.add_apply, Measure.map_apply measurableSet_range_inl.compl
    measurable_inl.aemeasurable, Measure.dirac_apply' _ measurableSet_range_inl.compl]
  simp [Set.indicator]

private lemma cell_mass : μ cell = ∞ := by
  rw [← Measure.restrict_apply_univ, cell_restrict,
    Measure.map_apply .univ measurable_inl.aemeasurable, preimage_univ, infinite]

private lemma cell_not_sfinite : ¬ SFinite (μ.restrict cell) := by
  rw [cell_restrict]
  intro h
  let f : X → I := Sum.elim id (fun _ ↦ 0)
  have hf : Measurable f := measurable_id.sumElim measurable_const
  have hs : SFinite ((η.map Sum.inl measurable_inl.aemeasurable).map f hf.aemeasurable) :=
    inferInstance
  rw [Measure.map_map measurable_inl.aemeasurable hf.aemeasurable] at hs
  change SFinite (η.map id measurable_id.aemeasurable) at hs
  rw [Measure.map_id] at hs
  exact not_sfinite hs

open ProbabilityTheory SigmaAlgebra

example {hm : generateFrom {cell} ≤ (inferInstance : SigmaAlgebra X)} :
    ¬ ∃ ξ : @Kernel X X (generateFrom {cell}) inferInstance, IsMarkovKernel ξ ∧
      (condExpJointLaw μ hm).IsCondKernel ξ := by
  rw [exists_condKernel_binary_iff]
  exact fun h ↦ cell_not_sfinite (h.1.resolve_left (not_not.mpr cell_mass)).1

end BaireCell
