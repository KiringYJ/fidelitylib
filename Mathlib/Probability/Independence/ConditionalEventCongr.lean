/-
Copyright (c) 2027 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.Probability.Independence.ConditionalEvent

/-!
# Changes on null sets and conditioning-measurable events

Both the domain and the value of conditional probability depend only on the event modulo
null sets. For an event in the conditioning σ-algebra, its indicator is always a version.
It determines the conditional probability whenever uniqueness holds.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {m : SigmaAlgebra Ω} [mΩ : SigmaAlgebra Ω] {μ : Measure Ω}
  {s t : Set Ω} {g : Ω → ℝ}

/-- Replacing an event by an almost everywhere equal one preserves every version. -/
theorem IsCondEventProb.congr_event (h : IsCondEventProb m μ s g) (e : s =ᵐ[μ] t) :
    IsCondEventProb m μ t g where
  nullMeasurableSet := h.nullMeasurableSet.congr e
  aestronglyMeasurable := h.aestronglyMeasurable
  bounds := h.bounds
  setLIntegral_eq u hu := (h.setLIntegral_eq u hu).trans (measure_congr (.inter .rfl e))

/-- Conditional probability is defined on the whole almost everywhere class of an event. -/
theorem HasCondEventProb.congr (h : HasCondEventProb m μ s) (e : s =ᵐ[μ] t) :
    HasCondEventProb m μ t where
  le := h.le
  exists_version := h.exists_version.imp fun _ hg ↦ hg.congr_event e
  unique _ _ hg hg' := h.unique (hg.congr_event e.symm) (hg'.congr_event e.symm)

/-- Almost everywhere equal events have the same conditional probability class. -/
theorem condEventProb_congr {h : HasCondEventProb m μ s} {h' : HasCondEventProb m μ t}
    (e : s =ᵐ[μ] t) : condEventProb h = condEventProb h' := by
  obtain ⟨g, hg⟩ := h.exists_version
  exact Germ.eq_of_mem ((mem_condEventProb_iff h).mpr hg)
    ((mem_condEventProb_iff h').mpr (hg.congr_event e))

/-- The indicator of a conditioning-measurable event solves all the density tests. -/
theorem isCondEventProb_indicator (hm : m ≤ mΩ) (hs : s ∈ m) :
    IsCondEventProb m μ s (s.indicator fun _ ↦ (1 : ℝ)) := by
  have hs' : MeasurableSet s := hm hs
  refine ⟨hs'.nullMeasurableSet, (stronglyMeasurable_const.indicator hs).aestronglyMeasurable,
    ae_of_all _ fun x ↦ ?_, fun u _ ↦ ?_⟩
  · by_cases hx : x ∈ s <;> simp [hx]
  · rw [← inter_comm s u, ← setLIntegral_one, ← setLIntegral_indicator hs']
    exact lintegral_congr fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]

/-- A semifinite trim suffices to condition on events of the conditioning σ-algebra. -/
theorem HasCondEventProb.of_measurable (hm : m ≤ mΩ) [Semifinite (μ.trim hm)] (hs : s ∈ m) :
    HasCondEventProb m μ s :=
  ⟨hm, ⟨_, isCondEventProb_indicator hm hs⟩, fun _ _ hg hg' ↦ hg.ae_eq hg' hm⟩

/-- If the conditional probability of a conditioning-measurable event is defined, it is
the almost everywhere class of its indicator. -/
theorem condEventProb_eq_indicator (h : HasCondEventProb m μ s) (hs : s ∈ m) :
    condEventProb h = (↑(s.indicator fun _ ↦ (1 : ℝ)) : Germ (ae μ) ℝ) :=
  Germ.eq_of_mem ((mem_condEventProb_iff h).mpr (isCondEventProb_indicator h.le hs))
    (Germ.coe_mem _)

/-- The whole event has a unique conditional probability precisely when the trim is
semifinite. On a positive cell invisible to finite cuts, lowering one to a positive
constant leaves every test integral unchanged. -/
theorem hasCondEventProb_univ_iff (hm : m ≤ mΩ) :
    HasCondEventProb m μ univ ↔ Semifinite (μ.trim hm) := by
  classical
  refine ⟨fun h ↦ ⟨fun s hs hp ↦ ?_⟩, fun _ ↦ .of_measurable hm m.univ_mem⟩
  by_contra! hn
  let g := s.piecewise (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ 1)
  have hg : IsCondEventProb m μ univ g := by
    have hg : Measurable[m] g := measurable_const.piecewise hs measurable_const
    refine ⟨.univ, hg.stronglyMeasurable.aestronglyMeasurable, ae_of_all _ fun x ↦ ?_,
      fun t ht ↦ ?_⟩
    · by_cases hx : x ∈ s <;> norm_num [g, hx]
    rw [inter_univ]
    by_cases hf : μ t = ∞
    · rw [hf]
      refine top_unique ?_
      calc
        ∞ = ∫⁻ _ in t, ENNReal.ofReal (1 / 2 : ℝ) ∂μ := by
          rw [setLIntegral_const, hf, ENNReal.mul_top (by positivity)]
        _ ≤ _ := lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
          (by by_cases hx : x ∈ s <;> norm_num [g, hx])
    have hz : μ (s ∩ t) = 0 := by
      have hst := m.inter_mem hs ht
      rw [← trim_measurableSet_eq hm hst]
      by_contra hne
      have hl := hn _ inter_subset_left hst (pos_of_ne_zero hne)
      have hu := measure_mono (μ := μ.trim hm) (inter_subset_right (s := s) (t := t))
      rw [trim_measurableSet_eq hm ht] at hu
      exact (hu.trans_lt (lt_top_iff_ne_top.mpr hf)).not_ge hl
    have ha : ∀ᵐ x ∂μ.restrict t, x ∉ s := measure_eq_zero_iff_ae_notMem.mp
      (by rw [Measure.restrict_apply (hm hs), hz])
    calc
      _ = ∫⁻ _ in t, (1 : ℝ≥0∞) ∂μ := lintegral_congr_ae (ha.mono fun x hx ↦ by simp [g, hx])
      _ = _ := by simp
  have he := h.unique hg (isCondEventProb_indicator hm m.univ_mem)
  rw [trim_measurableSet_eq hm hs] at hp
  apply hp.ne'
  refine measure_mono_null ?_ (ae_iff.mp he)
  intro x hx
  change g x ≠ _
  norm_num [g, hx]

end ProbabilityTheory
