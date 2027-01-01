/-
Copyright (c) 2027 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
public import Mathlib.Probability.Notation

/-!
# Conditional probabilities of individual events

A version of the probability of `s` given a sub-σ-algebra `m` is a density with values in
`[0, 1]` whose nonnegative integral over every conditioning set `t` is `μ (t ∩ s)`.
The tests include sets of infinite measure, even when the indicator fails to be integrable.

`HasCondEventProb` is the domain of the almost everywhere class `condEventProb`.
Semifiniteness of the trim suffices for uniqueness and σ-finiteness supplies existence
as well. On a finite measure space the class agrees with the conditional expectation of
the real indicator.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} {m : SigmaAlgebra Ω} {mΩ : SigmaAlgebra Ω} {μ : Measure Ω}
  {s : Set Ω} {g g' : Ω → ℝ}

/-- A supplied version of a conditional event probability. The conditioning sets are
tested using nonnegative integration regardless of the mass of the event. -/
structure IsCondEventProb (m : SigmaAlgebra Ω) {mΩ : SigmaAlgebra Ω} (μ : Measure Ω)
    (s : Set Ω) (g : Ω → ℝ) : Prop where
  /-- Events may belong to the completion. -/
  nullMeasurableSet : NullMeasurableSet s μ
  /-- A version is measurable for the conditioning σ-algebra up to a null set. -/
  aestronglyMeasurable : AEStronglyMeasurable[m] g μ
  /-- A probability takes values in the unit interval almost everywhere. -/
  bounds : ∀ᵐ x ∂μ, g x ∈ Icc (0 : ℝ) 1
  /-- Reconstruction of the event measure on all conditioning sets. -/
  setLIntegral_eq : ∀ t ∈ m, ∫⁻ x in t, ENNReal.ofReal (g x) ∂μ = μ (t ∩ s)

/-- The event admits a conditional probability determined up to almost everywhere equality. -/
structure HasCondEventProb (m : SigmaAlgebra Ω) {mΩ : SigmaAlgebra Ω} (μ : Measure Ω)
    (s : Set Ω) : Prop where
  /-- Conditioning is on a sub-σ-algebra. -/
  le : m ≤ mΩ
  /-- The defining tests have a solution. -/
  exists_version : ∃ g, IsCondEventProb m μ s g
  /-- Every two solutions agree almost everywhere. -/
  unique ⦃g g' : Ω → ℝ⦄ : IsCondEventProb m μ s g → IsCondEventProb m μ s g' → g =ᵐ[μ] g'

theorem HasCondEventProb.nullMeasurableSet (h : HasCondEventProb m μ s) :
    NullMeasurableSet s μ :=
  h.exists_version.elim fun _ hg ↦ hg.nullMeasurableSet

theorem IsCondEventProb.congr (hg : IsCondEventProb m μ s g) (he : g =ᵐ[μ] g') :
    IsCondEventProb m μ s g' where
  nullMeasurableSet := hg.nullMeasurableSet
  aestronglyMeasurable := hg.aestronglyMeasurable.congr he
  bounds := (hg.bounds.and he).mono fun _ hx ↦ hx.2 ▸ hx.1
  setLIntegral_eq t ht := (lintegral_congr_ae
    (ae_restrict_of_ae (he.symm.fun_comp ENNReal.ofReal))).trans (hg.setLIntegral_eq t ht)

/-- Every version has a conditioning-measurable representative taking values in the
unit interval everywhere, including on its exceptional set. -/
theorem IsCondEventProb.exists_measurable (hg : IsCondEventProb m μ s g) :
    ∃ u : Ω → ℝ, Measurable[m] u ∧ (∀ x, u x ∈ Icc (0 : ℝ) 1) ∧
      g =ᵐ[μ] u ∧ IsCondEventProb m μ s u := by
  obtain ⟨v, hv, he⟩ := hg.aestronglyMeasurable
  let u := fun x ↦ max 0 (min (v x) 1)
  have hu : g =ᵐ[μ] u := by
    filter_upwards [he, hg.bounds] with x hx hb
    simp [u, ← hx, min_eq_left hb.2, max_eq_right hb.1]
  exact ⟨u, measurable_const.max (hv.measurable.min measurable_const),
    fun _ ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩, hu, hg.congr hu⟩

private theorem setLIntegral_event (hs : NullMeasurableSet s μ) (t : Set Ω) :
    ∫⁻ x in t, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ = μ (t ∩ s) := by
  have hs' := hs.mono (Measure.restrict_le_self (s := t))
  rw [lintegral_indicator_fun_one₀ hs', Measure.restrict_apply₀ hs', inter_comm]

/-- Passing to extended nonnegative reals gives a conditional Lebesgue expectation. -/
theorem IsCondEventProb.isCondLExp (hg : IsCondEventProb m μ s g) :
    IsCondLExp m μ (s.indicator fun _ ↦ (1 : ℝ≥0∞)) (fun x ↦ ENNReal.ofReal (g x)) := by
  obtain ⟨u, hu, he⟩ := hg.aestronglyMeasurable
  refine ⟨⟨_, hu.measurable.ennreal_ofReal.stronglyMeasurable, he.fun_comp ENNReal.ofReal⟩,
    fun t ht ↦ ?_⟩
  rw [hg.setLIntegral_eq t ht, setLIntegral_event hg.nullMeasurableSet]

/-- Semifinite conditioning suffices for uniqueness, even when existence is in doubt. -/
theorem IsCondEventProb.ae_eq (hg : IsCondEventProb m μ s g) (hg' : IsCondEventProb m μ s g')
    (hm : m ≤ mΩ) [Semifinite (μ.trim hm)] : g =ᵐ[μ] g' := by
  obtain ⟨u, hu, heu, hcu⟩ := hg.isCondLExp.exists_measurable
  obtain ⟨v, hv, hev, hcv⟩ := hg'.isCondLExp.exists_measurable
  have huv : u =ᵐ[μ] v := by
    refine ae_eq_of_ae_eq_trim (ae_eq_of_forall_setLIntegral_eq_of_semifinite hu hv
      fun t ht _ ↦ ?_)
    have ht' : t ∈ m := measurableSet_iff_mem.mp ht
    rw [setLIntegral_trim hm hu ht', setLIntegral_trim hm hv ht',
      hcu.setLIntegral_eq t ht', hcv.setLIntegral_eq t ht']
  filter_upwards [heu.trans (huv.trans hev.symm), hg.bounds, hg'.bounds] with x hx h h'
  exact (ENNReal.ofReal_eq_ofReal_iff h.1 h'.1).mp hx

/-- A σ-finite trim gives conditional probabilities for all completed events. -/
theorem HasCondEventProb.of_sigmaFinite (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    (hs : NullMeasurableSet s μ) : HasCondEventProb m μ s := by
  refine ⟨hm, ?_, fun _ _ hg hg' ↦ hg.ae_eq hg' hm⟩
  obtain ⟨G, hG, hc⟩ := exists_measurable_isCondLExp (P := μ) hm
    (s.indicator fun _ ↦ (1 : ℝ≥0∞))
  have hle : ∀ᵐ x ∂μ, G x ≤ 1 := by
    refine hc.mono hm (isCondLExp_const 1) (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ s <;> simp [hx]
  refine ⟨fun x ↦ (G x).toReal, hs, hG.ennreal_toReal.stronglyMeasurable.aestronglyMeasurable,
    ?_, fun t ht ↦ ?_⟩
  · filter_upwards [hle] with x hx
    exact ⟨ENNReal.toReal_nonneg, by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hx⟩
  · rw [← setLIntegral_event hs, ← hc.setLIntegral_eq t ht]
    exact lintegral_congr_ae (ae_restrict_of_ae (hle.mono fun _ hx ↦
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hx)))

theorem existsUnique_germ_isCondEventProb (h : HasCondEventProb m μ s) :
    ∃! p : Germ (ae μ) ℝ, ∃ g, IsCondEventProb m μ s g ∧ g ∈ p := by
  obtain ⟨g, hg⟩ := h.exists_version
  refine ⟨↑g, ⟨g, hg, Germ.coe_mem g⟩, ?_⟩
  rintro p ⟨g', hg', hp⟩
  exact Germ.eq_of_mem (Germ.mem_of_eventuallyEq hp (h.unique hg' hg)) (Germ.coe_mem g)

/-- The almost everywhere class of the conditional probability of a completed event. -/
noncomputable def condEventProb (h : HasCondEventProb m μ s) : Germ (ae μ) ℝ :=
  (existsUnique_germ_isCondEventProb h).exists.choose

theorem mem_condEventProb_iff (h : HasCondEventProb m μ s) :
    g ∈ condEventProb h ↔ IsCondEventProb m μ s g := by
  obtain ⟨g', hg', hp⟩ := (existsUnique_germ_isCondEventProb h).exists.choose_spec
  exact ⟨fun hg ↦ hg'.congr (Germ.eventuallyEq_of_mem hp hg),
    fun hg ↦ Germ.mem_of_eventuallyEq hp (h.unique hg' hg)⟩

/-- For a finite base measure the nonnegative tests recover the Bochner formulation. -/
theorem isCondEventProb_iff_isCondExp (hm : m ≤ mΩ) [IsFiniteMeasure μ]
    (hs : NullMeasurableSet s μ) :
    IsCondEventProb m μ s g ↔ IsCondExp m μ (s.indicator fun _ ↦ (1 : ℝ)) g := by
  constructor
  · intro hg
    have h := (isCondExp_indicator_toReal_iff hm hs (measure_ne_top _ _)
      hg.isCondLExp.aestronglyMeasurable (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)).mpr
      hg.setLIntegral_eq
    exact h.congr_right (hg.bounds.mono fun _ hx ↦ ENNReal.toReal_ofReal hx.1)
  · intro hg
    have hi : Integrable (s.indicator fun _ ↦ (1 : ℝ)) μ := (integrable_const 1).indicator₀ hs
    have h₀ : 0 ≤ᵐ[μ] g := hg.nonneg hm hi (ae_of_all _ fun x ↦
      indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    have h₁ : ∀ᵐ x ∂μ, g x ≤ 1 := by
      refine hg.mono hm (isCondExp_const 1) hi (integrable_const 1) (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ s <;> simp [hx]
    have h := hg.ofReal hm hi (ae_of_all _ fun x ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    refine ⟨hs, hg.aestronglyMeasurable, h₀.and h₁, fun t ht ↦ ?_⟩
    rw [h.setLIntegral_eq t ht, ← setLIntegral_event hs]
    exact lintegral_congr fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]

/-- The class agrees with the conditional expectation of the indicator for finite measures. -/
theorem condEventProb_eq_condExp (h : HasCondEventProb m μ s) [IsFiniteMeasure μ] :
    condEventProb h = condExp m μ (s.indicator fun _ ↦ (1 : ℝ))
      (HasUniqueCondExp.of_integrable h.le
        ((integrable_const 1).indicator₀ h.nullMeasurableSet)) := by
  obtain ⟨g, hg⟩ := h.exists_version
  exact Germ.eq_of_mem ((mem_condEventProb_iff h).mpr hg)
    (((isCondEventProb_iff_isCondExp h.le h.nullMeasurableSet).mp hg).mem_condExp _)

end ProbabilityTheory
