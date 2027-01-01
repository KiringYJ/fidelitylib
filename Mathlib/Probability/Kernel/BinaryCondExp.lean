/-
Copyright (c) 2027 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.Probability.Kernel.Disintegration.Binary
public import Mathlib.Probability.Kernel.Disintegration.ProbabilityFactor
public import Mathlib.Probability.Kernel.Disintegration.ZeroOneFactor

import Mathlib.MeasureTheory.SetAlgebra

/-!
# Conditional kernels given one event

A Markov disintegration has a constant probability row on each nonempty cell. Multiplying
each row by the mass of its cell recovers the restricted measure. An infinite cell requires
s-finiteness and purely zero-or-infinite values. Uniqueness there is equivalent to the
absence of a measurable split into two positive pieces. The class ignores null cells.
-/

public section

open MeasureTheory Set SigmaAlgebra
open scoped ENNReal

namespace ProbabilityTheory

variable {Ω : Type*} [mΩ : SigmaAlgebra Ω] {μ : Measure Ω} {s : Set Ω}
  {hm : generateFrom {s} ≤ mΩ}

private def Fits (μ : Measure Ω) (s : Set Ω) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧ μ s • P = μ.restrict s

private lemma fits_of_condKernel [Nonempty Ω] {ξ : @Kernel Ω Ω (generateFrom {s}) mΩ}
    [IsMarkovKernel ξ] {t : Set Ω} (h : ∀ a ∈ t, μ t • ξ a = μ.restrict t) :
    ∃ P, Fits μ t P := by
  rcases t.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨Measure.dirac (Classical.arbitrary Ω), inferInstance, by simp⟩
  exact ⟨ξ a, inferInstance, h a ha⟩

private lemma assemble (hm : generateFrom {s} ≤ mΩ) {P Q : Measure Ω}
    (hp : Fits μ s P) (hq : Fits μ sᶜ Q) :
    ∃ ξ : @Kernel Ω Ω (generateFrom {s}) mΩ, IsMarkovKernel ξ ∧
      (condExpJointLaw μ hm).IsCondKernel ξ ∧ (∀ a ∈ s, ξ a = P) ∧ (∀ a ∈ sᶜ, ξ a = Q) := by
  classical
  have hs : s ∈ generateFrom {s} := mem_generateFrom (mem_singleton s)
  let ξ : @Kernel Ω Ω (generateFrom {s}) mΩ :=
    Kernel.piecewise hs (@Kernel.const Ω Ω (generateFrom {s}) mΩ P)
      (@Kernel.const Ω Ω (generateFrom {s}) mΩ Q)
  have h₁ (a) (ha : a ∈ s) : ξ a = P := ite_eq_left ha
  have h₂ (a) (ha : a ∈ sᶜ) : ξ a = Q := ite_eq_right ha
  have hξ : IsMarkovKernel ξ := ⟨fun a ↦ by
    by_cases ha : a ∈ s
    · rw [h₁ a ha]; exact hp.1
    · rw [h₂ a ha]; exact hq.1⟩
  refine ⟨ξ, hξ, (isCondKernel_binary_iff ξ).2 ⟨?_, ?_⟩, h₁, h₂⟩
  · intro a ha
    rw [h₁ a ha, hp.2]
  · intro a ha
    rw [h₂ a ha, hq.2]

/-- Existence tests s-finiteness and purity separately on each infinite cell. -/
theorem exists_condKernel_binary_iff :
    (∃ ξ : @Kernel Ω Ω (generateFrom {s}) mΩ, IsMarkovKernel ξ ∧
      (condExpJointLaw μ hm).IsCondKernel ξ) ↔
    (μ s ≠ ∞ ∨ SFinite (μ.restrict s) ∧
      ∀ u, MeasurableSet u → μ.restrict s u = 0 ∨ μ.restrict s u = ∞) ∧
    (μ sᶜ ≠ ∞ ∨ SFinite (μ.restrict sᶜ) ∧
      ∀ u, MeasurableSet u → μ.restrict sᶜ u = 0 ∨ μ.restrict sᶜ u = ∞) := by
  rcases isEmpty_or_nonempty Ω with h | h
  · exact iff_of_true (Measure.HasUniqueCondKernel.exists_isMarkovKernel_isCondKernel
      (ρ := condExpJointLaw μ hm)) (by simp [Measure.eq_zero_of_isEmpty μ])
  have e (t : Set Ω) := Measure.exists_probabilityFactor_iff (μ.restrict t)
  simp only [Measure.restrict_apply_univ] at e
  rw [← e s, ← e sᶜ]
  constructor
  · rintro ⟨ξ, _, hξ⟩
    obtain ⟨h₁, h₂⟩ := (isCondKernel_binary_iff ξ).1 hξ
    exact ⟨fits_of_condKernel h₁, fits_of_condKernel h₂⟩
  · rintro ⟨⟨P, hp⟩, ⟨Q, hq⟩⟩
    obtain ⟨ξ, hξ, h', _⟩ := assemble hm (P := P) (Q := Q) (μ := μ) hp hq
    exact ⟨ξ, hξ, h'⟩

private lemma unique_on_cell {t : Set Ω}
    (ht : t ∈ generateFrom {s}) (hu : (condExpJointLaw μ hm).HasUniqueCondKernel)
    {P : Measure Ω} (hp : Fits μ t P)
    (make : ∀ Q, Fits μ t Q → ∃ ξ : @Kernel Ω Ω (generateFrom {s}) mΩ,
      IsMarkovKernel ξ ∧ (condExpJointLaw μ hm).IsCondKernel ξ ∧ ∀ a ∈ t, ξ a = Q) :
    μ t = 0 ∨ ∃! Q, Fits μ t Q := by
  refine or_iff_not_imp_left.mpr fun hn ↦ ⟨P, hp, fun Q hq ↦ ?_⟩
  obtain ⟨ξ, _, _, hξ⟩ := make P hp
  obtain ⟨η, _, _, hη⟩ := make Q hq
  have he := hu.ae_eq_of_isCondKernel η ξ
  rw [fst_condExpJointLaw, ae_iff] at he
  by_contra hne
  apply hn
  rw [← trim_measurableSet_eq hm ht]
  refine measure_mono_null ?_ he
  intro a ha heq
  exact hne ((hη a ha).symm.trans (heq.trans (hξ a ha)))

private lemma ae_eq_on_cell {t : Set Ω} (hm : generateFrom {s} ≤ mΩ)
    (ht : t ∈ generateFrom {s}) (hu : μ t = 0 ∨ ∃! P, Fits μ t P)
    {ξ η : @Kernel Ω Ω (generateFrom {s}) mΩ} [IsMarkovKernel ξ] [IsMarkovKernel η]
    (hξ : ∀ a ∈ t, μ t • ξ a = μ.restrict t)
    (hη : ∀ a ∈ t, μ t • η a = μ.restrict t) :
    ∀ᵐ a ∂μ.trim hm, a ∈ t → ξ a = η a := by
  rcases hu with h | h
  · rw [← trim_measurableSet_eq hm ht] at h
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h] with a ha ha' using (ha ha').elim
  exact ae_of_all _ fun a ha ↦ h.unique ⟨inferInstance, hξ a ha⟩ ⟨inferInstance, hη a ha⟩

/-- The conditional kernel class exists exactly when every infinite cell is an infinite
multiple of a zero-one probability. Equality of whole rows is taken for the trim. -/
theorem hasUniqueCondKernel_binary_iff :
    (condExpJointLaw μ hm).HasUniqueCondKernel ↔
    (μ s ≠ ∞ ∨ ∃ P : Measure Ω, IsProbabilityMeasure P ∧ IsZeroOneMeasure P ∧
      ∞ • P = μ.restrict s) ∧
    (μ sᶜ ≠ ∞ ∨ ∃ P : Measure Ω, IsProbabilityMeasure P ∧ IsZeroOneMeasure P ∧
      ∞ • P = μ.restrict sᶜ) := by
  rcases isEmpty_or_nonempty Ω with h | h
  · exact iff_of_true inferInstance (by simp [Measure.eq_zero_of_isEmpty μ])
  have hs : s ∈ generateFrom {s} := mem_generateFrom (mem_singleton s)
  have hc := (generateFrom {s}).compl_mem hs
  have e (t : Set Ω) := Measure.unique_probabilityFactor_iff (μ.restrict t)
  simp only [Measure.restrict_apply_univ] at e
  rw [← e s, ← e sᶜ]
  constructor
  · intro hu
    obtain ⟨ξ, _, hξ⟩ := hu.exists_isMarkovKernel_isCondKernel
    obtain ⟨h₁, h₂⟩ := (isCondKernel_binary_iff ξ).1 hξ
    obtain ⟨P, hp⟩ := fits_of_condKernel h₁
    obtain ⟨Q, hq⟩ := fits_of_condKernel h₂
    refine ⟨unique_on_cell hs hu hp ?_, unique_on_cell hc hu hq ?_⟩
    · intro R hr
      obtain ⟨η, hη, h', ha, _⟩ := assemble hm hr hq
      exact ⟨η, hη, h', ha⟩
    · intro R hr
      obtain ⟨η, hη, h', _, ha⟩ := assemble hm hp hr
      exact ⟨η, hη, h', ha⟩
  · rintro ⟨h₁, h₂⟩
    have ex (t : Set Ω) (ht : μ t = 0 ∨ ∃! P, Fits μ t P) : ∃ P, Fits μ t P := by
      rcases ht with hz | hu
      · exact ⟨Measure.dirac (Classical.arbitrary Ω), inferInstance, by
          rw [hz, zero_smul, Measure.restrict_eq_zero.mpr hz]⟩
      exact hu.exists
    obtain ⟨P, hp⟩ := ex s h₁
    obtain ⟨Q, hq⟩ := ex sᶜ h₂
    obtain ⟨ξ, hξ, hx, _⟩ := assemble hm hp hq
    refine ⟨⟨ξ, hξ, hx⟩, fun η η' _ _ hη hη' ↦ ?_⟩
    obtain ⟨ha, hb⟩ := (isCondKernel_binary_iff η).1 hη
    obtain ⟨ha', hb'⟩ := (isCondKernel_binary_iff η').1 hη'
    rw [fst_condExpJointLaw]
    filter_upwards [ae_eq_on_cell hm hs h₁ ha ha', ae_eq_on_cell hm hc h₂ hb hb']
      with a ha hb
    exact (em (a ∈ s)).elim ha hb

/-- Intrinsic criterion for the class. Each infinite cell has exactly two measurable
events modulo null sets, the empty event and the entire cell. -/
theorem hasUniqueCondKernel_binary_iff_eventClasses :
    (condExpJointLaw μ hm).HasUniqueCondKernel ↔
      (μ s = ∞ → (μ.restrict s).eventClasses.encard = 2) ∧
      (μ sᶜ = ∞ → (μ.restrict sᶜ).eventClasses.encard = 2) := by
  rw [hasUniqueCondKernel_binary_iff]
  have e (t : Set Ω) :
      (μ t ≠ ∞ ∨ ∃ P : Measure Ω, IsProbabilityMeasure P ∧ IsZeroOneMeasure P ∧
        ∞ • P = μ.restrict t) ↔ (μ t = ∞ → (μ.restrict t).eventClasses.encard = 2) := by
    by_cases ht : μ t = ∞
    · simpa only [ht, ne_eq, not_true_eq_false, false_or, true_implies] using
        Measure.zeroOneFactor_iff_encard_eventClasses_eq_two (μ.restrict t)
          (by rwa [Measure.restrict_apply_univ])
    simp [ht]
  exact and_congr (e s) (e sᶜ)

open SigmaAlgebra in
/-- Countable generation forces a zero-one probability to be Dirac, even if measurable
sets do not separate points. The point need not be unique. -/
theorem _root_.MeasureTheory.IsZeroOneMeasure.exists_eq_dirac_of_countablyGenerated
    [CountablyGenerated Ω] (P : Measure Ω) [IsProbabilityMeasure P] [IsZeroOneMeasure P] :
    ∃ x, P = Measure.dirac x := by
  let C := generateSetAlgebra (countableGeneratingSet Ω)
  have hc : C.Countable := countable_generateSetAlgebra countable_countableGeneratingSet
  have hg : mΩ = generateFrom C :=
    (generateFrom_generateSetAlgebra_eq.trans generateFrom_countableGeneratingSet).symm
  have h : ∀ᵐ x ∂P, ∀ t ∈ C, P t = Measure.dirac x t := by
    refine (ae_ball_iff hc).mpr fun t ht ↦ ?_
    have hm : MeasurableSet t := by rw [hg]; exact mem_generateFrom ht
    rcases P.zero_one t with h | h
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with x hx
      rw [Measure.dirac_apply' _ hm, indicator_of_notMem hx, h]
    · filter_upwards [(ae_iff.mpr ((prob_compl_eq_zero_iff hm).mpr h) :
        ∀ᵐ x ∂P, x ∈ t)] with x hx
      rw [Measure.dirac_apply_of_mem hx, h]
  obtain ⟨x, hx⟩ := h.exists
  exact ⟨x, ext_of_generate_finite C hg isSetAlgebra_generateSetAlgebra.isPiSystem hx
    (by simp)⟩

end ProbabilityTheory
