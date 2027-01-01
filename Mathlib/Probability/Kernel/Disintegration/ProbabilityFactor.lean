/-
Copyright (c) 2027 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Probability factors of a measure

To disintegrate over a single conditioning cell of mass `ν univ`, one needs a probability
`P` such that `ν univ • P = ν`. A positive finite cell determines its normalized restriction.
An infinite cell determines only the null sets of the row. It admits a row exactly when
its measure is s-finite and takes only the values zero and infinity. The row is then
unique exactly when it is a zero-one probability. No separation property of the target is
needed. A null cell imposes no restriction on the row and is ignored for uniqueness.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {Ω : Type*} [SigmaAlgebra Ω]

/-- Infinite multiples of two measures agree exactly when their null sets agree. -/
theorem top_smul_eq_top_smul_iff {P Q : Measure Ω} :
    ∞ • P = ∞ • Q ↔ ∀ s, P s = 0 ↔ Q s = 0 := by
  constructor
  · intro h s
    have he := congrArg (fun μ : Measure Ω ↦ μ s = 0) h
    simpa using he
  · intro h
    ext s
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    by_cases hs : P s = 0
    · rw [hs, (h s).mp hs]
    · rw [ENNReal.top_mul hs, ENNReal.top_mul (mt (h s).mpr hs)]

private theorem unique_probabilityFactor_of_finite (ν : Measure Ω)
    (h₀ : ν univ ≠ 0) (hν : ν univ ≠ ∞) :
    ∃! P : Measure Ω, IsProbabilityMeasure P ∧ ν univ • P = ν := by
  refine ⟨(ν univ)⁻¹ • ν, ⟨⟨?_⟩, ?_⟩, ?_⟩
  · rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h₀ hν]
  · rw [smul_smul, ENNReal.mul_inv_cancel h₀ hν, one_smul]
  · rintro P ⟨_, hP⟩
    conv_rhs => arg 2; rw [← hP]
    rw [smul_smul, ENNReal.inv_mul_cancel h₀ hν, one_smul]

/-- A probability row exists on every finite cell of a nonempty target. On an infinite
cell, purity and s-finiteness are jointly necessary and sufficient. -/
theorem exists_probabilityFactor_iff [Nonempty Ω] (ν : Measure Ω) :
    (∃ P : Measure Ω, IsProbabilityMeasure P ∧ ν univ • P = ν) ↔
      ν univ ≠ ∞ ∨ (SFinite ν ∧ ∀ s, MeasurableSet s → ν s = 0 ∨ ν s = ∞) := by
  constructor
  · rintro ⟨P, hP, he⟩
    by_cases hν : ν univ = ∞
    · rw [hν] at he
      right
      rw [← he]
      refine ⟨inferInstance, fun s _ ↦ ?_⟩
      rw [smul_apply, smul_eq_mul]
      by_cases hs : P s = 0
      · exact Or.inl (by rw [hs, mul_zero])
      · exact Or.inr (ENNReal.top_mul hs)
    · exact Or.inl hν
  · intro h
    by_cases h₀ : ν univ = 0
    · obtain ⟨x⟩ := ‹Nonempty Ω›
      exact ⟨dirac x, inferInstance, by rw [h₀, zero_smul, (measure_univ_eq_zero.mp h₀)]⟩
    by_cases hν : ν univ = ∞
    · obtain ⟨hfin, hpure⟩ := h.resolve_left (not_not.mpr hν)
      obtain ⟨ρ, hρ, hνρ, hρν⟩ := exists_isFiniteMeasure_absolutelyContinuous ν
      have hρ₀ : ρ univ ≠ 0 := mt (@hνρ univ) h₀
      refine ⟨(ρ univ)⁻¹ • ρ, ⟨?_⟩, ?_⟩
      · rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hρ₀ (measure_ne_top _ _)]
      · rw [hν, smul_smul, ENNReal.top_mul (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))]
        ext s hs
        rw [smul_apply, smul_eq_mul]
        rcases hpure s hs with hz | ht
        · rw [hρν hz, mul_zero, hz]
        · rw [ENNReal.top_mul (mt (@hνρ s) (ht ▸ ENNReal.top_ne_zero)), ht]
    · exact (unique_probabilityFactor_of_finite ν h₀ hν).exists

/-- Doubling the weight of one measurable set and normalizing preserves null sets.
If this cannot change the probability, the event has probability zero or one. -/
private theorem zeroOne_of_unique_null_sets (P : Measure Ω) [IsProbabilityMeasure P]
    (h : ∀ Q : Measure Ω, IsProbabilityMeasure Q → ∞ • Q = ∞ • P → Q = P) :
    IsZeroOneMeasure P := by
  constructor
  intro s hs
  let c := (1 + P s)⁻¹
  have ht : 1 + P s ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, measure_ne_top _ _⟩
  let Q := c • (P + P.restrict s)
  have hQ (t : Set Ω) : Q t = c * (P t + P (t ∩ s)) := by
    rw [show Q = c • (P + P.restrict s) from rfl, smul_apply, smul_eq_mul, add_apply,
      restrict_apply' hs]
  have hprob : IsProbabilityMeasure Q := ⟨by
    rw [hQ, univ_inter, measure_univ]
    exact ENNReal.inv_mul_cancel (by simp) ht⟩
  have he : Q = P := by
    apply h Q hprob
    rw [top_smul_eq_top_smul_iff]
    intro t
    rw [hQ, mul_eq_zero, or_iff_right (ENNReal.inv_ne_zero.mpr ht), add_eq_zero]
    exact and_iff_left_of_imp (measure_mono_null inter_subset_left)
  by_cases hz : P sᶜ = 0
  · exact Or.inr ((prob_compl_eq_zero_iff hs).mp hz)
  have hmass : Q sᶜ = P sᶜ := by rw [he]
  rw [hQ, compl_inter_self, measure_empty, add_zero] at hmass
  have hone : c = 1 := (ENNReal.mul_left_inj hz (measure_ne_top _ _)).mp
    (hmass.trans (one_mul _).symm)
  exact Or.inl ((ENNReal.add_right_inj ENNReal.one_ne_top).mp
    ((ENNReal.inv_eq_one.mp hone).trans (add_zero _).symm))

/-- Ignoring null cells, the probability factor is unique exactly on finite cells and
infinite multiples of zero-one probabilities. -/
theorem unique_probabilityFactor_iff (ν : Measure Ω) :
    (ν univ = 0 ∨ ∃! P : Measure Ω, IsProbabilityMeasure P ∧ ν univ • P = ν) ↔
      ν univ ≠ ∞ ∨ ∃ P : Measure Ω, IsProbabilityMeasure P ∧ IsZeroOneMeasure P ∧ ∞ • P = ν := by
  by_cases hν : ν univ = ∞
  · rw [hν, or_iff_right ENNReal.top_ne_zero, or_iff_right (not_not.mpr rfl)]
    constructor
    · rintro ⟨P, ⟨hP, he⟩, hu⟩
      exact ⟨P, hP, zeroOne_of_unique_null_sets P fun Q hQ h ↦ hu Q ⟨hQ, h.trans he⟩, he⟩
    · rintro ⟨P, hP, hz, he⟩
      refine ⟨P, ⟨hP, he⟩, ?_⟩
      rintro Q ⟨hQ, he'⟩
      have hnull := top_smul_eq_top_smul_iff.mp (he.trans he'.symm)
      ext s hs
      rcases P.zero_one s with h | h
      · exact ((hnull s).mp h).trans h.symm
      · exact ((prob_compl_eq_zero_iff hs).mp
          ((hnull sᶜ).mp ((prob_compl_eq_zero_iff hs).mpr h))).trans h.symm
  · refine iff_of_true ?_ (Or.inl hν)
    exact or_iff_not_imp_left.mpr fun h₀ ↦ unique_probabilityFactor_of_finite ν h₀ hν

end MeasureTheory.Measure
