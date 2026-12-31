/-
Copyright (c) 2027 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne
public import Mathlib.Probability.Kernel.WithDensity

/-!
# Probability kernels determined by their null sets

A Markov kernel which agrees almost everywhere with every Markov kernel with the same
rowwise null sets is almost everywhere Dirac on a standard Borel target. Doubling the
weight of a single measurable set and normalizing detects every intermediate probability.
-/

public section

open MeasureTheory Set SigmaAlgebra
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {B X Ω : Type*} [SigmaAlgebra B] [SigmaAlgebra X] [SigmaAlgebra Ω]

private lemma ae_zero_one_of_forall_tilt (P : Kernel X Ω) [IsMarkovKernel P]
    (μ : Measure B) (f : B → X)
    (h : ∀ Q : Kernel X Ω, IsMarkovKernel Q → (∀ x, P x ≪ Q x ∧ Q x ≪ P x) →
      ∀ᵐ b ∂μ, P (f b) = Q (f b))
    {s : Set Ω} (hs : MeasurableSet s) : ∀ᵐ b ∂μ, P (f b) s = 0 ∨ P (f b) s = 1 := by
  let c (x : X) := (1 + P x s)⁻¹
  have hc : Measurable c := (measurable_const.add (P.measurable_coe hs)).inv
  have htop (x : X) : 1 + P x s ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
    measure_ne_top _ _⟩
  let Q := (P + P.restrict hs).withDensity (fun x _ ↦ c x) (measurable_withDensity_const _ hc)
  have hQ (x : X) (t : Set Ω) : Q x t = c x * (P x t + P x (t ∩ s)) := by
    rw [show Q x = c x • (P x + (P x).restrict s) from MeasureTheory.withDensity_const _,
      Measure.smul_apply, smul_eq_mul, Measure.add_apply, Measure.restrict_apply' hs]
  have hprob : IsMarkovKernel Q := ⟨fun x ↦ ⟨by
    rw [hQ, univ_inter, measure_univ]
    exact ENNReal.inv_mul_cancel (by simp) (htop x)⟩⟩
  have hnull (x : X) (t : Set Ω) : Q x t = 0 ↔ P x t = 0 := by
    rw [hQ, mul_eq_zero, or_iff_right (ENNReal.inv_ne_zero.mpr (htop x)), add_eq_zero]
    exact and_iff_left_of_imp (measure_mono_null inter_subset_left)
  have he := h Q hprob fun x ↦ ⟨fun t ↦ (hnull x t).mp, fun t ↦ (hnull x t).mpr⟩
  filter_upwards [he] with b hb
  let x := f b
  have hx : P x = Q x := hb
  by_cases hz : P x sᶜ = 0
  · exact Or.inr ((prob_compl_eq_zero_iff hs).mp hz)
  have hmass : Q x sᶜ = P x sᶜ := by rw [hx]
  rw [hQ, compl_inter_self, measure_empty, add_zero] at hmass
  have hone : c x = 1 := (ENNReal.mul_left_inj hz (measure_ne_top _ _)).mp
    (hmass.trans (one_mul _).symm)
  exact Or.inl ((ENNReal.add_right_inj ENNReal.one_ne_top).mp
    ((ENNReal.inv_eq_one.mp hone).trans (add_zero _).symm))

/-- A Markov kernel into a standard Borel space has almost everywhere Dirac rows along `f`
if it agrees almost everywhere along `f` with every Markov kernel having the same row null sets. -/
theorem ae_eq_dirac_of_forall_tilt [StandardBorelSpace Ω] (P : Kernel X Ω) [IsMarkovKernel P]
    (μ : Measure B) (f : B → X)
    (h : ∀ Q : Kernel X Ω, IsMarkovKernel Q → (∀ x, P x ≪ Q x ∧ Q x ≪ P x) →
      ∀ᵐ b ∂μ, P (f b) = Q (f b)) :
    ∀ᵐ b ∂μ, ∃ y, P (f b) = Measure.dirac y := by
  filter_upwards [ae_all_iff.mpr fun n ↦
    ae_zero_one_of_forall_tilt P μ f h (measurableSet_natGeneratingSequence (α := Ω) n)] with b hx
  let x := f b
  have : IsZeroOneMeasure (P x) := by
    constructor
    intro s hs
    rw [← generateFrom_natGeneratingSequence Ω] at hs
    refine generateFrom_induction (range (natGeneratingSequence Ω))
      (fun t _ ↦ P x t = 0 ∨ P x t = 1) ?_ (Or.inl measure_empty) ?_ ?_ hs
    · rintro _ ⟨n, rfl⟩
      exact hx n
    · intro t ht ih
      rw [generateFrom_natGeneratingSequence] at ht
      rw [prob_compl_eq_zero_iff ht, prob_compl_eq_one_iff ht]
      exact ih.symm
    · intro f _ ih
      by_cases hz : ∀ n, P x (f n) = 0
      · exact Or.inl (measure_iUnion_null hz)
      push Not at hz
      obtain ⟨n, hn⟩ := hz
      exact Or.inr (le_antisymm prob_le_one <|
        ((ih n).resolve_left hn).symm.le.trans (measure_mono <| subset_iUnion f n))
  exact IsZeroOneMeasure.exists_eq_dirac

end ProbabilityTheory.Kernel
