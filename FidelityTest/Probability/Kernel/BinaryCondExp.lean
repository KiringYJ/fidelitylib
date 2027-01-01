/-
Copyright (c) 2027 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Counterexamples.CondExpKernelCocountable
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.Kernel.BinaryCondExp

/-!
# Markov disintegration under binary conditioning

Infinite point mass, two infinite atoms and ordinary counting measure distinguish
uniqueness, mere existence and failure of existence. A cocountable probability gives
a unique non-Dirac row on an infinite cell opposite an atom of unit mass.
-/

open MeasureTheory ProbabilityTheory Set SigmaAlgebra
open scoped ENNReal

noncomputable section

namespace BinaryCondExpTest

private lemma dirac_zeroOne {Ω : Type*} [SigmaAlgebra Ω] (a : Ω) :
    IsZeroOneMeasure (Measure.dirac a) := by
  constructor
  intro s hs
  by_cases ha : a ∈ s
  · exact Or.inr (Measure.dirac_apply_of_mem ha)
  · left
    simp [Measure.dirac_apply' _ hs, ha]

example : (condExpJointLaw (∞ • Measure.dirac (0 : ℕ))
    (generateFrom_singleton_le MeasurableSet.univ)).HasUniqueCondKernel := by
  refine hasUniqueCondKernel_binary_iff.mpr ⟨.inr ⟨Measure.dirac 0, inferInstance,
    dirac_zeroOne _, ?_⟩, .inl ?_⟩ <;> simp

private def twoAtoms : Measure Bool := ∞ • (Measure.dirac true + Measure.dirac false)

example : (∃ ξ : @Kernel Bool Bool (generateFrom {univ}) _,
      IsMarkovKernel ξ ∧ (condExpJointLaw twoAtoms
        (generateFrom_singleton_le MeasurableSet.univ)).IsCondKernel ξ) ∧
    ¬ (condExpJointLaw twoAtoms
      (generateFrom_singleton_le MeasurableSet.univ)).HasUniqueCondKernel := by
  constructor
  · refine exists_condKernel_binary_iff.mpr ⟨.inr ⟨?_, ?_⟩,
      .inl (by rw [compl_univ, measure_empty]; exact ENNReal.zero_ne_top)⟩
    · unfold twoAtoms
      infer_instance
    · rw [Measure.restrict_univ]
      intro u _
      rw [twoAtoms, Measure.smul_apply, smul_eq_mul]
      by_cases h : (Measure.dirac true + Measure.dirac false) u = 0
      · exact .inl (by rw [h, mul_zero])
      · exact .inr (ENNReal.top_mul h)
  · intro h
    obtain hfin | ⟨P, hP, hz, he⟩ := (hasUniqueCondKernel_binary_iff.mp h).1
    · simp [twoAtoms] at hfin
    rw [Measure.restrict_univ] at he
    have hp (b : Bool) : P {b} = 1 := by
      refine (P.zero_one _).resolve_left fun hb ↦ ?_
      have hm := congrArg (fun μ : Measure Bool ↦ μ {b}) he
      cases b <;> simp [twoAtoms, hb] at hm
    have hc := prob_compl_eq_zero_iff (measurableSet_singleton true) |>.mpr (hp true)
    have : P {false} = 0 := measure_mono_null (by simp) hc
    exact zero_ne_one (this.symm.trans (hp false))

example : ¬ ∃ ξ : @Kernel ℕ ℕ (generateFrom {univ}) _,
    IsMarkovKernel ξ ∧ (condExpJointLaw Measure.count
      (generateFrom_singleton_le MeasurableSet.univ)).IsCondKernel ξ := by
  intro h
  obtain hfin | ⟨_, hp⟩ := (exists_condKernel_binary_iff.mp h).1
  · exact hfin (Measure.count_apply_infinite infinite_univ)
  specialize hp {0} (measurableSet_singleton 0)
  simp at hp

open Counterexample.CondExpKernelCocountable

private lemma cocountable_zeroOne : IsZeroOneMeasure oneOnCocountable := by
  constructor
  intro s hs
  exact (measurableSet_iff.mp hs).imp oneOnCocountable_of_countable
    oneOnCocountable_of_countable_compl

private def mixed (a : CountableCocountable) :=
  ∞ • oneOnCocountable + Measure.dirac a

private lemma singleton_meas (a : CountableCocountable) : MeasurableSet {a} :=
  measurableSet_iff.mpr (.inl (countable_singleton _))

private lemma mixed_restrict (a : CountableCocountable) :
    (mixed a).restrict {a}ᶜ = ∞ • oneOnCocountable := by
  classical
  have he : oneOnCocountable.restrict {a}ᶜ = oneOnCocountable :=
    Measure.restrict_eq_self_of_ae_mem
      (measure_eq_zero_iff_ae_notMem.mp (oneOnCocountable_of_countable (countable_singleton a)))
  rw [mixed, Measure.restrict_add, Measure.restrict_smul, he,
    restrict_dirac' (singleton_meas a).compl]
  simp

example (a : CountableCocountable) :
    (condExpJointLaw (mixed a)
      (generateFrom_singleton_le (singleton_meas a).compl)).HasUniqueCondKernel := by
  refine hasUniqueCondKernel_binary_iff.mpr ⟨.inr ⟨oneOnCocountable, inferInstance,
    cocountable_zeroOne, (mixed_restrict a).symm⟩, .inl ?_⟩
  rw [compl_compl, mixed, Measure.add_apply, Measure.smul_apply,
    oneOnCocountable_of_countable (countable_singleton a),
    Measure.dirac_apply_of_mem (mem_singleton a)]
  simp

example (a : CountableCocountable)
    (ξ : @Kernel CountableCocountable CountableCocountable (generateFrom {{a}ᶜ}) _)
    [IsMarkovKernel ξ] (hξ : (condExpJointLaw (mixed a)
      (generateFrom_singleton_le (singleton_meas a).compl)).IsCondKernel ξ)
    (b : CountableCocountable) (hb : b ≠ a) :
    ξ b = oneOnCocountable ∧ ∀ c, ξ b ≠ Measure.dirac c := by
  have he := ((isCondKernel_binary_iff ξ).mp hξ).1 b hb
  have ht : mixed a {a}ᶜ = ∞ := by
    rw [← Measure.restrict_apply_univ, mixed_restrict, Measure.smul_apply, measure_univ]
    simp
  rw [mixed_restrict, ht] at he
  have hn := Measure.top_smul_eq_top_smul_iff.mp he
  constructor
  · ext s hs
    rcases measurableSet_iff.mp hs with h | h
    · rw [oneOnCocountable_of_countable h]
      exact (hn s).mpr (oneOnCocountable_of_countable h)
    · rw [oneOnCocountable_of_countable_compl h]
      exact (prob_compl_eq_zero_iff hs).mp ((hn sᶜ).mpr (oneOnCocountable_of_countable h))
  · intro c h
    have hz := (hn {c}).mpr (oneOnCocountable_of_countable (countable_singleton c))
    rw [h, Measure.dirac_apply_of_mem (mem_singleton c)] at hz
    exact one_ne_zero hz

end BinaryCondExpTest
