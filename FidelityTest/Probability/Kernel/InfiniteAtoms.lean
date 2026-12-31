/-
Copyright (c) 2027 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Counterexamples.CondKernel
import Mathlib.Probability.Kernel.Disintegration.SFinite

/-!
# Conditional laws over a single atom of infinite mass

Two infinite atoms admit every strictly positive Bernoulli law, whereas ordinary counting
has finite positive mass on a singleton.
-/

open MeasureTheory ProbabilityTheory Set Counterexample.CondKernel
open scoped ENNReal

noncomputable section

namespace InfiniteAtoms

-- The Markov class is unique. Even a finite disintegrator can lie outside that class.
example : infDirac.HasUniqueCondKernel ∧
    infDirac.IsCondKernel (Kernel.const Unit ((2 : ℝ≥0∞) • Measure.dirac (0 : ℝ))) ∧
    Kernel.const Unit ((2 : ℝ≥0∞) • Measure.dirac (0 : ℝ)) ∉ infDirac.condKernel :=
  ⟨inferInstance, isCondKernel_two_smul_infDirac, const_two_smul_dirac_not_mem_condKernel_infDirac⟩

private abbrev twoAtoms : Measure (Unit × ℝ) :=
  ∞ • (Measure.dirac ((), (0 : ℝ)) + Measure.dirac ((), 1))

private lemma fst_twoAtoms : twoAtoms.fst = ∞ • Measure.dirac () := by
  rw [twoAtoms, Measure.fst, Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_add _ _ measurable_fst, Measure.map_dirac' measurable_fst,
    Measure.map_dirac' measurable_fst]
  change ∞ • (Measure.dirac () + Measure.dirac ()) = _
  rw [← two_smul ℝ≥0∞, smul_smul, ENNReal.top_mul two_ne_zero]

private abbrev bernoulli (p q : ℝ≥0∞) : Kernel Unit ℝ :=
  Kernel.const Unit (p • Measure.dirac 0 + q • Measure.dirac 1)

example (p q : ℝ≥0∞) (hp : p ≠ 0) (hq : q ≠ 0) (hs : p + q = 1) :
    IsMarkovKernel (bernoulli p q) ∧ twoAtoms.IsCondKernel (bernoulli p q) ∧
      bernoulli p q () {0} = p := by
  have hm : IsMarkovKernel (bernoulli p q) := ⟨fun _ ↦ ⟨by simp [bernoulli, hs]⟩⟩
  refine ⟨hm, .of_compProd_eq fst_twoAtoms ?_, by simp [bernoulli]⟩
  rw [Measure.compProd_smul_left, bernoulli, Measure.dirac_unit_compProd_const,
    Measure.map_add _ _ measurable_prodMk_left,
    Measure.map_smul _ measurable_prodMk_left.aemeasurable,
    Measure.map_smul _ measurable_prodMk_left.aemeasurable,
    Measure.map_dirac' measurable_prodMk_left, Measure.map_dirac' measurable_prodMk_left,
    smul_add, smul_smul, smul_smul, ENNReal.top_mul hp,
    ENNReal.top_mul hq, twoAtoms, smul_add]

private abbrev counting := (Measure.count : Measure (Unit × ℕ))

private lemma fst_counting : counting.fst {()} = ∞ := by
  rw [show ({()} : Set Unit) = univ by ext; simp, Measure.fst_univ]
  exact Measure.count_apply_infinite infinite_univ

-- The singleton lies in the infinite strip but has finite positive joint mass.
private lemma counting_obstruction : {((), 0)} ⊆ Prod.fst ⁻¹' counting.fst.sigmaFiniteSetᶜ ∧
    counting {((), 0)} = 1 := by
  refine ⟨singleton_subset_iff.mpr ?_, Measure.count_singleton _⟩
  intro hx
  change () ∈ counting.fst.sigmaFiniteSet at hx
  have h := measure_singleton_lt_top (a := ())
    (μ := counting.fst.restrict counting.fst.sigmaFiniteSet)
  rw [Measure.restrict_apply (measurableSet_singleton ()), singleton_inter_of_mem hx,
    fst_counting] at h
  exact h.false

example : ¬ (Kernel.const Unit counting).IsZeroOrTopOnInfiniteStrip := by
  intro h
  have he : counting {((), 0)} = 0 ∨ counting {((), 0)} = ∞ :=
    h () _ (measurableSet_singleton _) counting_obstruction.1
  simp [counting_obstruction.2] at he

example (P : Kernel Unit ℕ) : ¬ counting.IsCondKernel P := by
  intro h
  have he := congrArg (fun ν : Measure (Unit × ℕ) ↦ ν ({()} ×ˢ {0}))
    (counting.disintegrate P)
  rw [Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _),
    singleton_prod_singleton, Measure.count_singleton] at he
  change ∫⁻ _ in {()}, P () {0} ∂counting.fst = 1 at he
  rw [setLIntegral_const, fst_counting] at he
  by_cases h0 : P () {0} = 0
  · simp [h0] at he
  · rw [ENNReal.mul_top h0] at he
    exact ENNReal.top_ne_one he

end InfiniteAtoms
