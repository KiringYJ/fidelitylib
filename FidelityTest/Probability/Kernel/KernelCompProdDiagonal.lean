/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.SigmaAlgebra.Card
import Mathlib.Probability.Kernel.Composition.CompProd

/-!
# Fiberwise composition-products need not form a kernel

Counting on a non-Borel set and a moving deterministic output give the indicator
of that set when tested on the diagonal.
-/

open MeasureTheory ProbabilityTheory Set
open Cardinal SigmaAlgebra in
theorem KernelCompProdDiagonal.exists_nonBorel_real : ∃ T : Set ℝ, ¬ MeasurableSet T := by
  by_contra! h
  have hcard := cardinal_measurableSet_le_continuum
    ((le_aleph0_iff_set_countable.mpr
      (countable_countableGeneratingSet (α := ℝ))).trans aleph0_le_continuum)
  have hall : (↑(inferInstance : SigmaAlgebra ℝ) : Set (Set ℝ)) = Set.univ :=
    eq_univ_of_forall h
  rw [generateFrom_countableGeneratingSet, hall, mk_univ, mk_set, mk_real] at hcard
  exact (cantor _).not_ge hcard

example :
    let η := Kernel.deterministic (Prod.fst : ℝ × ℝ → ℝ) measurable_fst
    ∃ κ : Kernel ℝ ℝ, (∀ a, (κ a).HasCompProd (Kernel.sectR η a)) ∧ ¬ κ.HasCompProd η := by
  intro η
  obtain ⟨T, hT⟩ := KernelCompProdDiagonal.exists_nonBorel_real
  let κ := Kernel.const ℝ (Measure.count.restrict T)
  refine ⟨κ, fun a ↦ ?_, ?_⟩
  · unfold η
    infer_instance
  intro h
  have heval (x : ℝ) : (κ ⊗ₖ η) x (diagonal ℝ) = 1 ↔ x ∈ T := by
    unfold η
    rw [Kernel.compProd_deterministic_apply measurable_fst measurableSet_diagonal]
    change Measure.count.restrict T {x} = 1 ↔ x ∈ T
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    by_cases hx : x ∈ T
    · rw [singleton_inter_of_mem hx, Measure.count_singleton]
      exact iff_of_true rfl hx
    · rw [singleton_inter_eq_empty.mpr hx, measure_empty]
      exact iff_of_false zero_ne_one hx
  have hset : T = (fun x ↦ (κ ⊗ₖ η) x (diagonal ℝ)) ⁻¹' {1} :=
    Set.ext fun x ↦ (heval x).symm
  apply hT
  rw [hset]
  exact (κ ⊗ₖ η).measurable_coe measurableSet_diagonal (measurableSet_singleton _)
