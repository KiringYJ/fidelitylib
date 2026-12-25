/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.MeasureTheory.Integral.Bochner.Dyadic
import Mathlib.MeasureTheory.Integral.Bochner.FiniteEvent

/-!
The dyadic average of the unit vectors of `c₀₀` has every coordinate nonzero.
The target inherits the ℓ¹ norm, so each coordinate projection is continuous.
-/

noncomputable section

open MeasureTheory Set UniformSpace
open scoped lp

private def finiteSequences : Submodule ℝ ℓ¹(ℕ, ℝ) where
  carrier := {x | Memℓp (⇑x) 0}
  zero_mem' := zero_memℓp
  add_mem' := fun hx hy ↦ Memℓp.add hx hy
  smul_mem' := fun c _ hx ↦ Memℓp.const_smul hx c

private def basisVector (n : ℕ) : finiteSequences :=
  ⟨lp.single 1 n (1 : ℝ), lp.memℓp (lp.single (E := fun _ : ℕ ↦ ℝ) 0 n 1)⟩

private lemma norm_basisVector (n : ℕ) : ‖basisVector n‖ = 1 := by
  change ‖lp.single (E := fun _ : ℕ ↦ ℝ) 1 n 1‖ = 1
  rw [lp.norm_single zero_lt_one, norm_one]

variable {μ : Measure ℕ} [IsProbabilityMeasure μ]

private lemma integrable_basisVector : Integrable basisVector μ :=
  ⟨.of_discrete, .of_bounded (ae_of_all _ fun n ↦ (norm_basisVector n).le)⟩

private lemma no_basis_average (hμ : ∀ n : ℕ, μ.real {n} = (1 / 2 : ℝ) ^ (n + 1)) :
    ¬BochnerIntegralExists basisVector μ := by
  rintro ⟨v, hv⟩
  have hb : Bornology.IsBounded (range basisVector) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, forall_mem_range.mpr fun n ↦ (norm_basisVector n).le⟩
  have hs := (hasBochnerIntegral_dyadic_iff hμ hb).mp hv
  have hfinite : Set.Finite {n | v.val n ≠ 0} := memℓp_zero_iff.mp v.property
  obtain ⟨k, hk⟩ := hfinite.exists_notMem
  let πk := (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 k).comp finiteSequences.subtypeL
  have he (n : ℕ) : πk (basisVector n) = if n = k then 1 else 0 := by
    change lp.single (E := fun _ : ℕ ↦ ℝ) 1 n 1 k = _
    by_cases hn : n = k
    · subst n
      rw [lp.single_apply_self, ite_eq_left rfl]
    · rw [lp.single_apply_ne _ _ _ (Ne.symm hn), ite_eq_right hn]
  have hcoord : πk v = (1 / 2 : ℝ) ^ (k + 1) := by
    apply (hs.mapL πk).unique
    refine (hasSum_ite_eq k _).congr_fun fun n ↦ ?_
    simp only [map_smul, he, smul_eq_mul]
    by_cases h : n = k
    · subst n
      simp
    · simp [h]
  apply hk
  change πk v ≠ 0
  rw [hcoord]
  positivity

-- Even the canonical linear isometry fails to reflect existence.
example : ∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧ Integrable basisVector μ ∧
    ¬BochnerIntegralExists basisVector μ ∧
    BochnerIntegralExists ((Completion.toComplL :
      finiteSequences →L[ℝ] Completion finiteSequences) ∘ basisVector) μ := by
  obtain ⟨μ, hprob, hμ⟩ := exists_probabilityMeasure_dyadic
  refine ⟨μ, hprob, integrable_basisVector, no_basis_average hμ, ?_⟩
  have lift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℕ → E}
      (hf : Integrable f μ) :
      BochnerIntegralExists ((Completion.toComplL : E →L[ℝ] Completion E) ∘ f) μ :=
    ((Completion.toComplL : E →L[ℝ] Completion E).integrable_comp hf).bochnerIntegralExists
  exact lift (integrable_basisVector (μ := μ))

example : ¬CompleteSpace finiteSequences := by
  intro h
  obtain ⟨μ, _, hμ⟩ := exists_probabilityMeasure_dyadic
  exact no_basis_average hμ integrable_basisVector.bochnerIntegralExists

private lemma constant_average (v : finiteSequences) :
    HasBochnerIntegral (fun _ : ℕ ↦ v) v μ := by
  let A : μ.FiniteEvent := .ofSet univ .univ (measure_ne_top _ _)
  simpa [A] using A.hasBochnerIntegral_indicator v

example : basisVector 0 ≠ 0 ∧ HasBochnerIntegral (fun _ : ℕ ↦ basisVector 0) (basisVector 0) μ :=
  ⟨norm_pos_iff.mp (by rw [norm_basisVector]; exact zero_lt_one), constant_average _⟩

-- The mass at zero equals the remaining mass, so cancellation gives a genuine zero integral.
example (hμ : ∀ n : ℕ, μ.real {n} = (1 / 2 : ℝ) ^ (n + 1)) :
    HasBochnerIntegral (fun n : ℕ ↦ if n = 0 then basisVector 0 else -basisVector 0) 0 μ := by
  let v := basisVector 0
  let A : μ.FiniteEvent := .ofSet {0} (.singleton 0) (measure_ne_top _ _)
  have h : HasBochnerIntegral (({0} : Set ℕ).indicator fun _ ↦ (2 : ℝ) • v) v μ := by
    simpa [A, hμ, smul_smul] using A.hasBochnerIntegral_indicator ((2 : ℝ) • v)
  have hzero := h.sub (constant_average v)
  rw [sub_self] at hzero
  refine hzero.congr (ae_of_all _ fun n ↦ ?_)
  by_cases hn : n = 0 <;> simp [hn, two_smul, v]

end
