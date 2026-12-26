/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import FidelityTest.MeasureTheory.DyadicBasis
import Mathlib.MeasureTheory.Integral.Bochner.EvaluateMeasure

/-!
The dyadic average of the unit vectors of `c₀₀` has every coordinate nonzero.
The target inherits the ℓ¹ norm, so each coordinate projection is continuous.
-/

noncomputable section

open MeasureTheory Set UniformSpace
open FidelityTest.DyadicBasis

variable {μ : Measure ℕ} [IsProbabilityMeasure μ]

private lemma integrable_basisVector : Integrable basisVector μ :=
  ⟨.of_discrete, .of_bounded (ae_of_all _ fun n ↦ (norm_basisVector n).le)⟩

private lemma no_basis_average (hμ : ∀ n : ℕ, μ.real {n} = (1 / 2 : ℝ) ^ (n + 1)) :
    ¬BochnerIntegralExists basisVector μ := by
  rintro ⟨v, hv⟩
  have hb : Bornology.IsBounded (range basisVector) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, forall_mem_range.mpr fun n ↦ (norm_basisVector n).le⟩
  exact not_summable_basisVector ((hasBochnerIntegral_dyadic_iff hμ hb).mp hv).summable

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
private lemma cancellation (hμ : ∀ n : ℕ, μ.real {n} = (1 / 2 : ℝ) ^ (n + 1)) :
    HasBochnerIntegral (fun n : ℕ ↦ if n = 0 then basisVector 0 else -basisVector 0) 0 μ := by
  let v := basisVector 0
  let A : μ.FiniteEvent := .ofSet {0} (.singleton 0) (measure_ne_top _ _)
  have h : HasBochnerIntegral (({0} : Set ℕ).indicator fun _ ↦ (2 : ℝ) • v) v μ := by
    simpa [A, hμ, smul_smul] using A.hasBochnerIntegral_indicator ((2 : ℝ) • v)
  have hzero := h.sub (constant_average v)
  rw [sub_self] at hzero
  refine hzero.congr (ae_of_all _ fun n ↦ ?_)
  by_cases hn : n = 0 <;> simp [hn, two_smul, v]

-- The same integrand fails on the dyadic probability space but succeeds for a point mass.
example (hμ : ∀ n : ℕ, μ.real {n} = (1 / 2 : ℝ) ^ (n + 1)) :
    letI : MeasureSpace ℕ := { volume := μ }
    ¬BochnerIntegralExists basisVector volume ∧
      (∃ h : BochnerIntegralExists basisVector (Measure.dirac 0),
        integral (Measure.dirac 0) basisVector h = basisVector 0) ∧
      (∫ _ : ℕ, basisVector 0) = basisVector 0 ∧
      (∫ _ : ℕ, basisVector 0 ∂μ) = basisVector 0 := by
  let _ : MeasureSpace ℕ := { volume := μ }
  have h := constant_average (μ := μ) (basisVector 0)
  have hd := HasBochnerIntegral.dirac' 0 (show StronglyMeasurable basisVector from .of_discrete)
  exact ⟨no_basis_average hμ, ⟨hd.bochnerIntegralExists, hd.integral_eq⟩,
    h.integral_eq, h.integral_eq⟩

example (hμ : ∀ n : ℕ, μ.real {n} = (1 / 2 : ℝ) ^ (n + 1)) :
    letI : MeasureSpace ℕ := { volume := μ }
    let f := fun n : ℕ ↦ if n = 0 then basisVector 0 else -basisVector 0
    let h : BochnerIntegralExists f μ := (cancellation hμ).bochnerIntegralExists
    (∫ n : ℕ, f n) = 0 ∧ (∫ n, f n ∂μ) = 0 := by
  exact ⟨(cancellation hμ).integral_eq, (cancellation hμ).integral_eq⟩

/-- error: expected a proof of BochnerIntegralExists for this function and measure -/
#guard_msgs (substring := true) in
example (ν : Measure ℕ) (hi : Integrable basisVector ν) : finiteSequences :=
  letI : MeasureSpace ℕ := { volume := ν }
  ∫ n : ℕ, basisVector n

/-- error: expected a proof of BochnerIntegralExists for this function and measure -/
#guard_msgs (substring := true) in
example (ν : Measure ℕ) (hi : Integrable basisVector ν) : finiteSequences :=
  ∫ n, basisVector n ∂ν

end
