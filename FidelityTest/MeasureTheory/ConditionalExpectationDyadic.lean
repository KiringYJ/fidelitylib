/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Dyadic

/-! Conditioning a function whose completed integral lies outside the target. -/

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- The full σ-algebra needs neither completeness nor σ-finiteness.
example {α : Type*} {m : SigmaAlgebra α} {μ : Measure[m] α} {f : α → E}
    (hf : Integrable f μ) : μ[f | m] = f :=
  condExp_of_aestronglyMeasurable _ hf.aestronglyMeasurable

-- Full conditioning determines the class of the function. The whole-space equation
-- rules out every candidate for trivial conditioning, even before requiring uniqueness.
private theorem conditioning_of_not_bochnerIntegralExists {α : Type*}
    {m : SigmaAlgebra α} {μ : Measure[m] α} [IsProbabilityMeasure μ] {f : α → E}
    (hf : Integrable f μ) (h : ¬ BochnerIntegralExists f μ) :
    (∃ hfull : HasUniqueCondExp m μ f, condExp m μ f hfull = f) ∧
      ¬ ∃ g, IsCondExp ⊥ μ f g := by
  have hs := isCondExp_self hf.aestronglyMeasurable
  have hfull := HasUniqueCondExp.of_isCondExp le_rfl hf hs
  refine ⟨⟨hfull, hs.condExp_eq hfull⟩, ?_⟩
  rintro ⟨g, hg⟩
  exact h ((hasUniqueCondExp_bot_iff hf).mp (.of_isCondExp bot_le hf hg))

-- The same bounded function witnesses both outcomes in every incomplete space.
example (hE : ¬ CompleteSpace E) :
    ∃ (μ : Measure ℕ) (f : ℕ → E), IsProbabilityMeasure μ ∧
      (∀ n : ℕ, μ.real {n} = (1 / 2 : ℝ) ^ (n + 1)) ∧
      Bornology.IsBounded (Set.range f) ∧ Integrable f μ ∧ ¬ BochnerIntegralExists f μ ∧
      (∃ hfull : HasUniqueCondExp ⊤ μ f, condExp ⊤ μ f hfull = f) ∧
      ¬ ∃ g, IsCondExp ⊥ μ f g := by
  obtain ⟨μ, hμ, hw⟩ := exists_probabilityMeasure_dyadic
  have h := mt (completeSpace_iff_bochnerIntegralExists_dyadic E hw).mpr hE
  obtain ⟨f, hf⟩ := not_forall.mp h
  obtain ⟨hb, hnot⟩ := not_imp.mp hf
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  have hi : Integrable f μ :=
    ⟨.of_discrete, .of_bounded (ae_of_all _ (fun n ↦ hC _ (Set.mem_range_self n)))⟩
  exact ⟨μ, f, hμ, hw, hb, hi, hnot, conditioning_of_not_bochnerIntegralExists hi hnot⟩

-- Integrability on a probability space alone cannot discharge this obligation.
/-- error: this function needs a proof `HasUniqueCondExp m μ f` -/
#guard_msgs (substring := true) in
noncomputable example {μ : Measure ℕ} [IsProbabilityMeasure μ] {f : ℕ → E}
    (hf : Integrable f μ) : (ae μ).Germ E := μ[f | ⊥]
