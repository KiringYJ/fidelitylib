/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Measure.Count

/-! The kernel composition-product needs only a.e. section integrals. -/

open MeasureTheory ProbabilityTheory

private def sectionFunction (p : ℕ × ℕ) : ℝ := if p.1 = 0 then 0 else 1

-- Every positive index gives a nonintegrable section, yet the outer measure is
-- concentrated on zero, so the product has a genuine zero integral.
example :
    let μ := Measure.dirac (0 : ℕ)
    let κ := Kernel.const ℕ (Measure.count : Measure ℕ)
    ¬BochnerIntegralExists (fun y ↦ sectionFunction (1, y)) (κ 1) ∧
      HasBochnerIntegral sectionFunction 0 (μ ⊗ₘ κ) := by
  intro μ κ
  constructor
  · intro h
    have := (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp
      (show Integrable (fun _ : ℕ ↦ (1 : ℝ)) Measure.count from h.integrable)
    exact measure_ne_top (Measure.count : Measure ℕ) Set.univ
      (Measure.count_apply_infinite Set.infinite_univ)
  · have hs : ∀ᵐ x ∂μ, HasBochnerIntegral (fun y ↦ sectionFunction (x, y)) 0 (κ x) := by
      rw [show μ = Measure.dirac 0 from rfl, ae_dirac_eq, Filter.eventually_pure]
      exact HasBochnerIntegral.zero
    have hf : Integrable sectionFunction (μ ⊗ₘ κ) := by
      refine (Measure.integrable_compProd_iff .of_discrete).mpr
        ⟨hs.mono fun _ hx ↦ hx.integrable, 0, ?_, integrable_zero _ _ _⟩
      rw [show μ = Measure.dirac 0 from rfl, ae_dirac_eq, Filter.eventually_pure]
      exact HasBochnerIntegral.zero.congr (ae_of_all _ fun y ↦ by simp [sectionFunction])
    exact (Measure.hasBochnerIntegral_compProd_iff hf (g := 0) hs).mpr HasBochnerIntegral.zero

-- No completeness or s-finiteness hypothesis is required for ordinary composition.
example {α β E : Type*} [SigmaAlgebra α] [SigmaAlgebra β] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {κ : Kernel α β} {μ : Measure α} {f : β → E} {g : α → E}
    (hf : Integrable f (κ ∘ₘ μ)) (hg : ∀ᵐ x ∂μ, HasBochnerIntegral f (g x) (κ x)) :
    BochnerIntegralExists f (κ ∘ₘ μ) ↔ BochnerIntegralExists g μ :=
  exists_congr fun _ ↦ Measure.hasBochnerIntegral_comp_iff hf hg
