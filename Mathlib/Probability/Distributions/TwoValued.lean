/-
Copyright (c) 2024 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.CondVar


/-!
# Distributions on two values

This file proves a few lemmas about random variables that take at most two values: the integral of
such a random variable, its conditional variance, and its variance.
-/

public section

open MeasureTheory
open scoped ProbabilityTheory

namespace MeasureTheory
variable {Ω : Type*} {m : SigmaAlgebra Ω} {X : Ω → ℝ} {μ : Measure Ω}

/-- An almost surely binary function is the indicator of its one set, so a finite mass
of that set gives its integral even when the whole space has infinite mass. -/
lemma hasBochnerIntegral_of_ae_eq_zero_or_one (hXmeas : AEMeasurable X μ)
    (hX : ∀ᵐ ω ∂μ, X ω = 0 ∨ X ω = 1) (h₁ : μ {ω | X ω = 1} ≠ ⊤) :
    HasBochnerIntegral X (μ.real {ω | X ω = 1}) μ := by
  have hs : NullMeasurableSet {ω | X ω = 1} μ :=
    hXmeas.nullMeasurable (measurableSet_singleton 1)
  refine ((hasBochnerIntegral_indicator_iff₀ hs).mpr (hasBochnerIntegral_one_restrict h₁)).congr ?_
  filter_upwards [hX] with ω hω
  rcases hω with hω | hω <;> simp [hω]

/-- For a binary random variable, integrability is exactly finiteness of the one set. -/
lemma integrable_iff_of_ae_eq_zero_or_one (hXmeas : AEMeasurable X μ)
    (hX : ∀ᵐ ω ∂μ, X ω = 0 ∨ X ω = 1) :
    Integrable X μ ↔ μ {ω | X ω = 1} ≠ ⊤ := by
  refine ⟨fun hi ↦ ?_, fun h₁ ↦ (hasBochnerIntegral_of_ae_eq_zero_or_one hXmeas hX h₁).integrable⟩
  have hs : NullMeasurableSet {ω | X ω = 1} μ :=
    hXmeas.nullMeasurable (measurableSet_singleton 1)
  have hc : IntegrableOn (fun _ ↦ (1 : ℝ)) {ω | X ω = 1} μ :=
    hi.restrict.congr (ae_restrict_mem₀ hs)
  simpa [integrableOn_const_iff, lt_top_iff_ne_top] using hc

lemma integral_of_ae_eq_zero_or_one (hXmeas : AEMeasurable X μ)
    (hX : ∀ᵐ ω ∂μ, X ω = 0 ∨ X ω = 1) (h₁ : μ {ω | X ω = 1} ≠ ⊤ := by finiteness) :
    integral μ X (hasBochnerIntegral_of_ae_eq_zero_or_one hXmeas hX h₁).bochnerIntegralExists =
      μ.real {ω | X ω = 1} :=
  (hasBochnerIntegral_of_ae_eq_zero_or_one hXmeas hX h₁).integral_eq

/-- The integral of one minus a binary function is the mass of its zero set. -/
lemma hasBochnerIntegral_one_sub_of_ae_eq_zero_or_one (hXmeas : AEMeasurable X μ)
    (hX : ∀ᵐ ω ∂μ, X ω = 0 ∨ X ω = 1) (h₀ : μ {ω | X ω = 0} ≠ ⊤) :
    HasBochnerIntegral (fun ω ↦ 1 - X ω) (μ.real {ω | X ω = 0}) μ := by
  simpa [Pi.sub_def] using hasBochnerIntegral_of_ae_eq_zero_or_one
    (aemeasurable_const (b := 1).sub hXmeas)
    (by simpa [sub_eq_zero, or_comm, eq_comm (a := (1 : ℝ))] using hX)
    (by simpa using h₀)

lemma integral_one_sub_of_ae_eq_zero_or_one (hXmeas : AEMeasurable X μ)
    (hX : ∀ᵐ ω ∂μ, X ω = 0 ∨ X ω = 1) (h₀ : μ {ω | X ω = 0} ≠ ⊤ := by finiteness) :
    integral μ (fun ω ↦ 1 - X ω)
        (hasBochnerIntegral_one_sub_of_ae_eq_zero_or_one hXmeas hX h₀).bochnerIntegralExists =
      μ.real {ω | X ω = 0} :=
  (hasBochnerIntegral_one_sub_of_ae_eq_zero_or_one hXmeas hX h₀).integral_eq

end MeasureTheory


namespace ProbabilityTheory
variable {Ω : Type*} {m₀ m : SigmaAlgebra Ω} {μ : Measure[m₀] Ω} {X g : Ω → ℝ}

/-- If a random variable is ae equal to `0` or `1` and `g` is a conditional expectation of it given
a sub-σ-algebra, then `g * (1 - g)`, the product of the conditional probabilities that it equals `1`
and that it equals `0`, is a conditional variance of it. -/
theorem isCondVar_of_ae_eq_zero_or_one (hm : m ≤ m₀) (hX : Integrable X μ)
    (hX01 : ∀ᵐ ω ∂μ, X ω = 0 ∨ X ω = 1) (hg : IsCondExp m μ X g) :
    IsCondVar m μ X (g * (1 - g)) := by
  have hX_sq : X ^ 2 =ᵐ[μ] X := by
    filter_upwards [hX01] with ω hω
    rcases hω with hω | hω <;> simp [hω]
  have hX₂ : MemLp X 2 μ := (memLp_two_iff_integrable_sq hX.1).2 (hX.congr hX_sq.symm)
  refine (isCondVar_condExp_sq_sub_sq_condExp hm hX hX₂ hg (hg.congr_left hX_sq.symm)).congr_right
    (.of_forall fun ω ↦ ?_)
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.one_apply]
  ring

/-- If a random variable is ae equal to `0` or `1`, then its conditional variance is the product of
the conditional probabilities that it equals `1` and that it equals `0`:
`Var[X; μ | m] = μ[X | m] * μ[1 - X | m]`. -/
theorem condVar_of_ae_eq_zero_or_one (hm : m ≤ m₀) [IsFiniteMeasure μ] (hX : AEMeasurable X μ)
    (hX01 : ∀ᵐ ω ∂μ, X ω = 0 ∨ X ω = 1) (h : HasCondVar m μ X)
    (h' : HasUniqueCondExp m μ (1 - X)) :
    condVar m μ X h = condExp m μ X h.hasUniqueCondExp * condExp m μ (1 - X) h' := by
  have hX_int : Integrable X μ := .of_bound hX.aestronglyMeasurable 1 <| by
    filter_upwards [hX01]
    rintro ω (hω | hω) <;> simp [hω]
  obtain ⟨g, hg⟩ := h.hasUniqueCondExp.exists_isCondExp
  have h_one_sub : IsCondExp m μ (1 - X) (1 - g) :=
    (isCondExp_const 1).sub hg (integrable_const 1) hX_int
  rw [(isCondVar_of_ae_eq_zero_or_one hm hX_int hX01 hg).condVar_eq h, hg.condExp_eq,
    h_one_sub.condExp_eq, Filter.Germ.coe_mul]
/-- A bounded binary random variable belongs to `L²` for a finite measure. -/
lemma memLp_two_of_ae_eq_zero_or_one [IsFiniteMeasure μ]
    (hXmeas : AEMeasurable X μ) (hX : ∀ᵐ ω ∂μ, X ω = 0 ∨ X ω = 1) : MemLp X 2 μ := by
  refine .of_bound hXmeas.aestronglyMeasurable 1 ?_
  filter_upwards [hX] with ω hω
  rcases hω with hω | hω <;> simp [hω]

/-- The variance of a binary random variable is the product of its two probabilities. -/
lemma variance_of_ae_eq_zero_or_one {μ : Measure Ω} [IsZeroOrProbabilityMeasure μ]
    (hXmeas : AEMeasurable X μ) (hX : ∀ᵐ ω ∂μ, X ω = 0 ∨ X ω = 1) :
    variance X μ (.of_memLp (memLp_two_of_ae_eq_zero_or_one hXmeas hX)) =
      μ.real {ω | X ω = 0} * μ.real {ω | X ω = 1} := by
  obtain rfl | hμ := eq_zero_or_isProbabilityMeasure μ
  · simp
  have hX₂ := memLp_two_of_ae_eq_zero_or_one hXmeas hX
  have h₁ := hasBochnerIntegral_of_ae_eq_zero_or_one hXmeas hX (measure_ne_top μ _)
  have h₀ := hasBochnerIntegral_one_sub_of_ae_eq_zero_or_one hXmeas hX (measure_ne_top μ _)
  have hc : HasBochnerIntegral (fun _ ↦ (1 : ℝ)) 1 μ := by
    simpa using hasBochnerIntegral_const (μ := μ) (1 : ℝ)
  have hg := (isCondExp_bot_const_iff h₁.integrable _).mpr h₁
  have hv := isCondVar_of_ae_eq_zero_or_one bot_le h₁.integrable hX hg
  have he := (isCondVar_bot_of_isProbabilityMeasure hX₂).ae_eq bot_le h₁.integrable hX₂ hv
  obtain ⟨ω, hω⟩ := he.exists
  rw [h₀.unique (hc.sub h₁), mul_comm]
  exact hω

end ProbabilityTheory
