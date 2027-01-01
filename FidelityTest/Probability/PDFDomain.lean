/-
Copyright (c) 2027 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Probability.Distributions.Uniform

/-!
# Probability density domains

The same law admits a density against its own Dirac measure and is singular against the
other Dirac measure. For infinite laws, even an existing density need not be unique.
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace PDFDomain

private lemma ownDirac : IsPDF (id : Bool → Bool) (Measure.dirac false) (Measure.dirac false) 1 :=
  ⟨aemeasurable_id, measurable_one, by rw [Measure.map_id, withDensity_one]⟩

example : let _ := ownDirac.hasPDF
    (1 : Bool → ℝ≥0∞) ∈ pdf id (Measure.dirac false) (Measure.dirac false) := by
  let _ := ownDirac.hasPDF
  exact ownDirac.mem_pdf

example : HaveLebesgueDecomposition (Measure.dirac false) (Measure.dirac true) ∧
    ¬ HasPDF (id : Bool → Bool) (Measure.dirac false) (Measure.dirac true) := by
  refine ⟨inferInstance, fun h ↦ ?_⟩
  have hac := h.absolutelyContinuous
  rw [Measure.map_id] at hac
  have he := hac (s := {false}) (by simp)
  simp at he

example : HasPDF (id : Bool → Bool) (∞ • Measure.dirac false) (∞ • Measure.dirac false) ∧
    ¬ HasUniqueRNDeriv (∞ • Measure.dirac false) (∞ • Measure.dirac false) := by
  let ν := ∞ • Measure.dirac false
  have h₁ : IsPDF (id : Bool → Bool) ν ν 1 :=
    ⟨aemeasurable_id, measurable_one, by rw [Measure.map_id, withDensity_one]⟩
  have h₂ : IsPDF (id : Bool → Bool) ν ν ((2 : ℝ≥0∞) • 1) := by
    refine ⟨aemeasurable_id, measurable_one.const_smul _, ?_⟩
    rw [Measure.map_id, withDensity_smul _ measurable_one, withDensity_one, smul_smul,
      ENNReal.mul_top two_ne_zero]
  refine ⟨h₁.hasPDF, fun h ↦ ?_⟩
  have h₁' := h₁.isRNDeriv
  have h₂' := h₂.isRNDeriv
  rw [Measure.map_id] at h₁' h₂'
  have he := h.ae_eq_of_isRNDeriv h₁' h₂'
  have : NeZero ν := ⟨fun hν ↦ by simpa [ν] using congrArg (fun m : Measure Bool ↦ m Set.univ) hν⟩
  obtain ⟨x, hx⟩ := he.exists
  simp at hx

section

variable {Ω E : Type*} [SigmaAlgebra Ω] [SigmaAlgebra E]
  {X : Ω → E} {P : Measure Ω} {μ : Measure E} {f g : E → ℝ≥0∞}

-- Changing values off a conull set changes neither the law nor the germ.
example [IsFiniteMeasure P] (hf : IsPDF X P μ f) (hg : Measurable g) (he : f =ᵐ[μ] g) :
    let _ := hf.hasPDF
    IsPDF X P μ g ∧ g ∈ pdf X P μ := by
  have := hf.hasPDF
  have h := hf.congr_density hg he
  exact ⟨h, h.mem_pdf⟩

-- The nonnegative change of variables does not require a uniqueness hypothesis.
example (hf : IsPDF X P μ f) (hg : AEMeasurable g μ) :
    ∫⁻ x, f x * g x ∂μ = ∫⁻ ω, g (X ω) ∂P :=
  hf.lintegral_mul hg

-- The first moment identity works for a supplied version without a global density choice.
example [IsFiniteMeasure P] {Z : Ω → ℝ} {p : ℝ → ℝ≥0∞} (hp : IsPDF Z P volume p) (v : ℝ) :
    HasBochnerIntegral (fun x ↦ x * (p x).toReal) v volume ↔ HasBochnerIntegral Z v P :=
  hp.hasBochnerIntegral_mul_iff hp.ae_lt_top

example {s : Set E} (hu : pdf.IsUniform X s P μ) (hs : MeasurableSet s) :
    IsPDF X P μ (pdf.uniformPDF s μ hu.isConditionable) :=
  hu.isPDF hs

-- A null-measurable support suffices for the normalized indicator to represent the germ.
example {s : Set E} (hu : pdf.IsUniform X s P μ) :
    let _ := hu.isProbabilityMeasure
    let _ := hu.hasPDF
    pdf.uniformPDF s μ hu.isConditionable ∈ pdf X P μ := by
  have := hu.isProbabilityMeasure
  have := hu.hasPDF
  exact Filter.Germ.mem_def.mpr hu.pdf_eq.symm

/--
error: failed to synthesize instance of type class
  HasPDF X P μ

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example (X : Ω → E) (P : Measure Ω) (μ : Measure E) (hX : AEMeasurable X P)
    [(P.map X hX).HasUniqueRNDeriv μ] : (ae μ).Germ ℝ≥0∞ :=
  pdf X P μ

/--
error: failed to synthesize instance of type class
  (map X P ⋯).HasUniqueRNDeriv μ

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example (X : Ω → E) (P : Measure Ω) (μ : Measure E) [HasPDF X P μ] : (ae μ).Germ ℝ≥0∞ :=
  pdf X P μ

end

end PDFDomain
