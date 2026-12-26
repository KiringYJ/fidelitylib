/-
Copyright (c) 2022 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Basic

/-!
# Bochner integrals of kernels

-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {α β : Type*} {mα : SigmaAlgebra α} {mβ : SigmaAlgebra β} {κ : Kernel α β}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : β → E} {a : α}

namespace Kernel

lemma IsFiniteKernel.integrable (μ : Measure α) [IsFiniteMeasure μ]
    (κ : Kernel α β) [IsFiniteKernel κ] {s : Set β} (hs : MeasurableSet s) :
    Integrable (fun x ↦ (κ x).real s) μ := by
  refine Integrable.mono' (integrable_const κ.bound.toReal)
    ((κ.measurable_coe hs).ennreal_toReal.aestronglyMeasurable)
    (ae_of_all μ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact ENNReal.toReal_mono (Kernel.bound_ne_top _) (Kernel.measure_le_bound _ _ _)

lemma IsMarkovKernel.integrable (μ : Measure α) [IsFiniteMeasure μ]
    (κ : Kernel α β) [IsMarkovKernel κ] {s : Set β} (hs : MeasurableSet s) :
    Integrable (fun x => (κ x).real s) μ :=
  IsFiniteKernel.integrable μ κ hs

lemma integral_congr_ae₂ {f g : α → β → E} {μ : Measure α} {F G : α → E}
    (h : ∀ᵐ a ∂μ, f a =ᵐ[κ a] g a)
    (hF : ∀ᵐ a ∂μ, HasBochnerIntegral (f a) (F a) (κ a))
    (hG : ∀ᵐ a ∂μ, HasBochnerIntegral (g a) (G a) (κ a))
    (hi : BochnerIntegralExists F μ) :
    ∃ hj : BochnerIntegralExists G μ, integral μ F hi = integral μ G hj := by
  have he : F =ᵐ[μ] G := by
    filter_upwards [h, hF, hG] with a ha hfa hga using (hfa.congr ha).unique hga
  exact ⟨hi.congr he, integral_congr_ae he hi⟩

lemma integral_indicator₂ (f : α → β → E) (s : Set α) (a : α) {F : α → E}
    (hF : ∀ x ∈ s, HasBochnerIntegral (f x) (F x) (κ x)) :
    HasBochnerIntegral (fun y ↦ s.indicator (f · y) a) (s.indicator F a) (κ a) := by
  by_cases ha : a ∈ s
  · simpa [ha] using hF a ha
  · simp only [Set.indicator_of_notMem ha]
    exact HasBochnerIntegral.zero

section Deterministic

variable {g : α → β}

theorem hasBochnerIntegral_deterministic' (hg : Measurable g) (hf : StronglyMeasurable f) :
    HasBochnerIntegral f (f (g a)) (deterministic g hg a) := by
  rw [deterministic_apply]
  exact .dirac' _ hf

theorem hasBochnerIntegral_deterministic [MeasurableSingletonClass β] (hg : Measurable g) :
    HasBochnerIntegral f (f (g a)) (deterministic g hg a) := by
  rw [deterministic_apply]
  exact .dirac _ _

theorem integral_deterministic' (hg : Measurable g) (hf : StronglyMeasurable f) :
    integral (deterministic g hg a) f
      (hasBochnerIntegral_deterministic' hg hf).bochnerIntegralExists = f (g a) :=
  (hasBochnerIntegral_deterministic' hg hf).integral_eq

@[simp]
theorem integral_deterministic [MeasurableSingletonClass β] (hg : Measurable g) :
    integral (deterministic g hg a) f
      (hasBochnerIntegral_deterministic hg).bochnerIntegralExists = f (g a) :=
  (hasBochnerIntegral_deterministic hg).integral_eq

theorem setIntegral_deterministic' (hg : Measurable g)
    (hf : StronglyMeasurable f) {s : Set β} (hs : MeasurableSet s) [Decidable (g a ∈ s)] :
    integral ((deterministic g hg a).restrict s) f (by
      rw [deterministic_apply]
      exact (hasBochnerIntegral_restrict_dirac' hf (g a) hs).bochnerIntegralExists) =
      if g a ∈ s then f (g a) else 0 := by
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  rw [deterministic_apply]
  exact hasBochnerIntegral_restrict_dirac' hf _ hs

@[simp]
theorem setIntegral_deterministic [MeasurableSingletonClass β] (hg : Measurable g)
    (s : Set β) [Decidable (g a ∈ s)] :
    integral ((deterministic g hg a).restrict s) f (by
      rw [deterministic_apply]
      exact (hasBochnerIntegral_restrict_dirac f (g a) s).bochnerIntegralExists) =
      if g a ∈ s then f (g a) else 0 := by
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  rw [deterministic_apply]
  exact hasBochnerIntegral_restrict_dirac f _ s

end Deterministic

@[simp]
theorem integral_const {μ : Measure β} (h : BochnerIntegralExists f μ) :
    integral (const α μ a) f (by rw [const_apply]; exact h) = integral μ f h := by
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  rw [const_apply]
  exact hasBochnerIntegral_integral h

@[simp]
theorem setIntegral_const {μ : Measure β} {s : Set β}
    (h : BochnerIntegralExists f (μ.restrict s)) :
    integral ((const α μ a).restrict s) f (by rw [const_apply]; exact h) =
      integral (μ.restrict s) f h := by
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  rw [const_apply]
  exact hasBochnerIntegral_integral h

section Restrict

variable {s : Set β}

@[simp]
theorem integral_restrict (hs : MeasurableSet s)
    (h : BochnerIntegralExists f ((κ a).restrict s)) :
    integral (κ.restrict hs a) f (by rw [restrict_apply]; exact h) =
      integral ((κ a).restrict s) f h := by
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  rw [restrict_apply]
  exact hasBochnerIntegral_integral h

@[simp]
theorem setIntegral_restrict (hs : MeasurableSet s) (t : Set β)
    (h : BochnerIntegralExists f ((κ a).restrict (t ∩ s))) :
    integral ((κ.restrict hs a).restrict t) f
      (by rw [restrict_apply, Measure.restrict_restrict' hs]; exact h) =
        integral ((κ a).restrict (t ∩ s)) f h := by
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  rw [restrict_apply, Measure.restrict_restrict' hs]
  exact hasBochnerIntegral_integral h

end Restrict

section Piecewise

variable {η : Kernel α β} {s : Set α} {hs : MeasurableSet s} [DecidablePred (· ∈ s)]

theorem integral_piecewise (a : α) (g : β → E)
    (h : BochnerIntegralExists g (piecewise hs κ η a)) :
    integral (piecewise hs κ η a) g h =
      if ha : a ∈ s then integral (κ a) g (by simpa [piecewise_apply, ha] using h)
      else integral (η a) g (by simpa [piecewise_apply, ha] using h) := by
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  split <;> rename_i ha <;> rw [piecewise_apply] <;>
    simp only [ha, ↓reduceIte] <;> exact hasBochnerIntegral_integral _

theorem setIntegral_piecewise (a : α) (g : β → E) (t : Set β)
    (h : BochnerIntegralExists g ((piecewise hs κ η a).restrict t)) :
    integral ((piecewise hs κ η a).restrict t) g h =
      if ha : a ∈ s then integral ((κ a).restrict t) g (by simpa [piecewise_apply, ha] using h)
      else integral ((η a).restrict t) g (by simpa [piecewise_apply, ha] using h) := by
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  split <;> rename_i ha <;> rw [piecewise_apply] <;>
    simp only [ha, ↓reduceIte] <;> exact hasBochnerIntegral_integral _

end Piecewise

end Kernel
end ProbabilityTheory
