/-
Copyright (c) 2024 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Lebesgue and Bochner integrals of conditional kernels

Integrals against a conditional kernel: a kernel `η` that disintegrates a kernel `κ`
(`κ.IsCondKernel η`) or a measure `ρ` (`ρ.IsCondKernel η`). The statements about Lebesgue
integrals hold for every such kernel, in particular for every representative of
`ProbabilityTheory.Kernel.condKernel κ` or `MeasureTheory.Measure.condKernel ρ`, which are classes
of kernels (`ProbabilityTheory.Kernel.isCondKernel_of_mem_condKernel`,
`MeasureTheory.Measure.isCondKernel_of_mem_condKernel`); those about Bochner integrals also assume
that `ρ.fst` and `η` are s-finite, respectively that `Kernel.fst κ a` and the section
`Kernel.sectR η a` are s-finite at the point `a`.

## Main statements

* `ProbabilityTheory.setIntegral_condKernel`: the integral
  `∫ b in s, ∫ ω in t, f (b, ω) ∂(η (a, b)) ∂(Kernel.fst κ a)` is equal to
  `∫ x in s ×ˢ t, f x ∂(κ a)`.
* `MeasureTheory.Measure.setIntegral_condKernel`:
  `∫ b in s, ∫ ω in t, f (b, ω) ∂(η b) ∂ρ.fst = ∫ x in s ×ˢ t, f x ∂ρ`

Bochner statements apply to any family of target-valued section integrals specified almost
everywhere. No value is required on exceptional fibers. The equivalences for
`HasBochnerIntegral` also apply to incomplete targets.
-/

public section

open MeasureTheory ProbabilityTheory SigmaAlgebra

open scoped ENNReal

namespace ProbabilityTheory

variable {α β Ω : Type*} {mα : SigmaAlgebra α} {mβ : SigmaAlgebra β} [SigmaAlgebra Ω]

section Lintegral

variable {κ : Kernel α (β × Ω)} {η : Kernel (α × β) Ω} [κ.IsCondKernel η] {f : β × Ω → ℝ≥0∞}

lemma lintegral_condKernel_mem (a : α) {s : Set (β × Ω)} (hs : MeasurableSet s) :
    ∫⁻ x, η (a, x) (Prod.mk x ⁻¹' s) ∂(Kernel.fst κ a) = κ a s := by
  conv_rhs => rw [← κ.disintegrate η]
  simp_rw [Kernel.compProd_apply hs]

lemma setLIntegral_condKernel_eq_measure_prod (a : α) {s : Set β} (hs : MeasurableSet s)
    {t : Set Ω} (ht : MeasurableSet t) :
    ∫⁻ b in s, η (a, b) t ∂(Kernel.fst κ a) = κ a (s ×ˢ t) := by
  have : κ a (s ×ˢ t) = (Kernel.fst κ ⊗ₖ η) a (s ×ˢ t) := by
    congr; exact (κ.disintegrate η).symm
  simpa [this] using (Kernel.compProd_apply_prod hs ht).symm

lemma lintegral_condKernel (hf : Measurable f) (a : α) :
    ∫⁻ b, ∫⁻ ω, f (b, ω) ∂(η (a, b)) ∂(Kernel.fst κ a) = ∫⁻ x, f x ∂(κ a) := by
  conv_rhs => rw [← κ.disintegrate η]
  rw [Kernel.lintegral_compProd _ _ _ hf]

lemma setLIntegral_condKernel (hf : Measurable f) (a : α) {s : Set β}
    (hs : MeasurableSet s) {t : Set Ω} (ht : MeasurableSet t) :
    ∫⁻ b in s, ∫⁻ ω in t, f (b, ω) ∂(η (a, b)) ∂(Kernel.fst κ a)
      = ∫⁻ x in s ×ˢ t, f x ∂(κ a) := by
  conv_rhs => rw [← κ.disintegrate η]
  rw [Kernel.setLIntegral_compProd _ _ _ hf hs ht]

lemma setLIntegral_condKernel_univ_right (hf : Measurable f) (a : α) {s : Set β}
    (hs : MeasurableSet s) :
    ∫⁻ b in s, ∫⁻ ω, f (b, ω) ∂(η (a, b)) ∂(Kernel.fst κ a)
      = ∫⁻ x in s ×ˢ Set.univ, f x ∂(κ a) := by
  rw [← setLIntegral_condKernel (η := η) hf a hs MeasurableSet.univ]
  simp_rw [Measure.restrict_univ]

lemma setLIntegral_condKernel_univ_left (hf : Measurable f) (a : α) {t : Set Ω}
    (ht : MeasurableSet t) :
    ∫⁻ b, ∫⁻ ω in t, f (b, ω) ∂(η (a, b)) ∂(Kernel.fst κ a)
      = ∫⁻ x in Set.univ ×ˢ t, f x ∂(κ a) := by
  rw [← setLIntegral_condKernel (η := η) hf a MeasurableSet.univ ht]
  simp_rw [Measure.restrict_univ]

end Lintegral

end ProbabilityTheory

namespace MeasureTheory.Measure

variable {β Ω : Type*} {mβ : SigmaAlgebra β} [SigmaAlgebra Ω]

section Lintegral

variable {ρ : Measure (β × Ω)} {η : Kernel β Ω} [ρ.IsCondKernel η] {f : β × Ω → ℝ≥0∞}

lemma lintegral_condKernel_mem {s : Set (β × Ω)} (hs : MeasurableSet s) :
    ∫⁻ x, η x {y | (x, y) ∈ s} ∂ρ.fst = ρ s := by
  conv_rhs => rw [← ρ.disintegrate η]
  simp_rw [compProd_apply hs]
  rfl

lemma setLIntegral_condKernel_eq_measure_prod {s : Set β} (hs : MeasurableSet s) {t : Set Ω}
    (ht : MeasurableSet t) :
    ∫⁻ b in s, η b t ∂ρ.fst = ρ (s ×ˢ t) := by
  have : ρ (s ×ˢ t) = (ρ.fst ⊗ₘ η) (s ×ˢ t) := by
    congr; exact (ρ.disintegrate η).symm
  simpa [this] using (compProd_apply_prod hs ht).symm

lemma lintegral_condKernel (hf : Measurable f) :
    ∫⁻ b, ∫⁻ ω, f (b, ω) ∂(η b) ∂ρ.fst = ∫⁻ x, f x ∂ρ := by
  conv_rhs => rw [← ρ.disintegrate η]
  rw [lintegral_compProd hf]

lemma setLIntegral_condKernel (hf : Measurable f) {s : Set β}
    (hs : MeasurableSet s) {t : Set Ω} (ht : MeasurableSet t) :
    ∫⁻ b in s, ∫⁻ ω in t, f (b, ω) ∂(η b) ∂ρ.fst
      = ∫⁻ x in s ×ˢ t, f x ∂ρ := by
  conv_rhs => rw [← ρ.disintegrate η]
  rw [setLIntegral_compProd hf hs ht]

lemma setLIntegral_condKernel_univ_right (hf : Measurable f) {s : Set β}
    (hs : MeasurableSet s) :
    ∫⁻ b in s, ∫⁻ ω, f (b, ω) ∂(η b) ∂ρ.fst
      = ∫⁻ x in s ×ˢ Set.univ, f x ∂ρ := by
  rw [← setLIntegral_condKernel (η := η) hf hs MeasurableSet.univ]; simp_rw [Measure.restrict_univ]

lemma setLIntegral_condKernel_univ_left (hf : Measurable f) {t : Set Ω}
    (ht : MeasurableSet t) :
    ∫⁻ b, ∫⁻ ω in t, f (b, ω) ∂(η b) ∂ρ.fst
      = ∫⁻ x in Set.univ ×ˢ t, f x ∂ρ := by
  rw [← setLIntegral_condKernel (η := η) hf MeasurableSet.univ ht]; simp_rw [Measure.restrict_univ]

end Lintegral

section Integral

variable {ρ : Measure (β × Ω)} [SFinite ρ.fst] {η : Kernel β Ω} [IsSFiniteKernel η]
  [ρ.IsCondKernel η] {E : Type*} {f : β × Ω → E} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {g : β → E} {v : E}

lemma _root_.MeasureTheory.AEStronglyMeasurable.integral_condKernel
    (hf : AEStronglyMeasurable f ρ)
    (hg : ∀ᵐ x ∂ρ.fst, HasBochnerIntegral (fun y ↦ f (x, y)) (g x) (η x)) :
    AEStronglyMeasurable g ρ.fst := by
  rw [← ρ.disintegrate η, Measure.compProd_eq_compProd_const_apply] at hf
  exact AEStronglyMeasurable.integral_kernel_compProd hf (by simpa using hg)

omit [SFinite ρ.fst] in
lemma hasBochnerIntegral_condKernel_iff (hf : Integrable f ρ)
    (hg : ∀ᵐ x ∂ρ.fst, HasBochnerIntegral (fun y ↦ f (x, y)) (g x) (η x)) :
    HasBochnerIntegral g v ρ.fst ↔ HasBochnerIntegral f v ρ := by
  rw [← ρ.disintegrate η] at hf
  conv_rhs => rw [← ρ.disintegrate η]
  exact (hasBochnerIntegral_compProd_iff hf hg).symm

lemma hasBochnerIntegral_restrict_condKernel_iff {s : Set β} (hs : MeasurableSet s)
    {t : Set Ω} (ht : MeasurableSet t) (hf : IntegrableOn f (s ×ˢ t) ρ)
    (hg : ∀ᵐ x ∂ρ.fst.restrict s, HasBochnerIntegral (fun y ↦ f (x, y)) (g x) ((η x).restrict t)) :
    HasBochnerIntegral g v (ρ.fst.restrict s) ↔ HasBochnerIntegral f v (ρ.restrict (s ×ˢ t)) := by
  rw [← ρ.disintegrate η, compProd_eq_compProd_const_apply] at hf
  conv_rhs => rw [← ρ.disintegrate η, compProd_eq_compProd_const_apply]
  exact (ProbabilityTheory.hasBochnerIntegral_restrict_compProd_iff hs ht hf
    (g := g) (by simpa using hg)).symm

omit [SFinite ρ.fst] in
lemma integral_condKernel (hf : BochnerIntegralExists f ρ)
    (hg : ∀ᵐ x ∂ρ.fst, HasBochnerIntegral (fun y ↦ f (x, y)) (g x) (η x)) :
    integral ρ.fst g
      ((hasBochnerIntegral_condKernel_iff hf.integrable hg).mpr
        hf.choose_spec).bochnerIntegralExists = integral ρ f hf :=
  ((hasBochnerIntegral_condKernel_iff hf.integrable hg).mpr
    (hasBochnerIntegral_integral hf)).integral_eq

lemma setIntegral_condKernel {s : Set β} (hs : MeasurableSet s)
    {t : Set Ω} (ht : MeasurableSet t) (hf : BochnerIntegralExists f (ρ.restrict (s ×ˢ t)))
    (hg : ∀ᵐ x ∂ρ.fst.restrict s, HasBochnerIntegral (fun y ↦ f (x, y)) (g x) ((η x).restrict t))
    (ho : BochnerIntegralExists g (ρ.fst.restrict s)) :
    integral (ρ.fst.restrict s) g ho = integral (ρ.restrict (s ×ˢ t)) f hf :=
  ((hasBochnerIntegral_restrict_condKernel_iff hs ht hf.integrable hg).mpr
    (hasBochnerIntegral_integral hf)).integral_eq

lemma setIntegral_condKernel_univ_right {s : Set β} (hs : MeasurableSet s)
    (hf : BochnerIntegralExists f (ρ.restrict (s ×ˢ Set.univ)))
    (hg : ∀ᵐ x ∂ρ.fst.restrict s, HasBochnerIntegral (fun y ↦ f (x, y)) (g x) (η x))
    (ho : BochnerIntegralExists g (ρ.fst.restrict s)) :
    integral (ρ.fst.restrict s) g ho = integral (ρ.restrict (s ×ˢ Set.univ)) f hf :=
  setIntegral_condKernel (η := η) hs MeasurableSet.univ hf
    (by simpa only [Measure.restrict_univ] using hg) ho

lemma setIntegral_condKernel_univ_left {t : Set Ω} (ht : MeasurableSet t)
    (hf : BochnerIntegralExists f (ρ.restrict (Set.univ ×ˢ t)))
    (hg : ∀ᵐ x ∂ρ.fst, HasBochnerIntegral (fun y ↦ f (x, y)) (g x) ((η x).restrict t))
    (ho : BochnerIntegralExists g ρ.fst) :
    integral ρ.fst g ho = integral (ρ.restrict (Set.univ ×ˢ t)) f hf := by
  rw [← setIntegral_univ ho]
  exact setIntegral_condKernel (η := η) MeasurableSet.univ ht hf
    (by simpa only [Measure.restrict_univ] using hg) _

end Integral

end MeasureTheory.Measure

namespace ProbabilityTheory

variable {α β Ω : Type*} {mα : SigmaAlgebra α} {mβ : SigmaAlgebra β} [SigmaAlgebra Ω]
  {κ : Kernel α (β × Ω)} {η : Kernel (α × β) Ω} [κ.IsCondKernel η]
  {E : Type*} {f : β × Ω → E} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! The Bochner integrals against a conditional kernel of a kernel `κ` on the fiber over a point `a`
at which `Kernel.fst κ a` and the section `Kernel.sectR η a` are s-finite are those against the
conditional kernel `sectR η a` of the measure `κ a`
(`ProbabilityTheory.Kernel.IsCondKernel.isCondKernel_sectR`). -/

variable {g : β → E} {v : E}

lemma _root_.MeasureTheory.AEStronglyMeasurable.integral_kernel_condKernel (a : α)
    [SFinite (Kernel.fst κ a)] [IsSFiniteKernel (Kernel.sectR η a)]
    (hf : AEStronglyMeasurable f (κ a))
    (hg : ∀ᵐ x ∂Kernel.fst κ a, HasBochnerIntegral (fun y ↦ f (x, y)) (g x) (η (a, x))) :
    AEStronglyMeasurable g (Kernel.fst κ a) := by
  have := Kernel.IsCondKernel.isCondKernel_sectR κ η a
  rw [Kernel.fst_apply_eq_fst] at hg ⊢
  exact hf.integral_condKernel (η := Kernel.sectR η a) hg

lemma hasBochnerIntegral_condKernel_iff (a : α) [IsSFiniteKernel (Kernel.sectR η a)]
    (hf : Integrable f (κ a))
    (hg : ∀ᵐ x ∂Kernel.fst κ a, HasBochnerIntegral (fun y ↦ f (x, y)) (g x) (η (a, x))) :
    HasBochnerIntegral g v (Kernel.fst κ a) ↔ HasBochnerIntegral f v (κ a) := by
  have := Kernel.IsCondKernel.isCondKernel_sectR κ η a
  rw [Kernel.fst_apply_eq_fst] at hg ⊢
  exact Measure.hasBochnerIntegral_condKernel_iff (η := Kernel.sectR η a) hf hg

lemma integral_condKernel (a : α) [IsSFiniteKernel (Kernel.sectR η a)]
    (hf : BochnerIntegralExists f (κ a))
    (hg : ∀ᵐ x ∂Kernel.fst κ a, HasBochnerIntegral (fun y ↦ f (x, y)) (g x) (η (a, x)))
    (ho : BochnerIntegralExists g (Kernel.fst κ a)) :
    integral (Kernel.fst κ a) g ho = integral (κ a) f hf :=
  ((hasBochnerIntegral_condKernel_iff a hf.integrable hg).mpr
    (hasBochnerIntegral_integral hf)).integral_eq

lemma setIntegral_condKernel (a : α) [SFinite (Kernel.fst κ a)]
    [IsSFiniteKernel (Kernel.sectR η a)] {s : Set β} (hs : MeasurableSet s) {t : Set Ω}
    (ht : MeasurableSet t) (hf : BochnerIntegralExists f ((κ a).restrict (s ×ˢ t)))
    (hg : ∀ᵐ x ∂(Kernel.fst κ a).restrict s,
      HasBochnerIntegral (fun y ↦ f (x, y)) (g x) ((η (a, x)).restrict t))
    (ho : BochnerIntegralExists g ((Kernel.fst κ a).restrict s)) :
    integral ((Kernel.fst κ a).restrict s) g ho = integral ((κ a).restrict (s ×ˢ t)) f hf := by
  have := Kernel.IsCondKernel.isCondKernel_sectR κ η a
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  rw [Kernel.fst_apply_eq_fst] at hg ⊢
  exact (Measure.hasBochnerIntegral_restrict_condKernel_iff (η := Kernel.sectR η a)
    hs ht hf.integrable hg).mpr (hasBochnerIntegral_integral hf)

lemma setIntegral_condKernel_univ_right (a : α) [SFinite (Kernel.fst κ a)]
    [IsSFiniteKernel (Kernel.sectR η a)] {s : Set β} (hs : MeasurableSet s)
    (hf : BochnerIntegralExists f ((κ a).restrict (s ×ˢ Set.univ)))
    (hg : ∀ᵐ x ∂(Kernel.fst κ a).restrict s, HasBochnerIntegral (fun y ↦ f (x, y)) (g x) (η (a, x)))
    (ho : BochnerIntegralExists g ((Kernel.fst κ a).restrict s)) :
    integral ((Kernel.fst κ a).restrict s) g ho = integral ((κ a).restrict (s ×ˢ Set.univ)) f hf :=
  setIntegral_condKernel (η := η) a hs MeasurableSet.univ hf
    (by simpa only [Measure.restrict_univ] using hg) ho

lemma setIntegral_condKernel_univ_left (a : α) [SFinite (Kernel.fst κ a)]
    [IsSFiniteKernel (Kernel.sectR η a)] {t : Set Ω} (ht : MeasurableSet t)
    (hf : BochnerIntegralExists f ((κ a).restrict (Set.univ ×ˢ t)))
    (hg : ∀ᵐ x ∂(Kernel.fst κ a),
      HasBochnerIntegral (fun y ↦ f (x, y)) (g x) ((η (a, x)).restrict t))
    (ho : BochnerIntegralExists g (Kernel.fst κ a)) :
    integral (Kernel.fst κ a) g ho = integral ((κ a).restrict (Set.univ ×ˢ t)) f hf := by
  rw [← setIntegral_univ ho]
  exact setIntegral_condKernel (η := η) a MeasurableSet.univ ht hf
    (by simpa only [Measure.restrict_univ] using hg) _

end ProbabilityTheory

namespace MeasureTheory

/-! ### Integrability

We place these lemmas in the `MeasureTheory` namespace to enable dot notation. -/

open ProbabilityTheory

variable {α Ω E F : Type*} {mα : SigmaAlgebra α} [SigmaAlgebra Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] {ρ : Measure (α × Ω)} {η : Kernel α Ω}
  [IsSFiniteKernel η] [ρ.IsCondKernel η]

theorem AEStronglyMeasurable.ae_integrable_condKernel_iff {f : α × Ω → F}
    (hf : AEStronglyMeasurable f ρ) :
    (∀ᵐ a ∂ρ.fst, Integrable (fun ω ↦ f (a, ω)) (η a)) ∧
      (∃ b : α → ℝ, (∀ᵐ x ∂ρ.fst, HasBochnerIntegral (fun y ↦ ‖f (x, y)‖) (b x) (η x)) ∧
        Integrable b ρ.fst) ↔ Integrable f ρ := by
  rw [← ρ.disintegrate η] at hf
  conv_rhs => rw [← ρ.disintegrate η]
  rw [Measure.integrable_compProd_iff hf]

theorem Integrable.condKernel_ae {f : α × Ω → F} (hf_int : Integrable f ρ) :
    ∀ᵐ a ∂ρ.fst, Integrable (fun ω ↦ f (a, ω)) (η a) := by
  have hf_ae : AEStronglyMeasurable f ρ := hf_int.1
  rw [← hf_ae.ae_integrable_condKernel_iff (η := η)] at hf_int
  exact hf_int.1

/-- Section integrals in a complete space have a representative on the base. Its values
off the full-measure set of integrable fibers are immaterial. -/
theorem Integrable.exists_hasBochnerIntegral_condKernel [CompleteSpace E] {f : α × Ω → E}
    (hf : Integrable f ρ) :
    ∃ g : α → E, ∀ᵐ x ∂ρ.fst, HasBochnerIntegral (fun y ↦ f (x, y)) (g x) (η x) := by
  choose! g hg using fun x (h : Integrable (fun y ↦ f (x, y)) (η x)) ↦ h.bochnerIntegralExists
  exact ⟨g, (hf.condKernel_ae (η := η)).mono hg⟩

theorem Integrable.integral_condKernel {f : α × Ω → E} {g : α → E} (hf : Integrable f ρ)
    (hg : ∀ᵐ x ∂ρ.fst, HasBochnerIntegral (fun y ↦ f (x, y)) (g x) (η x)) :
    Integrable g ρ.fst := by
  rw [← ρ.disintegrate η] at hf
  exact Measure.integrable_section_of_compProd hf hg

theorem Integrable.integral_norm_condKernel {f : α × Ω → F} {g : α → ℝ}
    (hf : Integrable f ρ)
    (hg : ∀ᵐ x ∂ρ.fst, HasBochnerIntegral (fun y ↦ ‖f (x, y)‖) (g x) (η x)) :
    Integrable g ρ.fst :=
  hf.norm.integral_condKernel hg

theorem Integrable.norm_integral_condKernel {f : α × Ω → E} {g : α → E}
    (hf : Integrable f ρ)
    (hg : ∀ᵐ x ∂ρ.fst, HasBochnerIntegral (fun y ↦ f (x, y)) (g x) (η x)) :
    Integrable (fun x ↦ ‖g x‖) ρ.fst :=
  (hf.integral_condKernel hg).norm

end MeasureTheory
