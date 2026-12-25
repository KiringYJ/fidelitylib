/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.HasIntegral
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fubini's theorem for integrals in a normed space

`HasBochnerSectionIntegrals f g μ ν` specifies the values of the inner integrals almost
everywhere. When `f` is integrable, such a `g` determines a unique `L¹` class. The class
exists precisely when almost all sections have integrals in the target, which holds in
particular for complete targets.

The product and outer integrals agree in the completion. Thus, given the section relation,
each integral has a specified target value exactly when the other does. The product integral
alone need not determine any target-valued section integrals.
-/

@[expose] public section

open Filter UniformSpace
open scoped ENNReal

namespace MeasureTheory

variable {α β E : Type*} {mα : SigmaAlgebra α} {mβ : SigmaAlgebra β}
  {μ : Measure α} {ν : Measure β} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f f' : α × β → E} {g g' : α → E} {v : E}

/-- Almost every section in the second variable has the specified integral in `E`. -/
def HasBochnerSectionIntegrals (f : α × β → E) (g : α → E) (μ : Measure α) (ν : Measure β) :
    Prop :=
  ∀ᵐ x ∂μ, HasBochnerIntegral (fun y ↦ f (x, y)) (g x) ν

theorem HasBochnerSectionIntegrals.ae_eq (h : HasBochnerSectionIntegrals f g μ ν)
    (h' : HasBochnerSectionIntegrals f g' μ ν) : g =ᵐ[μ] g' := by
  filter_upwards [h, h'] with x hx hx' using hx.unique hx'

theorem HasBochnerSectionIntegrals.congr (h : HasBochnerSectionIntegrals f g μ ν)
    (hgg' : g =ᵐ[μ] g') : HasBochnerSectionIntegrals f g' μ ν := by
  filter_upwards [h, hgg'] with x hx he
  rwa [← he]

theorem HasBochnerSectionIntegrals.ae_exists (h : HasBochnerSectionIntegrals f g μ ν) :
    ∀ᵐ x ∂μ, BochnerIntegralExists (fun y ↦ f (x, y)) ν := by
  filter_upwards [h] with x hx using hx.bochnerIntegralExists

/-- On integrable functions the integral of the embedding into the completion is the
canonical completed integral of the `L¹` class. -/
theorem Integrable.completedIntegral_eq_integral {u : α → E} (hu : Integrable u μ) :
    L1.completedIntegral (hu.toL1 u) = ∫ x, (u x : Completion E) ∂μ := by
  have hi : Integrable (fun x ↦ (u x : Completion E)) μ :=
    (Completion.toComplL : E →L[ℝ] Completion E).integrable_comp hu
  rw [integral_eq _ hi]
  exact L1.completedIntegral_apply _

variable [SFinite ν]

theorem HasBochnerSectionIntegrals.congr_ae (h : HasBochnerSectionIntegrals f g μ ν)
    (hff' : f =ᵐ[μ.productBySections ν] f') : HasBochnerSectionIntegrals f' g μ ν := by
  filter_upwards [h, Measure.ae_ae_of_ae_prod hff'] with x hx he using hx.congr he

omit [NormedSpace ℝ E] in
/-- A product-integrable function has an a.e.-equal representative whose sections are
integrable at every first coordinate. Changing it on the exceptional cylinder preserves
the product class and avoids evaluating any integral of a nonintegrable section. -/
theorem Integrable.exists_ae_eq_integrable_sections
    (hf : Integrable f (μ.productBySections ν)) :
    ∃ u : α × β → E, f =ᵐ[μ.productBySections ν] u ∧
      ∀ x, Integrable (fun y ↦ u (x, y)) ν := by
  classical
  let s := {x | Integrable (fun y ↦ f (x, y)) ν}
  have hs : ∀ᵐ x ∂μ, x ∈ s := by
    have hi := hf.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_enorm, lintegral_productBySections _ hf.aestronglyMeasurable.enorm]
      at hi
    filter_upwards [hf.aestronglyMeasurable.prodMk_left,
      ae_lt_top' hf.aestronglyMeasurable.enorm.lintegral_prod_right' hi.ne] with x hx hfin
    exact ⟨hx, hfin⟩
  refine ⟨(Prod.fst ⁻¹' s).indicator f, ?_, ?_⟩
  · filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := ν)).ae hs] with z hz
    exact (Set.indicator_of_mem (show z ∈ Prod.fst ⁻¹' s from hz) f).symm
  · intro x
    by_cases hx : x ∈ s
    · simpa [Set.indicator, hx] using (show Integrable (fun y ↦ f (x, y)) ν from hx)
    · simp [Set.indicator, hx]

omit [SFinite ν] in
private theorem section_integral_ae_eq (h : HasBochnerSectionIntegrals f g μ ν)
    (hi : ∀ x, Integrable (fun y ↦ f (x, y)) ν) :
    (fun x ↦ ∫ y, (f (x, y) : Completion E) ∂ν) =ᵐ[μ] fun x ↦ (g x : Completion E) := by
  filter_upwards [h] with x hx
  exact (hi x).completedIntegral_eq_integral.symm.trans hx.completedIntegral_eq

theorem HasBochnerSectionIntegrals.integrable (h : HasBochnerSectionIntegrals f g μ ν)
    (hf : Integrable f (μ.productBySections ν)) : Integrable g μ := by
  obtain ⟨u, he, hu⟩ := hf.exists_ae_eq_integrable_sections
  let j : E →L[ℝ] Completion E := Completion.toComplL
  have hcomp := j.integrable_comp (hf.congr he)
  have hj := (Completion.toComplₗᵢ : E →ₗᵢ[ℝ] Completion E).isometry
  apply (LipschitzWith.integrable_comp_iff_of_antilipschitz hj.lipschitzWith
    hj.antilipschitzWith j.map_zero).mp
  exact hcomp.integral_prod_left.congr (section_integral_ae_eq (h.congr_ae he) hu)

/-- Inner target-valued integrability almost everywhere is the exact condition for a
unique class of section integrals. -/
theorem Integrable.existsUnique_bochnerSectionIntegrals_iff
    (hf : Integrable f (μ.productBySections ν)) :
    (∃! u : α →₁[μ] E, HasBochnerSectionIntegrals f u μ ν) ↔
      ∀ᵐ x ∂μ, BochnerIntegralExists (fun y ↦ f (x, y)) ν := by
  constructor
  · rintro ⟨u, hu, _⟩
    exact hu.ae_exists
  · intro he
    classical
    have hp (x : α) : ∃ v, BochnerIntegralExists (fun y ↦ f (x, y)) ν →
        HasBochnerIntegral (fun y ↦ f (x, y)) v ν := by
      by_cases hx : BochnerIntegralExists (fun y ↦ f (x, y)) ν
      · exact ⟨hx.choose, fun _ ↦ hx.choose_spec⟩
      · exact ⟨0, fun h ↦ (hx h).elim⟩
    choose u hu using hp
    have h : HasBochnerSectionIntegrals f u μ ν := he.mono hu
    have hi := h.integrable hf
    have hu' := h.congr hi.coeFn_toL1.symm
    exact ⟨hi.toL1 u, hu', fun w hw ↦ Lp.ext (hw.ae_eq hu')⟩

theorem Integrable.ae_bochnerIntegralExists [CompleteSpace E]
    (hf : Integrable f (μ.productBySections ν)) :
    ∀ᵐ x ∂μ, BochnerIntegralExists (fun y ↦ f (x, y)) ν := by
  obtain ⟨u, he, hu⟩ := hf.exists_ae_eq_integrable_sections
  filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx
  exact (hu x).bochnerIntegralExists.congr (EventuallyEq.symm hx)

/-- The unique `L¹` class of second-variable integrals. Completeness supplies the
a.e. existence proof in the usual Banach-space case. -/
noncomputable def Integrable.bochnerSectionIntegrals (hf : Integrable f (μ.productBySections ν))
    (he : ∀ᵐ x ∂μ, BochnerIntegralExists (fun y ↦ f (x, y)) ν) : α →₁[μ] E :=
  (hf.existsUnique_bochnerSectionIntegrals_iff.mpr he).exists.choose

theorem Integrable.hasBochnerSectionIntegrals (hf : Integrable f (μ.productBySections ν))
    (he : ∀ᵐ x ∂μ, BochnerIntegralExists (fun y ↦ f (x, y)) ν) :
    HasBochnerSectionIntegrals f (hf.bochnerSectionIntegrals he) μ ν :=
  (hf.existsUnique_bochnerSectionIntegrals_iff.mpr he).exists.choose_spec

variable [SFinite μ]

/-- Fubini's theorem in the completion, given a.e. target-valued section integrals. -/
theorem HasBochnerSectionIntegrals.completedIntegral_eq
    (h : HasBochnerSectionIntegrals f g μ ν) (hf : Integrable f (μ.productBySections ν)) :
    L1.completedIntegral (hf.toL1 f) = L1.completedIntegral ((h.integrable hf).toL1 g) := by
  obtain ⟨u, he, hu⟩ := hf.exists_ae_eq_integrable_sections
  have hi := (Completion.toComplL : E →L[ℝ] Completion E).integrable_comp (hf.congr he)
  rw [(Integrable.toL1_eq_toL1_iff f u hf (hf.congr he)).mpr he,
    (hf.congr he).completedIntegral_eq_integral, (h.integrable hf).completedIntegral_eq_integral]
  exact (integral_prod _ hi).trans (integral_congr_ae (section_integral_ae_eq (h.congr_ae he) hu))

/-- The product integral has a given value in the target precisely when the outer
integral of the section values has that value. The target may be incomplete. -/
theorem HasBochnerSectionIntegrals.hasBochnerIntegral_iff
    (h : HasBochnerSectionIntegrals f g μ ν) (hf : Integrable f (μ.productBySections ν)) :
    HasBochnerIntegral f v (μ.productBySections ν) ↔ HasBochnerIntegral g v μ :=
  ⟨fun hh ↦ ⟨h.integrable hf, (h.completedIntegral_eq hf).symm.trans hh.completedIntegral_eq⟩,
    fun hh ↦ ⟨hf, (h.completedIntegral_eq hf).trans hh.completedIntegral_eq⟩⟩

theorem HasBochnerSectionIntegrals.bochnerIntegralExists_iff
    (h : HasBochnerSectionIntegrals f g μ ν) (hf : Integrable f (μ.productBySections ν)) :
    BochnerIntegralExists f (μ.productBySections ν) ↔ BochnerIntegralExists g μ :=
  exists_congr fun _ ↦ h.hasBochnerIntegral_iff hf

theorem hasBochnerIntegral_prod_swap_iff (hf : Integrable f (μ.productBySections ν)) :
    HasBochnerIntegral (f ∘ Prod.swap) v (ν.productBySections μ) ↔
      HasBochnerIntegral f v (μ.productBySections ν) := by
  have he : L1.completedIntegral (hf.swap.toL1 (f ∘ Prod.swap)) =
      L1.completedIntegral (hf.toL1 f) := by
    rw [hf.swap.completedIntegral_eq_integral, hf.completedIntegral_eq_integral]
    exact integral_prod_swap (fun z ↦ (f z : Completion E))
  exact ⟨fun h ↦ ⟨hf, he.symm.trans h.completedIntegral_eq⟩,
    fun h ↦ ⟨hf.swap, he.trans h.completedIntegral_eq⟩⟩

/-- Both orders of integration agree whenever the sections have target values
almost everywhere in each order. -/
theorem HasBochnerSectionIntegrals.swap_iff {k : β → E}
    (hg : HasBochnerSectionIntegrals f g μ ν)
    (hk : HasBochnerSectionIntegrals (f ∘ Prod.swap) k ν μ)
    (hf : Integrable f (μ.productBySections ν)) :
    HasBochnerIntegral g v μ ↔ HasBochnerIntegral k v ν :=
  (hg.hasBochnerIntegral_iff hf).symm.trans
    ((hasBochnerIntegral_prod_swap_iff hf).symm.trans (hk.hasBochnerIntegral_iff hf.swap))

end MeasureTheory
