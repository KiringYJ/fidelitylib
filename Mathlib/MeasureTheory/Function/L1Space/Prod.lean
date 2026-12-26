/-
Copyright (c) 2020 Floris van Doorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn, Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Integrable functions on a product

Tonelli's theorem expresses product integrability through an extended nonnegative
integral. The section in the second variable is integrable almost everywhere. These
facts precede any evaluation of a Bochner integral.
-/

public section

open scoped ENNReal
open Set Function Real ENNReal
open MeasureTheory MeasureTheory.Measure

variable {α β E : Type*} [SigmaAlgebra α] [SigmaAlgebra β] {μ : Measure α} {ν : Measure β}
variable [NormedAddCommGroup E]

namespace MeasureTheory

namespace Measure

variable [SFinite ν]

theorem integrable_measure_prodMk_left {s : Set (α × β)} (hs : MeasurableSet s)
    (h2s : (μ.productBySections ν) s ≠ ∞) : Integrable (fun x => ν.real (Prod.mk x ⁻¹' s)) μ := by
  refine ⟨(measurable_measure_prodMk_left hs).ennreal_toReal.aemeasurable.aestronglyMeasurable, ?_⟩
  simp_rw [hasFiniteIntegral_iff_enorm, measureReal_def, enorm_eq_ofReal toReal_nonneg]
  convert! h2s.lt_top using 1
  rw [productBySections_apply hs]
  apply lintegral_congr_ae
  filter_upwards [ae_measure_lt_top hs h2s] with x hx
  rw [lt_top_iff_ne_top] at hx
  simp [ofReal_toReal, hx]

end Measure

end MeasureTheory

open MeasureTheory.Measure

section

variable {X : Type*} [TopologicalSpace X]

protected theorem MeasureTheory.AEStronglyMeasurable.prod_swap [SFinite μ] [SFinite ν]
    {f : β × α → X} (hf : AEStronglyMeasurable f (ν.productBySections μ)) :
    AEStronglyMeasurable (fun z : α × β => f z.swap) (μ.productBySections ν) := by
  rw [← productBySections_swap] at hf
  exact hf.comp_measurable measurable_swap

theorem MeasureTheory.AEStronglyMeasurable.comp_fst [SFinite ν] {γ} [TopologicalSpace γ] {f : α → γ}
    (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun z : α × β => f z.1) (μ.productBySections ν) :=
  hf.comp_quasiMeasurePreserving quasiMeasurePreserving_fst

theorem MeasureTheory.AEStronglyMeasurable.comp_snd [SFinite ν] {γ} [TopologicalSpace γ] {f : β → γ}
    (hf : AEStronglyMeasurable f ν) :
    AEStronglyMeasurable (fun z : α × β => f z.2) (μ.productBySections ν) :=
  hf.comp_quasiMeasurePreserving quasiMeasurePreserving_snd

theorem MeasureTheory.AEStronglyMeasurable.prodMk_left [SFinite ν] {f : α × β → X}
    (hf : AEStronglyMeasurable f (μ.productBySections ν)) :
    ∀ᵐ x ∂μ, AEStronglyMeasurable (fun y => f (x, y)) ν := by
  filter_upwards [ae_ae_of_ae_prod hf.ae_eq_mk] with x hx
  exact ⟨fun y ↦ hf.mk f (x, y),
    hf.stronglyMeasurable_mk.comp_measurable measurable_prodMk_left, hx⟩

theorem MeasureTheory.AEStronglyMeasurable.prodMk_right [SFinite μ] [SFinite ν] {f : α × β → X}
    (hf : AEStronglyMeasurable f (μ.productBySections ν)) :
    ∀ᵐ y ∂ν, AEStronglyMeasurable (fun x => f (x, y)) μ :=
  hf.prod_swap.prodMk_left

protected theorem MeasureTheory.AEStronglyMeasurable.of_comp_snd {f : β → X} [SFinite ν]
    (hf : AEStronglyMeasurable (f ·.2) (μ.productBySections ν)) (hμ : μ ≠ 0) :
    AEStronglyMeasurable f ν := by
  have := NeZero.mk hμ
  obtain ⟨y, hy⟩ := hf.prodMk_left.exists
  exact hy

protected theorem MeasureTheory.AEStronglyMeasurable.of_comp_fst {f : α → X} [SFinite μ] [SFinite ν]
    (hf : AEStronglyMeasurable (f ·.1) (μ.productBySections ν)) (hν : ν ≠ 0) :
    AEStronglyMeasurable f μ :=
  hf.prod_swap.of_comp_snd hν

theorem MeasureTheory.AEStronglyMeasurable.comp_fst_iff [SFinite μ] [SFinite ν] {f : α → X}
    (hν : ν ≠ 0) :
    AEStronglyMeasurable (f ·.1) (μ.productBySections ν) ↔ AEStronglyMeasurable f μ :=
  ⟨(.of_comp_fst · hν), .comp_fst⟩

theorem MeasureTheory.AEStronglyMeasurable.comp_snd_iff [SFinite ν] {f : β → X}
    (hμ : μ ≠ 0) :
    AEStronglyMeasurable (f ·.2) (μ.productBySections ν) ↔ AEStronglyMeasurable f ν :=
  ⟨(.of_comp_snd · hμ), .comp_snd⟩

end

namespace MeasureTheory

variable [SFinite ν]

/-! ### Integrability on a product -/

section

theorem integrable_swap_iff [SFinite μ] {f : α × β → E} :
    Integrable (f ∘ Prod.swap) (ν.productBySections μ) ↔ Integrable f (μ.productBySections ν) :=
  measurePreserving_swap_productBySections.integrable_comp_emb
    MeasurableEquiv.prodComm.measurableEmbedding

theorem Integrable.swap [SFinite μ] ⦃f : α × β → E⦄ (hf : Integrable f (μ.productBySections ν)) :
    Integrable (f ∘ Prod.swap) (ν.productBySections μ) :=
  integrable_swap_iff.2 hf

theorem hasFiniteIntegral_prod_iff' ⦃f : α × β → E⦄
    (h1f : AEStronglyMeasurable f (μ.productBySections ν)) :
    HasFiniteIntegral f (μ.productBySections ν) ↔
      (∫⁻ x, ∫⁻ y, ‖f (x, y)‖ₑ ∂ν ∂μ) < ∞ := by
  rw [hasFiniteIntegral_iff_enorm, lintegral_productBySections _ h1f.enorm]

theorem hasFiniteIntegral_prod_iff ⦃f : α × β → E⦄ (h1f : StronglyMeasurable f) :
    HasFiniteIntegral f (μ.productBySections ν) ↔
      (∫⁻ x, ∫⁻ y, ‖f (x, y)‖ₑ ∂ν ∂μ) < ∞ :=
  hasFiniteIntegral_prod_iff' h1f.aestronglyMeasurable

theorem Integrable.prod_right_ae ⦃f : α × β → E⦄ (hf : Integrable f (μ.productBySections ν)) :
    ∀ᵐ x ∂μ, Integrable (fun y ↦ f (x, y)) ν := by
  have hfin := (hasFiniteIntegral_prod_iff' hf.aestronglyMeasurable).mp hf.hasFiniteIntegral
  filter_upwards [hf.aestronglyMeasurable.prodMk_left,
    ae_lt_top' hf.aestronglyMeasurable.enorm.lintegral_prod_right' hfin.ne] with x hx hi
  exact ⟨hx, hi⟩

theorem Integrable.prod_left_ae [SFinite μ] ⦃f : α × β → E⦄
    (hf : Integrable f (μ.productBySections ν)) :
    ∀ᵐ y ∂ν, Integrable (fun x ↦ f (x, y)) μ :=
  hf.swap.prod_right_ae

theorem Integrable.op_fst_snd {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    {op : E → F → G} (hop : Continuous op.uncurry) (hop_norm : ∃ C, ∀ x y, ‖op x y‖ ≤ C * ‖x‖ * ‖y‖)
    {f : α → E} {g : β → F} (hf : Integrable f μ) (hg : Integrable g ν) :
    Integrable (fun z ↦ op (f z.1) (g z.2)) (μ.productBySections ν) := by
  use hop.comp_aestronglyMeasurable₂ hf.1.comp_fst hg.1.comp_snd
  rcases hop_norm with ⟨C, hC⟩
  calc
    ∫⁻ z, ‖op (f z.1) (g z.2)‖ₑ ∂μ.productBySections ν ≤
      ∫⁻ z, .ofReal C * ‖f z.1‖ₑ * ‖g z.2‖ₑ ∂μ.productBySections ν := by
      gcongr with z
      simp only [enorm_eq_nnnorm, ENNReal.ofReal, ← ENNReal.coe_mul, ENNReal.coe_le_coe,
        ← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnnorm]
      refine (hC _ _).trans ?_
      gcongr
      apply le_coe_toNNReal
    _ ≤ ∫⁻ x, ∫⁻ y, .ofReal C * ‖f x‖ₑ * ‖g y‖ₑ ∂ν ∂μ := lintegral_productBySections_le _
    _ ≤ .ofReal C * (∫⁻ x, ‖f x‖ₑ ∂μ) * ∫⁻ y, ‖g y‖ₑ ∂ν := by
      simp [lintegral_const_mul', lintegral_mul_const', hg.2.ne, mul_assoc]
    _ < ∞ := by apply_rules [ENNReal.mul_lt_top, hf.2, hg.2, ENNReal.ofReal_lt_top]

lemma Integrable.comp_fst {f : α → E} (hf : Integrable f μ) (ν : Measure β) [IsFiniteMeasure ν] :
    Integrable (fun x ↦ f x.1) (μ.productBySections ν) := by
  rw [← memLp_one_iff_integrable] at hf ⊢
  exact hf.comp_fst ν

lemma Integrable.comp_snd {f : β → E} (hf : Integrable f ν) (μ : Measure α) [IsFiniteMeasure μ] :
    Integrable (fun x ↦ f x.2) (μ.productBySections ν) := by
  rw [← memLp_one_iff_integrable] at hf ⊢
  exact hf.comp_snd μ

@[fun_prop]
theorem Integrable.smul_prod {R : Type*} [NormedRing R] [Module R E] [IsBoundedSMul R E]
    {f : α → R} {g : β → E} (hf : Integrable f μ) (hg : Integrable g ν) :
    Integrable (fun z : α × β => f z.1 • g z.2) (μ.productBySections ν) :=
  hf.op_fst_snd continuous_smul ⟨1, by simpa using norm_smul_le⟩ hg

@[fun_prop]
theorem Integrable.mul_prod {L : Type*} [NormedRing L] {f : α → L} {g : β → L} (hf : Integrable f μ)
    (hg : Integrable g ν) : Integrable (fun z : α × β => f z.1 * g z.2) (μ.productBySections ν) :=
  hf.smul_prod hg

theorem IntegrableOn.swap [SFinite μ] {f : α × β → E} {s : Set α} {t : Set β}
    (hf : IntegrableOn f (s ×ˢ t) (μ.productBySections ν)) :
    IntegrableOn (f ∘ Prod.swap) (t ×ˢ s) (ν.productBySections μ) := by
  rw [IntegrableOn, ← Measure.productBySections_restrict] at hf ⊢
  exact hf.swap

theorem Integrable.of_comp_snd {f : β → E}
    (hf : Integrable (f ·.2) (μ.productBySections ν)) (hμ : μ ≠ 0) :
    Integrable f ν := by
  rcases hf with ⟨hf_meas, hf_fin⟩
  use hf_meas.of_comp_snd hμ
  have := hf_meas.enorm
  aesop (add simp [HasFiniteIntegral, lintegral_productBySections, ENNReal.mul_lt_top_iff])

theorem Integrable.of_comp_fst [SFinite μ] {f : α → E}
    (hf : Integrable (f ·.1) (μ.productBySections ν))
    (hν : ν ≠ 0) : Integrable f μ :=
  hf.swap.of_comp_snd hν

theorem Integrable.comp_snd_iff [IsFiniteMeasure μ] {f : β → E} (hμ : μ ≠ 0) :
    Integrable (f ·.2) (μ.productBySections ν) ↔ Integrable f ν :=
  ⟨(.of_comp_snd · hμ), (.comp_snd · μ)⟩

theorem Integrable.comp_fst_iff [SFinite μ] [IsFiniteMeasure ν] {f : α → E} (hν : ν ≠ 0) :
    Integrable (f ·.1) (μ.productBySections ν) ↔ Integrable f μ :=
  ⟨(.of_comp_fst · hν), (.comp_fst · ν)⟩

end

end MeasureTheory
