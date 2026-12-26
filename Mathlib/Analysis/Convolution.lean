/-
Copyright (c) 2022 Floris van Doorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn, Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Convolution

For a measure `μ` and a continuous bilinear pairing `L`, the value at `x` is the integral
of `t ↦ L (f t) (g (x - t))`. The names distinguish integrability of this function
(`ConvolutionIntegrableAt`) from existence of a value in the requested space
(`ConvolutionExistsAt`). The latter is the domain of `(f ⋆[L, μ] g) x h`.

For integrable inputs, the convolution integrand is integrable almost everywhere. In
general the output is specified by the relation `HasConvolutionAt` only on the points
where a target-valued integral exists.
-/

assert_not_exists ContDiffAt HasDerivAt

@[expose] public section
open Set Function Filter MeasureTheory MeasureTheory.Measure TopologicalSpace

open ContinuousLinearMap Metric Topology
open scoped Pointwise NNReal Filter

universe u𝕜 uG uE uE' uE'' uF uF' uF'' uP

variable {𝕜 : Type u𝕜} {G : Type uG} {E : Type uE} {E' : Type uE'} {E'' : Type uE''} {F : Type uF}
  {F' : Type uF'} {F'' : Type uF''} {P : Type uP}

variable [NormedAddCommGroup E] [NormedAddCommGroup E'] [NormedAddCommGroup E'']
  [NormedAddCommGroup F] {f f' : G → E} {g g' : G → E'} {x x' : G} {y : E}

namespace MeasureTheory
section NontriviallyNormedField

variable [NontriviallyNormedField 𝕜]
variable [NormedSpace 𝕜 E] [NormedSpace 𝕜 E'] [NormedSpace 𝕜 E''] [NormedSpace 𝕜 F]
variable (L : E →L[𝕜] E' →L[𝕜] F)

section NoMeasurability

variable [AddGroup G] [TopologicalSpace G]

theorem convolution_integrand_bound_right_of_le_of_subset {C : ℝ} (hC : ∀ i, ‖g i‖ ≤ C) {x t : G}
    {s u : Set G} (hx : x ∈ s) (hu : -tsupport g + s ⊆ u) :
    ‖L (f t) (g (x - t))‖ ≤ u.indicator (fun t => ‖L‖ * ‖f t‖ * C) t := by
  -- Porting note: had to add `f := _`
  refine le_indicator (f := fun t ↦ ‖L (f t) (g (x - t))‖) (fun t _ => ?_) (fun t ht => ?_) t
  · apply_rules [L.le_of_opNorm₂_le_of_le, le_rfl]
  · have : x - t ∉ support g := by
      refine mt (fun hxt => hu ?_) ht
      refine ⟨_, Set.neg_mem_neg.mpr (subset_closure hxt), _, hx, ?_⟩
      simp only [neg_sub, sub_add_cancel]
    simp only [notMem_support.mp this, (L _).map_zero, norm_zero, le_rfl]

theorem _root_.HasCompactSupport.convolution_integrand_bound_right_of_subset
    (hcg : HasCompactSupport g) (hg : Continuous g)
    {x t : G} {s u : Set G} (hx : x ∈ s) (hu : -tsupport g + s ⊆ u) :
    ‖L (f t) (g (x - t))‖ ≤ u.indicator (fun t => ‖L‖ * ‖f t‖ * ⨆ i, ‖g i‖) t := by
  refine convolution_integrand_bound_right_of_le_of_subset _ (fun i => ?_) hx hu
  exact le_ciSup (hg.norm.bddAbove_range_of_hasCompactSupport hcg.norm) _

theorem _root_.HasCompactSupport.convolution_integrand_bound_right (hcg : HasCompactSupport g)
    (hg : Continuous g) {x t : G} {s : Set G} (hx : x ∈ s) :
    ‖L (f t) (g (x - t))‖ ≤ (-tsupport g + s).indicator (fun t => ‖L‖ * ‖f t‖ * ⨆ i, ‖g i‖) t :=
  hcg.convolution_integrand_bound_right_of_subset L hg hx Subset.rfl

theorem _root_.Continuous.convolution_integrand_fst [ContinuousSub G] (hg : Continuous g) (t : G) :
    Continuous fun x => L (f t) (g (x - t)) :=
  L.continuous₂.comp₂ continuous_const <| by fun_prop

theorem _root_.HasCompactSupport.convolution_integrand_bound_left (hcf : HasCompactSupport f)
    (hf : Continuous f) {x t : G} {s : Set G} (hx : x ∈ s) :
    ‖L (f (x - t)) (g t)‖ ≤
      (-tsupport f + s).indicator (fun t => (‖L‖ * ⨆ i, ‖f i‖) * ‖g t‖) t := by
  convert! hcf.convolution_integrand_bound_right L.flip hf hx using 1
  simp_rw [L.opNorm_flip, mul_right_comm]

end NoMeasurability

section Measurability
variable [SigmaAlgebra G] {μ ν : Measure G}

/-- Integrability of the convolution integrand at `x`. -/
def ConvolutionIntegrableAt [Sub G] (f : G → E) (g : G → E') (x : G) (L : E →L[𝕜] E' →L[𝕜] F)
    (μ : Measure G := by volume_tac) : Prop :=
  Integrable (fun t => L (f t) (g (x - t))) μ

/-- Integrability of the convolution integrand for every `x`. -/
def ConvolutionIntegrable [Sub G] (f : G → E) (g : G → E') (L : E →L[𝕜] E' →L[𝕜] F)
    (μ : Measure G := by volume_tac) : Prop :=
  ∀ x : G, ConvolutionIntegrableAt f g x L μ

section ConvolutionIntegrable

variable {L} in
theorem ConvolutionIntegrableAt.integrable [Sub G] {x : G} (h : ConvolutionIntegrableAt f g x L μ) :
    Integrable (fun t => L (f t) (g (x - t))) μ :=
  h

section Group

variable [AddGroup G]

theorem AEStronglyMeasurable.convolution_integrand' [SFinite ν] [MeasurableAdd₂ G]
    [MeasurableNeg G] (hf : AEStronglyMeasurable f ν)
    (hg : AEStronglyMeasurable g <| map (fun p : G × G => p.1 - p.2) (μ.productBySections ν)) :
    AEStronglyMeasurable (fun p : G × G => L (f p.2) (g (p.1 - p.2))) (μ.productBySections ν) :=
  L.aestronglyMeasurable_comp₂ hf.comp_snd <| hg.comp_measurable measurable_sub

section

variable [MeasurableAdd G] [MeasurableNeg G]

theorem AEStronglyMeasurable.convolution_integrand_snd'
    (hf : AEStronglyMeasurable f μ) {x : G}
    (hg : AEStronglyMeasurable g <| map (fun t => x - t) μ) :
    AEStronglyMeasurable (fun t => L (f t) (g (x - t))) μ :=
  L.aestronglyMeasurable_comp₂ hf <| hg.comp_measurable <| measurable_id.const_sub x

theorem AEStronglyMeasurable.convolution_integrand_swap_snd' {x : G}
    (hf : AEStronglyMeasurable f <| map (fun t => x - t) μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun t => L (f (x - t)) (g t)) μ :=
  L.aestronglyMeasurable_comp₂ (hf.comp_measurable <| measurable_id.const_sub x) hg

/-- A sufficient condition for integrability of the convolution integrand.
We assume that `f` is integrable on a set `s` and `g` is bounded and ae strongly measurable
on `x₀ - s` (note that both properties hold if `g` is continuous with compact support). -/
theorem _root_.BddAbove.convolutionIntegrableAt' {x₀ : G} {s : Set G}
    (hbg : BddAbove ((fun i => ‖g i‖) '' ((fun t => -t + x₀) ⁻¹' s))) (hs : MeasurableSet s)
    (h2s : (support fun t => L (f t) (g (x₀ - t))) ⊆ s) (hf : IntegrableOn f s μ)
    (hmg : AEStronglyMeasurable g <| map (fun t => x₀ - t) (μ.restrict s)) :
    ConvolutionIntegrableAt f g x₀ L μ := by
  rw [ConvolutionIntegrableAt]
  rw [← integrableOn_iff_integrable_of_support_subset h2s]
  set s' := (fun t => -t + x₀) ⁻¹' s
  have : ∀ᵐ t : G ∂μ.restrict s,
      ‖L (f t) (g (x₀ - t))‖ ≤ s.indicator (fun t => ‖L‖ * ‖f t‖ * ⨆ i : s', ‖g i‖) t := by
    filter_upwards
    refine le_indicator (fun t ht => ?_) fun t ht => ?_
    · apply_rules [L.le_of_opNorm₂_le_of_le, le_rfl]
      refine (le_ciSup_set hbg <| mem_preimage.mpr ?_)
      rwa [neg_sub, sub_add_cancel]
    · have : t ∉ support fun t => L (f t) (g (x₀ - t)) := mt (fun h => h2s h) ht
      rw [notMem_support.mp this, norm_zero]
  refine Integrable.mono' ?_ ?_ this
  · rw [integrable_indicator_iff hs]; exact ((hf.norm.const_mul _).mul_const _).integrableOn
  · exact hf.aestronglyMeasurable.convolution_integrand_snd' L hmg

/-- If `‖f‖ *[μ] ‖g‖` is integrable, then `f *[L, μ] g` is integrable. -/
theorem ConvolutionIntegrableAt.of_norm' {x₀ : G}
    (h : ConvolutionIntegrableAt (fun x => ‖f x‖) (fun x => ‖g x‖) x₀ (mul ℝ ℝ) μ)
    (hmf : AEStronglyMeasurable f μ) (hmg : AEStronglyMeasurable g <| map (fun t => x₀ - t) μ) :
    ConvolutionIntegrableAt f g x₀ L μ := by
  refine (h.const_mul ‖L‖).mono'
    (hmf.convolution_integrand_snd' L hmg) (Eventually.of_forall fun x => ?_)
  rw [mul_apply', ← mul_assoc]
  apply L.le_opNorm₂

end

section Left

variable [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite μ] [IsAddRightInvariant μ]

theorem AEStronglyMeasurable.convolution_integrand_snd (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) (x : G) :
    AEStronglyMeasurable (fun t => L (f t) (g (x - t))) μ :=
  hf.convolution_integrand_snd' L <|
    hg.mono_ac <| (quasiMeasurePreserving_sub_left_of_right_invariant μ x).absolutelyContinuous

theorem AEStronglyMeasurable.convolution_integrand_swap_snd
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) (x : G) :
    AEStronglyMeasurable (fun t => L (f (x - t)) (g t)) μ :=
  (hf.mono_ac
        (quasiMeasurePreserving_sub_left_of_right_invariant μ
            x).absolutelyContinuous).convolution_integrand_swap_snd'
    L hg

/-- If `‖f‖ *[μ] ‖g‖` is integrable, then `f *[L, μ] g` is integrable. -/
theorem ConvolutionIntegrableAt.of_norm {x₀ : G}
    (h : ConvolutionIntegrableAt (fun x => ‖f x‖) (fun x => ‖g x‖) x₀ (mul ℝ ℝ) μ)
    (hmf : AEStronglyMeasurable f μ) (hmg : AEStronglyMeasurable g μ) :
    ConvolutionIntegrableAt f g x₀ L μ :=
  h.of_norm' L hmf <|
    hmg.mono_ac (quasiMeasurePreserving_sub_left_of_right_invariant μ x₀).absolutelyContinuous

end Left

section Right

variable [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite μ] [IsAddRightInvariant μ] [SFinite ν]

theorem AEStronglyMeasurable.convolution_integrand (hf : AEStronglyMeasurable f ν)
    (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (fun p : G × G => L (f p.2) (g (p.1 - p.2))) (μ.productBySections ν) :=
  hf.convolution_integrand' L <|
    hg.mono_ac (quasiMeasurePreserving_sub_of_right_invariant μ ν).absolutelyContinuous

theorem Integrable.convolution_integrand (hf : Integrable f ν) (hg : Integrable g μ) :
    Integrable (fun p : G × G ↦ L (f p.2) (g (p.1 - p.2))) (μ.productBySections ν) := by
  have hi : Integrable (fun p : G × G ↦ L (f p.1) (g p.2)) (ν.productBySections μ) :=
    hf.op_fst_snd (op := fun u v ↦ L u v) L.continuous₂ ⟨‖L‖, L.le_opNorm₂⟩ hg
  have h := (measurePreserving_prod_sub_swap μ ν).integrable_comp_of_integrable hi
  exact h

theorem Integrable.ae_convolution_integrable (hf : Integrable f ν) (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, ConvolutionIntegrableAt f g x L ν :=
  (hf.convolution_integrand L hg).prod_right_ae

end Right

variable [TopologicalSpace G] [IsTopologicalAddGroup G] [BorelSpace G]

theorem _root_.HasCompactSupport.convolutionIntegrableAt {x₀ : G}
    (h : HasCompactSupport fun t => L (f t) (g (x₀ - t))) (hf : LocallyIntegrable f μ)
    (hg : Continuous g) : ConvolutionIntegrableAt f g x₀ L μ := by
  let u := (Homeomorph.neg G).trans (Homeomorph.addRight x₀)
  let v := (Homeomorph.neg G).trans (Homeomorph.addLeft x₀)
  apply ((u.isCompact_preimage.mpr h).bddAbove_image hg.norm.continuousOn).convolutionIntegrableAt'
    L
    isClosed_closure.measurableSet subset_closure (hf.integrableOn_isCompact h)
  have A : AEStronglyMeasurable (g ∘ v)
      (μ.restrict (tsupport fun t : G => L (f t) (g (x₀ - t)))) := by
    apply (hg.comp v.continuous).continuousOn.aestronglyMeasurable_of_isCompact h
    exact (isClosed_tsupport _).measurableSet
  convert!
    ((v.continuous.measurable.measurePreserving
              (μ.restrict (tsupport fun t => L (f t) (g (x₀ - t))))).aestronglyMeasurable_comp_iff
          v.measurableEmbedding).1
      A
  ext x
  simp only [v, Homeomorph.neg, sub_eq_add_neg, val_toAddUnits_apply, Homeomorph.trans_apply,
    Equiv.neg_apply, Homeomorph.homeomorph_mk_coe, Homeomorph.coe_addLeft]

theorem _root_.HasCompactSupport.convolutionIntegrable_right (hcg : HasCompactSupport g)
    (hf : LocallyIntegrable f μ) (hg : Continuous g) : ConvolutionIntegrable f g L μ := by
  intro x₀
  refine HasCompactSupport.convolutionIntegrableAt L ?_ hf hg
  refine (hcg.comp_homeomorph (Homeomorph.subLeft x₀)).mono ?_
  refine fun t => mt fun ht : g (x₀ - t) = 0 => ?_
  simp_rw [ht, (L _).map_zero]

theorem _root_.HasCompactSupport.convolutionIntegrable_left_of_continuous_right
    (hcf : HasCompactSupport f) (hf : LocallyIntegrable f μ) (hg : Continuous g) :
    ConvolutionIntegrable f g L μ := by
  intro x₀
  refine HasCompactSupport.convolutionIntegrableAt L ?_ hf hg
  refine hcf.mono ?_
  refine fun t => mt fun ht : f t = 0 => ?_
  simp_rw [ht, L.map_zero₂]

end Group

section CommGroup

variable [AddCommGroup G]

section MeasurableGroup

variable [MeasurableNeg G] [IsAddLeftInvariant μ]

/-- A sufficient condition for integrability of the convolution integrand.
We assume that the integrand has compact support and `g` is bounded on this support (note that
both properties hold if `g` is continuous with compact support). We also require that `f` is
integrable on the support of the integrand, and that both functions are strongly measurable.

This is a variant of `BddAbove.convolutionIntegrableAt'` in an abelian group with a left-invariant
measure. This allows us to state the boundedness and measurability of `g` in a more natural way. -/
theorem _root_.BddAbove.convolutionIntegrableAt [MeasurableAdd₂ G] [SFinite μ] {x₀ : G} {s : Set G}
    (hbg : BddAbove ((fun i => ‖g i‖) '' ((fun t => x₀ - t) ⁻¹' s))) (hs : MeasurableSet s)
    (h2s : (support fun t => L (f t) (g (x₀ - t))) ⊆ s) (hf : IntegrableOn f s μ)
    (hmg : AEStronglyMeasurable g μ) : ConvolutionIntegrableAt f g x₀ L μ := by
  refine BddAbove.convolutionIntegrableAt' L ?_ hs h2s hf ?_
  · simp_rw [← sub_eq_neg_add, hbg]
  · have : AEStronglyMeasurable g (map (fun t : G => x₀ - t) μ) :=
      hmg.mono_ac (quasiMeasurePreserving_sub_left_of_right_invariant μ x₀).absolutelyContinuous
    apply this.mono_measure
    exact map_mono restrict_le_self (measurable_const.sub measurable_id')

variable {L} [MeasurableAdd G] [IsNegInvariant μ]

theorem convolutionIntegrableAt_flip :
    ConvolutionIntegrableAt g f x L.flip μ ↔ ConvolutionIntegrableAt f g x L μ := by
  simp_rw [ConvolutionIntegrableAt, ← integrable_comp_sub_left (fun t => L (f t) (g (x - t))) x,
    sub_sub_cancel, flip_apply]

theorem ConvolutionIntegrableAt.integrable_swap (h : ConvolutionIntegrableAt f g x L μ) :
    Integrable (fun t => L (f (x - t)) (g t)) μ := by
  convert! h.comp_sub_left x
  simp_rw [sub_sub_self]

theorem convolutionIntegrableAt_iff_integrable_swap :
    ConvolutionIntegrableAt f g x L μ ↔ Integrable (fun t => L (f (x - t)) (g t)) μ :=
  convolutionIntegrableAt_flip.symm

end MeasurableGroup

variable [TopologicalSpace G] [IsTopologicalAddGroup G] [BorelSpace G]
variable [IsAddLeftInvariant μ] [IsNegInvariant μ]

theorem _root_.HasCompactSupport.convolutionIntegrable_left
    (hcf : HasCompactSupport f) (hf : Continuous f)
    (hg : LocallyIntegrable g μ) : ConvolutionIntegrable f g L μ := fun x₀ =>
  convolutionIntegrableAt_flip.mp <| hcf.convolutionIntegrable_right L.flip hg hf x₀

theorem _root_.HasCompactSupport.convolutionIntegrable_right_of_continuous_left
    (hcg : HasCompactSupport g) (hf : Continuous f) (hg : LocallyIntegrable g μ) :
    ConvolutionIntegrable f g L μ := fun x₀ =>
  convolutionIntegrableAt_flip.mp <|
    hcg.convolutionIntegrable_left_of_continuous_right L.flip hg hf x₀

end CommGroup

end ConvolutionIntegrable

variable [NormedSpace ℝ F]

/-- The value of the convolution at a point. -/
abbrev HasConvolutionAt [Sub G] (f : G → E) (g : G → E') (x : G) (L : E →L[𝕜] E' →L[𝕜] F)
    (μ : Measure G) (v : F) : Prop :=
  HasBochnerIntegral (fun t ↦ L (f t) (g (x - t))) v μ

/-- The convolution exists at a point precisely when the weighted integral exists there. -/
abbrev ConvolutionExistsAt [Sub G] (f : G → E) (g : G → E') (x : G)
    (L : E →L[𝕜] E' →L[𝕜] F) (μ : Measure G := by volume_tac) : Prop :=
  BochnerIntegralExists (fun t ↦ L (f t) (g (x - t))) μ

/-- Existence of a target-valued convolution at every point. -/
def ConvolutionExists [Sub G] (f : G → E) (g : G → E') (L : E →L[𝕜] E' →L[𝕜] F)
    (μ : Measure G := by volume_tac) : Prop :=
  ∀ x, ConvolutionExistsAt f g x L μ

section Existence

variable {L} [Sub G]

theorem ConvolutionExistsAt.integrable (h : ConvolutionExistsAt f g x L μ) :
    Integrable (fun t ↦ L (f t) (g (x - t))) μ :=
  BochnerIntegralExists.integrable h

theorem ConvolutionIntegrableAt.convolutionExistsAt [CompleteSpace F]
    (h : ConvolutionIntegrableAt f g x L μ) : ConvolutionExistsAt f g x L μ :=
  h.integrable.bochnerIntegralExists

theorem ConvolutionIntegrable.convolutionExists [CompleteSpace F]
    (h : ConvolutionIntegrable f g L μ) : ConvolutionExists f g L μ :=
  fun x ↦ (h x).convolutionExistsAt

theorem convolutionExistsAt_iff [CompleteSpace F] :
    ConvolutionExistsAt f g x L μ ↔ ConvolutionIntegrableAt f g x L μ :=
  ⟨fun h ↦ h.integrable, fun h ↦ h.convolutionExistsAt⟩

theorem ConvolutionExists.apply (h : ConvolutionExists f g L μ) (x : G) :
    ConvolutionExistsAt f g x L μ := h x

end Existence

/-- Convolution at `x` on its exact domain. -/
noncomputable def convolution [Sub G] (f : G → E) (g : G → E') (L : E →L[𝕜] E' →L[𝕜] F)
    (μ : Measure G) (x : G) (h : ConvolutionExistsAt f g x L μ) : F :=
  integral μ _ h

/-- The convolution of two functions with respect to a bilinear operation `L` and a measure `μ`. -/
scoped[Convolution] notation:67 f " ⋆[" L:67 ", " μ:67 "] " g:66 => convolution f g L μ

/-- The convolution of two functions with respect to a bilinear operation `L` and the volume. -/
scoped[Convolution]
  notation:67 f " ⋆[" L:67 "] " g:66 => convolution f g L MeasureSpace.volume

/-- The convolution of two real-valued functions with respect to volume. -/
scoped[Convolution]
  notation:67 f " ⋆ " g:66 =>
    convolution f g (ContinuousLinearMap.lsmul ℝ ℝ) MeasureSpace.volume

open scoped Convolution

theorem hasConvolutionAt_convolution [Sub G] (h : ConvolutionExistsAt f g x L μ) :
    HasConvolutionAt f g x L μ (convolution f g L μ x h) :=
  hasBochnerIntegral_integral h

theorem convolution_def [Sub G] (h : ConvolutionExistsAt f g x L μ) :
    (f ⋆[L, μ] g) x h = integral μ (fun t ↦ L (f t) (g (x - t))) h := rfl

theorem convolution_lsmul [Sub G] {f : G → 𝕜} {g : G → F}
    (h : ConvolutionExistsAt f g x (lsmul 𝕜 𝕜) μ) :
    (f ⋆[lsmul 𝕜 𝕜, μ] g) x h = integral μ (fun t ↦ f t • g (x - t)) h := rfl

theorem convolution_mul [Sub G] [NormedSpace ℝ 𝕜] {f : G → 𝕜} {g : G → 𝕜}
    (h : ConvolutionExistsAt f g x (mul 𝕜 𝕜) μ) :
    (f ⋆[mul 𝕜 𝕜, μ] g) x h = integral μ (fun t ↦ f t * g (x - t)) h := rfl

section Group

variable {L} [AddGroup G] {u v : F}

theorem HasConvolutionAt.smul_left [SMulCommClass ℝ 𝕜 F]
    (h : HasConvolutionAt f g x L μ u) (c : 𝕜) :
    HasConvolutionAt (c • f) g x L μ (c • u) :=
  (h.smul_of_comm c).congr (ae_of_all _ fun t ↦ by simp only [Pi.smul_apply, L.map_smul₂])

theorem HasConvolutionAt.smul_right [SMulCommClass ℝ 𝕜 F]
    (h : HasConvolutionAt f g x L μ u) (c : 𝕜) :
    HasConvolutionAt f (c • g) x L μ (c • u) :=
  (h.smul_of_comm c).congr (ae_of_all _ fun t ↦ by simp only [Pi.smul_apply, map_smul])

theorem smul_convolution [SMulCommClass ℝ 𝕜 F] (h : ConvolutionExistsAt f g x L μ) (c : 𝕜) :
    convolution (c • f) g L μ x (HasConvolutionAt.smul_left h.choose_spec c).bochnerIntegralExists =
      c • convolution f g L μ x h :=
  (HasConvolutionAt.smul_left (hasConvolutionAt_convolution L h) c).integral_eq

theorem convolution_smul [SMulCommClass ℝ 𝕜 F] (h : ConvolutionExistsAt f g x L μ) (c : 𝕜) :
    convolution f (c • g) L μ x
      (HasConvolutionAt.smul_right h.choose_spec c).bochnerIntegralExists =
      c • convolution f g L μ x h :=
  (HasConvolutionAt.smul_right (hasConvolutionAt_convolution L h) c).integral_eq

theorem hasConvolutionAt_zero_left : HasConvolutionAt 0 g x L μ 0 :=
  HasBochnerIntegral.zero.congr (ae_of_all _ fun t ↦ by simp)

theorem hasConvolutionAt_zero_right : HasConvolutionAt f 0 x L μ 0 :=
  HasBochnerIntegral.zero.congr (ae_of_all _ fun t ↦ by simp)

@[simp]
theorem zero_convolution :
    convolution 0 g L μ x hasConvolutionAt_zero_left.bochnerIntegralExists = 0 :=
  hasConvolutionAt_zero_left.integral_eq

@[simp]
theorem convolution_zero :
    convolution f 0 L μ x hasConvolutionAt_zero_right.bochnerIntegralExists = 0 :=
  hasConvolutionAt_zero_right.integral_eq

theorem HasConvolutionAt.add_right (h : HasConvolutionAt f g x L μ u)
    (h' : HasConvolutionAt f g' x L μ v) : HasConvolutionAt f (g + g') x L μ (u + v) :=
  (h.add h').congr (ae_of_all _ fun t ↦ by simp only [Pi.add_apply, map_add])

theorem HasConvolutionAt.add_left (h : HasConvolutionAt f g x L μ u)
    (h' : HasConvolutionAt f' g x L μ v) : HasConvolutionAt (f + f') g x L μ (u + v) :=
  (h.add h').congr (ae_of_all _ fun t ↦ by simp only [Pi.add_apply, L.map_add₂])

theorem ConvolutionExistsAt.distrib_add (h : ConvolutionExistsAt f g x L μ)
    (h' : ConvolutionExistsAt f g' x L μ) :
    convolution f (g + g') L μ x
      (HasConvolutionAt.add_right h.choose_spec h'.choose_spec).bochnerIntegralExists =
      convolution f g L μ x h + convolution f g' L μ x h' :=
  (HasConvolutionAt.add_right (hasConvolutionAt_convolution L h)
    (hasConvolutionAt_convolution L h')).integral_eq

theorem ConvolutionExists.distrib_add (h : ConvolutionExists f g L μ)
    (h' : ConvolutionExists f g' L μ) : ConvolutionExists f (g + g') L μ :=
  fun x ↦ (HasConvolutionAt.add_right (h x).choose_spec (h' x).choose_spec).bochnerIntegralExists

theorem ConvolutionExistsAt.add_distrib (h : ConvolutionExistsAt f g x L μ)
    (h' : ConvolutionExistsAt f' g x L μ) :
    convolution (f + f') g L μ x
      (HasConvolutionAt.add_left h.choose_spec h'.choose_spec).bochnerIntegralExists =
      convolution f g L μ x h + convolution f' g L μ x h' :=
  (HasConvolutionAt.add_left (hasConvolutionAt_convolution L h)
    (hasConvolutionAt_convolution L h')).integral_eq

theorem ConvolutionExists.add_distrib (h : ConvolutionExists f g L μ)
    (h' : ConvolutionExists f' g L μ) : ConvolutionExists (f + f') g L μ :=
  fun x ↦ (HasConvolutionAt.add_left (h x).choose_spec (h' x).choose_spec).bochnerIntegralExists

theorem convolution_mono_right {f g g' : G → ℝ} (hfg : ConvolutionExistsAt f g x (lsmul ℝ ℝ) μ)
    (hfg' : ConvolutionExistsAt f g' x (lsmul ℝ ℝ) μ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, g x ≤ g' x) :
    (f ⋆[lsmul ℝ ℝ, μ] g) x hfg ≤ (f ⋆[lsmul ℝ ℝ, μ] g') x hfg' :=
  integral_mono hfg hfg' (fun t ↦ mul_le_mul_of_nonneg_left (hg _) (hf t))

theorem convolution_mono_right_of_nonneg {f g g' : G → ℝ}
    (hfg' : ConvolutionExistsAt f g' x (lsmul ℝ ℝ) μ) (hf : ∀ x, 0 ≤ f x)
    (hg : ∀ x, g x ≤ g' x) (hg₀ : ∀ x, 0 ≤ g x)
    (hm : AEStronglyMeasurable (fun t ↦ f t * g (x - t)) μ) :
    ∃ h : ConvolutionExistsAt f g x (lsmul ℝ ℝ) μ,
      convolution f g (lsmul ℝ ℝ) μ x h ≤ convolution f g' (lsmul ℝ ℝ) μ x hfg' := by
  have h : Integrable (fun t ↦ f t * g (x - t)) μ := by
    refine hfg'.integrable.mono' hm (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hf _) (hg₀ _))]
    exact mul_le_mul_of_nonneg_left (hg _) (hf _)
  exact ⟨h.bochnerIntegralExists, convolution_mono_right h.bochnerIntegralExists hfg' hf hg⟩

variable (L)

theorem HasConvolutionAt.congr_ae [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite μ]
    [IsAddRightInvariant μ] (h : HasConvolutionAt f g x L μ u)
    (h1 : f =ᵐ[μ] f') (h2 : g =ᵐ[μ] g') : HasConvolutionAt f' g' x L μ u :=
  h.congr ((h1.prodMk <| h2.comp_tendsto
    (quasiMeasurePreserving_sub_left_of_right_invariant μ x).tendsto_ae).fun_comp
      ↿fun x y ↦ L x y)

theorem convolution_congr [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite μ]
    [IsAddRightInvariant μ] (h1 : f =ᵐ[μ] f') (h2 : g =ᵐ[μ] g')
    (h : ConvolutionExistsAt f g x L μ) :
    convolution f g L μ x h =
      convolution f' g' L μ x
        (HasConvolutionAt.congr_ae L h.choose_spec h1 h2).bochnerIntegralExists :=
  (HasConvolutionAt.congr_ae L (hasConvolutionAt_convolution L h) h1 h2).integral_eq.symm

theorem support_convolution_subset_swap {u : G → F}
    (h : ∀ x, HasConvolutionAt f g x L μ (u x)) : support u ⊆ support g + support f := by
  intro x h2x
  by_contra hx
  apply h2x
  refine (h x).unique (HasBochnerIntegral.zero.congr (ae_of_all _ fun t ↦ ?_))
  simp_rw [Set.mem_add, ← exists_and_left, not_exists, not_and_or, notMem_support] at hx
  rcases hx (x - t) t with (h | h | h)
  · simp [h]
  · simp [h]
  · exact (h <| sub_add_cancel x t).elim

section IsAddRightInvariant

variable [MeasurableAdd₂ G] [MeasurableNeg G] [SFinite μ] [IsAddRightInvariant μ]

theorem Integrable.ae_convolution_exists [CompleteSpace F] (hf : Integrable f ν)
    [SFinite ν] (hg : Integrable g μ) : ∀ᵐ x ∂μ, ConvolutionExistsAt f g x L ν :=
  (hf.convolution_integrand L hg).prod_right_ae.mono fun _ h ↦ h.bochnerIntegralExists

protected theorem AEStronglyMeasurable.convolution (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) {u : G → F}
    (h : ∀ᵐ x ∂μ, HasConvolutionAt f g x L μ (u x)) : AEStronglyMeasurable u μ :=
  (hf.convolution_integrand L hg).integral_prod_right' h

theorem Integrable.integrable_convolution (hf : Integrable f μ)
    (hg : Integrable g μ) {u : G → F}
    (h : ∀ᵐ x ∂μ, HasConvolutionAt f g x L μ (u x)) : Integrable u μ :=
  (hf.convolution_integrand L hg).integral_prod_left h

end IsAddRightInvariant

section IsAddLeftInvariant

variable [MeasurableAdd₂ G] [MeasurableNeg G] [IsNegInvariant μ] [IsAddLeftInvariant μ]

omit [NormedSpace ℝ F] in
lemma eLpNorm_convolution_integrand_le {p q r : ENNReal} [hpq : p.HolderTriple q r]
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) (x₀ : G) :
    eLpNorm (fun a ↦ L (f a) (g (x₀ - a))) r μ ≤ ‖L‖ₑ * eLpNorm f p μ * eLpNorm g q μ := by
  have hmp := μ.measurePreserving_sub_left x₀
  rw [← eLpNorm_comp_measurePreserving hg hmp]
  exact eLpNorm_le_enorm_mul_eLpNorm_mul_eLpNorm L hf (hg.comp_measurePreserving hmp)

omit [NormedSpace ℝ F] in
/-- If `MemLp f p μ` and `MemLp g q μ`, where `p` and `q` are Hölder conjugates, then the
convolution integrand is integrable at every point. -/
theorem ConvolutionIntegrable.of_memLp_memLp [SFinite μ] [IsAddRightInvariant μ] {p q : ENNReal}
    [hpq : p.HolderConjugate q] (hfp : MemLp f p μ) (hgq : MemLp g q μ) :
    ConvolutionIntegrable f g L μ := by
  intro x
  refine memLp_one_iff_integrable.mp ⟨?_, ?_⟩
  · exact hfp.aestronglyMeasurable.convolution_integrand_snd L hgq.aestronglyMeasurable x
  · exact (eLpNorm_convolution_integrand_le L hfp.aestronglyMeasurable
      hgq.aestronglyMeasurable x).trans_lt (by finiteness)

theorem ConvolutionExists.of_memLp_memLp [SFinite μ] [IsAddRightInvariant μ] [CompleteSpace F]
    {p q : ENNReal} [p.HolderConjugate q] (hfp : MemLp f p μ) (hgq : MemLp g q μ) :
    ConvolutionExists f g L μ :=
  (ConvolutionIntegrable.of_memLp_memLp L hfp hgq).convolutionExists

theorem enorm_convolution_le {p q : ENNReal}
    [hpq : p.HolderConjugate q] (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (x₀ : G) (h : ConvolutionExistsAt f g x₀ L μ) :
    ‖convolution f g L μ x₀ h‖ₑ ≤ ‖L‖ₑ * eLpNorm f p μ * eLpNorm g q μ := by
  refine (enorm_integral_le_lintegral_enorm _ h).trans ?_
  rw [← eLpNorm_one_eq_lintegral_enorm]
  exact eLpNorm_convolution_integrand_le L hf hg x₀

end IsAddLeftInvariant

variable [TopologicalSpace G] [IsTopologicalAddGroup G]

protected theorem _root_.HasCompactSupport.convolution [T2Space G] (hcf : HasCompactSupport f)
    (hcg : HasCompactSupport g) {u : G → F} (h : ∀ x, HasConvolutionAt f g x L μ (u x)) :
    HasCompactSupport u :=
  (hcg.isCompact.add hcf).of_isClosed_subset isClosed_closure <|
    closure_minimal
      ((support_convolution_subset_swap L h).trans <| add_subset_add subset_closure subset_closure)
      (hcg.isCompact.add hcf).isClosed

variable [BorelSpace G] [TopologicalSpace P]

theorem _root_.HasCompactSupport.convolutionExists_right [CompleteSpace F]
    (hcg : HasCompactSupport g) (hf : LocallyIntegrable f μ) (hg : Continuous g) :
    ConvolutionExists f g L μ :=
  (hcg.convolutionIntegrable_right L hf hg).convolutionExists

theorem _root_.HasCompactSupport.convolutionExists_left_of_continuous_right [CompleteSpace F]
    (hcf : HasCompactSupport f) (hf : LocallyIntegrable f μ) (hg : Continuous g) :
    ConvolutionExists f g L μ :=
  (hcf.convolutionIntegrable_left_of_continuous_right L hf hg).convolutionExists

omit [BorelSpace G] in
/-- The convolution `f * g` is continuous if `f` is locally integrable and `g` is continuous and
compactly supported. Version where `g` depends on an additional parameter in a subset `s` of
a parameter space `P` (and the compact support `k` is independent of the parameter in `s`). -/
theorem continuousOn_convolution_right_with_param {g : P → G → E'} {s : Set P} {k : Set G}
    (hk : IsCompact k) (hgs : ∀ p, ∀ x, p ∈ s → x ∉ k → g p x = 0)
    (hf : LocallyIntegrable f μ) (hg : ContinuousOn ↿g (s ×ˢ univ))
    {u : P × G → F} (h : ∀ q ∈ s ×ˢ (univ : Set G), HasConvolutionAt f (g q.1) q.2 L μ (u q)) :
    ContinuousOn u (s ×ˢ univ) := by
  /- First get rid of the case where the space is not locally compact. Then `g` vanishes everywhere
  and the conclusion is trivial. -/
  by_cases! H : ∀ p ∈ s, ∀ x, g p x = 0
  · apply (continuousOn_const (c := 0)).congr
    rintro ⟨p, x⟩ ⟨hp, -⟩
    refine (h (p, x) ⟨hp, mem_univ _⟩).unique (HasBochnerIntegral.zero.congr ?_)
    exact ae_of_all _ fun y ↦ by simp [H p hp]
  have : LocallyCompactSpace G := by
    rcases H with ⟨p, hp, x, hx⟩
    have A : support (g p) ⊆ k := support_subset_iff'.2 (fun y hy ↦ hgs p y hp hy)
    have B : Continuous (g p) := by
      refine hg.comp_continuous (.prodMk_right _) fun x => ?_
      simpa only [prodMk_mem_set_prod_eq, mem_univ, and_true] using hp
    rcases eq_zero_or_locallyCompactSpace_of_support_subset_isCompact_of_addGroup hk A B with H | H
    · simp [H] at hx
    · exact H
  /- Since `G` is locally compact, one may thicken `k` a little bit into a larger compact set
  `(-k) + t`, outside of which all functions that appear in the convolution vanish. Then we can
  apply a continuity statement for integrals depending on a parameter, with respect to
  locally integrable functions and compactly supported continuous functions. -/
  rintro ⟨q₀, x₀⟩ ⟨hq₀, -⟩
  obtain ⟨t, t_comp, ht⟩ : ∃ t, IsCompact t ∧ t ∈ 𝓝 x₀ := exists_compact_mem_nhds x₀
  let k' : Set G := (-k) +ᵥ t
  have k'_comp : IsCompact k' := IsCompact.vadd_set hk.neg t_comp
  let g' : (P × G) → G → E' := fun p x ↦ g p.1 (p.2 - x)
  let s' : Set (P × G) := s ×ˢ t
  have A : ContinuousOn g'.uncurry (s' ×ˢ univ) := by
    have : g'.uncurry = g.uncurry ∘ (fun w ↦ (w.1.1, w.1.2 - w.2)) := by ext y; rfl
    rw [this]
    refine hg.comp (by fun_prop) ?_
    simp +contextual [s', MapsTo]
  have B : ContinuousOn u s' := by
    refine continuousOn_integral_bilinear_of_locally_integrable_of_compact_support L k'_comp A ?_
      (hf.integrableOn_isCompact k'_comp) (fun p hp ↦ h p ⟨hp.1, mem_univ _⟩)
    rintro ⟨p, x⟩ y ⟨hp, hx⟩ hy
    apply hgs p _ hp
    contrapose hy
    exact ⟨y - x, by simpa using hy, x, hx, by simp⟩
  apply ContinuousWithinAt.mono_of_mem_nhdsWithin (B (q₀, x₀) ⟨hq₀, mem_of_mem_nhds ht⟩)
  exact mem_nhdsWithin_prod_iff.2 ⟨s, self_mem_nhdsWithin, t, nhdsWithin_le_nhds ht, Subset.rfl⟩

omit [BorelSpace G] in
theorem continuousOn_convolution_right_with_param_comp {s : Set P} {v : P → G}
    (hv : ContinuousOn v s) {g : P → G → E'} {k : Set G} (hk : IsCompact k)
    (hgs : ∀ p, ∀ x, p ∈ s → x ∉ k → g p x = 0) (hf : LocallyIntegrable f μ)
    (hg : ContinuousOn ↿g (s ×ˢ univ)) {u : P × G → F}
    (h : ∀ q ∈ s ×ˢ (univ : Set G), HasConvolutionAt f (g q.1) q.2 L μ (u q)) :
    ContinuousOn (fun x ↦ u (x, v x)) s := by
  apply (continuousOn_convolution_right_with_param L hk hgs hf hg h).comp
    (continuousOn_id.prodMk hv)
  intro x hx
  exact ⟨hx, mem_univ _⟩

omit [BorelSpace G] in
theorem _root_.HasCompactSupport.continuous_convolution_right (hcg : HasCompactSupport g)
    (hf : LocallyIntegrable f μ) (hg : Continuous g) {u : G → F}
    (h : ∀ x, HasConvolutionAt f g x L μ (u x)) : Continuous u := by
  rw [← continuousOn_univ]
  let g' : G → G → E' := fun _ q ↦ g q
  have h' : ContinuousOn ↿g' (univ ×ˢ univ) := (hg.comp continuous_snd).continuousOn
  exact continuousOn_convolution_right_with_param_comp L
    (continuousOn_univ.2 continuous_id) hcg
    (fun p x _ hx ↦ image_eq_zero_of_notMem_tsupport hx) hf h' (u := fun q ↦ u q.2)
    (fun q _ ↦ h q.2)

omit [BorelSpace G] in
theorem _root_.BddAbove.continuous_convolution_right_of_integrable
    [FirstCountableTopology G]
    (hbg : BddAbove (range fun x ↦ ‖g x‖)) (hf : Integrable f μ) (hg : Continuous g)
    {u : G → F} (h : ∀ x, HasConvolutionAt f g x L μ (u x)) : Continuous u := by
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  have hb : ∀ᶠ x in 𝓝 x₀, ∀ᵐ t : G ∂μ, ‖L (f t) (g (x - t))‖ ≤ ‖L‖ * ‖f t‖ * ⨆ i, ‖g i‖ := by
    filter_upwards with x
    filter_upwards with t
    apply_rules [L.le_of_opNorm₂_le_of_le, le_rfl, le_ciSup hbg (x - t)]
  refine continuousAt_of_dominated (F := fun x t ↦ L (f t) (g (x - t)))
    (h x₀) (Eventually.of_forall h) hb (by fun_prop) ?_
  filter_upwards with t
  fun_prop

end Group

section CommGroup

variable [AddCommGroup G]

theorem support_convolution_subset {u : G → F} (h : ∀ x, HasConvolutionAt f g x L μ (u x)) :
    support u ⊆ support f + support g :=
  (support_convolution_subset_swap L h).trans (add_comm _ _).subset

variable [MeasurableNeg G] [MeasurableAdd G]
variable [IsAddLeftInvariant μ] [IsNegInvariant μ]

section Measurable

theorem HasConvolutionAt.flip {v : F} (h : HasConvolutionAt f g x L μ v) :
    HasConvolutionAt g f x L.flip μ v := by
  refine (h.comp_measurePreserving (μ.measurePreserving_sub_left x)).congr ?_
  filter_upwards with t
  simp

theorem convolutionExistsAt_flip :
    ConvolutionExistsAt g f x L.flip μ ↔ ConvolutionExistsAt f g x L μ :=
  ⟨fun h ↦ (HasConvolutionAt.flip L.flip h.choose_spec).bochnerIntegralExists,
    fun h ↦ (HasConvolutionAt.flip L h.choose_spec).bochnerIntegralExists⟩

theorem ConvolutionExistsAt.integrable_swap (h : ConvolutionExistsAt f g x L μ) :
    Integrable (fun t ↦ L (f (x - t)) (g t)) μ :=
  (HasConvolutionAt.flip L h.choose_spec).integrable

theorem convolution_flip (h : ConvolutionExistsAt f g x L μ) :
    convolution g f L.flip μ x ((convolutionExistsAt_flip L).mpr h) = convolution f g L μ x h :=
  (HasConvolutionAt.flip L (hasConvolutionAt_convolution L h)).integral_eq

theorem convolution_symm (L : E →L[𝕜] E →L[𝕜] F) (hL : L.flip = L)
    (h : ConvolutionExistsAt f f' x L μ) (h' : ConvolutionExistsAt f' f x L μ) :
    convolution f f' L μ x h = convolution f' f L μ x h' := by
  have he := HasConvolutionAt.flip L (hasConvolutionAt_convolution L h)
  rw [hL] at he
  exact he.integral_eq.symm

theorem convolution_eq_swap (h : ConvolutionExistsAt f g x L μ) :
    convolution f g L μ x h = integral μ (fun t ↦ L (f (x - t)) (g t))
      ((convolutionExistsAt_flip L).mpr h) :=
  (convolution_flip L h).symm

theorem convolution_lsmul_swap {f : G → 𝕜} {g : G → F}
    (h : ConvolutionExistsAt f g x (lsmul 𝕜 𝕜) μ) :
    convolution f g (lsmul 𝕜 𝕜) μ x h =
      integral μ (fun t ↦ f (x - t) • g t) ((convolutionExistsAt_flip (lsmul 𝕜 𝕜)).mpr h) :=
  convolution_eq_swap _ h

theorem convolution_mul_swap [NormedSpace ℝ 𝕜] {f : G → 𝕜} {g : G → 𝕜}
    (h : ConvolutionExistsAt f g x (mul 𝕜 𝕜) μ) :
    convolution f g (mul 𝕜 𝕜) μ x h =
      integral μ (fun t ↦ f (x - t) * g t) ((convolutionExistsAt_flip (mul 𝕜 𝕜)).mpr h) :=
  convolution_eq_swap _ h

theorem HasConvolutionAt.neg_of_neg_eq {v : F} (h : HasConvolutionAt f g x L μ v)
    (h1 : ∀ᵐ t ∂μ, f (-t) = f t) (h2 : ∀ᵐ t ∂μ, g (-t) = g t) :
    HasConvolutionAt f g (-x) L μ v := by
  refine (HasBochnerIntegral.of_invariant (fun t ↦ -t)
    measurable_neg (map_neg_eq_self μ) h).congr ?_
  filter_upwards [h1, (eventually_add_left_iff μ x).2 h2] with t ht ht'
  simp only [ht, sub_neg_eq_add, ← ht', neg_add']

theorem convolution_neg_of_neg_eq (h1 : ∀ᵐ t ∂μ, f (-t) = f t)
    (h2 : ∀ᵐ t ∂μ, g (-t) = g t) (h : ConvolutionExistsAt f g x L μ) :
    convolution f g L μ (-x)
      (HasConvolutionAt.neg_of_neg_eq L h.choose_spec h1 h2).bochnerIntegralExists =
      convolution f g L μ x h :=
  (HasConvolutionAt.neg_of_neg_eq L (hasConvolutionAt_convolution L h) h1 h2).integral_eq

end Measurable

variable [TopologicalSpace G] [IsTopologicalAddGroup G]

theorem _root_.HasCompactSupport.continuous_convolution_left
    (hcf : HasCompactSupport f) (hf : Continuous f) (hg : LocallyIntegrable g μ)
    {u : G → F} (h : ∀ x, HasConvolutionAt f g x L μ (u x)) : Continuous u :=
  hcf.continuous_convolution_right L.flip hg hf fun x ↦ HasConvolutionAt.flip L (h x)

theorem _root_.BddAbove.continuous_convolution_left_of_integrable
    [FirstCountableTopology G]
    (hbf : BddAbove (range fun x ↦ ‖f x‖)) (hf : Continuous f) (hg : Integrable g μ)
    {u : G → F} (h : ∀ x, HasConvolutionAt f g x L μ (u x)) : Continuous u :=
  hbf.continuous_convolution_right_of_integrable L.flip hg hf fun x ↦ HasConvolutionAt.flip L (h x)

end CommGroup

section NormedAddCommGroup

variable [SeminormedAddCommGroup G]

theorem convolution_eq_right' {x₀ : G} {R : ℝ} (hf : support f ⊆ ball (0 : G) R)
    (hg : ∀ x ∈ ball x₀ R, g x = g x₀) (h : ConvolutionExistsAt f g x₀ L μ)
    (hu : BochnerIntegralExists (fun t ↦ L (f t) (g x₀)) μ) :
    convolution f g L μ x₀ h = integral μ (fun t ↦ L (f t) (g x₀)) hu := by
  have h2 : ∀ t, L (f t) (g (x₀ - t)) = L (f t) (g x₀) := fun t ↦ by
    by_cases ht : t ∈ support f
    · have h2t := hf ht
      rw [mem_ball_zero_iff] at h2t
      specialize hg (x₀ - t)
      rw [sub_eq_add_neg, add_mem_ball_iff_norm, norm_neg, ← sub_eq_add_neg] at hg
      rw [hg h2t]
    · rw [notMem_support] at ht
      simp_rw [ht, L.map_zero₂]
  exact ((hasConvolutionAt_convolution L h).congr (ae_of_all _ h2)).integral_eq.symm

/-- Estimate two specified values directly. Neither the convolution nor the
comparison integral needs to exist away from the point of evaluation. -/
theorem dist_convolution_le' {x₀ : G} {R ε : ℝ} {z₀ : E'} {u v : F} (hε : 0 ≤ ε)
    (hif : Integrable f μ) (hf : support f ⊆ ball (0 : G) R)
    (hg : ∀ x ∈ ball x₀ R, dist (g x) z₀ ≤ ε)
    (hu : HasConvolutionAt f g x₀ L μ u) (hv : HasBochnerIntegral (fun t ↦ L (f t) z₀) v μ) :
    dist u v ≤ (‖L‖ * integral μ (fun x ↦ ‖f x‖) hif.norm.bochnerIntegralExists) * ε := by
  have h2 : ∀ t, dist (L (f t) (g (x₀ - t))) (L (f t) z₀) ≤ ‖L (f t)‖ * ε := by
    intro t; by_cases ht : t ∈ support f
    · have h2t := hf ht
      rw [mem_ball_zero_iff] at h2t
      specialize hg (x₀ - t)
      rw [sub_eq_add_neg, add_mem_ball_iff_norm, norm_neg, ← sub_eq_add_neg] at hg
      refine ((L (f t)).dist_le_opNorm _ _).trans ?_
      gcongr
      exact hg h2t
    · rw [notMem_support] at ht
      simp_rw [ht, L.map_zero₂, L.map_zero, norm_zero, zero_mul, dist_self]
      rfl
  let r := integral μ (fun x ↦ ‖f x‖) hif.norm.bochnerIntegralExists
  have hbound : HasBochnerIntegral (fun t ↦ ε * (‖L‖ * ‖f t‖)) (ε * (‖L‖ * r)) μ :=
    ((hasBochnerIntegral_integral hif.norm.bochnerIntegralExists).smul ‖L‖).smul ε
  have hd := hu.sub hv
  rw [dist_eq_norm, mul_comm _ ε]
  refine (hd.norm_le.trans_eq (L1.norm_of_fun_eq_integral_norm hd.integrable)).trans ?_
  refine (hasBochnerIntegral_integral hd.integrable.norm.bochnerIntegralExists).mono hbound ?_
  filter_upwards with t
  rw [Pi.sub_apply, ← dist_eq_norm, mul_comm ε]
  exact (h2 t).trans (mul_le_mul_of_nonneg_right (L.le_opNorm _) hε)

variable [NormedSpace ℝ E']

theorem dist_convolution_le {f : G → ℝ} {x₀ : G} {R ε : ℝ} {z₀ u : E'} (hε : 0 ≤ ε)
    (hf : support f ⊆ ball (0 : G) R) (hnf : ∀ x, 0 ≤ f x) (hintf : HasBochnerIntegral f 1 μ)
    (hg : ∀ x ∈ ball x₀ R, dist (g x) z₀ ≤ ε)
    (hu : HasConvolutionAt f g x₀ (lsmul ℝ ℝ) μ u) : dist u z₀ ≤ ε := by
  have hv : HasBochnerIntegral (fun t ↦ f t • z₀) z₀ μ := by
    simpa [Function.comp_def] using
      hintf.continuousLinearMap (ContinuousLinearMap.toSpanSingleton ℝ z₀)
  have hnorm : HasBochnerIntegral (fun x ↦ ‖f x‖) 1 μ :=
    hintf.congr (ae_of_all _ fun x ↦ (Real.norm_of_nonneg (hnf x)).symm)
  refine (dist_convolution_le' (lsmul ℝ ℝ) hε hintf.integrable hf hg hu hv).trans ?_
  rw [hnorm.integral_eq, mul_one]
  exact (mul_le_mul_of_nonneg_right opNorm_lsmul_le hε).trans_eq (one_mul ε)

theorem convolution_tendsto_right {ι} {g : ι → G → E'} {l : Filter ι} {x₀ : G} {z₀ : E'}
    {φ : ι → G → ℝ} {k : ι → G} {u : ι → E'}
    (hnφ : ∀ᶠ i in l, ∀ x, 0 ≤ φ i x) (hiφ : ∀ᶠ i in l, HasBochnerIntegral (φ i) 1 μ)
    (hφ : Tendsto (fun n ↦ support (φ n)) l (𝓝 0).smallSets)
    (hcg : Tendsto (uncurry g) (l ×ˢ 𝓝 x₀) (𝓝 z₀)) (hk : Tendsto k l (𝓝 x₀))
    (hu : ∀ᶠ i in l, HasConvolutionAt (φ i) (g i) (k i) (lsmul ℝ ℝ) μ (u i)) :
    Tendsto u l (𝓝 z₀) := by
  simp_rw [tendsto_smallSets_iff] at hφ
  rw [Metric.tendsto_nhds] at hcg ⊢
  simp_rw [Metric.eventually_prod_nhds_iff] at hcg
  intro ε hε
  have h2ε : 0 < ε / 3 := div_pos hε (by simp)
  obtain ⟨p, hp, δ, hδ, hgδ⟩ := hcg _ h2ε
  dsimp only [uncurry] at hgδ
  have h2k := hk.eventually (ball_mem_nhds x₀ <| half_pos hδ)
  have h2φ := hφ (ball (0 : G) _) <| ball_mem_nhds _ (half_pos hδ)
  filter_upwards [hp, h2k, h2φ, hnφ, hiφ, hu] with i hpi hki hφi hnφi hiφi hui
  have hgi : dist (g i (k i)) z₀ < ε / 3 := hgδ hpi (hki.trans <| half_lt_self hδ)
  have h1 : ∀ x' ∈ ball (k i) (δ / 2), dist (g i x') (g i (k i)) ≤ ε / 3 + ε / 3 := by
    intro x' hx'
    grw [dist_triangle_right, hgδ hpi ?_, hgi]
    grw [dist_triangle, hx'.out, hki, add_halves]
  have := dist_convolution_le (add_pos h2ε h2ε).le hφi hnφi hiφi h1 hui
  refine ((dist_triangle _ _ _).trans_lt (add_lt_add_of_le_of_lt this hgi)).trans_eq ?_
  ring

end NormedAddCommGroup

end Measurability

end NontriviallyNormedField

section RCLike

variable [RCLike 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 E'] [NormedSpace 𝕜 E'']
  [NormedSpace ℝ F] [NormedSpace 𝕜 F] [SigmaAlgebra G] {μ ν : Measure G}
  (L : E →L[𝕜] E' →L[𝕜] F)

section Assoc

variable [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [NormedAddCommGroup F''] [NormedSpace ℝ F''] [NormedSpace 𝕜 F'']
  {k : G → E''} {u : G → F} {v : G → F''}
  (L₂ : F →L[𝕜] E'' →L[𝕜] F') (L₃ : E →L[𝕜] F'' →L[𝕜] F')
  (L₄ : E' →L[𝕜] E'' →L[𝕜] F'')
  [AddGroup G] [SFinite μ] [SFinite ν] [IsAddRightInvariant μ]
  [MeasurableAdd₂ G] [MeasurableNeg G]

/-- The integral of any representative of the a.e. convolution is the pairing of
the integrals. This holds without completeness of the input or output spaces. -/
theorem hasBochnerIntegral_convolution [NormedSpace ℝ E] [NormedSpace ℝ E'] {a : E} {b : E'}
    (hf : HasBochnerIntegral f a ν) (hg : HasBochnerIntegral g b μ)
    (hu : ∀ᵐ x ∂μ, HasConvolutionAt f g x L ν (u x)) :
    HasBochnerIntegral u (L a b) μ := by
  have hp := (HasBochnerIntegral.prod_bilin L hf hg).comp_measurePreserving
    (measurePreserving_prod_sub_swap μ ν)
  have he : HasBochnerSectionIntegrals (fun p : G × G ↦ L (f p.2) (g (p.1 - p.2))) u μ ν := hu
  exact (he.hasBochnerIntegral_iff hp.integrable).mp hp

theorem integral_convolution [NormedSpace ℝ E] [NormedSpace ℝ E']
    (hf : BochnerIntegralExists f ν) (hg : BochnerIntegralExists g μ)
    (hu : ∀ᵐ x ∂μ, HasConvolutionAt f g x L ν (u x)) :
    integral μ u (hasBochnerIntegral_convolution L hf.choose_spec hg.choose_spec hu
      |>.bochnerIntegralExists) = L (integral ν f hf) (integral μ g hg) :=
  (hasBochnerIntegral_convolution L (hasBochnerIntegral_integral hf)
    (hasBochnerIntegral_integral hg) hu).integral_eq

variable [IsAddRightInvariant ν]

/-- Associativity as an equivalence. Given both a.e. inner convolutions, the two
outer convolutions have the same domain and the same value there. -/
theorem hasConvolutionAt_assoc {w : F'}
    (hL : ∀ x y z, L₂ (L x y) z = L₃ x (L₄ y z)) {x₀ : G}
    (hfg : ∀ᵐ y ∂μ, HasConvolutionAt f g y L ν (u y))
    (hgk : ∀ᵐ x ∂ν, HasConvolutionAt g k x L₄ μ (v x))
    (hi : Integrable (uncurry fun x y ↦ L₃ (f y) (L₄ (g (x - y)) (k (x₀ - x))))
      (μ.productBySections ν)) :
    HasConvolutionAt u k x₀ L₂ μ w ↔ HasConvolutionAt f v x₀ L₃ ν w := by
  let p := uncurry fun x y ↦ L₃ (f y) (L₄ (g (x - y)) (k (x₀ - x)))
  have h₁ : HasBochnerSectionIntegrals p (fun x ↦ L₂ (u x) (k (x₀ - x))) μ ν := by
    filter_upwards [hfg] with x hx
    refine (hx.continuousSemilinearMap (L₂.flip (k (x₀ - x)))).congr ?_
    exact ae_of_all _ fun y ↦ hL _ _ _
  have h₂ : HasBochnerSectionIntegrals (p ∘ Prod.swap) (fun y ↦ L₃ (f y) (v (x₀ - y))) ν μ := by
    filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant ν x₀).ae hgk] with y hy
    have ht := (hy.continuousSemilinearMap (L₃ (f y))).comp_measurePreserving
      (measurePreserving_sub_right μ y)
    refine ht.congr (ae_of_all _ fun x ↦ ?_)
    simp [p, sub_sub_sub_cancel_right]
  exact h₁.swap_iff h₂ hi

theorem convolution_assoc' (hL : ∀ x y z, L₂ (L x y) z = L₃ x (L₄ y z)) {x₀ : G}
    (hfg : ∀ᵐ y ∂μ, HasConvolutionAt f g y L ν (u y))
    (hgk : ∀ᵐ x ∂ν, HasConvolutionAt g k x L₄ μ (v x))
    (hi : Integrable (uncurry fun x y ↦ L₃ (f y) (L₄ (g (x - y)) (k (x₀ - x))))
      (μ.productBySections ν))
    (hl : ConvolutionExistsAt u k x₀ L₂ μ) (hr : ConvolutionExistsAt f v x₀ L₃ ν) :
    convolution u k L₂ μ x₀ hl = convolution f v L₃ ν x₀ hr :=
  ((hasConvolutionAt_assoc L L₂ L₃ L₄ hL hfg hgk hi).mp
    (hasConvolutionAt_convolution L₂ hl)).integral_eq.symm

/-- Associativity with a scalar convolution of the pointwise norms as majorant. -/
theorem convolution_assoc (hL : ∀ x y z, L₂ (L x y) z = L₃ x (L₄ y z)) {x₀ : G}
    (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g μ) (hk : AEStronglyMeasurable k μ)
    (hfg : ∀ᵐ y ∂μ, HasConvolutionAt f g y L ν (u y))
    (hgk : ∀ᵐ x ∂ν, HasConvolutionAt g k x L₄ μ (v x)) {b : G → ℝ}
    (hbgk : ∀ᵐ x ∂ν, HasConvolutionAt (fun y ↦ ‖g y‖) (fun y ↦ ‖k y‖) x (mul ℝ ℝ) μ (b x))
    (hfgk : ConvolutionIntegrableAt (fun y ↦ ‖f y‖) b x₀ (mul ℝ ℝ) ν)
    (hl : ConvolutionExistsAt u k x₀ L₂ μ) (hr : ConvolutionExistsAt f v x₀ L₃ ν) :
    convolution u k L₂ μ x₀ hl = convolution f v L₃ ν x₀ hr := by
  refine convolution_assoc' L L₂ L₃ L₄ hL hfg hgk ?_ hl hr
  have hm : AEStronglyMeasurable (fun p : G × G ↦ k (x₀ - p.2 - p.1)) (μ.productBySections ν) := by
    refine (hk.mono_ac ?_).comp_measurable (by fun_prop)
    refine QuasiMeasurePreserving.absolutelyContinuous ?_
    refine QuasiMeasurePreserving.prod_of_left (by fun_prop) (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    exact quasiMeasurePreserving_sub_left_of_right_invariant μ (x₀ - y)
  let Q := fun p : G × G ↦ ‖f p.2‖ * (‖g p.1‖ * ‖k (x₀ - p.2 - p.1)‖)
  have hQ : Integrable Q (μ.productBySections ν) := by
    have hmQ : AEStronglyMeasurable Q (μ.productBySections ν) :=
      hf.comp_snd.norm.mul (hg.comp_fst.norm.mul hm.norm)
    have hsec : ∀ᵐ y ∂ν, HasBochnerIntegral (fun x ↦ Q (x, y)) (‖f y‖ * b (x₀ - y)) μ := by
      filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant ν x₀).ae hbgk] with y hy
      exact hy.smul ‖f y‖
    refine (integrable_prod_iff' hmQ).mpr ⟨hsec.mono fun _ hy ↦ hy.integrable,
      (fun y ↦ ‖f y‖ * b (x₀ - y)), ?_, hfgk.integrable⟩
    filter_upwards [hsec] with y hy
    refine hy.congr (ae_of_all _ fun x ↦ ?_)
    exact (Real.norm_of_nonneg (show 0 ≤ Q (x, y) from by unfold Q; positivity)).symm
  let U := uncurry fun x y ↦ L₃ (f y) (L₄ (g x) (k (x₀ - y - x)))
  have hU : Integrable U (μ.productBySections ν) := by
    refine (hQ.const_mul (‖L₃‖ * ‖L₄‖)).mono'
      (L₃.aestronglyMeasurable_comp₂ hf.comp_snd (L₄.aestronglyMeasurable_comp₂ hg.comp_fst hm)) ?_
    filter_upwards with p
    simp only [U, Q]
    refine (L₃.le_opNorm₂ _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (L₄.le_opNorm₂ _ _) (by positivity)).trans_eq ?_
    ring
  have hh := (measurePreserving_sub_prod μ ν).integrable_comp_of_integrable hU
  simpa [U, Function.comp_def, uncurry, sub_sub_sub_cancel_right] using! hh

end Assoc

theorem convolution_precompR_apply [NormedAddCommGroup G]
    {g : G → E'' →L[𝕜] E'} (x₀ : G) (x : E'')
    (h : ConvolutionExistsAt f g x₀ (L.precompR E'') μ) :
    convolution f g (L.precompR E'') μ x₀ h x =
      convolution f (fun a ↦ g a x) L μ x₀
        (h.continuousSemilinearMap (ContinuousLinearMap.apply 𝕜 F x)) :=
  ContinuousLinearMap.integral_apply h x

end RCLike

section Nonneg

variable [NormedSpace ℝ E] [NormedSpace ℝ E'] [NormedSpace ℝ F]

/-- The forward convolution integrates over the actual half-open interval `(0, x]`.
That interval is empty when `x ≤ 0`, in which case the integral genuinely vanishes. -/
abbrev HasPosConvolutionAt (f : ℝ → E) (g : ℝ → E') (x : ℝ) (L : E →L[ℝ] E' →L[ℝ] F)
    (ν : Measure ℝ) (v : F) : Prop :=
  HasConvolutionAt f g x L (ν.restrict (Ioc 0 x)) v

/-- Forward convolution on its target-valued domain. -/
noncomputable def posConvolution (f : ℝ → E) (g : ℝ → E') (L : E →L[ℝ] E' →L[ℝ] F)
    (ν : Measure ℝ) (x : ℝ) (h : ConvolutionExistsAt f g x L (ν.restrict (Ioc 0 x))) : F :=
  convolution f g L (ν.restrict (Ioc 0 x)) x h

variable {f : ℝ → E} {g : ℝ → E'} {L : E →L[ℝ] E' →L[ℝ] F} {x : ℝ}
  {μ ν : Measure ℝ} [NullSingletonClass ν] {v : F} {u : ℝ → F}

theorem hasPosConvolutionAt_iff_indicator :
    HasPosConvolutionAt f g x L ν v ↔
      HasConvolutionAt ((Ioi 0).indicator f) ((Ioi 0).indicator g) x L ν v := by
  rw [HasPosConvolutionAt, HasConvolutionAt, ← restrict_Ioo_eq_restrict_Ioc,
    ← hasBochnerIntegral_indicator_iff measurableSet_Ioo]
  have he : (Ioo 0 x).indicator (fun t ↦ L (f t) (g (x - t))) =
      fun t ↦ L ((Ioi 0).indicator f t) ((Ioi 0).indicator g (x - t)) := by
    funext t
    by_cases ht : 0 < t <;> by_cases hx : t < x <;> simp [ht, hx, sub_pos]
  rw [he]

theorem posConvolution_eq_convolution_indicator
    (h : ConvolutionExistsAt f g x L (ν.restrict (Ioc 0 x))) :
    posConvolution f g L ν x h = convolution ((Ioi 0).indicator f) ((Ioi 0).indicator g) L ν x
      (hasPosConvolutionAt_iff_indicator.mp h.choose_spec).bochnerIntegralExists :=
  (hasPosConvolutionAt_iff_indicator.mp (hasConvolutionAt_convolution L h)).integral_eq.symm

variable [SFinite μ] [SFinite ν] [IsAddRightInvariant μ]

theorem integrable_posConvolution (hf : IntegrableOn f (Ioi 0) ν) (hg : IntegrableOn g (Ioi 0) μ)
    (hu : ∀ᵐ x ∂μ, HasPosConvolutionAt f g x L ν (u x)) : Integrable u μ := by
  rw [← integrable_indicator_iff measurableSet_Ioi] at hf hg
  exact (hf.convolution_integrand L hg).integral_prod_left
    (hu.mono fun _ h ↦ hasPosConvolutionAt_iff_indicator.mp h)

/-- Integrating a forward convolution over the positive half-line pairs the two
half-line integrals. No choice of its value on exceptional points is used. -/
theorem hasBochnerIntegral_posConvolution {a : E} {b : E'}
    (hf : HasBochnerIntegral f a (ν.restrict (Ioi 0)))
    (hg : HasBochnerIntegral g b (μ.restrict (Ioi 0)))
    (hu : ∀ᵐ x ∂μ.restrict (Ioi 0), HasPosConvolutionAt f g x L ν (u x)) :
    HasBochnerIntegral u (L a b) (μ.restrict (Ioi 0)) := by
  apply (hasBochnerIntegral_indicator_iff measurableSet_Ioi).mp
  refine hasBochnerIntegral_convolution L (hf.indicator measurableSet_Ioi)
    (hg.indicator measurableSet_Ioi) ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hu] with x hx
  apply hasPosConvolutionAt_iff_indicator.mp
  by_cases h : x ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem h]
    exact hx h
  · rw [indicator_of_notMem h]
    rw [HasPosConvolutionAt, Ioc_eq_empty (show ¬ 0 < x from h), Measure.restrict_empty]
    exact hasBochnerIntegral_zero_measure _

theorem integral_posConvolution (hf : BochnerIntegralExists f (ν.restrict (Ioi 0)))
    (hg : BochnerIntegralExists g (μ.restrict (Ioi 0)))
    (hu : ∀ᵐ x ∂μ.restrict (Ioi 0), HasPosConvolutionAt f g x L ν (u x)) :
    integral (μ.restrict (Ioi 0)) u
      (hasBochnerIntegral_posConvolution hf.choose_spec hg.choose_spec hu).bochnerIntegralExists =
      L (integral (ν.restrict (Ioi 0)) f hf) (integral (μ.restrict (Ioi 0)) g hg) :=
  (hasBochnerIntegral_posConvolution (hasBochnerIntegral_integral hf)
    (hasBochnerIntegral_integral hg) hu).integral_eq

end Nonneg

end MeasureTheory
