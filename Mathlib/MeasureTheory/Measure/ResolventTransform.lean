/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka
-/
module

public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Positivity

/-!
# Resolvent Transform of a Measure

Given a normed algebra `A` over a normed field `𝕜` and a measure `μ` on `𝕜`, the
resolvent transform at `a : A` integrates the inverse of `algebraMap 𝕜 A x - a`.
The resolvent must be defined almost everywhere, and its integral over that conull set must
exist in the original algebra. `HasResolventTransform μ a v` records these two facts.

For `𝕜 = ℝ` and `A = ℂ` this gives the Stieltjes transform. For `𝕜 = A = ℂ` it gives
the Cauchy transform.

## Main statements

* `hasDerivAt_resolventTransform`: Away from the image of the support of a finite measure,
  the derivative is the integral of the squared resolvent over the support.
* `analyticOn_resolventTransform`: For `A = ℂ`, the transform is holomorphic on that
  open complement.
-/

public section

variable {𝕜 A : Type*}

open Filter MeasureTheory Measure Metric Complex Set spectrum
open scoped Topology

namespace MeasureTheory

section Definition

variable [NormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A] [NormedAlgebra ℝ A]
  [SigmaAlgebra 𝕜]

/-- At `a` the resolvent exists almost everywhere and integrates to `v` in the target algebra. -/
@[expose]
def HasResolventTransform (μ : Measure 𝕜) (a v : A) : Prop :=
  resolventSet 𝕜 a ∈ ae μ ∧
    HasBochnerIntegral (resolvent a) v (μ.comap (Subtype.val : resolventSet 𝕜 a → 𝕜))

theorem HasResolventTransform.unique {μ : Measure 𝕜} {a u v : A}
    (h : HasResolventTransform μ a u) (h' : HasResolventTransform μ a v) : u = v :=
  h.2.unique h'.2

/-- The points at which the resolvent transform has a value in `A`. -/
@[expose]
def resolventTransformDomain (μ : Measure 𝕜) : Set A := {a | ∃ v, HasResolventTransform μ a v}

theorem HasResolventTransform.mem_domain {μ : Measure 𝕜} {a v : A}
    (h : HasResolventTransform μ a v) : a ∈ resolventTransformDomain μ :=
  ⟨v, h⟩

/-- The integral of the resolvent over its `μ`-conull domain. -/
@[expose]
noncomputable def resolventTransform (μ : Measure 𝕜)
    (a : resolventTransformDomain (A := A) μ) : A :=
  integral (μ.comap Subtype.val) (resolvent a.val) a.2.choose_spec.2.bochnerIntegralExists

lemma resolventTransform_def (μ : Measure 𝕜) :
    resolventTransform μ = fun a : resolventTransformDomain (A := A) μ ↦
      integral (μ.comap Subtype.val) (resolvent a.val)
        a.2.choose_spec.2.bochnerIntegralExists := rfl

lemma resolventTransform_apply (μ : Measure 𝕜) (a : resolventTransformDomain (A := A) μ) :
    resolventTransform μ a =
      integral (μ.comap Subtype.val) (resolvent a.val)
        a.2.choose_spec.2.bochnerIntegralExists := rfl

theorem hasResolventTransform_resolventTransform (μ : Measure 𝕜)
    (a : resolventTransformDomain (A := A) μ) :
    HasResolventTransform μ a.val (resolventTransform μ a) :=
  ⟨a.2.choose_spec.1, hasBochnerIntegral_integral _⟩

theorem HasResolventTransform.resolventTransform_eq {μ : Measure 𝕜} {a v : A}
    (h : HasResolventTransform μ a v) : resolventTransform μ ⟨a, h.mem_domain⟩ = v :=
  (hasResolventTransform_resolventTransform μ _).unique h

theorem hasResolventTransform_zero_measure (a : A) :
    HasResolventTransform (0 : Measure 𝕜) a 0 := by
  refine ⟨by simp, ?_⟩
  rw [Measure.comap_zero]
  exact hasBochnerIntegral_zero_measure _

@[simp]
lemma resolventTransform_zero_measure : resolventTransform (0 : Measure 𝕜) =
    (0 : resolventTransformDomain (A := A) (0 : Measure 𝕜) → A) := by
  ext a
  exact (hasResolventTransform_zero_measure a.val).resolventTransform_eq

theorem hasResolventTransform_dirac [MeasurableSingletonClass 𝕜]
    (x : 𝕜) (a : A) (hx : x ∈ resolventSet 𝕜 a) :
    HasResolventTransform (.dirac x) a (resolvent a ⟨x, hx⟩) := by
  refine ⟨by simpa [ae_dirac_eq] using hx, ?_⟩
  let y : resolventSet 𝕜 a := ⟨x, hx⟩
  have hnull : NullMeasurableSet (resolventSet 𝕜 a) (.dirac x) := by
    apply NullMeasurableSet.compl_iff.mp
    exact NullMeasurableSet.of_null (by simp [Measure.dirac_apply, hx])
  have hImage (s : Set (resolventSet 𝕜 a)) (hs : MeasurableSet s) :
      NullMeasurableSet (Subtype.val '' s) (.dirac x) := by
    obtain ⟨t, ht, rfl⟩ := hs
    rw [image_preimage_eq_inter_range, Subtype.range_val]
    exact (show MeasurableSet t from ht).nullMeasurableSet.inter hnull
  have hcomap : (Measure.dirac x).comap (Subtype.val : resolventSet 𝕜 a → 𝕜) = .dirac y := by
    ext1 s hs
    rw [Measure.comap_apply₀ _ _ Subtype.val_injective hImage hs.nullMeasurableSet]
    have hmem : x ∈ Subtype.val '' s ↔ y ∈ s := by
      constructor
      · rintro ⟨z, hz, hz'⟩
        have hy : z = y := Subtype.ext hz'
        exact hy ▸ hz
      · exact fun hy ↦ ⟨y, hy, rfl⟩
    rw [Measure.dirac_apply, Measure.dirac_apply]
    by_cases hx' : x ∈ Subtype.val '' s
    · rw [indicator_of_mem hx', indicator_of_mem (hmem.mp hx')]
      rfl
    · rw [indicator_of_notMem hx', indicator_of_notMem (hmem.not.mp hx')]
  rw [hcomap]
  exact HasBochnerIntegral.dirac _ y

@[simp]
lemma resolventTransform_dirac [MeasurableSingletonClass 𝕜]
    (x : 𝕜) (a : A) (hx : x ∈ resolventSet 𝕜 a) :
    resolventTransform (.dirac x) ⟨a, (hasResolventTransform_dirac x a hx).mem_domain⟩ =
      resolvent a ⟨x, hx⟩ :=
  (hasResolventTransform_dirac x a hx).resolventTransform_eq

end Definition

section Resolvent

variable [NontriviallyNormedField 𝕜] [SigmaAlgebra 𝕜]

@[fun_prop]
theorem measurable_resolvent {a : A} [OpensSigmaAlgebra 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]
    [CompleteSpace A] [SigmaAlgebra A] [BorelSpace A] :
    Measurable (resolvent (R := 𝕜) a) :=
  (continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_resolvent_const_left x).hasFDerivAt.continuousAt
      continuous_subtype_val.continuousAt).measurable

variable [NormedDivisionRing A] [NormedAlgebra 𝕜 A]

theorem mem_resolventSet_of_mem_support {μ : Measure 𝕜} {a : A}
    (ha : a ∉ algebraMap 𝕜 A '' μ.support) {x : 𝕜} (hx : x ∈ μ.support) :
    x ∈ resolventSet 𝕜 a :=
  (sub_ne_zero.mpr fun h ↦ ha ⟨x, hx, h⟩).isUnit

theorem ae_mem_resolventSet_of_notMem_image_support [HereditarilyLindelofSpace 𝕜]
    {μ : Measure 𝕜} {a : A} (ha : a ∉ algebraMap 𝕜 A '' μ.support) :
    resolventSet 𝕜 a ∈ ae μ :=
  Filter.mem_of_superset (support_mem_ae (μ := μ)) fun _ hx ↦
    mem_resolventSet_of_mem_support ha hx

private theorem isClosed_image_support [CompleteSpace 𝕜] (μ : Measure 𝕜) :
    IsClosed (algebraMap 𝕜 A '' μ.support) :=
  (algebraMap_isometry 𝕜 A).isClosedEmbedding.isClosed_iff_image_isClosed.mp isClosed_support

/-- A point outside the embedded nonempty support has positive distance from it. -/
theorem infDist_image_support_pos [CompleteSpace 𝕜] {μ : Measure 𝕜} {a : A}
    (ha : a ∉ algebraMap 𝕜 A '' μ.support) (hμ : μ.support.Nonempty) :
    0 < infDist a (algebraMap 𝕜 A '' μ.support) :=
  (IsClosed.notMem_iff_infDist_pos (isClosed_image_support μ) (hμ.image _)).mp ha

omit [SigmaAlgebra 𝕜] in
private theorem norm_resolvent_eq_inv_norm {a : A} (x : resolventSet 𝕜 a) :
    ‖resolvent a x‖ = Checked.inv ‖algebraMap 𝕜 A x - a‖
      (norm_ne_zero_iff.mpr x.property.ne_zero).isUnit := by
  change ‖Checked.inv (algebraMap 𝕜 A x - a) x.property‖ = _
  exact norm_inv _

theorem norm_resolvent_le_inv_infDist_support [CompleteSpace 𝕜] {μ : Measure 𝕜} {a : A}
    (ha : a ∉ algebraMap 𝕜 A '' μ.support) {x : 𝕜} (hx : x ∈ μ.support) :
    ‖resolvent a ⟨x, mem_resolventSet_of_mem_support ha hx⟩‖ ≤
      Checked.inv (infDist a (algebraMap 𝕜 A '' μ.support))
        (infDist_image_support_pos ha ⟨x, hx⟩).ne'.isUnit := by
  have hdist := infDist_image_support_pos ha ⟨x, hx⟩
  have hle : infDist a (algebraMap 𝕜 A '' μ.support) ≤ ‖algebraMap 𝕜 A x - a‖ := by
    simpa only [dist_comm a, dist_eq_norm] using
      (infDist_le_dist_of_mem (x := a) (mem_image_of_mem (algebraMap 𝕜 A) hx))
  rw [norm_resolvent_eq_inv_norm]
  exact (inv_le_inv₀ (hdist.trans_le hle) hdist).mpr hle

variable [OpensSigmaAlgebra 𝕜] [CompleteSpace A]

private theorem measurable_resolvent_on_support [SigmaAlgebra A] [BorelSpace A]
    {μ : Measure 𝕜} {a : A} (ha : a ∉ algebraMap 𝕜 A '' μ.support) :
    Measurable (fun x : μ.support ↦ resolvent a ⟨x.val, mem_resolventSet_of_mem_support ha x.2⟩) :=
  measurable_resolvent.comp (measurable_inclusion fun _ hx ↦ mem_resolventSet_of_mem_support ha hx)

theorem integrable_resolvent [CompleteSpace 𝕜] [HereditarilyLindelofSpace 𝕜]
    [SecondCountableTopology A] [SigmaAlgebra A] [BorelSpace A]
    {μ : Measure 𝕜} [IsFiniteMeasure μ] {a : A} (ha : a ∉ algebraMap 𝕜 A '' μ.support) :
    Integrable (fun x : μ.support ↦ resolvent a ⟨x.val, mem_resolventSet_of_mem_support ha x.2⟩)
      (μ.comap Subtype.val) := by
  by_cases h : μ.support.Nonempty
  · refine ⟨(measurable_resolvent_on_support ha).aestronglyMeasurable, ?_⟩
    exact HasFiniteIntegral.of_bounded
      (C := Checked.inv _ (infDist_image_support_pos ha h).ne'.isUnit)
      (Eventually.of_forall fun x ↦ norm_resolvent_le_inv_infDist_support ha x.2)
  · have hzero := support_eq_empty_iff.mp (not_nonempty_iff_eq_empty.mp h)
    simp [hzero]

/-- Off the embedded support, the integral can equivalently be taken over the support. -/
theorem hasResolventTransform_iff_support [NormedAlgebra ℝ A]
    [HereditarilyLindelofSpace 𝕜] {μ : Measure 𝕜} {a v : A}
    (ha : a ∉ algebraMap 𝕜 A '' μ.support) :
    HasResolventTransform μ a v ↔
      HasBochnerIntegral (fun x : μ.support ↦
        resolvent a ⟨x.val, mem_resolventSet_of_mem_support ha x.2⟩) v (μ.comap Subtype.val) := by
  let i : μ.support → resolventSet 𝕜 a := inclusion fun _ hx ↦
    mem_resolventSet_of_mem_support ha hx
  have hi : Measurable i := measurable_inclusion _
  have hρ : MeasurableSet (resolventSet 𝕜 a) := (isOpen_resolventSet a).measurableSet
  have hS : MeasurableSet μ.support := isClosed_support.measurableSet
  have eρ := MeasurableEmbedding.subtype_coe hρ
  have ei : MeasurableEmbedding i := by
    refine ⟨inclusion_injective _, hi, fun s hs ↦ eρ.measurableSet_image.mp ?_⟩
    rw [← image_comp]
    exact (MeasurableEmbedding.subtype_coe hS).measurableSet_image' hs
  have hm : (μ.comap (Subtype.val : μ.support → 𝕜)).map i hi.aemeasurable =
      μ.comap (Subtype.val : resolventSet 𝕜 a → 𝕜) := by
    apply eρ.map_injective
    change ((μ.comap (Subtype.val : μ.support → 𝕜)).map i hi.aemeasurable).map
      (Subtype.val : resolventSet 𝕜 a → 𝕜) eρ.measurable.aemeasurable =
      (μ.comap (Subtype.val : resolventSet 𝕜 a → 𝕜)).map Subtype.val
        eρ.measurable.aemeasurable
    rw [Measure.map_map hi.aemeasurable eρ.measurable.aemeasurable]
    change (μ.comap (Subtype.val : μ.support → 𝕜)).map Subtype.val _ =
      (μ.comap (Subtype.val : resolventSet 𝕜 a → 𝕜)).map Subtype.val _
    rw [map_comap_subtype_coe hS μ, map_comap_subtype_coe hρ μ,
      Measure.restrict_eq_self_of_ae_mem (s := μ.support) support_mem_ae,
      Measure.restrict_eq_self_of_ae_mem (s := resolventSet 𝕜 a)
        (ae_mem_resolventSet_of_notMem_image_support ha)]
  rw [HasResolventTransform, and_iff_right (ae_mem_resolventSet_of_notMem_image_support ha), ← hm]
  exact ei.hasBochnerIntegral_map_iff

theorem mem_resolventTransformDomain_of_notMem_image_support [NormedAlgebra ℝ A]
    [CompleteSpace 𝕜] [HereditarilyLindelofSpace 𝕜] [SecondCountableTopology A]
    [SigmaAlgebra A] [BorelSpace A] {μ : Measure 𝕜} [IsFiniteMeasure μ] {a : A}
    (ha : a ∉ algebraMap 𝕜 A '' μ.support) : a ∈ resolventTransformDomain μ :=
  ((hasResolventTransform_iff_support ha).mpr
    (integrable_resolvent ha).hasBochnerIntegral).mem_domain

end Resolvent

section Deriv

variable [NontriviallyNormedField 𝕜] [HereditarilyLindelofSpace 𝕜] [CompleteSpace 𝕜]
  [SigmaAlgebra 𝕜] [BorelSpace 𝕜]

omit [HereditarilyLindelofSpace 𝕜] [BorelSpace 𝕜] in
private theorem exists_resolvent_bound [RCLike A] [NormedAlgebra 𝕜 A] {μ : Measure 𝕜}
    {a : A} (ha : a ∉ algebraMap 𝕜 A '' μ.support) :
    ∃ R > (0 : ℝ), ∀ x : μ.support, 2 * R ≤ ‖algebraMap 𝕜 A x - a‖ := by
  obtain ⟨δ, hδ, hs⟩ := Metric.isOpen_iff.mp (isClosed_image_support μ).isOpen_compl a ha
  refine ⟨δ / 2, half_pos hδ, fun x ↦ ?_⟩
  rw [mul_div_cancel₀, ← dist_eq_norm]
  exact le_of_not_gt fun h ↦ hs (mem_ball.mpr h) (mem_image_of_mem (algebraMap 𝕜 A) x.2)

omit [HereditarilyLindelofSpace 𝕜] in
theorem integrable_resolvent_sq [RCLike A] [NormedAlgebra 𝕜 A] {μ : Measure 𝕜}
    [IsFiniteMeasure μ] {a : A} (ha : a ∉ algebraMap 𝕜 A '' μ.support) :
    Integrable (fun x : μ.support ↦ resolvent a
      ⟨x.val, mem_resolventSet_of_mem_support ha x.2⟩ ^ 2) (μ.comap Subtype.val) := by
  obtain ⟨R, hR, h⟩ := exists_resolvent_bound ha
  refine ⟨((measurable_resolvent_on_support ha).pow_const 2).aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := Checked.inv R hR.ne'.isUnit ^ 2) ?_⟩
  refine Eventually.of_forall fun x ↦ ?_
  have hle : R ≤ ‖algebraMap 𝕜 A x - a‖ := by linarith [h x]
  rw [norm_pow, norm_resolvent_eq_inv_norm]
  gcongr

/-- A function giving the transform near `a` has the indicated derivative at `a`. -/
theorem hasDerivAt_resolventTransform_of_eventually [RCLike A] [NormedAlgebra 𝕜 A]
    {μ : Measure 𝕜} [IsFiniteMeasure μ] (a : {a : A // a ∉ algebraMap 𝕜 A '' μ.support})
    {g : {w : A // w ∉ algebraMap 𝕜 A '' μ.support} → A} {v : A}
    (hg : ∀ᶠ w in 𝓝 a, HasResolventTransform μ w.val (g w))
    (hv : HasBochnerIntegral (fun x : μ.support ↦ resolvent a.val
      ⟨x.val, mem_resolventSet_of_mem_support a.2 x.2⟩ ^ 2) v (μ.comap Subtype.val)) :
    HasDerivAt g v a Subtype.val := by
  let D : Set A := (algebraMap 𝕜 A '' μ.support)ᶜ
  let F (w : D) (x : μ.support) : A :=
    resolvent w.val ⟨x.val, mem_resolventSet_of_mem_support w.2 x.2⟩
  let ν := μ.comap (Subtype.val : μ.support → 𝕜)
  have hF : ∀ᶠ w in 𝓝 a, HasBochnerIntegral (F w) (g w) ν :=
    hg.mono fun w hw ↦ (hasResolventTransform_iff_support w.2).mp hw
  obtain ⟨R, hR, hd⟩ := exists_resolvent_bound a.2
  let s : Set D := Subtype.val ⁻¹' ball a.val R
  have hs : s ∈ 𝓝 a := continuous_subtype_val.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hR)
  have hdist {w : D} (hw : w ∈ s) (x : μ.support) : R ≤ ‖algebraMap 𝕜 A x - w.val‖ := by
    calc
      R = 2 * R - R := by ring
      _ ≤ ‖algebraMap 𝕜 A x - a.val‖ - ‖a.val - w.val‖ := by
        gcongr
        · exact hd x
        · have hw' : dist w.val a.val < R := hw
          simpa only [dist_eq_norm, norm_sub_rev w.val a.val] using hw'.le
      _ ≤ ‖algebraMap 𝕜 A x - w.val‖ := by
        rw [sub_le_iff_le_add]
        simpa only [dist_eq_norm, norm_sub_rev w.val a.val] using
          dist_triangle (algebraMap 𝕜 A x) w.val a.val
  have hbound : ∀ᵐ x ∂ν, ∀ w ∈ s, ‖F w x ^ 2‖ ≤ Checked.inv R hR.ne'.isUnit ^ 2 := by
    refine Eventually.of_forall fun x w hw ↦ ?_
    rw [norm_pow]
    gcongr
    dsimp only [F]
    rw [norm_resolvent_eq_inv_norm]
    exact (inv_le_inv₀ (hR.trans_le (hdist hw x)) hR).mpr (hdist hw x)
  have hderiv (w : D) (x : μ.support) :
      HasDerivAt (F · x) (F w x ^ 2) w Subtype.val := by
    let i (z : D) : {a : A | x.val ∈ resolventSet 𝕜 a} :=
      ⟨z.val, mem_resolventSet_of_mem_support z.2 x.2⟩
    have hFid : HasFDerivAt (Subtype.val : D → A) (.id A A) w Subtype.val :=
      (hasFDerivAt_id w.val).comp_tendsto (Subtype.val : D → A)
        (continuous_subtype_val.continuousAt.tendsto.prodMap (Filter.tendsto_pure_pure ..))
    have hid : HasDerivAt ((Subtype.val : {a : A | x.val ∈ resolventSet 𝕜 a} → A) ∘ i)
        1 w (Subtype.val : D → A) := by
      simpa only [ContinuousLinearMap.id_apply, Function.comp_def, i] using hFid.hasDerivAt
    simpa only [Function.comp_def, F, i, mul_one] using
      (hasDerivAt_resolvent_const_right (i w).2).comp w hid
        continuous_subtype_val.continuousAt Topology.IsEmbedding.subtypeVal
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun w x ↦ (F w x) ^ 2)
    hs hF hv hbound (integrable_const _)
    (Eventually.of_forall fun x w _ ↦ hderiv w x)
    (isClosed_image_support μ).isOpen_compl.isOpenEmbedding_subtypeVal

theorem hasDerivAt_resolventTransform [RCLike A] [NormedAlgebra 𝕜 A] {μ : Measure 𝕜}
    [IsFiniteMeasure μ] (a : {a : A // a ∉ algebraMap 𝕜 A '' μ.support}) :
    HasDerivAt
      (fun w : {w : A // w ∉ algebraMap 𝕜 A '' μ.support} ↦ resolventTransform μ
        ⟨w.val, mem_resolventTransformDomain_of_notMem_image_support w.2⟩)
      (integral (μ.comap Subtype.val) (fun x : μ.support ↦ resolvent a.val
        ⟨x.val, mem_resolventSet_of_mem_support a.2 x.2⟩ ^ 2)
        (integrable_resolvent_sq a.2).bochnerIntegralExists) a Subtype.val :=
  hasDerivAt_resolventTransform_of_eventually a
    (Eventually.of_forall fun w ↦ hasResolventTransform_resolventTransform μ
      ⟨w.val, mem_resolventTransformDomain_of_notMem_image_support w.2⟩)
    (hasBochnerIntegral_integral _)

theorem analyticOn_resolventTransform [NormedAlgebra 𝕜 ℂ] {μ : Measure 𝕜} [IsFiniteMeasure μ] :
    AnalyticOn ℂ (fun a : {a : ℂ // a ∉ algebraMap 𝕜 ℂ '' μ.support} ↦ resolventTransform μ
      ⟨a.val, mem_resolventTransformDomain_of_notMem_image_support a.2⟩) univ Subtype.val := by
  let D : Set ℂ := (algebraMap 𝕜 ℂ '' μ.support)ᶜ
  let f (a : D) := resolventTransform μ
    ⟨a.val, mem_resolventTransformDomain_of_notMem_image_support a.2⟩
  let g := Function.extend (Subtype.val : D → ℂ) f 0
  have heq : (fun a : D ↦ g a.val) = f :=
    funext fun a ↦ Subtype.val_injective.extend_apply _ _ a
  have hopen : IsOpen D := (isClosed_image_support μ).isOpen_compl
  have hdiff : DifferentiableOn ℂ g D := by
    intro z hz
    have hd := (hasDerivAt_resolventTransform (μ := μ) (⟨z, hz⟩ : D)).differentiableAt
    exact (DifferentiableAt.of_restrict (s := D) (x := (⟨z, hz⟩ : D))
      (by rw [heq]; exact hd) (hopen.mem_nhds hz)).differentiableWithinAt
  refine AnalyticOnNhd.analyticOn ?_
  intro a _
  change AnalyticAt ℂ f a Subtype.val
  rw [← heq]
  exact (hdiff.analyticAt (hopen.mem_nhds a.2)).comp_domain (g := Subtype.val) (x := a)

end Deriv

end MeasureTheory
