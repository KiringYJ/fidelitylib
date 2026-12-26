/-
Copyright (c) 2021 Kexing Ying. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kexing Ying
-/
module

public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.VectorMeasure.Relations

/-!

# Vector measure defined by an integral

Given a measure `μ` and a density `f : α → E` with integrals on every event, define
a vector measure `v` such
that for all measurable sets `s`, `v s = ∫ x in s, f x ∂μ`. This definition is useful for
the Radon-Nikodym theorem for signed measures.

## Main definitions

* `MeasureTheory.Measure.withDensityᵥ`: the vector measure formed by integrating an integrable
  function `f` with respect to a measure `μ` on measurable sets.

-/

@[expose] public section


noncomputable section

open scoped MeasureTheory NNReal ENNReal

variable {α : Type*} {m : SigmaAlgebra α}

namespace MeasureTheory

open TopologicalSpace

variable {μ : Measure α}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exact domain of the indefinite Bochner integral. A single integral over the
whole space can exist even when an integral over an event has no value in the target. -/
def HasBochnerDensity (f : α → E) (μ : Measure α) : Prop :=
  ∀ s : Set α, MeasurableSet s → BochnerIntegralExists f (μ.restrict s)

variable {f g : α → E}

theorem HasBochnerDensity.integrable (hf : HasBochnerDensity f μ) : Integrable f μ := by
  simpa using (hf Set.univ .univ).integrable

theorem Integrable.hasBochnerDensity [CompleteSpace E] (hf : Integrable f μ) :
    HasBochnerDensity f μ :=
  fun _ _ ↦ hf.integrableOn.bochnerIntegralExists

theorem SimpleFunc.hasBochnerDensity (u : SimpleFunc α E) (hu : Integrable u μ) :
    HasBochnerDensity u μ :=
  fun _ _ ↦ u.bochnerIntegralExists hu.integrableOn

theorem HasBochnerDensity.add (hf : HasBochnerDensity f μ) (hg : HasBochnerDensity g μ) :
    HasBochnerDensity (f + g) μ :=
  fun s hs ↦ (hf s hs).add (hg s hs)

theorem HasBochnerDensity.neg (hf : HasBochnerDensity f μ) :
    HasBochnerDensity (-f) μ :=
  fun s hs ↦ (hf s hs).neg

theorem HasBochnerDensity.sub (hf : HasBochnerDensity f μ) (hg : HasBochnerDensity g μ) :
    HasBochnerDensity (f - g) μ :=
  fun s hs ↦ (hf s hs).sub (hg s hs)

theorem HasBochnerDensity.smul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (hf : HasBochnerDensity f μ) (r : 𝕜) :
    HasBochnerDensity (r • f) μ :=
  fun s hs ↦ ((hf s hs).choose_spec.smul_of_comm r).bochnerIntegralExists

theorem HasBochnerDensity.congr (hf : HasBochnerDensity f μ) (h : f =ᵐ[μ] g) :
    HasBochnerDensity g μ :=
  fun s hs ↦ (hf s hs).congr (ae_restrict_of_ae h)

open scoped Classical in
/-- The vector measure of the indefinite integral. -/
def Measure.withDensityᵥ {m : SigmaAlgebra α} (μ : Measure α) (f : α → E)
    (hf : HasBochnerDensity f μ) : VectorMeasure α E where
  measureOf' s := if hs : MeasurableSet s then integral _ f (hf s hs) else 0
  empty' := by
    rw [dite_eq_left MeasurableSet.empty]
    apply (integral_eq_iff_hasBochnerIntegral _).mpr
    rw [Measure.restrict_empty]
    exact .zero_measure
  not_measurable' _ hs := dite_eq_right hs
  m_iUnion' s hs hd := by
    simp only [dite_eq_left (MeasurableSet.iUnion hs)]
    refine (hasSum_integral_iUnion hs hd (hf _ (MeasurableSet.iUnion hs))
      (fun i ↦ hf _ (hs i))).congr_fun fun i ↦ ?_
    rw [dite_eq_left (hs i)]

open Measure

theorem withDensityᵥ_apply (hf : HasBochnerDensity f μ) {s : Set α} (hs : MeasurableSet s) :
    μ.withDensityᵥ f hf s = integral (μ.restrict s) f (hf s hs) :=
  dite_eq_left hs

theorem HasBochnerDensity.zero : HasBochnerDensity (0 : α → E) μ :=
  fun _ _ ↦ HasBochnerIntegral.zero.bochnerIntegralExists

@[simp]
theorem withDensityᵥ_zero : μ.withDensityᵥ (0 : α → E) HasBochnerDensity.zero = 0 := by
  ext1 s hs
  rw [withDensityᵥ_apply HasBochnerDensity.zero hs, integral_zero']
  rfl

@[simp]
theorem withDensityᵥ_neg (hf : HasBochnerDensity f μ) :
    μ.withDensityᵥ (-f) hf.neg = -μ.withDensityᵥ f hf := by
  ext1 i hi
  rw [_root_.neg_apply, withDensityᵥ_apply hf hi, ← integral_neg (hf i hi),
    withDensityᵥ_apply hf.neg hi]


theorem withDensityᵥ_neg' (hf : HasBochnerDensity f μ) :
    (μ.withDensityᵥ (fun x => -f x) hf.neg) = -μ.withDensityᵥ f hf :=
  withDensityᵥ_neg hf

@[simp]
theorem withDensityᵥ_add (hf : HasBochnerDensity f μ) (hg : HasBochnerDensity g μ) :
    μ.withDensityᵥ (f + g) (hf.add hg) = μ.withDensityᵥ f hf + μ.withDensityᵥ g hg := by
  ext1 i hi
  rw [withDensityᵥ_apply (hf.add hg) hi, _root_.add_apply, withDensityᵥ_apply hf hi,
    withDensityᵥ_apply hg hi]
  exact integral_add (hf i hi) (hg i hi)

theorem withDensityᵥ_add' (hf : HasBochnerDensity f μ) (hg : HasBochnerDensity g μ) :
    (μ.withDensityᵥ (fun x => f x + g x) (hf.add hg)) =
      μ.withDensityᵥ f hf + μ.withDensityᵥ g hg :=
  withDensityᵥ_add hf hg

@[simp]
theorem withDensityᵥ_sub (hf : HasBochnerDensity f μ) (hg : HasBochnerDensity g μ) :
    μ.withDensityᵥ (f - g) (hf.sub hg) = μ.withDensityᵥ f hf - μ.withDensityᵥ g hg := by
  ext1 i hi
  rw [withDensityᵥ_apply (hf.sub hg) hi, _root_.sub_apply, withDensityᵥ_apply hf hi,
    withDensityᵥ_apply hg hi]
  exact integral_sub (hf i hi) (hg i hi)

theorem withDensityᵥ_sub' (hf : HasBochnerDensity f μ) (hg : HasBochnerDensity g μ) :
    (μ.withDensityᵥ (fun x => f x - g x) (hf.sub hg)) =
      μ.withDensityᵥ f hf - μ.withDensityᵥ g hg :=
  withDensityᵥ_sub hf hg

@[simp]
theorem withDensityᵥ_smul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (hf : HasBochnerDensity f μ) (r : 𝕜) :
    μ.withDensityᵥ (r • f) (hf.smul r) = r • μ.withDensityᵥ f hf := by
  ext1 i hi
  rw [withDensityᵥ_apply (hf.smul r) hi, _root_.smul_apply, withDensityᵥ_apply hf hi]
  exact integral_smul r f (hf i hi)

theorem withDensityᵥ_smul' {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (hf : HasBochnerDensity f μ) (r : 𝕜) :
    (μ.withDensityᵥ (fun x => r • f x) (hf.smul r)) = r • μ.withDensityᵥ f hf :=
  withDensityᵥ_smul hf r

theorem HasBochnerDensity.withDensity_smul {u : α → ℝ≥0} (hu : AEMeasurable u μ)
    (hf : HasBochnerDensity (u • f) μ) :
    HasBochnerDensity f (μ.withDensity fun x ↦ u x) := by
  intro s hs
  rw [restrict_withDensity hs]
  exact (bochnerIntegralExists_withDensity_iff hu.restrict).mpr (hf s hs)

theorem withDensityᵥ_smul_eq_withDensityᵥ_withDensity {u : α → ℝ≥0}
    (hu : AEMeasurable u μ) (hf : HasBochnerDensity (u • f) μ) :
    μ.withDensityᵥ (u • f) hf = (μ.withDensity (fun x ↦ u x)).withDensityᵥ f
      (HasBochnerDensity.withDensity_smul hu hf) := by
  ext s hs
  rw [withDensityᵥ_apply hf hs, withDensityᵥ_apply _ hs]
  symm
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  rw [restrict_withDensity hs]
  exact (hasBochnerIntegral_withDensity_iff hu.restrict).mpr
    (hasBochnerIntegral_integral (hf s hs))

theorem HasBochnerDensity.withDensity_toReal_smul {u : α → ℝ≥0∞} (hu : AEMeasurable u μ)
    (hfin : ∀ᵐ x ∂μ, u x < ∞) (hf : HasBochnerDensity (fun x ↦ (u x).toReal • f x) μ) :
    HasBochnerDensity f (μ.withDensity u) := by
  intro s hs
  rw [restrict_withDensity hs]
  exact (bochnerIntegralExists_withDensity_toReal_iff hu.restrict
    (ae_restrict_of_ae hfin)).mpr (hf s hs)

theorem withDensityᵥ_smul_eq_withDensityᵥ_withDensity' {u : α → ℝ≥0∞}
    (hu : AEMeasurable u μ) (hfin : ∀ᵐ x ∂μ, u x < ∞)
    (hf : HasBochnerDensity (fun x ↦ (u x).toReal • f x) μ) :
    μ.withDensityᵥ (fun x ↦ (u x).toReal • f x) hf = (μ.withDensity u).withDensityᵥ f
      (HasBochnerDensity.withDensity_toReal_smul hu hfin hf) := by
  ext s hs
  rw [withDensityᵥ_apply hf hs, withDensityᵥ_apply _ hs]
  symm
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  rw [restrict_withDensity hs]
  exact (hasBochnerIntegral_withDensity_toReal_iff hu.restrict (ae_restrict_of_ae hfin)).mpr
    (hasBochnerIntegral_integral (hf s hs))

theorem Measure.withDensityᵥ_absolutelyContinuous (μ : Measure α) {f : α → E}
    (hf : HasBochnerDensity f μ) : μ.withDensityᵥ f hf ≪ᵥ μ.toENNRealVectorMeasure := by
  refine VectorMeasure.AbsolutelyContinuous.mk fun i hi₁ hi₂ => ?_
  rw [toENNRealVectorMeasure_apply_measurable hi₁] at hi₂
  rw [withDensityᵥ_apply hf hi₁]
  exact setIntegral_measure_zero f hi₂

theorem HasBochnerDensity.ae_eq_of_withDensityᵥ_eq (hf : HasBochnerDensity f μ)
    (hg : HasBochnerDensity g μ) (hfg : μ.withDensityᵥ f hf = μ.withDensityᵥ g hg) :
    f =ᵐ[μ] g := by
  refine hf.integrable.ae_eq_of_forall_setIntegral_eq f g hg.integrable fun i hi _ ↦ ?_
  have he : integral _ f (hf i hi) = integral _ g (hg i hi) := by
    rw [← withDensityᵥ_apply hf hi, hfg, withDensityᵥ_apply hg hi]
  have h := (hasBochnerIntegral_integral (hf i hi)).sub (hasBochnerIntegral_integral (hg i hi))
  rwa [he, sub_self] at h

theorem WithDensityᵥEq.congr_ae (hf : HasBochnerDensity f μ) (h : f =ᵐ[μ] g) :
    μ.withDensityᵥ f hf = μ.withDensityᵥ g (hf.congr h) := by
  ext i hi
  rw [withDensityᵥ_apply hf hi, withDensityᵥ_apply _ hi]
  exact integral_congr_ae (ae_restrict_of_ae h) (hf i hi)

theorem HasBochnerDensity.withDensityᵥ_eq_iff (hf : HasBochnerDensity f μ)
    (hg : HasBochnerDensity g μ) :
    μ.withDensityᵥ f hf = μ.withDensityᵥ g hg ↔ f =ᵐ[μ] g :=
  ⟨fun hfg ↦ hf.ae_eq_of_withDensityᵥ_eq hg hfg, fun h ↦ WithDensityᵥEq.congr_ae hf h⟩

section SignedMeasure

theorem withDensityᵥ_toReal {f : α → ℝ≥0∞} (hfm : AEMeasurable f μ) (hf : (∫⁻ x, f x ∂μ) ≠ ∞) :
    (μ.withDensityᵥ (fun x => (f x).toReal)
      (integrable_toReal_of_lintegral_ne_top hfm hf).hasBochnerDensity) =
      @toSignedMeasure α _ (μ.withDensity f) (isFiniteMeasure_withDensity hf) := by
  have hfi := integrable_toReal_of_lintegral_ne_top hfm hf
  have := isFiniteMeasure_withDensity hf
  ext i hi
  rw [withDensityᵥ_apply hfi.hasBochnerDensity hi, toSignedMeasure_apply_measurable hi,
    measureReal_def,
    withDensity_apply _ hi, integral_toReal hfm.restrict]
  refine ne_top_of_le_ne_top hf ?_
  conv_rhs => rw [← setLIntegral_univ]
  exact lintegral_mono_set (Set.subset_univ _)

theorem withDensityᵥ_eq_withDensity_pos_part_sub_withDensity_neg_part {f : α → ℝ}
    (hfi : Integrable f μ) :
    μ.withDensityᵥ f hfi.hasBochnerDensity =
      @toSignedMeasure α _ (μ.withDensity fun x => ENNReal.ofReal <| f x)
          (isFiniteMeasure_withDensity_ofReal hfi.2) -
        @toSignedMeasure α _ (μ.withDensity fun x => ENNReal.ofReal <| -f x)
          (isFiniteMeasure_withDensity_ofReal hfi.neg.2) := by
  have := isFiniteMeasure_withDensity_ofReal hfi.2
  have := isFiniteMeasure_withDensity_ofReal hfi.neg.2
  ext i hi
  rw [withDensityᵥ_apply hfi.hasBochnerDensity hi,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hfi.integrableOn,
    _root_.sub_apply, toSignedMeasure_apply_measurable hi,
    toSignedMeasure_apply_measurable hi,
    measureReal_def, measureReal_def,
    withDensity_apply _ hi, withDensity_apply _ hi]

theorem Integrable.withDensityᵥ_trim_eq_integral {𝓐 𝓑 : SigmaAlgebra α} {μ : Measure α}
    (h𝓐𝓑 : 𝓐 ≤ 𝓑) {f : α → ℝ} (hf : Integrable f μ) {i : Set α} (hi : i ∈ 𝓐) :
    (μ.withDensityᵥ f hf.hasBochnerDensity).trim h𝓐𝓑 i =
      integral (μ.restrict i) f hf.integrableOn.bochnerIntegralExists := by
  rw [VectorMeasure.trim_measurableSet_eq h𝓐𝓑 hi, withDensityᵥ_apply hf.hasBochnerDensity (h𝓐𝓑 hi)]

theorem HasBochnerDensity.withDensityᵥ_trim_absolutelyContinuous
    {𝓐 𝓑 : SigmaAlgebra α} {μ : Measure α}
    (h𝓐𝓑 : 𝓐 ≤ 𝓑) (hfi : HasBochnerDensity f μ) :
    (μ.withDensityᵥ f hfi).trim h𝓐𝓑 ≪ᵥ (μ.trim h𝓐𝓑).toENNRealVectorMeasure := by
  refine VectorMeasure.AbsolutelyContinuous.mk fun j hj₁ hj₂ => ?_
  rw [Measure.toENNRealVectorMeasure_apply_measurable hj₁,
    trim_measurableSet_eq h𝓐𝓑 hj₁] at hj₂
  rw [VectorMeasure.trim_measurableSet_eq h𝓐𝓑 hj₁, withDensityᵥ_apply hfi (h𝓐𝓑 hj₁)]
  exact setIntegral_measure_zero f hj₂

end SignedMeasure

end MeasureTheory
