/-
Copyright (c) 2021 Kexing Ying. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kexing Ying, Rémy Degenne
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Radon–Nikodym theorem

For measures admitting a Lebesgue decomposition, absolute continuity is equivalent to recovery
of the whole measure by weighting the reference measure with any density of the absolutely
continuous part. The results here use explicit measurable versions (`Measure.IsRNDeriv`).
The germ `Measure.rnDeriv` and its exact uniqueness criterion are defined in
`Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue`.

This file includes change of reference measure, chain rules, transport along measurable
embeddings, integration against a density and convolution.
-/

public section

assert_not_exists InnerProductSpace
assert_not_exists MeasureTheory.VectorMeasure

noncomputable section

open Filter Set
open scoped MeasureTheory NNReal ENNReal

namespace MeasureTheory.Measure

variable {α β : Type*} {m : SigmaAlgebra α}
  {μ ν ξ : Measure α} {f g h w : α → ℝ≥0∞}

namespace IsRNDeriv

/-- A Radon–Nikodym version reconstructs the entire measure under absolute continuity. -/
theorem withDensity_eq_of_ac (hf : μ.IsRNDeriv ν f) (hμν : μ ≪ ν) :
    ν.withDensity f = μ := by
  have := hf.haveLebesgueDecomposition
  exact hf.withDensity_eq.trans (acPart_eq_self.2 hμν)

/-- **Radon–Nikodym theorem** for any measurable version of the derivative. -/
theorem absolutelyContinuous_iff (hf : μ.IsRNDeriv ν f) :
    μ ≪ ν ↔ ν.withDensity f = μ :=
  ⟨hf.withDensity_eq_of_ac, fun h ↦ h ▸ withDensity_absolutelyContinuous _ _⟩

lemma pos (hf : μ.IsRNDeriv ν f) (hμν : μ ≪ ν) : ∀ᵐ x ∂μ, 0 < f x := by
  rw [← hf.withDensity_eq_of_ac hμν, ae_withDensity_iff hf.measurable]
  exact ae_of_all _ (fun x hx ↦ hx.pos)

lemma pos_of_dominating (hf : μ.IsRNDeriv ν f) (hνμ : ν ≪ μ) : ∀ᵐ x ∂ν, 0 < f x := by
  obtain ⟨s, hs, he⟩ := hf.exists_singular
  have h : ν ≪ ν.withDensity f := by
    rw [he, add_comm] at hνμ
    exact absolutelyContinuous_of_add_of_mutuallySingular hνμ hs.symm
  exact h.ae_le ((ae_withDensity_iff hf.measurable).2 (ae_of_all _ fun _ hx ↦ hx.pos))

lemma ae_of_ne_zero (hf : μ.IsRNDeriv ν f) {p : α → Prop} (hp : ∀ᵐ a ∂μ, p a) :
    ∀ᵐ a ∂ν, f a ≠ 0 → p a := by
  have := hf.haveLebesgueDecomposition
  rw [← ae_withDensity_iff hf.measurable, hf.withDensity_eq]
  exact ae_mono (acPart_le μ ν) hp

lemma ae_eq_zero_of_mutuallySingular (hf : μ.IsRNDeriv ξ f) (h : μ ⟂ₘ ν) (hνξ : ν ≪ ξ) :
    f =ᵐ[ν] 0 := by
  obtain ⟨s, _, hs, hs'⟩ := h
  have hp := hf.ae_of_ne_zero (measure_eq_zero_iff_ae_notMem.1 hs)
  filter_upwards [hνξ.ae_le hp, measure_eq_zero_iff_ae_notMem.1 hs'] with x hx hx'
  exact not_ne_iff.mp (fun hne ↦ hx' (hx hne))

lemma ae_eq_zero_ae_singularPart [HaveLebesgueDecomposition ν μ] (hf : μ.IsRNDeriv ν f) :
    ∀ᵐ x ∂(ν.singularPart μ), f x = 0 :=
  hf.ae_eq_zero_of_mutuallySingular (mutuallySingular_singularPart ν μ).symm
    (singularPart_le ν μ).absolutelyContinuous

/-- Adding a singular summand to the dominating measure leaves the density unchanged
on the original part. -/
lemma of_add_right_of_mutuallySingular (hg : μ.IsRNDeriv (ν + ξ) g) (hνξ : ν ⟂ₘ ξ) :
    μ.IsRNDeriv ν g := by
  obtain ⟨s, hs, he⟩ := hg.exists_singular
  refine ⟨hg.measurable, s + ξ.withDensity g,
    (hs.mono_ac .rfl (AbsolutelyContinuous.rfl.add_right _)).add_left hνξ.symm.withDensity, ?_⟩
  rw [he, withDensity_add_measure, add_assoc, add_comm (ξ.withDensity g)]

lemma add_right_of_mutuallySingular [HasUniqueRNDeriv μ ν] (hf : μ.IsRNDeriv ν f)
    (hg : μ.IsRNDeriv (ν + ξ) g) (hνξ : ν ⟂ₘ ξ) : g =ᵐ[ν] f :=
  (hg.of_add_right_of_mutuallySingular hνξ).ae_eq hf

/-- Weighting the numerator multiplies a version of the density by the weight. -/
lemma withDensity_left (hf : μ.IsRNDeriv ν f) (hw : Measurable w) :
    (μ.withDensity w).IsRNDeriv ν (w * f) := by
  obtain ⟨s, hs, he⟩ := hf.exists_singular
  refine ⟨hw.mul hf.measurable, s.withDensity w, hs.withDensity, ?_⟩
  rw [he, withDensity_add_measure, mul_comm w f, withDensity_mul _ hf.measurable hw]

lemma ae_eq_withDensity_left [Semifinite ν] (hf : μ.IsRNDeriv ν f)
    (hg : (μ.withDensity w).IsRNDeriv ν g) (hw : AEMeasurable w ν) :
    g =ᵐ[ν] w * f := by
  have := hg.haveLebesgueDecomposition
  obtain ⟨s, hs, he⟩ := hf.exists_singular
  have h : (μ.withDensity w).IsRNDeriv ν (hw.mk w * f) := by
    refine ⟨hw.measurable_mk.mul hf.measurable, s.withDensity w, hs.withDensity, ?_⟩
    rw [he, withDensity_add_measure, mul_comm _ f,
      withDensity_mul _ hf.measurable hw.measurable_mk,
      ← withDensity_congr_ae ((withDensity_absolutelyContinuous ν f).ae_eq hw.ae_eq_mk)]
  exact (hg.ae_eq h).trans (hw.ae_eq_mk.symm.mul (EventuallyEq.refl _ _))

/-- A positive finite change of base measure divides the density by the weight. -/
lemma ae_eq_withDensity_right [Semifinite ν] (hf : μ.IsRNDeriv ν f)
    (hg : μ.IsRNDeriv (ν.withDensity w) g) (hw : AEMeasurable w ν)
    (hw₀ : ∀ᵐ x ∂ν, w x ≠ 0) (hwt : ∀ᵐ x ∂ν, w x ≠ ∞) : g =ᵐ[ν] w⁻¹ * f := by
  have := hf.haveLebesgueDecomposition
  obtain ⟨s, hs, he⟩ := hg.exists_singular
  have h : μ.IsRNDeriv ν (hw.mk w * g) := by
    refine ⟨hw.measurable_mk.mul hg.measurable,
      s, hs.mono_ac .rfl (withDensity_absolutelyContinuous' hw hw₀), ?_⟩
    rw [he, withDensity_mul _ hw.measurable_mk hg.measurable, ← withDensity_congr_ae hw.ae_eq_mk]
  filter_upwards [hf.ae_eq h, hw.ae_eq_mk, hw₀, hwt] with x hx he hx₀ hxt
  simp only [Pi.inv_apply, Pi.mul_apply] at hx ⊢
  rw [hx, ← he, ← mul_assoc, ENNReal.inv_mul_cancel hx₀ hxt, one_mul]

/-- Weighting just the absolutely continuous part gives the same density as weighting
the entire measure, even when the weight is not measurable. -/
lemma withDensity_acPart_left [HaveLebesgueDecomposition μ ν] [Semifinite ν]
    (hg : ((μ.acPart ν).withDensity w).IsRNDeriv ν g) (hh : (μ.withDensity w).IsRNDeriv ν h) :
    g =ᵐ[ν] h := by
  have := hh.haveLebesgueDecomposition
  have he := (IsRNDeriv.of_mutuallySingular
    ((mutuallySingular_singularPart μ ν).withDensity (f := w))).add hg
  rw [zero_add, ← withDensity_add_measure, singularPart_add_acPart] at he
  exact he.ae_eq hh

lemma withDensity_acPart_right [HaveLebesgueDecomposition μ ν] [Semifinite ν]
    (hg : (μ.acPart ν).IsRNDeriv (ν.withDensity w) g) (hh : μ.IsRNDeriv (ν.withDensity w) h)
    (hw : AEMeasurable w ν) (hw₀ : ∀ᵐ x ∂ν, w x ≠ 0) (hwt : ∀ᵐ x ∂ν, w x ≠ ∞) :
    g =ᵐ[ν] h := by
  have := hh.haveLebesgueDecomposition
  have := Semifinite.withDensity_of_ne_top hw.measurable_mk
    (show ∀ᵐ x ∂ν, hw.mk w x ≠ ∞ from by
      filter_upwards [hw.ae_eq_mk, hwt] with x he ht using he ▸ ht)
  have : Semifinite (ν.withDensity w) := by
    rw [withDensity_congr_ae hw.ae_eq_mk]
    infer_instance
  have he := (IsRNDeriv.of_mutuallySingular
    (mutuallySingular_singularPart μ ν).symm.withDensity.symm).add hg
  rw [zero_add, singularPart_add_acPart] at he
  exact (withDensity_absolutelyContinuous' hw hw₀).ae_eq (he.ae_eq hh)

section Integral

variable (hf : μ.IsRNDeriv ν f)
include hf

open MeasureTheory

lemma setLIntegral_le (s : Set α) :
    ∫⁻ x in s, f x ∂ν ≤ μ s := by
  have := hf.haveLebesgueDecomposition
  refine (withDensity_apply_le _ _).trans ?_
  rw [hf.withDensity_eq]
  exact acPart_le μ ν s

lemma lintegral_le : ∫⁻ x, f x ∂ν ≤ μ Set.univ :=
  (setLIntegral_univ _).symm ▸ hf.setLIntegral_le Set.univ

lemma setLIntegral_eq_of_measurable (hμν : μ ≪ ν) {s : Set α}
    (hs : MeasurableSet s) :
    ∫⁻ x in s, f x ∂ν = μ s := by
  rw [← withDensity_apply _ hs, hf.withDensity_eq_of_ac hμν]

lemma setLIntegral_eq [SFinite ν]
    (hμν : μ ≪ ν) (s : Set α) :
    ∫⁻ x in s, f x ∂ν = μ s := by
  rw [← withDensity_apply' _ s, hf.withDensity_eq_of_ac hμν]

lemma lintegral_eq (hμν : μ ≪ ν) :
    ∫⁻ x, f x ∂ν = μ Set.univ := by
  rw [← setLIntegral_univ, hf.setLIntegral_eq_of_measurable hμν MeasurableSet.univ]

lemma integrableOn_toReal {s : Set α} (hμs : μ s ≠ ∞) :
    IntegrableOn (fun x ↦ (f x).toReal) s ν := by
  refine integrable_toReal_of_lintegral_ne_top hf.measurable.aemeasurable ?_
  exact ((hf.setLIntegral_le _).trans_lt hμs.lt_top).ne

lemma setIntegral_toReal_eq_withDensity'
    {s : Set α} (hs : MeasurableSet s)
    (hfin : ν.withDensity f s ≠ ∞ := by finiteness) :
    integral (ν.restrict s) (fun x ↦ (f x).toReal)
      (integrable_toReal_of_lintegral_ne_top hf.measurable.aemeasurable
        (by rwa [← withDensity_apply _ hs])).bochnerIntegralExists =
      (ν.withDensity f).real s := by
  rw [measureReal_def, integral_toReal hf.measurable.aemeasurable
    (by rwa [← withDensity_apply _ hs]), withDensity_apply _ hs]

lemma setIntegral_toReal_eq_withDensity [SFinite ν]
    (s : Set α)
    (hfin : ν.withDensity f s ≠ ∞ := by finiteness) :
    integral (ν.restrict s) (fun x ↦ (f x).toReal)
      (integrable_toReal_of_lintegral_ne_top hf.measurable.aemeasurable
        (by rwa [← withDensity_apply' _ s])).bochnerIntegralExists =
      (ν.withDensity f).real s := by
  rw [measureReal_def, integral_toReal hf.measurable.aemeasurable
    (by rwa [← withDensity_apply' _ s]), withDensity_apply' _ s]

lemma setIntegral_toReal_le {s : Set α} (hμs : μ s ≠ ∞) :
    integral (ν.restrict s) (fun x ↦ (f x).toReal)
      (hf.integrableOn_toReal hμs).bochnerIntegralExists ≤ μ.real s := by
  have hi := ((hf.setLIntegral_le s).trans_lt hμs.lt_top).ne
  rw [integral_toReal hf.measurable.aemeasurable hi, measureReal_def]
  exact ENNReal.toReal_mono hμs (hf.setLIntegral_le _)

lemma setIntegral_toReal'
    (hμν : μ ≪ ν) {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞ := by finiteness) :
    integral (ν.restrict s) (fun x ↦ (f x).toReal)
      (hf.integrableOn_toReal hμs).bochnerIntegralExists = μ.real s := by
  rw [hf.setIntegral_toReal_eq_withDensity' hs
    (by rwa [hf.withDensity_eq_of_ac hμν]), hf.withDensity_eq_of_ac hμν]

lemma setIntegral_toReal [SFinite ν]
    (hμν : μ ≪ ν) (s : Set α) (hμs : μ s ≠ ∞ := by finiteness) :
    integral (ν.restrict s) (fun x ↦ (f x).toReal)
      (hf.integrableOn_toReal hμs).bochnerIntegralExists = μ.real s := by
  rw [hf.setIntegral_toReal_eq_withDensity s
    (by rwa [hf.withDensity_eq_of_ac hμν]), hf.withDensity_eq_of_ac hμν]

lemma integral_toReal_eq [IsFiniteMeasure μ] (hμν : μ ≪ ν) :
    integral ν (fun x ↦ (f x).toReal)
      (integrable_toReal_of_lintegral_ne_top hf.measurable.aemeasurable
        hf.lintegral_lt_top.ne).bochnerIntegralExists = μ.real Set.univ := by
  rw [integral_toReal hf.measurable.aemeasurable
    hf.lintegral_lt_top.ne, hf.lintegral_eq hμν, measureReal_def]

lemma integral_toReal_eq' [HaveLebesgueDecomposition μ ν] [IsFiniteMeasure μ] :
    integral ν (fun x ↦ (f x).toReal)
      (integrable_toReal_of_lintegral_ne_top hf.measurable.aemeasurable
        hf.lintegral_lt_top.ne).bochnerIntegralExists =
      μ.real Set.univ - (μ.singularPart ν).real Set.univ := by
  rw [integral_toReal hf.measurable.aemeasurable
    hf.lintegral_lt_top.ne, measureReal_def, measureReal_def,
    ← ENNReal.toReal_monus_of_le (μ.singularPart_le ν Set.univ) (measure_ne_top _ _),
    ← Measure.sub_apply .univ (Measure.singularPart_le μ ν), Measure.measure_sub_singularPart,
    ← hf.withDensity_eq,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]

end Integral

/-- Chain rule when the numerator is absolutely continuous with respect to the
intermediate measure. -/
lemma mul_of_ac (hf : μ.IsRNDeriv ν f) (hg : ν.IsRNDeriv ξ g) (hμν : μ ≪ ν) :
    μ.IsRNDeriv ξ (f * g) := by
  have h := hg.withDensity_left hf.measurable
  rwa [hf.withDensity_eq_of_ac hμν] at h

lemma ae_eq_mul [HasUniqueRNDeriv μ ξ] (hf : μ.IsRNDeriv ν f) (hg : ν.IsRNDeriv ξ g)
    (hh : μ.IsRNDeriv ξ h) (hμν : μ ≪ ν) : f * g =ᵐ[ξ] h :=
  (hf.mul_of_ac hg hμν).ae_eq hh

/-- Chain rule along the intermediate measure when it is absolutely continuous with
respect to the base. Restricting off the singular summand gives an ordinary density. -/
lemma ae_eq_mul' [Semifinite ξ] (hf : μ.IsRNDeriv ν f) (hg : ν.IsRNDeriv ξ g)
    (hh : μ.IsRNDeriv ξ h) (hνξ : ν ≪ ξ) : f * g =ᵐ[ν] h := by
  obtain ⟨s, hs, he⟩ := hf.exists_singular
  obtain ⟨t, ht, hst, hνt⟩ := hs
  have hfull : (ν.withDensity f).restrict t = ν.withDensity f := by
    have hz := (withDensity_absolutelyContinuous ν f) hνt
    simpa only [restrict_eq_zero.2 hz, add_zero] using
      (restrict_add_restrict_compl (μ := ν.withDensity f) ht)
  have hμ : μ.restrict t = ν.withDensity f := by
    rw [he, restrict_add, restrict_eq_zero.2 hst, zero_add, hfull]
  have hw := hh.restrict ht
  rw [hμ] at hw
  have := hw.haveLebesgueDecomposition
  have heq : f * g =ᵐ[ξ] t.indicator h :=
    ((of_withDensity ν hf.measurable).mul_of_ac hg
      (withDensity_absolutelyContinuous _ _)).ae_eq hw
  filter_upwards [hνξ.ae_le heq, measure_eq_zero_iff_ae_notMem.1 hνt] with x hx hxt
  exact hx.trans (indicator_of_mem (not_not.1 hxt) h)

/-- Reciprocal formula on the numerator measure. -/
lemma inv [Semifinite μ] (hf : μ.IsRNDeriv ν f) (hg : ν.IsRNDeriv μ g)
    (hμν : μ ≪ ν) : f⁻¹ =ᵐ[μ] g := by
  filter_upwards [(hf.mul_of_ac hg hμν).ae_eq_one_of_self] with x hx
  exact (ENNReal.eq_inv_of_mul_eq_one_left (show g x * f x = 1 from
    (mul_comm _ _).trans hx)).symm

lemma inv' [Semifinite μ] (hf : μ.IsRNDeriv ν f) (hg : ν.IsRNDeriv μ g)
    (hμν : μ ≪ ν) : g⁻¹ =ᵐ[μ] f := by
  filter_upwards [hf.inv hg hμν] with x hx
  simp only [Pi.inv_apply, ← hx, inv_inv]

lemma ae_eq_of_acPart [Semifinite μ] (hf : μ.IsRNDeriv ν f) (hg : ν.IsRNDeriv μ g)
    (hh : μ.IsRNDeriv (μ.withDensity g) h) (hμν : μ ≪ ν) : h =ᵐ[μ] f := by
  have hμ : μ ≪ μ.withDensity g := withDensity_absolutelyContinuous' hg.measurable.aemeasurable
    ((hg.pos_of_dominating hμν).mono fun _ hx ↦ hx.ne')
  exact (hh.inv' (of_withDensity μ hg.measurable) hμ).symm.trans (hf.inv' hg hμν)

/-- Under domination the derivative cannot exceed one on a positive set: replacing
it by one there preserves the density, so uniqueness forces agreement. -/
lemma le_one_of_le [HasUniqueRNDeriv μ ν] (hf : μ.IsRNDeriv ν f) (hμν : μ ≤ ν) :
    f ≤ᵐ[ν] 1 := by
  classical
  let D := {x | 1 < f x}
  have hD : MeasurableSet D := measurableSet_lt measurable_const hf.measurable
  have h : (ν.restrict D).withDensity f = ν.restrict D := by
    refine le_antisymm ?_ ?_
    · rw [← restrict_withDensity hD, hf.withDensity_eq_of_ac hμν.absolutelyContinuous]
      exact restrict_mono le_rfl hμν
    · have hle : (1 : α → ℝ≥0∞) ≤ᵐ[ν.restrict D] f :=
        (ae_restrict_mem hD).mono fun x hx ↦ (show 1 < f x from hx).le
      simpa only [withDensity_one] using withDensity_mono hle
  let g := D.piecewise (1 : α → ℝ≥0∞) f
  have hg : Measurable g := measurable_one.piecewise hD hf.measurable
  have he : ν.withDensity g = ν.withDensity f := by
    have hon : g =ᵐ[ν.restrict D] 1 :=
      (ae_restrict_mem hD).mono fun _ hx ↦ piecewise_eq_of_mem _ _ _ hx
    have hoff : g =ᵐ[ν.restrict Dᶜ] f :=
      (ae_restrict_mem hD.compl).mono fun _ hx ↦ piecewise_eq_of_notMem _ _ _ hx
    rw [← restrict_add_restrict_compl (μ := ν) hD, withDensity_add_measure,
      withDensity_add_measure, withDensity_congr_ae hon, withDensity_one, h,
      withDensity_congr_ae hoff]
  filter_upwards [hf.ae_eq (of_withDensity_eq hg (he.trans hf.withDensity_eq))] with x hx
  by_cases hxt : x ∈ D
  · exact (hx.trans (piecewise_eq_of_mem _ _ _ hxt)).le
  · exact le_of_not_gt hxt

lemma le_one_iff_le [HasUniqueRNDeriv μ ν] (hf : μ.IsRNDeriv ν f) (hμν : μ ≪ ν) :
    f ≤ᵐ[ν] 1 ↔ μ ≤ ν := by
  refine ⟨fun h ↦ ?_, hf.le_one_of_le⟩
  rw [← hf.withDensity_eq_of_ac hμν]
  simpa only [withDensity_one] using withDensity_mono h

lemma eq_one_iff_eq [HasUniqueRNDeriv μ ν] (hf : μ.IsRNDeriv ν f) (hμν : μ ≪ ν) :
    f =ᵐ[ν] 1 ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← hf.withDensity_eq_of_ac hμν, withDensity_congr_ae h, withDensity_one]
  · subst μ
    exact hf.ae_eq (self ν)

lemma add_self [Semifinite μ] (hf : μ.IsRNDeriv (ν + μ) f) (hg : ν.IsRNDeriv μ g) :
    f =ᵐ[μ] fun x ↦ (g x + 1)⁻¹ :=
  (hf.inv' (hg.add (self μ)) (AbsolutelyContinuous.rfl.add_right' _)).symm

lemma self_add [Semifinite ν] [SigmaFinite μ] (hf : μ.IsRNDeriv (μ + ν) f)
    (hg : μ.IsRNDeriv ν g) :
    f =ᵐ[ν] fun x ↦ ENNReal.divInf (g x) (g x + 1) := by
  have := hg.haveLebesgueDecomposition
  have hh := hf.ae_eq_mul (hg.add (self ν)) hg (AbsolutelyContinuous.rfl.add_right _)
  filter_upwards [hh, hg.ae_ne_top] with x hx ht
  change f x * (g x + 1) = g x at hx
  rw [ENNReal.divInf]
  exact (show g x * (g x + 1)⁻¹ = f x from calc
    _ = (f x * (g x + 1)) * (g x + 1)⁻¹ := by rw [hx]
    _ = f x := by rw [mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp [ht]), mul_one]).symm

/-- Divide two versions relative to a common dominating measure. -/
lemma ae_eq_div [Semifinite ξ] [SigmaFinite ν] (hf : μ.IsRNDeriv ν f)
    (hg : μ.IsRNDeriv ξ g) (hh : ν.IsRNDeriv ξ h) (hν : ν ≪ ξ) :
    f =ᵐ[ν] fun x ↦ ENNReal.divInf (g x) (h x) := by
  filter_upwards [hf.ae_eq_mul' hh hg hν, hh.pos hν, hν.ae_le hh.ae_ne_top] with x hx hp ht
  rw [ENNReal.divInf, ← hx, Pi.mul_apply, mul_assoc, ENNReal.mul_inv_cancel hp.ne' ht, mul_one]

lemma eq_div_add [SigmaFinite ν] [SigmaFinite μ] (hf : μ.IsRNDeriv ν f)
    (hg : μ.IsRNDeriv (μ + ν) g) (hh : ν.IsRNDeriv (μ + ν) h) :
    f =ᵐ[ν] fun x ↦ ENNReal.divInf (g x) (h x) :=
  hf.ae_eq_div hg hh (AbsolutelyContinuous.rfl.add_right' _)

lemma div_eq_div_add [Semifinite ξ] [SigmaFinite μ] [SigmaFinite ν] {k : α → ℝ≥0∞}
    (hf : μ.IsRNDeriv ξ f) (hg : ν.IsRNDeriv ξ g)
    (hh : μ.IsRNDeriv (μ + ν) h) (hk : ν.IsRNDeriv (μ + ν) k)
    (hμ : μ ≪ ξ) (hν : ν ≪ ξ) :
    (fun x ↦ ENNReal.divInf (f x) (g x)) =ᵐ[μ + ν] fun x ↦ ENNReal.divInf (h x) (k x) := by
  have := hf.haveLebesgueDecomposition
  have := hg.haveLebesgueDecomposition
  have hs := hf.add hg
  have h1 := hh.ae_eq_mul hs hf (AbsolutelyContinuous.rfl.add_right _)
  have h2 := hk.ae_eq_mul hs hg (AbsolutelyContinuous.rfl.add_right' _)
  have h_ac : μ + ν ≪ ξ := hμ.add_left hν
  filter_upwards [h_ac h1, h_ac h2, h_ac hs.ae_lt_top, hk.ae_lt_top, hs.pos h_ac]
    with a h1 h2 ht ht' hp
  rw [← h1, ← h2, Pi.mul_apply, Pi.mul_apply]
  simp only [ENNReal.divInf]
  rw [ENNReal.mul_inv (Or.inr ht.ne) (Or.inl ht'.ne), mul_assoc, mul_comm ((f + g) a),
    mul_assoc, ENNReal.inv_mul_cancel hp.ne' ht.ne, mul_one]

end IsRNDeriv

section MeasurableEmbedding

variable {mβ : SigmaAlgebra β} {e : α → β} {u : β → ℝ≥0∞}

/-- Extend a measurable version along an embedding. Only the existence of the mapped
decomposition matters, since values off the range are arbitrary. -/
theorem _root_.MeasurableEmbedding.haveLebesgueDecomposition_map (he : MeasurableEmbedding e)
    (μ ν : Measure α) [HaveLebesgueDecomposition μ ν] :
    (μ.map e he.measurable.aemeasurable).HaveLebesgueDecomposition
      (ν.map e he.measurable.aemeasurable) := by
  obtain ⟨f, hf⟩ := exists_isRNDeriv μ ν
  obtain ⟨u, hu, heu⟩ := he.exists_measurable_extend hf.measurable (fun _ ↦ ⟨0⟩)
  obtain ⟨s, hs, hμ⟩ := hf.exists_singular
  refine ⟨⟨(s.map e he.measurable.aemeasurable, u), hu, he.mutuallySingular_map hs, ?_⟩⟩
  have heq : (ν.map e he.measurable.aemeasurable).withDensity u =
      (ν.withDensity f).map e he.measurable.aemeasurable := by
    ext t ht
    rw [he.map_apply, withDensity_apply _ (he.measurable ht), withDensity_apply _ ht,
      setLIntegral_map ht hu he.measurable]
    exact lintegral_congr fun x ↦ congrFun heu x
  rw [heq, ← Measure.map_add _ _ he.measurable]
  exact congrArg (fun η : Measure α ↦ η.map e he.measurable.aemeasurable) hμ

lemma _root_.MeasurableEmbedding.singularPart_map (he : MeasurableEmbedding e)
    (μ ν : Measure α) [HaveLebesgueDecomposition μ ν] :
    have := he.haveLebesgueDecomposition_map μ ν
    (μ.map e he.measurable.aemeasurable).singularPart (ν.map e he.measurable.aemeasurable) =
      (μ.singularPart ν).map e he.measurable.aemeasurable := by
  have := he.haveLebesgueDecomposition_map μ ν
  refine (eq_singularPart_and_acPart
    (he.mutuallySingular_map (mutuallySingular_singularPart μ ν))
    (he.absolutelyContinuous_map (absolutelyContinuous_acPart μ ν)) ?_).1.symm
  rw [← Measure.map_add _ _ he.measurable]
  exact congrArg (fun η : Measure α ↦ η.map e he.measurable.aemeasurable)
    (singularPart_add_acPart μ ν).symm

lemma _root_.MeasurableEmbedding.map_withDensity_rnDeriv (he : MeasurableEmbedding e)
    (hf : μ.IsRNDeriv ν f) (hu : (μ.map e he.measurable.aemeasurable).IsRNDeriv
      (ν.map e he.measurable.aemeasurable) u) :
    (ν.withDensity f).map e he.measurable.aemeasurable =
      (ν.map e he.measurable.aemeasurable).withDensity u := by
  have := hu.haveLebesgueDecomposition
  obtain ⟨s, hs, hμ⟩ := hf.exists_singular
  rw [hu.withDensity_eq]
  refine (eq_singularPart_and_acPart (he.mutuallySingular_map hs)
    (he.absolutelyContinuous_map (withDensity_absolutelyContinuous ν f)) ?_).2
  rw [← Measure.map_add _ _ he.measurable]
  exact congrArg (fun η : Measure α ↦ η.map e he.measurable.aemeasurable) hμ

lemma _root_.MeasurableEmbedding.rnDeriv_map (he : MeasurableEmbedding e)
    [HasUniqueRNDeriv μ ν] (hf : μ.IsRNDeriv ν f)
    (hu : (μ.map e he.measurable.aemeasurable).IsRNDeriv
      (ν.map e he.measurable.aemeasurable) u) :
    (fun x ↦ u (e x)) =ᵐ[ν] f := by
  refine IsRNDeriv.ae_eq (IsRNDeriv.of_withDensity_eq (hu.measurable.comp he.measurable) ?_) hf
  rw [← hf.withDensity_eq]
  apply he.map_injective
  change (ν.withDensity (u ∘ e)).map e he.measurable.aemeasurable =
    (ν.withDensity f).map e he.measurable.aemeasurable
  rw [he.map_withDensity_rnDeriv hf hu]
  ext s hs
  rw [he.map_apply, withDensity_apply _ (he.measurable hs), withDensity_apply _ hs,
    setLIntegral_map hs hu.measurable he.measurable]
  rfl

end MeasurableEmbedding

end MeasureTheory.Measure

namespace MeasureTheory

open scoped MeasureTheory NNReal ENNReal

section IntegralRNDerivMul

open Measure

variable {α : Type*} {m : SigmaAlgebra α} {μ ν : Measure α} {d : α → ℝ≥0∞}

theorem lintegral_rnDeriv_mul (hd : μ.IsRNDeriv ν d) (hμν : μ ≪ ν) {f : α → ℝ≥0∞}
    (hf : AEMeasurable f ν) : ∫⁻ x, d x * f x ∂ν = ∫⁻ x, f x ∂μ := by
  rw [← hd.withDensity_eq_of_ac hμν]
  rw [lintegral_withDensity_eq_lintegral_mul₀ hd.measurable.aemeasurable hf]
  simp only [Pi.mul_apply]

lemma setLIntegral_rnDeriv_mul (hd : μ.IsRNDeriv ν d) (hμν : μ ≪ ν) {f : α → ℝ≥0∞}
    (hf : AEMeasurable f ν) {s : Set α} (hs : MeasurableSet s) :
    ∫⁻ x in s, d x * f x ∂ν = ∫⁻ x in s, f x ∂μ := by
  rw [← hd.withDensity_eq_of_ac hμν]
  rw [setLIntegral_withDensity_eq_lintegral_mul₀ hd.measurable.aemeasurable hf hs]
  simp only [Pi.mul_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SigmaFinite μ] {f : α → E}

theorem integrable_rnDeriv_smul_iff (hd : μ.IsRNDeriv ν d)
    (hμν : μ ≪ ν) :
    Integrable (fun x ↦ (d x).toReal • f x) ν ↔ Integrable f μ := by
  rw [← hd.withDensity_eq_of_ac hμν]
  rw [← integrable_withDensity_iff_integrable_smul' (E := E)
    hd.measurable hd.ae_lt_top]

lemma integrable_toReal_rnDeriv_mul_iff (hd : μ.IsRNDeriv ν d)
    (hμν : μ ≪ ν) {f : α → ℝ} :
    Integrable (fun x ↦ (d x).toReal * f x) ν ↔ Integrable f μ :=
  integrable_rnDeriv_smul_iff hd hμν

theorem hasBochnerIntegral_rnDeriv_smul_iff
    (hd : μ.IsRNDeriv ν d) (hμν : μ ≪ ν) {v : E} :
    HasBochnerIntegral (fun x ↦ (d x).toReal • f x) v ν ↔
      HasBochnerIntegral f v μ := by
  rw [← hasBochnerIntegral_withDensity_toReal_iff
    hd.measurable.aemeasurable hd.ae_lt_top,
    hd.withDensity_eq_of_ac hμν]

theorem integral_rnDeriv_smul (hd : μ.IsRNDeriv ν d) (hμν : μ ≪ ν)
    (hf : BochnerIntegralExists f μ := by bochner_integral_exists) :
    integral ν (fun x ↦ (d x).toReal • f x)
      ((hasBochnerIntegral_rnDeriv_smul_iff hd hμν).mpr
        hf.choose_spec).bochnerIntegralExists = integral μ f hf :=
  ((hasBochnerIntegral_rnDeriv_smul_iff hd hμν).mpr
    (hasBochnerIntegral_integral hf)).integral_eq

lemma integral_toReal_rnDeriv_mul (hd : μ.IsRNDeriv ν d) (hμν : μ ≪ ν) {f : α → ℝ}
    (hf : BochnerIntegralExists f μ := by bochner_integral_exists) :
    integral ν (fun x ↦ (d x).toReal * f x)
      ((hasBochnerIntegral_rnDeriv_smul_iff hd hμν).mpr
        hf.choose_spec).bochnerIntegralExists = integral μ f hf :=
  integral_rnDeriv_smul hd hμν hf

theorem hasBochnerIntegral_restrict_rnDeriv_smul_iff
    (hd : μ.IsRNDeriv ν d) (hμν : μ ≪ ν) {s : Set α} (hs : MeasurableSet s) {v : E} :
    HasBochnerIntegral (fun x ↦ (d x).toReal • f x) v (ν.restrict s) ↔
      HasBochnerIntegral f v (μ.restrict s) := by
  rw [← hasBochnerIntegral_withDensity_toReal_iff
    hd.measurable.aemeasurable.restrict (ae_restrict_of_ae hd.ae_lt_top),
    ← restrict_withDensity hs, hd.withDensity_eq_of_ac hμν]

theorem setIntegral_rnDeriv_smul (hd : μ.IsRNDeriv ν d) (hμν : μ ≪ ν)
    {s : Set α} (hs : MeasurableSet s)
    (hf : BochnerIntegralExists f (μ.restrict s) := by bochner_integral_exists) :
    integral (ν.restrict s) (fun x ↦ (d x).toReal • f x)
      ((hasBochnerIntegral_restrict_rnDeriv_smul_iff hd hμν hs).mpr
        hf.choose_spec).bochnerIntegralExists = integral (μ.restrict s) f hf :=
  ((hasBochnerIntegral_restrict_rnDeriv_smul_iff hd hμν hs).mpr
    (hasBochnerIntegral_integral hf)).integral_eq

lemma setIntegral_toReal_rnDeriv_mul (hd : μ.IsRNDeriv ν d)
    (hμν : μ ≪ ν) {f : α → ℝ} {s : Set α} (hs : MeasurableSet s)
    (hf : BochnerIntegralExists f (μ.restrict s) := by bochner_integral_exists) :
    integral (ν.restrict s) (fun x ↦ (d x).toReal * f x)
      ((hasBochnerIntegral_restrict_rnDeriv_smul_iff hd hμν hs).mpr
        hf.choose_spec).bochnerIntegralExists = integral (μ.restrict s) f hf :=
  setIntegral_rnDeriv_smul hd hμν hs hf

theorem hasBochnerIntegral_restrict_rnDeriv_smul_iff' [SigmaFinite ν]
    (hd : μ.IsRNDeriv ν d) (hμν : μ ≪ ν) (s : Set α) {v : E} :
    HasBochnerIntegral (fun x ↦ (d x).toReal • f x) v (ν.restrict s) ↔
      HasBochnerIntegral f v (μ.restrict s) := by
  rw [← hasBochnerIntegral_withDensity_toReal_iff
    hd.measurable.aemeasurable.restrict (ae_restrict_of_ae hd.ae_lt_top),
    ← restrict_withDensity' s, hd.withDensity_eq_of_ac hμν]

theorem setIntegral_rnDeriv_smul' [SigmaFinite ν] (hd : μ.IsRNDeriv ν d)
    (hμν : μ ≪ ν) (s : Set α)
    (hf : BochnerIntegralExists f (μ.restrict s) := by bochner_integral_exists) :
    integral (ν.restrict s) (fun x ↦ (d x).toReal • f x)
      ((hasBochnerIntegral_restrict_rnDeriv_smul_iff' hd hμν s).mpr
        hf.choose_spec).bochnerIntegralExists = integral (μ.restrict s) f hf :=
  ((hasBochnerIntegral_restrict_rnDeriv_smul_iff' hd hμν s).mpr
    (hasBochnerIntegral_integral hf)).integral_eq

lemma setIntegral_toReal_rnDeriv_mul' [SigmaFinite ν] (hd : μ.IsRNDeriv ν d)
    (hμν : μ ≪ ν) (f : α → ℝ) (s : Set α)
    (hf : BochnerIntegralExists f (μ.restrict s) := by bochner_integral_exists) :
    integral (ν.restrict s) (fun x ↦ (d x).toReal * f x)
      ((hasBochnerIntegral_restrict_rnDeriv_smul_iff' hd hμν s).mpr
        hf.choose_spec).bochnerIntegralExists = integral (μ.restrict s) f hf :=
  setIntegral_rnDeriv_smul' hd hμν s hf

end IntegralRNDerivMul

section Conv

open Measure

variable {G : Type*} [Group G] {mG : SigmaAlgebra G} [MeasurableMul₂ G] [MeasurableInv G]
  {μ : Measure G} [IsMulLeftInvariant μ] [SFinite μ] {ν₁ ν₂ : Measure G}
  {f g : G → ℝ≥0∞}

@[to_additive]
theorem mconv_eq_withDensity_mlconvolution_rnDeriv [SFinite ν₂]
    (hf : ν₁.IsRNDeriv μ f) (hg : ν₂.IsRNDeriv μ g) (hν₁ : ν₁ ≪ μ) (hν₂ : ν₂ ≪ μ) :
    ν₁ ∗ₘ ν₂ = μ.withDensity (f ⋆ₘₗ[μ] g) := by
  simpa only [hf.withDensity_eq_of_ac hν₁, hg.withDensity_eq_of_ac hν₂] using
    (mconv_withDensity_eq_mlconvolution (μ := μ) hf.measurable hg.measurable)

@[to_additive]
theorem Measure.IsRNDeriv.mconv [SFinite ν₂] (hf : ν₁.IsRNDeriv μ f) (hg : ν₂.IsRNDeriv μ g)
    (hν₁ : ν₁ ≪ μ) (hν₂ : ν₂ ≪ μ) : (ν₁ ∗ₘ ν₂).IsRNDeriv μ (f ⋆ₘₗ[μ] g) := by
  rw [mconv_eq_withDensity_mlconvolution_rnDeriv hf hg hν₁ hν₂]
  have := hf.measurable
  have := hg.measurable
  exact .of_withDensity _ (by fun_prop)

@[to_additive]
theorem HaveLebesgueDecomposition.mconv [SFinite ν₂] [ν₁.HaveLebesgueDecomposition μ]
    [ν₂.HaveLebesgueDecomposition μ] (hν₁ : ν₁ ≪ μ) (hν₂ : ν₂ ≪ μ) :
    (ν₁ ∗ₘ ν₂).HaveLebesgueDecomposition μ := by
  obtain ⟨f, hf⟩ := exists_isRNDeriv ν₁ μ
  obtain ⟨g, hg⟩ := exists_isRNDeriv ν₂ μ
  exact (hf.mconv hg hν₁ hν₂).haveLebesgueDecomposition

end Conv

end MeasureTheory
