/-
Copyright (c) 2021 Kexing Ying. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kexing Ying
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.MeasureTheory.Measure.Semifinite
public import Mathlib.Order.Filter.Germ.Representative

/-!
# Lebesgue decomposition

`Measure.HaveLebesgueDecomposition μ ν` asserts existence of a decomposition of `μ` into a
singular measure and a measure with a measurable density relative to `ν`. The two measures
`μ.singularPart ν` and `μ.acPart ν` are unique. The theorem
`Measure.haveLebesgueDecomposition_of_sigmaFinite` supplies existence for s-finite `μ` and
σ-finite `ν`.

`μ.IsRNDeriv ν f` describes a measurable density of the absolutely continuous part.
`Measure.HasUniqueRNDeriv μ ν` additionally requires that these versions agree almost
everywhere. Exactly on this domain, `μ.rnDeriv ν` is their germ along `ae ν`.
Use `Measure.exists_isRNDeriv` for an explicit version in a proof and
`Measure.mem_rnDeriv_iff` to relate measurable representatives to the germ.

For a version `f`, uniqueness is equivalent to semifiniteness of `ν` on its positive set.
Semifiniteness of the weighted part also requires that `f` be finite almost everywhere.
See `Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym` for change of measure.
-/

@[expose] public section

assert_not_exists MeasureTheory.VectorMeasure

open scoped MeasureTheory NNReal ENNReal
open Set

namespace MeasureTheory

namespace Measure

variable {α : Type*} {m : SigmaAlgebra α} {μ ν : Measure α}

/-- A pair of measures `μ` and `ν` is said to `HaveLebesgueDecomposition` if there exists a
measure `ξ` and a measurable function `f`, such that `ξ` is mutually singular with respect to
`ν` and `μ = ξ + ν.withDensity f`. -/
class HaveLebesgueDecomposition (μ ν : Measure α) : Prop where
  lebesgue_decomposition :
    ∃ p : Measure α × (α → ℝ≥0∞), Measurable p.2 ∧ p.1 ⟂ₘ ν ∧ μ = p.1 + ν.withDensity p.2

/-- A measurable density representing the absolutely continuous component in a
Lebesgue decomposition of `μ` relative to `ν`. -/
structure IsRNDeriv (μ ν : Measure α) (f : α → ℝ≥0∞) : Prop where
  measurable : Measurable f
  exists_singular : ∃ s : Measure α, s ⟂ₘ ν ∧ μ = s + ν.withDensity f

variable {f g : α → ℝ≥0∞}

theorem exists_isRNDeriv (μ ν : Measure α) [h : HaveLebesgueDecomposition μ ν] :
    ∃ f, μ.IsRNDeriv ν f := by
  obtain ⟨⟨s, f⟩, hf, hs, he⟩ := h.lebesgue_decomposition
  exact ⟨f, hf, s, hs, he⟩

theorem IsRNDeriv.haveLebesgueDecomposition (hf : μ.IsRNDeriv ν f) :
    HaveLebesgueDecomposition μ ν := by
  obtain ⟨s, hs, he⟩ := hf.exists_singular
  exact ⟨⟨(s, f), hf.measurable, hs, he⟩⟩

theorem IsRNDeriv.congr (hf : μ.IsRNDeriv ν f) (hg : Measurable g) (h : f =ᵐ[ν] g) :
    μ.IsRNDeriv ν g := by
  obtain ⟨s, hs, he⟩ := hf.exists_singular
  exact ⟨hg, s, hs, by rw [← withDensity_congr_ae h, ← he]⟩

/-- Two decompositions into singular and absolutely continuous measures have the same
components. Restricting to a common separating set avoids cancellation of infinite masses. -/
theorem eq_of_singular_add_absolutelyContinuous {s t a b : Measure α}
    (hs : s ⟂ₘ ν) (ht : t ⟂ₘ ν) (ha : a ≪ ν) (hb : b ≪ ν) (he : s + a = t + b) :
    s = t ∧ a = b := by
  obtain ⟨S, hS, hst, hν⟩ := hs.add_left ht
  rw [Measure.add_apply, add_eq_zero] at hst
  have hs0 := restrict_eq_zero.mpr hst.1
  have ht0 := restrict_eq_zero.mpr hst.2
  have ha0 := restrict_eq_zero.mpr (ha hν)
  have hb0 := restrict_eq_zero.mpr (hb hν)
  have hac : a.restrict S = a := by simpa only [ha0, add_zero] using
    (restrict_add_restrict_compl (μ := a) hS)
  have hbc : b.restrict S = b := by simpa only [hb0, add_zero] using
    (restrict_add_restrict_compl (μ := b) hS)
  have hsc : s.restrict Sᶜ = s := by simpa only [hs0, zero_add] using
    (restrict_add_restrict_compl (μ := s) hS)
  have htc : t.restrict Sᶜ = t := by simpa only [ht0, zero_add] using
    (restrict_add_restrict_compl (μ := t) hS)
  constructor
  · simpa only [restrict_add, ha0, hb0, hsc, htc, add_zero] using
      congrArg (fun ρ : Measure α ↦ ρ.restrict Sᶜ) he
  · simpa only [restrict_add, hs0, ht0, hac, hbc, zero_add] using
      congrArg (fun ρ : Measure α ↦ ρ.restrict S) he

/-- The two component measures are unique even when no a.e.-unique density exists. -/
theorem existsUnique_lebesgueDecomposition (μ ν : Measure α) [HaveLebesgueDecomposition μ ν] :
    ∃! p : Measure α × Measure α, p.1 ⟂ₘ ν ∧ p.2 ≪ ν ∧ μ = p.1 + p.2 := by
  obtain ⟨f, hf⟩ := exists_isRNDeriv μ ν
  obtain ⟨s, hs, he⟩ := hf.exists_singular
  have ha := withDensity_absolutelyContinuous ν f
  refine ⟨(s, ν.withDensity f), ⟨hs, ha, he⟩, ?_⟩
  rintro ⟨t, b⟩ ⟨ht, hb, he'⟩
  exact Prod.ext_iff.mpr (eq_of_singular_add_absolutelyContinuous ht hs hb ha (he'.symm.trans he))

/-- The component of `μ` singular to `ν` in their Lebesgue decomposition. -/
noncomputable def singularPart (μ ν : Measure α) [HaveLebesgueDecomposition μ ν] : Measure α :=
  (existsUnique_lebesgueDecomposition μ ν).exists.choose.1

/-- The component of `μ` absolutely continuous with respect to `ν` in their Lebesgue
decomposition. Its density need not be a.e. unique. -/
noncomputable def acPart (μ ν : Measure α) [HaveLebesgueDecomposition μ ν] : Measure α :=
  (existsUnique_lebesgueDecomposition μ ν).exists.choose.2

theorem haveLebesgueDecomposition_spec (μ ν : Measure α) [HaveLebesgueDecomposition μ ν] :
    μ.singularPart ν ⟂ₘ ν ∧ μ.acPart ν ≪ ν ∧ μ = μ.singularPart ν + μ.acPart ν :=
  (existsUnique_lebesgueDecomposition μ ν).exists.choose_spec

theorem mutuallySingular_singularPart (μ ν : Measure α) [HaveLebesgueDecomposition μ ν] :
    μ.singularPart ν ⟂ₘ ν :=
  (haveLebesgueDecomposition_spec μ ν).1

theorem absolutelyContinuous_acPart (μ ν : Measure α) [HaveLebesgueDecomposition μ ν] :
    μ.acPart ν ≪ ν :=
  (haveLebesgueDecomposition_spec μ ν).2.1

theorem singularPart_add_acPart (μ ν : Measure α) [HaveLebesgueDecomposition μ ν] :
    μ.singularPart ν + μ.acPart ν = μ :=
  (haveLebesgueDecomposition_spec μ ν).2.2.symm

theorem acPart_le (μ ν : Measure α) [HaveLebesgueDecomposition μ ν] :
    μ.acPart ν ≤ μ :=
  (Measure.le_add_left le_rfl).trans_eq (singularPart_add_acPart μ ν)

theorem singularPart_le (μ ν : Measure α) [HaveLebesgueDecomposition μ ν] :
    μ.singularPart ν ≤ μ :=
  (Measure.le_add_right le_rfl).trans_eq (singularPart_add_acPart μ ν)

theorem eq_singularPart_and_acPart [HaveLebesgueDecomposition μ ν] {s a : Measure α}
    (hs : s ⟂ₘ ν) (ha : a ≪ ν) (he : μ = s + a) :
    s = μ.singularPart ν ∧ a = μ.acPart ν :=
  eq_of_singular_add_absolutelyContinuous hs (mutuallySingular_singularPart μ ν) ha
    (absolutelyContinuous_acPart μ ν) (he.symm.trans (singularPart_add_acPart μ ν).symm)

theorem eq_singularPart [HaveLebesgueDecomposition μ ν] {s : Measure α}
    (_hf : Measurable f) (hs : s ⟂ₘ ν) (he : μ = s + ν.withDensity f) :
    s = μ.singularPart ν :=
  (eq_singularPart_and_acPart hs (withDensity_absolutelyContinuous ν f) he).1

theorem IsRNDeriv.withDensity_eq [HaveLebesgueDecomposition μ ν] (hf : μ.IsRNDeriv ν f) :
    ν.withDensity f = μ.acPart ν := by
  obtain ⟨s, hs, he⟩ := hf.exists_singular
  exact (eq_singularPart_and_acPart hs (withDensity_absolutelyContinuous ν f) he).2

theorem IsRNDeriv.of_withDensity_eq [HaveLebesgueDecomposition μ ν] (hf : Measurable f)
    (he : ν.withDensity f = μ.acPart ν) : μ.IsRNDeriv ν f :=
  ⟨hf, μ.singularPart ν, mutuallySingular_singularPart μ ν, by rw [he, singularPart_add_acPart]⟩

theorem IsRNDeriv.withDensity_eq_of_isRNDeriv (hf : μ.IsRNDeriv ν f) (hg : μ.IsRNDeriv ν g) :
    ν.withDensity f = ν.withDensity g := by
  have := hf.haveLebesgueDecomposition
  rw [hf.withDensity_eq, hg.withDensity_eq]

theorem MutuallySingular.haveLebesgueDecomposition (h : μ ⟂ₘ ν) : HaveLebesgueDecomposition μ ν :=
  ⟨⟨(μ, 0), measurable_zero, h, by simp⟩⟩

theorem IsRNDeriv.decomposition [HaveLebesgueDecomposition μ ν] (hf : μ.IsRNDeriv ν f) :
    μ = μ.singularPart ν + ν.withDensity f := by
  rw [hf.withDensity_eq, singularPart_add_acPart]

theorem haveLebesgueDecomposition_add (μ ν : Measure α) [HaveLebesgueDecomposition μ ν] :
    μ = μ.singularPart ν + μ.acPart ν := (singularPart_add_acPart μ ν).symm

lemma acPart_add_singularPart (μ ν : Measure α) [HaveLebesgueDecomposition μ ν] :
    μ.acPart ν + μ.singularPart ν = μ := by rw [add_comm, singularPart_add_acPart]

section HaveLebesgueDecomposition

instance instHaveLebesgueDecompositionZeroLeft : HaveLebesgueDecomposition 0 ν :=
  MutuallySingular.zero_left.haveLebesgueDecomposition

instance instHaveLebesgueDecompositionZeroRight : HaveLebesgueDecomposition μ 0 :=
  MutuallySingular.zero_right.haveLebesgueDecomposition

instance instHaveLebesgueDecompositionSelf : HaveLebesgueDecomposition μ μ where
  lebesgue_decomposition := ⟨⟨0, 1⟩, measurable_const, MutuallySingular.zero_left, by simp⟩

instance HaveLebesgueDecomposition.sum_left {ι : Type*} [Countable ι] (μ : ι → Measure α)
    [∀ i, HaveLebesgueDecomposition (μ i) ν] : HaveLebesgueDecomposition (.sum μ) ν := by
  choose f hf using fun i ↦ exists_isRNDeriv (μ i) ν
  have hfm (i : ι) : Measurable (f i) := (hf i).measurable
  refine ⟨⟨(.sum fun i ↦ (μ i).singularPart ν, ∑' i, f i),
    by dsimp only; fun_prop, by simp [mutuallySingular_singularPart], ?_⟩⟩
  dsimp only
  rw [withDensity_tsum hfm, Measure.sum_add_sum]
  exact congrArg Measure.sum (funext fun i ↦ (hf i).decomposition)

instance HaveLebesgueDecomposition.add_left {μ' : Measure α} [HaveLebesgueDecomposition μ ν]
    [HaveLebesgueDecomposition μ' ν] : HaveLebesgueDecomposition (μ + μ') ν := by
  have : ∀ b, HaveLebesgueDecomposition (cond b μ μ') ν := by simp [*]
  simpa using sum_left (cond · μ μ')

instance haveLebesgueDecompositionSMul' (μ ν : Measure α) [HaveLebesgueDecomposition μ ν]
    (r : ℝ≥0∞) : (r • μ).HaveLebesgueDecomposition ν where
  lebesgue_decomposition := by
    obtain ⟨f, hf⟩ := exists_isRNDeriv μ ν
    obtain ⟨s, hsing, hadd⟩ := hf.exists_singular
    refine ⟨⟨r • s, r • f⟩, hf.measurable.const_smul _, hsing.smul _, ?_⟩
    simp only
    rw [withDensity_smul _ hf.measurable, ← smul_add, ← hadd]

instance haveLebesgueDecompositionSMul (μ ν : Measure α) [HaveLebesgueDecomposition μ ν]
    (r : ℝ≥0) : (r • μ).HaveLebesgueDecomposition ν := by
  rw [ENNReal.smul_def]; infer_instance

instance haveLebesgueDecompositionSMulRight (μ ν : Measure α) [HaveLebesgueDecomposition μ ν]
    (r : ℝ≥0) :
    μ.HaveLebesgueDecomposition (r • ν) where
  lebesgue_decomposition := by
    obtain ⟨f, hf⟩ := exists_isRNDeriv μ ν
    obtain ⟨s, hsing, hadd⟩ := hf.exists_singular
    by_cases hr : r = 0
    · exact ⟨⟨μ, 0⟩, measurable_const, by simp [hr], by simp⟩
    refine ⟨⟨s, r⁻¹ • f⟩, hf.measurable.const_smul _,
      hsing.mono_ac AbsolutelyContinuous.rfl smul_absolutelyContinuous, ?_⟩
    have : r⁻¹ • f = ((r⁻¹ : ℝ≥0) : ℝ≥0∞) • f := by simp [ENNReal.smul_def]
    rw [this, withDensity_smul _ hf.measurable, ENNReal.smul_def r, withDensity_smul_measure,
      ← smul_assoc, smul_eq_mul, ENNReal.coe_inv, ENNReal.inv_mul_cancel, one_smul]
    · exact hadd
    · simp [hr]
    · exact ENNReal.coe_ne_top

theorem haveLebesgueDecomposition_withDensity (μ : Measure α) {f : α → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).HaveLebesgueDecomposition μ := ⟨⟨⟨0, f⟩, hf, .zero_left, (zero_add _).symm⟩⟩

instance instHaveLebesgueDecompositionAcPart [HaveLebesgueDecomposition μ ν] :
    HaveLebesgueDecomposition (μ.acPart ν) ν := by
  obtain ⟨f, hf⟩ := exists_isRNDeriv μ ν
  rw [← hf.withDensity_eq]
  exact haveLebesgueDecomposition_withDensity ν hf.measurable

instance instHaveLebesgueDecompositionSingularPart [HaveLebesgueDecomposition μ ν] :
    HaveLebesgueDecomposition (μ.singularPart ν) ν :=
  (mutuallySingular_singularPart μ ν).haveLebesgueDecomposition

theorem HaveLebesgueDecomposition.restrict_left (ν : Measure α)
    [HaveLebesgueDecomposition μ ν] {s : Set α} (hs : MeasurableSet s) :
    HaveLebesgueDecomposition (μ.restrict s) ν := by
  obtain ⟨f, hf⟩ := exists_isRNDeriv μ ν
  obtain ⟨ξ, hξ, he⟩ := hf.exists_singular
  refine ⟨⟨(ξ.restrict s, s.indicator f), hf.measurable.indicator hs, hξ.restrict s, ?_⟩⟩
  dsimp only
  rw [withDensity_indicator hs, ← restrict_withDensity hs, ← Measure.restrict_add, ← he]

end HaveLebesgueDecomposition

lemma _root_.AEMeasurable.singularPart {β : Type*} {_ : SigmaAlgebra β} {f : α → β}
    (hf : AEMeasurable f μ) (ν : Measure α) [HaveLebesgueDecomposition μ ν] :
    AEMeasurable f (μ.singularPart ν) :=
  AEMeasurable.mono_measure hf (Measure.singularPart_le _ _)

lemma _root_.AEMeasurable.acPart {β : Type*} {_ : SigmaAlgebra β} {f : α → β}
    (hf : AEMeasurable f μ) (ν : Measure α) [HaveLebesgueDecomposition μ ν] :
    AEMeasurable f (μ.acPart ν) :=
  AEMeasurable.mono_measure hf (Measure.acPart_le _ _)

protected lemma MutuallySingular.singularPart (h : μ ⟂ₘ ν) (ν' : Measure α)
    [HaveLebesgueDecomposition μ ν'] :
    μ.singularPart ν' ⟂ₘ ν :=
  h.mono (singularPart_le μ ν') le_rfl

lemma absolutelyContinuous_acPart_of_ac [HaveLebesgueDecomposition ν μ] (hμν : μ ≪ ν) :
    μ ≪ ν.acPart μ := by
  rw [haveLebesgueDecomposition_add ν μ] at hμν
  refine AbsolutelyContinuous.mk (fun s _ hνs ↦ ?_)
  obtain ⟨t, _, ht1, ht2⟩ := mutuallySingular_singularPart ν μ
  rw [← inter_union_compl s, ← nonpos_iff_eq_zero]
  refine (measure_union_le (s ∩ t) (s ∩ tᶜ)).trans ?_
  simp only [nonpos_iff_eq_zero, add_eq_zero]
  constructor
  · refine hμν ?_
    simp only [coe_add, Pi.add_apply, add_eq_zero]
    constructor
    · exact measure_mono_null Set.inter_subset_right ht1
    · exact measure_mono_null Set.inter_subset_left hνs
  · exact measure_mono_null Set.inter_subset_right ht2

lemma AbsolutelyContinuous.acPart {ξ : Measure α} [μ.HaveLebesgueDecomposition ν]
    (hξμ : ξ ≪ μ) (hξν : ξ ≪ ν) :
    ξ ≪ μ.acPart ν := by
  conv_rhs at hξμ => rw [μ.haveLebesgueDecomposition_add ν, add_comm]
  refine absolutelyContinuous_of_add_of_mutuallySingular hξμ ?_
  exact MutuallySingular.mono_ac (mutuallySingular_singularPart μ ν).symm hξν .rfl

lemma absolutelyContinuous_acPart_swap [μ.HaveLebesgueDecomposition ν]
    [ν.HaveLebesgueDecomposition μ] : μ.acPart ν ≪ ν.acPart μ :=
  (absolutelyContinuous_acPart μ ν).acPart (absolutelyContinuous_of_le (acPart_le _ _))

lemma singularPart_eq_zero_of_ac [HaveLebesgueDecomposition μ ν] (h : μ ≪ ν) :
    μ.singularPart ν = 0 := by
  rw [← MutuallySingular.self_iff]
  exact MutuallySingular.mono_ac (mutuallySingular_singularPart _ _)
    AbsolutelyContinuous.rfl ((absolutelyContinuous_of_le (singularPart_le _ _)).trans h)

@[simp]
theorem singularPart_zero (ν : Measure α) : (0 : Measure α).singularPart ν = 0 :=
  singularPart_eq_zero_of_ac (AbsolutelyContinuous.zero _)

@[simp]
lemma singularPart_zero_right (μ : Measure α) : μ.singularPart 0 = μ := by
  exact (eq_singularPart_and_acPart MutuallySingular.zero_right
    (AbsolutelyContinuous.zero _) (add_zero μ).symm).1.symm

lemma singularPart_eq_zero (μ ν : Measure α) [μ.HaveLebesgueDecomposition ν] :
    μ.singularPart ν = 0 ↔ μ ≪ ν := by
  have h_dec := haveLebesgueDecomposition_add μ ν
  refine ⟨fun h ↦ ?_, singularPart_eq_zero_of_ac⟩
  rw [h, zero_add] at h_dec
  rw [h_dec]
  exact absolutelyContinuous_acPart μ ν

@[simp]
lemma acPart_eq_zero (μ ν : Measure α) [μ.HaveLebesgueDecomposition ν] :
    μ.acPart ν = 0 ↔ μ ⟂ₘ ν := by
  have h_dec := haveLebesgueDecomposition_add μ ν
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, add_zero] at h_dec
    rw [h_dec]
    exact mutuallySingular_singularPart μ ν
  · rw [← MutuallySingular.self_iff]
    rw [h_dec, MutuallySingular.add_left_iff] at h
    refine MutuallySingular.mono_ac h.2 AbsolutelyContinuous.rfl ?_
    exact absolutelyContinuous_acPart μ ν

lemma acPart_eq_self [HaveLebesgueDecomposition μ ν] : μ.acPart ν = μ ↔ μ ≪ ν := by
  constructor
  · intro h
    rw [← h]
    exact absolutelyContinuous_acPart _ _
  · intro h
    simpa only [singularPart_eq_zero_of_ac h, zero_add] using singularPart_add_acPart μ ν

lemma IsRNDeriv.ae_eq_zero_iff (hf : μ.IsRNDeriv ν f) : f =ᵐ[ν] 0 ↔ μ ⟂ₘ ν := by
  have := hf.haveLebesgueDecomposition
  rw [← withDensity_eq_zero_iff hf.measurable.aemeasurable, hf.withDensity_eq, acPart_eq_zero]

lemma IsRNDeriv.zero (ν : Measure α) : (0 : Measure α).IsRNDeriv ν 0 :=
  ⟨measurable_zero, 0, .zero_left, by simp⟩

lemma MutuallySingular.rnDeriv_ae_eq_zero (hμν : μ ⟂ₘ ν) (hf : μ.IsRNDeriv ν f) :
    f =ᵐ[ν] 0 := hf.ae_eq_zero_iff.2 hμν

@[simp]
theorem singularPart_withDensity (ν : Measure α) (f : α → ℝ≥0∞)
    [HaveLebesgueDecomposition (ν.withDensity f) ν] :
    (ν.withDensity f).singularPart ν = 0 :=
  singularPart_eq_zero_of_ac (withDensity_absolutelyContinuous _ _)

lemma IsRNDeriv.singularPart (μ ν : Measure α) [HaveLebesgueDecomposition μ ν] :
    (μ.singularPart ν).IsRNDeriv ν 0 :=
  ⟨measurable_zero, _, mutuallySingular_singularPart μ ν, by simp⟩

@[simp]
lemma singularPart_self (μ : Measure α) : μ.singularPart μ = 0 :=
  singularPart_eq_zero_of_ac Measure.AbsolutelyContinuous.rfl

lemma IsRNDeriv.self (μ : Measure α) : μ.IsRNDeriv μ 1 :=
  ⟨measurable_const, 0, .zero_left, by simp⟩

lemma IsRNDeriv.ae_eq_one_of_self [Semifinite μ] (hf : μ.IsRNDeriv μ f) : f =ᵐ[μ] 1 := by
  refine ae_eq_of_forall_setLIntegral_eq_of_semifinite hf.measurable measurable_one
    fun s hs _ ↦ ?_
  rw [← withDensity_apply _ hs, ← withDensity_apply _ hs,
    hf.withDensity_eq_of_isRNDeriv (IsRNDeriv.self μ)]

lemma singularPart_eq_self [HaveLebesgueDecomposition μ ν] :
    μ.singularPart ν = μ ↔ μ ⟂ₘ ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h]
    exact mutuallySingular_singularPart _ _
  · conv_rhs => rw [← singularPart_add_acPart μ ν]
    rw [(acPart_eq_zero _ _).mpr h, add_zero]

@[simp]
lemma singularPart_singularPart (μ ν : Measure α) [HaveLebesgueDecomposition μ ν] :
    (μ.singularPart ν).singularPart ν = μ.singularPart ν :=
  singularPart_eq_self.2 (mutuallySingular_singularPart _ _)

section Finiteness

variable [HaveLebesgueDecomposition μ ν]

instance singularPart.instIsFiniteMeasure [IsFiniteMeasure μ] :
    IsFiniteMeasure (μ.singularPart ν) :=
  isFiniteMeasure_of_le μ <| singularPart_le μ ν

instance singularPart.instSigmaFinite [SigmaFinite μ] : SigmaFinite (μ.singularPart ν) :=
  sigmaFinite_of_le μ <| singularPart_le μ ν

instance singularPart.instIsLocallyFiniteMeasure [TopologicalSpace α] [IsLocallyFiniteMeasure μ] :
    IsLocallyFiniteMeasure (μ.singularPart ν) :=
  isLocallyFiniteMeasure_of_le <| singularPart_le μ ν

instance acPart.instIsFiniteMeasure [IsFiniteMeasure μ] :
    IsFiniteMeasure (μ.acPart ν) :=
  isFiniteMeasure_of_le μ <| acPart_le μ ν

instance acPart.instSigmaFinite [SigmaFinite μ] :
    SigmaFinite (μ.acPart ν) :=
  sigmaFinite_of_le μ <| acPart_le μ ν

instance acPart.instIsLocallyFiniteMeasure [TopologicalSpace α] [IsLocallyFiniteMeasure μ] :
    IsLocallyFiniteMeasure (μ.acPart ν) :=
  isLocallyFiniteMeasure_of_le <| acPart_le μ ν

end Finiteness

theorem singularPart_smul (μ ν : Measure α) [HaveLebesgueDecomposition μ ν] (r : ℝ≥0) :
    (r • μ).singularPart ν = r • μ.singularPart ν := by
  refine (eq_singularPart_and_acPart ((mutuallySingular_singularPart μ ν).smul r)
    ((absolutelyContinuous_acPart μ ν).smul_left r) ?_).1.symm
  change r • μ = r • μ.singularPart ν + r • μ.acPart ν
  rw [← smul_add, singularPart_add_acPart]

theorem acPart_smul (μ ν : Measure α) [HaveLebesgueDecomposition μ ν] (r : ℝ≥0) :
    (r • μ).acPart ν = r • μ.acPart ν := by
  refine (eq_singularPart_and_acPart ((mutuallySingular_singularPart μ ν).smul r)
    ((absolutelyContinuous_acPart μ ν).smul_left r) ?_).2.symm
  change r • μ = r • μ.singularPart ν + r • μ.acPart ν
  rw [← smul_add, singularPart_add_acPart]

theorem singularPart_smul_right (μ ν : Measure α) [HaveLebesgueDecomposition μ ν]
    (r : ℝ≥0) (hr : r ≠ 0) : μ.singularPart (r • ν) = μ.singularPart ν := by
  refine (eq_singularPart_and_acPart
    ((mutuallySingular_singularPart μ ν).mono_ac .rfl ?_)
    (a := μ.acPart ν) ?_ (haveLebesgueDecomposition_add μ ν)).1.symm
  · rw [ENNReal.smul_def]
    exact smul_absolutelyContinuous
  · rw [ENNReal.smul_def]
    exact (absolutelyContinuous_acPart μ ν).smul_right (by simp [hr])

theorem singularPart_add (μ₁ μ₂ ν : Measure α) [HaveLebesgueDecomposition μ₁ ν]
    [HaveLebesgueDecomposition μ₂ ν] :
    (μ₁ + μ₂).singularPart ν = μ₁.singularPart ν + μ₂.singularPart ν := by
  refine (eq_singularPart_and_acPart
    ((mutuallySingular_singularPart μ₁ ν).add_left (mutuallySingular_singularPart μ₂ ν))
    ((absolutelyContinuous_acPart μ₁ ν).add_left (absolutelyContinuous_acPart μ₂ ν)) ?_).1.symm
  rw [add_add_add_comm, singularPart_add_acPart, singularPart_add_acPart]

theorem acPart_add (μ₁ μ₂ ν : Measure α) [HaveLebesgueDecomposition μ₁ ν]
    [HaveLebesgueDecomposition μ₂ ν] :
    (μ₁ + μ₂).acPart ν = μ₁.acPart ν + μ₂.acPart ν := by
  refine (eq_singularPart_and_acPart
    ((mutuallySingular_singularPart μ₁ ν).add_left (mutuallySingular_singularPart μ₂ ν))
    ((absolutelyContinuous_acPart μ₁ ν).add_left (absolutelyContinuous_acPart μ₂ ν)) ?_).2.symm
  rw [add_add_add_comm, singularPart_add_acPart, singularPart_add_acPart]

lemma singularPart_restrict (μ ν : Measure α) [HaveLebesgueDecomposition μ ν]
    {s : Set α} (hs : MeasurableSet s) :
    haveI := HaveLebesgueDecomposition.restrict_left (μ := μ) ν hs
    (μ.restrict s).singularPart ν = (μ.singularPart ν).restrict s := by
  have := HaveLebesgueDecomposition.restrict_left (μ := μ) ν hs
  refine (eq_singularPart_and_acPart ((mutuallySingular_singularPart μ ν).restrict s)
    (a := (μ.acPart ν).restrict s) ?_ ?_).1.symm
  · exact (absolutelyContinuous_of_le restrict_le_self).trans (absolutelyContinuous_acPart μ ν)
  · rw [← restrict_add, singularPart_add_acPart]

lemma acPart_restrict (μ ν : Measure α) [HaveLebesgueDecomposition μ ν]
    {s : Set α} (hs : MeasurableSet s) :
    haveI := HaveLebesgueDecomposition.restrict_left (μ := μ) ν hs
    (μ.restrict s).acPart ν = (μ.acPart ν).restrict s := by
  have := HaveLebesgueDecomposition.restrict_left (μ := μ) ν hs
  refine (eq_singularPart_and_acPart ((mutuallySingular_singularPart μ ν).restrict s)
    (a := (μ.acPart ν).restrict s) ?_ ?_).2.symm
  · exact (absolutelyContinuous_of_le restrict_le_self).trans (absolutelyContinuous_acPart μ ν)
  · rw [← restrict_add, singularPart_add_acPart]

/-- If a set `s` separates the absolutely continuous part of `μ` with respect to `ν`
from the singular part, then the singular part equals the restriction of `μ` to `s`. -/
theorem singularPart_eq_restrict' {s : Set α} [μ.HaveLebesgueDecomposition ν]
    (hμs : μ.singularPart ν sᶜ = 0) (hνs : μ.acPart ν s = 0) :
    μ.singularPart ν = μ.restrict s := by
  conv_rhs => rw [← singularPart_add_acPart μ ν]
  rwa [restrict_add, restrict_eq_self_of_ae_mem, restrict_eq_zero.2 hνs, add_zero]

/-- If a set `s` separates `ν` from the singular part of `μ` with respect to `ν`,
then the singular part equals the restriction of `μ` to `s`. -/
theorem singularPart_eq_restrict {s : Set α} [μ.HaveLebesgueDecomposition ν]
    (hμs : μ.singularPart ν sᶜ = 0) (hνs : ν s = 0) :
    μ.singularPart ν = μ.restrict s :=
  singularPart_eq_restrict' hμs <| absolutelyContinuous_acPart μ ν hνs

lemma measure_sub_singularPart (μ ν : Measure α) [HaveLebesgueDecomposition μ ν]
    [IsFiniteMeasure μ] :
    μ - μ.singularPart ν = μ.acPart ν := by
  nth_rw 1 [← acPart_add_singularPart μ ν]
  exact Measure.add_sub_cancel

lemma measure_sub_acPart (μ ν : Measure α) [HaveLebesgueDecomposition μ ν] [IsFiniteMeasure μ] :
    μ - μ.acPart ν = μ.singularPart ν := by
  nth_rw 1 [← singularPart_add_acPart μ ν]
  exact Measure.add_sub_cancel

/-- If two finite measures `μ` and `ν` are not mutually singular, there exists some `ε > 0` and
a measurable set `E`, such that `ν(E) > 0` and `E` is positive with respect to `μ - εν`.

This lemma is useful for the Lebesgue decomposition theorem. -/
theorem exists_positive_of_not_mutuallySingular (μ ν : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : ¬ μ ⟂ₘ ν) :
    ∃ ε : ℝ≥0, 0 < ε ∧
      ∃ E : Set α, MeasurableSet E ∧ 0 < ν E
        ∧ ∀ A, MeasurableSet A → ε * ν (A ∩ E) ≤ μ (A ∩ E) := by
  -- for all `n : ℕ`, obtain the Hahn decomposition for `μ - (1 / n) ν`
  have h_decomp (n : ℕ) : ∃ s : Set α, MeasurableSet s
        ∧ (∀ t, MeasurableSet t → ((1 / (n + 1 : ℝ≥0)) • ν) (t ∩ s) ≤ μ (t ∩ s))
        ∧ (∀ t, MeasurableSet t → μ (t ∩ sᶜ) ≤ ((1 / (n + 1 : ℝ≥0)) • ν) (t ∩ sᶜ)) := by
    obtain ⟨s, hs, hs_le, hs_ge⟩ := hahn_decomposition μ ((1 / (n + 1 : ℝ≥0)) • ν)
    refine ⟨s, hs, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · exact hs_le (t ∩ s) (ht.inter hs) inter_subset_right
    · exact hs_ge (t ∩ sᶜ) (ht.inter hs.compl) inter_subset_right
  choose f hf₁ hf₂ hf₃ using h_decomp
  -- set `A` to be the intersection of all the negative parts of obtained Hahn decompositions
  -- and we show that `μ A = 0`
  let A := ⋂ n, (f n)ᶜ
  have hAmeas : MeasurableSet A := MeasurableSet.iInter fun n ↦ (hf₁ n).compl
  have hA₂ (n : ℕ) (t : Set α) (ht : MeasurableSet t) :
      μ (t ∩ A) ≤ ((1 / (n + 1 : ℝ≥0)) • ν) (t ∩ A) := by
    specialize hf₃ n (t ∩ A) (ht.inter hAmeas)
    have : A ∩ (f n)ᶜ = A := inter_eq_left.mpr (iInter_subset _ n)
    rwa [inter_assoc, this] at hf₃
  have hA₃ (n : ℕ) : μ A ≤ (1 / (n + 1 : ℝ≥0)) * ν A := by simpa using hA₂ n univ .univ
  have hμ : μ A = 0 := by
    lift μ A to ℝ≥0 using measure_ne_top _ _ with μA
    lift ν A to ℝ≥0 using measure_ne_top _ _ with νA
    rw [ENNReal.coe_eq_zero]
    by_cases! hb : 0 < νA
    · suffices ∀ b, 0 < b → μA ≤ b by
        by_contra h
        have h' := this (μA / 2) (half_pos (zero_lt_iff.2 h))
        rw [← @Classical.not_not (μA ≤ μA / 2)] at h'
        exact h' (not_le.2 (NNReal.half_lt_self h))
      intro c hc
      have : ∃ n : ℕ, 1 / (n + 1 : ℝ) < c * (νA : ℝ)⁻¹ := by
        refine exists_nat_one_div_lt ?_
        positivity
      rcases this with ⟨n, hn⟩
      have h' : 1 / (n + 1 : ℝ≥0) * νA < c := by
        have hn' := mul_lt_mul_of_pos_right hn (show (0 : ℝ) < νA from hb)
        simp only [mul_assoc, inv_mul_cancel₀, mul_one] at hn'
        apply NNReal.coe_lt_coe.mp
        simpa only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add,
          NNReal.coe_natCast] using hn'
      refine le_trans ?_ h'.le
      rw [← ENNReal.coe_le_coe, ENNReal.coe_mul]
      exact hA₃ n
    · rw [le_zero_iff] at hb
      simpa [hb] using hA₃ 0
  -- since `μ` and `ν` are not mutually singular, `μ A = 0` implies `ν Aᶜ > 0`
  rw [MutuallySingular] at h; push Not at h
  have := h _ hAmeas hμ
  simp_rw [A, compl_iInter, compl_compl] at this
  -- as `Aᶜ = ⋃ n, f n`, `ν Aᶜ > 0` implies there exists some `n` such that `ν (f n) > 0`
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null this
  -- thus, choosing `f n` as the set `E` suffices
  exact ⟨1 / (n + 1 : ℝ≥0), by simp, f n, hf₁ n, hn, hf₂ n⟩

namespace LebesgueDecomposition

/-- Given two measures `μ` and `ν`, `measurableLE μ ν` is the set of measurable
functions `f`, such that, for all measurable sets `A`, `∫⁻ x in A, f x ∂μ ≤ ν A`.

This is useful for the Lebesgue decomposition theorem. -/
def measurableLE (μ ν : Measure α) : Set (α → ℝ≥0∞) :=
  {f | Measurable f ∧ ∀ (A : Set α), MeasurableSet A → (∫⁻ x in A, f x ∂μ) ≤ ν A}

theorem zero_mem_measurableLE : (0 : α → ℝ≥0∞) ∈ measurableLE μ ν :=
  ⟨measurable_zero, fun A _ ↦ by simp⟩

theorem sup_mem_measurableLE {f g : α → ℝ≥0∞} (hf : f ∈ measurableLE μ ν)
    (hg : g ∈ measurableLE μ ν) : (fun a ↦ f a ⊔ g a) ∈ measurableLE μ ν := by
  refine ⟨Measurable.max hf.1 hg.1, fun A hA ↦ ?_⟩
  have h₁ := hA.inter (measurableSet_le hf.1 hg.1)
  have h₂ := hA.inter (measurableSet_lt hg.1 hf.1)
  rw [setLIntegral_max hf.1 hg.1]
  refine (add_le_add (hg.2 _ h₁) (hf.2 _ h₂)).trans_eq ?_
  simp only [← not_le, ← compl_ofPred, ← sdiff_eq]
  exact measure_inter_add_sdiff _ (measurableSet_le hf.1 hg.1)

theorem iSup_succ_eq_sup {α} (f : ℕ → α → ℝ≥0∞) (m : ℕ) (a : α) :
    ⨆ (k : ℕ) (_ : k ≤ m + 1), f k a = f m.succ a ⊔ ⨆ (k : ℕ) (_ : k ≤ m), f k a := by
  set c := ⨆ (k : ℕ) (_ : k ≤ m + 1), f k a with hc
  set d := f m.succ a ⊔ ⨆ (k : ℕ) (_ : k ≤ m), f k a with hd
  rw [le_antisymm_iff, hc, hd]
  constructor
  · refine iSup₂_le fun n hn ↦ ?_
    rcases Nat.of_le_succ hn with (h | h)
    · exact le_sup_of_le_right (le_iSup₂ (f := fun k (_ : k ≤ m) ↦ f k a) n h)
    · exact h ▸ le_sup_left
  · refine sup_le ?_ (biSup_mono fun n hn ↦ hn.trans m.le_succ)
    grw [← le_iSup₂ _ ?_]
    rfl

theorem iSup_mem_measurableLE (f : ℕ → α → ℝ≥0∞) (hf : ∀ n, f n ∈ measurableLE μ ν) (n : ℕ) :
    (fun x ↦ ⨆ (k) (_ : k ≤ n), f k x) ∈ measurableLE μ ν := by
  induction n with
  | zero =>
    constructor
    · simp [(hf 0).1]
    · intro A hA; simp [(hf 0).2 A hA]
  | succ m hm =>
    have :
      (fun a : α ↦ ⨆ (k : ℕ) (_ : k ≤ m + 1), f k a) = fun a ↦
        f m.succ a ⊔ ⨆ (k : ℕ) (_ : k ≤ m), f k a :=
      funext fun _ ↦ iSup_succ_eq_sup _ _ _
    refine ⟨.iSup fun n ↦ Measurable.iSup_Prop _ (hf n).1, fun A hA ↦ ?_⟩
    rw [this]; exact (sup_mem_measurableLE (hf m.succ) hm).2 A hA

theorem iSup_mem_measurableLE' (f : ℕ → α → ℝ≥0∞) (hf : ∀ n, f n ∈ measurableLE μ ν) (n : ℕ) :
    (⨆ (k) (_ : k ≤ n), f k) ∈ measurableLE μ ν := by
  convert! iSup_mem_measurableLE f hf n
  simp

section SuprLemmas

--TODO: these statements should be moved elsewhere

theorem iSup_monotone {α : Type*} (f : ℕ → α → ℝ≥0∞) :
    Monotone fun n x ↦ ⨆ (k) (_ : k ≤ n), f k x :=
  fun _ _ hnm _ ↦ biSup_mono fun _ ↦ ge_trans hnm

theorem iSup_monotone' {α : Type*} (f : ℕ → α → ℝ≥0∞) (x : α) :
    Monotone fun n ↦ ⨆ (k) (_ : k ≤ n), f k x := fun _ _ hnm ↦ iSup_monotone f hnm x

theorem iSup_le_le {α : Type*} (f : ℕ → α → ℝ≥0∞) (n k : ℕ) (hk : k ≤ n) :
    f k ≤ fun x ↦ ⨆ (k) (_ : k ≤ n), f k x :=
  fun x ↦ le_iSup₂ (f := fun k (_ : k ≤ n) ↦ f k x) k hk

end SuprLemmas

/-- `measurableLEEval μ ν` is the set of `∫⁻ x, f x ∂μ` for all `f ∈ measurableLE μ ν`. -/
-- Note: `Set` has no computational content, but Lean still attempts to compile it.
-- See https://github.com/leanprover/lean4/issues/14084.
noncomputable def measurableLEEval (μ ν : Measure α) : Set ℝ≥0∞ :=
  (fun f : α → ℝ≥0∞ ↦ ∫⁻ x, f x ∂μ) '' measurableLE μ ν

end LebesgueDecomposition

open LebesgueDecomposition

/-- Any pair of finite measures `μ` and `ν`, `HaveLebesgueDecomposition`. That is to say,
there exist a measure `ξ` and a measurable function `f`, such that `ξ` is mutually singular
with respect to `ν` and `μ = ξ + ν.withDensity f`.

This is not an instance since this is also shown for the more general σ-finite measures with
`MeasureTheory.Measure.haveLebesgueDecomposition_of_sigmaFinite`. -/
theorem haveLebesgueDecomposition_of_finiteMeasure [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    HaveLebesgueDecomposition μ ν where
  lebesgue_decomposition := by
    have h := @exists_seq_tendsto_sSup _ _ _ _ _ (measurableLEEval ν μ)
      ⟨0, 0, zero_mem_measurableLE, by simp⟩ (OrderTop.bddAbove _)
    choose g _ hg₂ f hf₁ hf₂ using h
    -- we set `ξ` to be the supremum of an increasing sequence of functions obtained from above
    set ξ := ⨆ (n) (k) (_ : k ≤ n), f k with hξ
    -- we see that `ξ` has the largest integral among all functions in `measurableLE`
    have hξ₁ : sSup (measurableLEEval ν μ) = ∫⁻ a, ξ a ∂ν := by
      have := @lintegral_tendsto_of_tendsto_of_monotone _ _ ν (fun n ↦ ⨆ (k) (_ : k ≤ n), f k)
          (⨆ (n) (k) (_ : k ≤ n), f k) ?_ ?_ ?_
      · refine tendsto_nhds_unique ?_ this
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le hg₂ tendsto_const_nhds (fun n ↦ ?_)
          fun n ↦ ?_
        · rw [← hf₂ n]
          apply lintegral_mono
          convert! iSup_le_le f n n le_rfl
          simp only [iSup_apply]
        · exact le_sSup ⟨⨆ (k : ℕ) (_ : k ≤ n), f k, iSup_mem_measurableLE' _ hf₁ _, rfl⟩
      · intro n
        refine Measurable.aemeasurable ?_
        convert! (iSup_mem_measurableLE _ hf₁ n).1
        simp
      · refine Filter.Eventually.of_forall fun a ↦ ?_
        simp [iSup_monotone' f _]
      · refine Filter.Eventually.of_forall fun a ↦ ?_
        simp [tendsto_atTop_iSup (iSup_monotone' f a)]
    have hξm : Measurable ξ := by
      convert! Measurable.iSup fun n ↦ (iSup_mem_measurableLE _ hf₁ n).1
      simp [hξ]
    -- we see that `ξ` has the largest integral among all functions in `measurableLE`
    have hξle A (hA : MeasurableSet A) : ∫⁻ a in A, ξ a ∂ν ≤ μ A := by
        rw [hξ]
        simp_rw [iSup_apply]
        rw [lintegral_iSup (fun n ↦ (iSup_mem_measurableLE _ hf₁ n).1) (iSup_monotone _)]
        exact iSup_le fun n ↦ (iSup_mem_measurableLE _ hf₁ n).2 A hA
    have hle : ν.withDensity ξ ≤ μ := by
      refine le_intro fun B hB _ ↦ ?_
      rw [withDensity_apply _ hB]
      exact hξle B hB
    have : IsFiniteMeasure (ν.withDensity ξ) := isFiniteMeasure_of_le _ hle
    -- `ξ` is the `f` in the theorem statement and we set `μ₁` to be `μ - ν.withDensity ξ`
    -- since we need `μ₁ + ν.withDensity ξ = μ`
    set μ₁ := μ - ν.withDensity ξ with hμ₁
    refine ⟨⟨μ₁, ξ⟩, hξm, ?_, ?_⟩
    · by_contra h
      -- if they are not mutually singular, then from `exists_positive_of_not_mutuallySingular`,
      -- there exists some `ε > 0` and a measurable set `E`, such that `μ(E) > 0` and `E` is
      -- positive with respect to `ν - εμ`
      obtain ⟨ε, hε₁, E, hE₁, hE₂, hE₃⟩ := exists_positive_of_not_mutuallySingular μ₁ ν h
      simp_rw [hμ₁] at hE₃
      -- since `E` is positive, we have `∫⁻ a in A ∩ E, ε + ξ a ∂ν ≤ μ (A ∩ E)` for all `A`
      have hε₂ (A : Set α) (hA : MeasurableSet A) : ∫⁻ a in A ∩ E, ε + ξ a ∂ν ≤ μ (A ∩ E) := by
        specialize hE₃ A hA
        rw [lintegral_add_left measurable_const, lintegral_const, restrict_apply_univ]
        rw [Measure.sub_apply (hA.inter hE₁) hle, withDensity_apply _ (hA.inter hE₁)] at hE₃
        refine ENNReal.add_le_of_le_monus_right_of_le (hξle _ (hA.inter hE₁)) hE₃
      -- from this, we can show `ξ + ε * E.indicator` is a function in `measurableLE` with
      -- integral greater than `ξ`
      have hξε : (ξ + E.indicator fun _ ↦ (ε : ℝ≥0∞)) ∈ measurableLE ν μ := by
        refine ⟨hξm.add (measurable_const.indicator hE₁), fun A hA ↦ ?_⟩
        have : ∫⁻ a in A, (ξ + E.indicator fun _ ↦ (ε : ℝ≥0∞)) a ∂ν =
            ∫⁻ a in A ∩ E, ε + ξ a ∂ν + ∫⁻ a in A \ E, ξ a ∂ν := by
          simp only [lintegral_add_left measurable_const, lintegral_add_left hξm,
            setLIntegral_const, add_assoc, lintegral_inter_add_sdiff _ _ hE₁, Pi.add_apply,
            lintegral_indicator hE₁, restrict_apply hE₁]
          rw [inter_comm, add_comm]
        rw [this, ← measure_inter_add_sdiff A hE₁]
        exact add_le_add (hε₂ A hA) (hξle (A \ E) (hA.diff hE₁))
      have : (∫⁻ a, ξ a + E.indicator (fun _ ↦ (ε : ℝ≥0∞)) a ∂ν) ≤ sSup (measurableLEEval ν μ) :=
        le_sSup ⟨ξ + E.indicator fun _ ↦ (ε : ℝ≥0∞), hξε, rfl⟩
      -- but this contradicts the maximality of `∫⁻ x, ξ x ∂ν`
      refine not_lt.2 this ?_
      rw [hξ₁, lintegral_add_left hξm, lintegral_indicator hE₁, setLIntegral_const]
      refine ENNReal.lt_add_right ?_ (ENNReal.mul_pos_iff.2 ⟨ENNReal.coe_pos.2 hε₁, hE₂⟩).ne'
      have := measure_ne_top (ν.withDensity ξ) univ
      rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
    -- since `ν.withDensity ξ ≤ μ`, it is clear that `μ = μ₁ + ν.withDensity ξ`
    · rw [hμ₁]
      ext1 A hA
      rw [Measure.coe_add, Pi.add_apply, Measure.sub_apply hA hle,
        ENNReal.monus_add_cancel_of_le (hle A)]

/-- If any finite measure has a Lebesgue decomposition with respect to `ν`,
then the same is true for any s-finite measure. -/
theorem HaveLebesgueDecomposition.sfinite_of_isFiniteMeasure [SFinite μ]
    (_h : ∀ (μ : Measure α) [IsFiniteMeasure μ], HaveLebesgueDecomposition μ ν) :
    HaveLebesgueDecomposition μ ν :=
  sum_sfiniteSeq μ ▸ sum_left _

attribute [local instance] haveLebesgueDecomposition_of_finiteMeasure

-- see Note [lower instance priority]
variable (μ ν) in
/-- **The Lebesgue decomposition theorem**:
Any s-finite measure `μ` has Lebesgue decomposition with respect to any σ-finite measure `ν`.
That is to say, there exist a measure `ξ` and a measurable function `f`,
such that `ξ` is mutually singular with respect to `ν` and `μ = ξ + ν.withDensity f` -/
nonrec instance (priority := 100) haveLebesgueDecomposition_of_sigmaFinite
    [SFinite μ] [SigmaFinite ν] : HaveLebesgueDecomposition μ ν := by
  wlog hμ : IsFiniteMeasure μ generalizing μ
  · exact .sfinite_of_isFiniteMeasure fun μ _ ↦ this μ ‹_›
  -- Take a disjoint cover that consists of sets of finite measure `ν`.
  set s : ℕ → Set α := disjointed (spanningSets ν)
  have hsm : ∀ n, MeasurableSet (s n) := .disjointed <| measurableSet_spanningSets _
  have hs : ∀ n, Fact (ν (s n) < ⊤) := fun n ↦
    ⟨lt_of_le_of_lt (measure_mono <| disjointed_le ..) (measure_spanningSets_lt_top ν n)⟩
  -- Note that the restrictions of `μ` and `ν` to `s n` are finite measures.
  -- Therefore, as we proved above, these restrictions have a Lebesgue decomposition.
  -- Let `ξ n` and `f n` be the singular part and the Radon-Nikodym derivative
  -- of these restrictions.
  set ξ : ℕ → Measure α := fun n : ℕ ↦ singularPart (.restrict μ (s n)) (.restrict ν (s n))
  choose g hg using fun n ↦ exists_isRNDeriv (μ.restrict (s n)) (ν.restrict (s n))
  let f : ℕ → α → ℝ≥0∞ := fun n ↦ (s n).indicator (g n)
  have hfm (n : ℕ) : Measurable (f n) := (hg n).measurable.indicator (hsm n)
  -- Each `ξ n` is supported on `s n` and is mutually singular with the restriction of `ν` to `s n`.
  -- Therefore, `ξ n` is mutually singular with `ν`, hence their sum is mutually singular with `ν`.
  have hξ : .sum ξ ⟂ₘ ν := by
    refine MutuallySingular.sum_left.2 fun n ↦ ?_
    rw [← ν.restrict_add_restrict_compl (hsm n)]
    refine (mutuallySingular_singularPart ..).add_right (.singularPart ?_ _)
    refine ⟨(s n)ᶜ, (hsm n).compl, ?_⟩
    simp [hsm]
  -- Finally, the sum of all `ξ n` and measure `ν` with the density `∑' n, f n`
  -- is equal to `μ`, thus `(Measure.sum ξ, ∑' n, f n)` is a Lebesgue decomposition for `μ` and `ν`.
  have hadd : .sum ξ + ν.withDensity (∑' n, f n) = μ := calc
    .sum ξ + ν.withDensity (∑' n, f n) = .sum fun n ↦ ξ n + ν.withDensity (f n) := by
      rw [withDensity_tsum hfm, Measure.sum_add_sum]
    _ = .sum fun n ↦ .restrict μ (s n) := by
      refine congrArg Measure.sum (funext fun n ↦ ?_)
      rw [show f n = (s n).indicator (g n) from rfl, withDensity_indicator (hsm n)]
      exact (hg n).decomposition.symm
    _ = μ := sum_restrict_disjointed_spanningSets ..
  exact ⟨⟨(.sum ξ, ∑' n, f n), by fun_prop, hξ, hadd.symm⟩⟩

end Measure

end MeasureTheory

open Filter Set
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [SigmaAlgebra α] {ν : Measure α} {f g : α → ℝ≥0∞}

/-- A positive density on a zero-or-infinite measure preserves that measure, even when
the density takes the value infinity. -/
theorem withDensity_eq_self_of_zero_or_top (hf : Measurable f) (hp : ∀ᵐ x ∂ν, 0 < f x)
    (hν : ∀ s, MeasurableSet s → ν s = 0 ∨ ν s = ∞) : ν.withDensity f = ν := by
  ext s hs
  have hz : ∀ t, MeasurableSet t → ν.restrict s t = 0 ∨ ν.restrict s t = ∞ := by
    intro t ht
    rw [Measure.restrict_apply ht]
    exact hν _ (ht.inter hs)
  rw [withDensity_apply _ hs, lintegral_eq_measure_support_of_zero_or_top hf.aemeasurable hz,
    ← Measure.restrict_apply_univ (μ := ν) s]
  apply measure_congr
  filter_upwards [ae_restrict_of_ae hp] with x hx
  exact propext (iff_of_true hx.ne' (mem_univ x))

/-- A measurable density is unique almost everywhere precisely when the base measure
is semifinite on its positive set. -/
theorem unique_withDensity_iff_semifinite_restrict (ν : Measure α) (hf : Measurable f) :
    (∀ g : α → ℝ≥0∞, Measurable g → ν.withDensity g = ν.withDensity f → g =ᵐ[ν] f) ↔
      Semifinite (ν.restrict {x | 0 < f x}) := by
  classical
  let S := {x | 0 < f x}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hf
  constructor
  · intro hu
    constructor
    intro s hs hpos
    by_contra htop
    push Not at htop
    let D := s ∩ S
    have hD : MeasurableSet D := hs.inter hS
    have hν : ∀ t, MeasurableSet t → ν.restrict D t = 0 ∨ ν.restrict D t = ∞ := by
      intro t ht
      rw [show D = s ∩ S from rfl, ← Measure.restrict_restrict hs, Measure.restrict_apply ht]
      exact (eq_zero_or_pos _).imp_right fun h ↦
        top_unique (htop _ inter_subset_right (ht.inter hs) h)
    have hF : (ν.restrict D).withDensity f = ν.restrict D :=
      withDensity_eq_self_of_zero_or_top hf
        ((ae_restrict_mem hD).mono fun _ hx ↦ hx.2) hν
    have hc (c : ℝ≥0∞) (hc : 0 < c) : ∀ᵐ x ∂ν, x ∈ D → c = f x := by
      let G := D.piecewise (fun _ ↦ c) f
      have hG : Measurable G := measurable_const.piecewise hD hf
      have hposG : ∀ᵐ x ∂ν.restrict D, 0 < G x := by
        filter_upwards [ae_restrict_mem hD] with x hx
        simpa [G, hx] using hc
      have hoff : G =ᵐ[ν.restrict Dᶜ] f := by
        filter_upwards [ae_restrict_mem hD.compl] with x hx
        exact piecewise_eq_of_notMem _ _ _ hx
      have he : ν.withDensity G = ν.withDensity f := by
        rw [← Measure.restrict_add_restrict_compl (μ := ν) hD, withDensity_add_measure,
          withDensity_add_measure, withDensity_eq_self_of_zero_or_top hG hposG hν, hF,
          withDensity_congr_ae hoff]
      filter_upwards [hu G hG he] with x hx hxD
      simpa [G, hxD] using hx
    apply hpos.ne'
    rw [Measure.restrict_apply hs]
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [hc 1 one_pos, hc 2 (by norm_num)] with x h1 h2 hx
    exact (show (1 : ℝ≥0∞) ≠ 2 by norm_num) ((h1 hx).trans (h2 hx).symm)
  · intro hν g hg he
    have hs : g =ᵐ[ν.restrict S] f := by
      refine ae_eq_of_forall_setLIntegral_eq_of_semifinite hg hf fun t ht _ ↦ ?_
      rw [Measure.restrict_restrict ht, ← withDensity_apply _ (ht.inter hS),
        ← withDensity_apply _ (ht.inter hS), he]
    have hg' : ∀ᵐ x ∂ν, g x ≠ 0 → f x ≠ 0 := by
      rw [← ae_withDensity_iff hg, he, ae_withDensity_iff hf]
      exact Eventually.of_forall fun _ ↦ id
    filter_upwards [(ae_restrict_iff' hS).1 hs, hg'] with x h h'
    by_cases hx : f x = 0
    · exact (not_ne_iff.mp (mt h' (not_not.mpr hx))).trans hx.symm
    · exact h (pos_iff_ne_zero.mpr hx)

end MeasureTheory

open Set Filter
open scoped ENNReal
namespace MeasureTheory

variable {α : Type*} [SigmaAlgebra α] {μ : Measure α} {f : α → ℝ≥0∞}

lemma Semifinite.withDensity_of_ne_top [Semifinite μ] (hf : Measurable f)
    (hfin : ∀ᵐ x ∂μ, f x ≠ ∞) : Semifinite (μ.withDensity f) where
  exists_subset_measure_lt_top s hs hp := by
    have hpos := mt (withDensity_apply_eq_zero (μ := μ) (s := s) hf).2 hp.ne'
    obtain ⟨t, hts, ht, htpos, htf⟩ := Semifinite.exists_subset_measure_lt_top
      _ ((measurableSet_eq_fun hf measurable_const).compl.inter hs) (pos_of_ne_zero hpos)
    have : IsFiniteMeasure (μ.restrict t) := isFiniteMeasure_restrict.2 htf.ne
    have : SigmaFinite ((μ.withDensity f).restrict t) := by
      rw [restrict_withDensity ht]
      exact SigmaFinite.withDensity_of_ne_top (ae_restrict_of_ae hfin)
    have hp' : 0 < (μ.withDensity f).restrict t t := by
      rw [Measure.restrict_apply ht, inter_self, pos_iff_ne_zero, Ne, withDensity_apply_eq_zero hf,
        inter_eq_self_of_subset_right (show t ⊆ {x | f x ≠ 0} from hts.trans inter_subset_left)]
      exact htpos.ne'
    obtain ⟨u, hu, hut, hup, huf⟩ := Measure.exists_subset_measure_lt_top ht hp'
    rw [Measure.restrict_apply hu, inter_eq_self_of_subset_left hut] at hup huf
    exact ⟨u, hut.trans (hts.trans inter_subset_right), hu, hup, huf⟩

lemma Semifinite.ae_ne_top_of_withDensity (h : Semifinite (μ.withDensity f))
    (hf : Measurable f) : ∀ᵐ x ∂μ, f x ≠ ∞ := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  by_contra hne
  have hp : 0 < μ.withDensity f {x | f x = ∞} := by
    rw [pos_iff_ne_zero, Ne, withDensity_apply_eq_zero hf,
      inter_eq_self_of_subset_right (show {x | f x = ∞} ⊆ {x | f x ≠ 0} from
        fun x hx h0 ↦ ENNReal.top_ne_zero ((show f x = ∞ from hx).symm.trans h0))]
    exact hne
  obtain ⟨t, hts, ht, htpos, htf⟩ := h.exists_subset_measure_lt_top
    _ (measurableSet_eq_fun hf measurable_const) hp
  rw [withDensity_apply _ ht] at htf
  have hae := (ae_restrict_iff' ht).1 (ae_lt_top hf htf.ne)
  have hz : μ t = 0 := measure_eq_zero_iff_ae_notMem.2 <| hae.mono
    fun x hx hxt ↦ (hx hxt).ne (hts hxt)
  exact htpos.ne' (withDensity_absolutelyContinuous μ f hz)

theorem semifinite_withDensity_iff (hf : Measurable f) :
    Semifinite (μ.withDensity f) ↔ Semifinite (μ.restrict {x | 0 < f x}) ∧
      ∀ᵐ x ∂μ, f x ≠ ∞ := by
  have hs : MeasurableSet {x | 0 < f x} := measurableSet_lt measurable_const hf
  have he : (μ.restrict {x | 0 < f x}).withDensity f = μ.withDensity f := by
    rw [← withDensity_indicator hs]
    congr 1
    ext x
    by_cases h : 0 < f x
    · exact indicator_of_mem (show x ∈ {x | 0 < f x} from h) f
    · exact (indicator_of_notMem (show x ∉ {x | 0 < f x} from h) f).trans
        (nonpos_iff_eq_zero.1 (not_lt.1 h)).symm
  constructor
  · intro h
    have hfin := h.ae_ne_top_of_withDensity hf
    refine ⟨?_, hfin⟩
    have hz : ∀ᵐ x ∂μ.restrict {x | 0 < f x}, f x ≠ 0 :=
      (ae_restrict_iff' hs).2 (ae_of_all _ fun x hx ↦ (show 0 < f x from hx).ne')
    have hi := withDensity_inv_same hf hz (ae_restrict_of_ae hfin)
    rw [he] at hi
    rw [← hi]
    refine Semifinite.withDensity_of_ne_top hf.inv ?_
    rw [ae_withDensity_iff hf]
    exact ae_of_all _ fun x hx ↦ ENNReal.inv_ne_top.2 hx
  · rintro ⟨h, hfin⟩
    rw [← he]
    exact Semifinite.withDensity_of_ne_top hf (ae_restrict_of_ae hfin)
end MeasureTheory
open Filter Set
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} {m : SigmaAlgebra α} {μ ν : Measure α} {f g : α → ℝ≥0∞}

/-- Restriction to a measurable set preserves semifiniteness. -/
lemma Semifinite.restrict [Semifinite ν] {s : Set α} (hs : MeasurableSet s) :
    Semifinite (ν.restrict s) where
  exists_subset_measure_lt_top t ht hp := by
    rw [Measure.restrict_apply ht] at hp
    obtain ⟨u, hu, hum, hup, huf⟩ :=
      Semifinite.exists_subset_measure_lt_top _ (ht.inter hs) hp
    refine ⟨u, hu.trans inter_subset_left, hum, ?_⟩
    rw [Measure.restrict_apply hum, inter_eq_self_of_subset_left (hu.trans inter_subset_right)]
    exact ⟨hup, huf⟩

namespace Measure

/-- The Lebesgue decomposition exists and its density is unique up to `ν`-a.e. equality. -/
class HasUniqueRNDeriv (μ ν : Measure α) : Prop extends HaveLebesgueDecomposition μ ν where
  /-- Any two measurable versions of the density agree almost everywhere. -/
  ae_eq_of_isRNDeriv : ∀ ⦃f g⦄, μ.IsRNDeriv ν f → μ.IsRNDeriv ν g → f =ᵐ[ν] g

/-- A version identifies the exact domain of uniqueness by its positive set. -/
theorem IsRNDeriv.hasUniqueRNDeriv_iff (hf : μ.IsRNDeriv ν f) :
    μ.HasUniqueRNDeriv ν ↔ Semifinite (ν.restrict {x | 0 < f x}) := by
  have := hf.haveLebesgueDecomposition
  rw [← unique_withDensity_iff_semifinite_restrict ν hf.measurable]
  constructor
  · intro h g hg he
    exact h.ae_eq_of_isRNDeriv (IsRNDeriv.of_withDensity_eq hg (he.trans hf.withDensity_eq)) hf
  · intro hu
    have h (g : α → ℝ≥0∞) (hg : μ.IsRNDeriv ν g) : g =ᵐ[ν] f :=
      hu g hg.measurable (hg.withDensity_eq.trans hf.withDensity_eq.symm)
    exact { toHaveLebesgueDecomposition := inferInstance
            ae_eq_of_isRNDeriv := fun g k hg hk ↦ (h g hg).trans (h k hk).symm }

/-- The absolutely continuous part is semifinite exactly when the derivative is unique
and its measurable version is finite almost everywhere. -/
theorem IsRNDeriv.semifinite_acPart_iff [HaveLebesgueDecomposition μ ν]
    (hf : μ.IsRNDeriv ν f) :
    Semifinite (μ.acPart ν) ↔ μ.HasUniqueRNDeriv ν ∧ ∀ᵐ x ∂ν, f x ≠ ∞ := by
  rw [← hf.withDensity_eq, semifinite_withDensity_iff hf.measurable, hf.hasUniqueRNDeriv_iff]

/-- Semifiniteness of the absolutely continuous part gives a unique derivative. -/
theorem hasUniqueRNDeriv_of_semifinite_acPart (μ ν : Measure α)
    [HaveLebesgueDecomposition μ ν] (h : Semifinite (μ.acPart ν)) :
    μ.HasUniqueRNDeriv ν := by
  obtain ⟨_, hf⟩ := exists_isRNDeriv μ ν
  exact (hf.semifinite_acPart_iff.mp h).1

-- See note [lower instance priority].
instance (priority := 100) hasUniqueRNDeriv_of_semifinite (μ ν : Measure α)
    [Semifinite ν] [HaveLebesgueDecomposition μ ν] : μ.HasUniqueRNDeriv ν := by
  obtain ⟨_, hf⟩ := exists_isRNDeriv μ ν
  exact hf.hasUniqueRNDeriv_iff.2
    (Semifinite.restrict (measurableSet_lt measurable_const hf.measurable))

-- See note [lower instance priority].
instance (priority := 90) hasUniqueRNDeriv_of_sigmaFinite (μ ν : Measure α)
    [SigmaFinite μ] [HaveLebesgueDecomposition μ ν] : μ.HasUniqueRNDeriv ν := by
  have := sigmaFinite_of_le μ (acPart_le μ ν)
  exact hasUniqueRNDeriv_of_semifinite_acPart μ ν inferInstance

/-- The unique germ containing a measurable version of the derivative. -/
theorem existsUnique_germ_isRNDeriv (μ ν : Measure α) [h : HasUniqueRNDeriv μ ν] :
    ∃! φ : Germ (ae ν) ℝ≥0∞, ∃ f, μ.IsRNDeriv ν f ∧ f ∈ φ := by
  obtain ⟨f, hf⟩ := exists_isRNDeriv μ ν
  refine ⟨f, ⟨f, hf, Germ.coe_mem f⟩, ?_⟩
  rintro φ ⟨g, hg, hgφ⟩
  exact Germ.eq_of_mem (Germ.mem_of_eventuallyEq hgφ (h.ae_eq_of_isRNDeriv hg hf))
    (Germ.coe_mem f)

/-- The Radon–Nikodym derivative as a germ along `ae ν`. Its measurable representatives
are precisely the densities of the absolutely continuous part. -/
noncomputable def rnDeriv (μ ν : Measure α) [HasUniqueRNDeriv μ ν] : Germ (ae ν) ℝ≥0∞ :=
  (existsUnique_germ_isRNDeriv μ ν).exists.choose

/-- The derivative admits a measurable representative realizing the decomposition. -/
theorem exists_isRNDeriv_mem (μ ν : Measure α) [HasUniqueRNDeriv μ ν] :
    ∃ f, μ.IsRNDeriv ν f ∧ f ∈ μ.rnDeriv ν :=
  (existsUnique_germ_isRNDeriv μ ν).exists.choose_spec

/-- Every version belongs to the derivative germ. -/
theorem IsRNDeriv.mem_rnDeriv [h : HasUniqueRNDeriv μ ν] (hf : μ.IsRNDeriv ν f) :
    f ∈ μ.rnDeriv ν := by
  obtain ⟨g, hg, hmem⟩ := exists_isRNDeriv_mem μ ν
  exact Germ.mem_of_eventuallyEq hmem (h.ae_eq_of_isRNDeriv hg hf)

/-- A measurable function represents the derivative precisely when it gives a decomposition. -/
theorem mem_rnDeriv_iff [HasUniqueRNDeriv μ ν] (hf : Measurable f) :
    f ∈ μ.rnDeriv ν ↔ μ.IsRNDeriv ν f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mem_rnDeriv⟩
  obtain ⟨g, hg, hmem⟩ := exists_isRNDeriv_mem μ ν
  exact hg.congr hf (Germ.eventuallyEq_of_mem hmem h)

end Measure

end MeasureTheory

namespace MeasureTheory.Measure

open Filter Set
open scoped ENNReal NNReal

variable {α : Type*} {m : SigmaAlgebra α} {μ ν ξ : Measure α} {f g : α → ℝ≥0∞}

namespace IsRNDeriv

theorem ae_eq [h : HasUniqueRNDeriv μ ν] (hf : μ.IsRNDeriv ν f) (hg : μ.IsRNDeriv ν g) :
    f =ᵐ[ν] g :=
  h.ae_eq_of_isRNDeriv hf hg

theorem lintegral_lt_top_of_measure_ne_top (hf : μ.IsRNDeriv ν f) {s : Set α} (hs : μ s ≠ ∞) :
    ∫⁻ x in s, f x ∂ν < ∞ := by
  have := hf.haveLebesgueDecomposition
  refine lt_of_le_of_lt (lintegral_mono_set (subset_toMeasurable μ s)) ?_
  rw [← withDensity_apply _ (measurableSet_toMeasurable _ _), hf.withDensity_eq]
  exact (acPart_le μ ν _).trans_lt (by rwa [measure_toMeasurable, lt_top_iff_ne_top])

theorem lintegral_lt_top [IsFiniteMeasure μ] (hf : μ.IsRNDeriv ν f) :
    ∫⁻ x, f x ∂ν < ∞ := by
  rw [← setLIntegral_univ]
  exact hf.lintegral_lt_top_of_measure_ne_top (measure_ne_top _ _)

theorem ae_lt_top [SigmaFinite μ] (hf : μ.IsRNDeriv ν f) : ∀ᵐ x ∂ν, f x < ∞ := by
  have := hf.haveLebesgueDecomposition
  have : SigmaFinite (ν.withDensity f) := by
    rw [hf.withDensity_eq]
    exact sigmaFinite_of_le μ (acPart_le μ ν)
  exact ((semifinite_withDensity_iff hf.measurable).1 inferInstance).2.mono
    fun _ hx ↦ hx.lt_top

theorem ae_ne_top [SigmaFinite μ] (hf : μ.IsRNDeriv ν f) : ∀ᵐ x ∂ν, f x ≠ ∞ :=
  hf.ae_lt_top.mono fun _ hx ↦ hx.ne

theorem of_withDensity (ν : Measure α) (hf : Measurable f) : (ν.withDensity f).IsRNDeriv ν f :=
  ⟨hf, 0, .zero_left, (zero_add _).symm⟩

theorem of_mutuallySingular (h : μ ⟂ₘ ν) : μ.IsRNDeriv ν 0 :=
  ⟨measurable_zero, μ, h, by simp⟩

theorem restrict (hf : μ.IsRNDeriv ν f) {s : Set α} (hs : MeasurableSet s) :
    (μ.restrict s).IsRNDeriv ν (s.indicator f) := by
  obtain ⟨t, ht, he⟩ := hf.exists_singular
  exact ⟨hf.measurable.indicator hs, t.restrict s, ht.restrict s, by
    rw [withDensity_indicator hs, ← restrict_withDensity hs, ← Measure.restrict_add, he]⟩

theorem add (hf : μ.IsRNDeriv ν f) (hg : ξ.IsRNDeriv ν g) :
    (μ + ξ).IsRNDeriv ν (f + g) := by
  obtain ⟨s, hs, he⟩ := hf.exists_singular
  obtain ⟨t, ht, he'⟩ := hg.exists_singular
  refine ⟨hf.measurable.add hg.measurable, s + t, hs.add_left ht, ?_⟩
  rw [he, he', withDensity_add_left hf.measurable, add_add_add_comm]

theorem smul_left (hf : μ.IsRNDeriv ν f) (r : ℝ≥0∞) :
    (r • μ).IsRNDeriv ν (r • f) := by
  obtain ⟨s, hs, he⟩ := hf.exists_singular
  exact ⟨hf.measurable.const_smul _, r • s, hs.smul r, by
    rw [withDensity_smul _ hf.measurable, ← smul_add, he]⟩

theorem smul_right (hf : μ.IsRNDeriv ν f) {r : ℝ≥0∞} (hr : r ≠ 0) (hr' : r ≠ ∞) :
    μ.IsRNDeriv (r • ν) (r⁻¹ • f) := by
  obtain ⟨s, hs, he⟩ := hf.exists_singular
  refine ⟨hf.measurable.const_smul _, s, hs.mono_ac .rfl smul_absolutelyContinuous, ?_⟩
  rw [withDensity_smul _ hf.measurable, withDensity_smul_measure, ← smul_assoc, smul_eq_mul,
    ENNReal.inv_mul_cancel hr hr', one_smul, he]

theorem smul_same (hf : μ.IsRNDeriv ν f) (r : ℝ≥0∞) :
    (r • μ).IsRNDeriv (r • ν) f := by
  obtain ⟨s, hs, he⟩ := hf.exists_singular
  refine ⟨hf.measurable, r • s, (hs.smul r).mono_ac .rfl smul_absolutelyContinuous, ?_⟩
  rw [withDensity_smul_measure, ← smul_add, he]

end IsRNDeriv

/-- An almost everywhere measurable function represents the derivative if and only if
its weighted measure is the absolutely continuous part. -/
theorem mem_rnDeriv_iff_of_aemeasurable [HasUniqueRNDeriv μ ν] (hf : AEMeasurable f ν) :
    f ∈ μ.rnDeriv ν ↔ ν.withDensity f = μ.acPart ν := by
  rw [withDensity_congr_ae hf.ae_eq_mk]
  have he : f ∈ μ.rnDeriv ν ↔ hf.mk f ∈ μ.rnDeriv ν :=
    ⟨fun h ↦ Germ.mem_of_eventuallyEq h hf.ae_eq_mk,
      fun h ↦ Germ.mem_of_eventuallyEq h hf.ae_eq_mk.symm⟩
  rw [he, mem_rnDeriv_iff hf.measurable_mk]
  exact ⟨IsRNDeriv.withDensity_eq, IsRNDeriv.of_withDensity_eq hf.measurable_mk⟩

theorem mem_rnDeriv_of_eq_add [HasUniqueRNDeriv μ ν] {s : Measure α}
    (hf : AEMeasurable f ν) (hs : s ⟂ₘ ν) (hadd : μ = s + ν.withDensity f) :
    f ∈ μ.rnDeriv ν :=
  (mem_rnDeriv_iff_of_aemeasurable hf).2
    (eq_singularPart_and_acPart hs (withDensity_absolutelyContinuous ν f) hadd).2

theorem rnDeriv_withDensity [HasUniqueRNDeriv (ν.withDensity f) ν] (hf : AEMeasurable f ν) :
    (ν.withDensity f).rnDeriv ν = (f : Germ (ae ν) ℝ≥0∞) :=
  (Germ.mem_def.1 (mem_rnDeriv_of_eq_add hf .zero_left (zero_add _).symm)).symm

theorem rnDeriv_add (μ ξ ν : Measure α) [HasUniqueRNDeriv μ ν] [HasUniqueRNDeriv ξ ν]
    [HasUniqueRNDeriv (μ + ξ) ν] :
    (μ + ξ).rnDeriv ν = μ.rnDeriv ν + ξ.rnDeriv ν := by
  obtain ⟨f, hf, hm⟩ := exists_isRNDeriv_mem μ ν
  obtain ⟨g, hg, hn⟩ := exists_isRNDeriv_mem ξ ν
  rw [← Germ.mem_def.1 hm, ← Germ.mem_def.1 hn, ← Germ.coe_add]
  exact (Germ.mem_def.1 (hf.add hg).mem_rnDeriv).symm

theorem rnDeriv_smul_left (μ ν : Measure α) (r : ℝ≥0∞) [HasUniqueRNDeriv μ ν]
    [HasUniqueRNDeriv (r • μ) ν] :
    (r • μ).rnDeriv ν = r • μ.rnDeriv ν := by
  obtain ⟨f, hf, hm⟩ := exists_isRNDeriv_mem μ ν
  rw [← Germ.mem_def.1 hm, ← Germ.coe_smul]
  exact (Germ.mem_def.1 (hf.smul_left r).mem_rnDeriv).symm

theorem rnDeriv_add_of_mutuallySingular (μ ξ ν : Measure α) [HasUniqueRNDeriv μ ν]
    [HasUniqueRNDeriv (μ + ξ) ν] (h : ξ ⟂ₘ ν) :
    (μ + ξ).rnDeriv ν = μ.rnDeriv ν := by
  obtain ⟨f, hf, hm⟩ := exists_isRNDeriv_mem μ ν
  have hg := hf.add (.of_mutuallySingular h)
  rw [add_zero] at hg
  exact Germ.eq_of_mem hg.mem_rnDeriv hm

theorem rnDeriv_self (μ : Measure α) [μ.HasUniqueRNDeriv μ] : μ.rnDeriv μ = 1 :=
  (Germ.mem_def.1 (IsRNDeriv.self μ).mem_rnDeriv).symm

theorem rnDeriv_zero (ν : Measure α) : (0 : Measure α).rnDeriv ν = 0 :=
  (Germ.mem_def.1 (IsRNDeriv.zero ν).mem_rnDeriv).symm

theorem rnDeriv_eq_zero (μ ν : Measure α) [μ.HasUniqueRNDeriv ν] :
    μ.rnDeriv ν = 0 ↔ μ ⟂ₘ ν := by
  obtain ⟨f, hf, hm⟩ := exists_isRNDeriv_mem μ ν
  rw [← Germ.mem_def.1 hm, ← Germ.coe_zero, Germ.coe_eq, hf.ae_eq_zero_iff]

theorem rnDeriv_restrict_self (ν : Measure α) {s : Set α} (hs : MeasurableSet s)
    [HasUniqueRNDeriv (ν.restrict s) ν] :
    (ν.restrict s).rnDeriv ν = (s.indicator (1 : α → ℝ≥0∞) : Germ (ae ν) ℝ≥0∞) :=
  (Germ.mem_def.1 ((IsRNDeriv.self ν).restrict hs).mem_rnDeriv).symm

lemma add_sub_of_mutuallySingular {ξ : Measure α} (h : μ ⟂ₘ ξ) : μ + (ν - ξ) = μ + ν - ξ := by
  let s := h.nullSet
  have hs : MeasurableSet s := h.measurableSet_nullSet
  have h_le_s : μ.restrict s + (ν - ξ).restrict s = μ.restrict s + ν.restrict s - ξ.restrict s := by
    rw [h.restrict_nullSet, restrict_sub_eq_restrict_sub_restrict hs]
    simp
  have h_le_s_compl : μ.restrict sᶜ + (ν - ξ).restrict sᶜ =
      μ.restrict sᶜ + ν.restrict sᶜ - ξ.restrict sᶜ := by
    rw [restrict_sub_eq_restrict_sub_restrict hs.compl, h.restrict_compl_nullSet]
    simp
  calc μ + (ν - ξ)
  _ = μ.restrict s + μ.restrict sᶜ + (ν - ξ).restrict s + (ν - ξ).restrict sᶜ := by
    rw [restrict_add_restrict_compl hs, add_assoc, restrict_add_restrict_compl hs]
  _ = μ.restrict s + (ν - ξ).restrict s + (μ.restrict sᶜ + (ν - ξ).restrict sᶜ) := by abel
  _ = (μ.restrict s + ν.restrict s - ξ.restrict s) +
      (μ.restrict sᶜ + ν.restrict sᶜ - ξ.restrict sᶜ) := by rw [h_le_s, h_le_s_compl]
  _ = (μ + ν - ξ).restrict s + (μ + ν - ξ).restrict sᶜ := by
      simp [restrict_sub_eq_restrict_sub_restrict hs,
        restrict_sub_eq_restrict_sub_restrict hs.compl]
  _ = μ + ν - ξ := by rw [restrict_add_restrict_compl hs]

end MeasureTheory.Measure
