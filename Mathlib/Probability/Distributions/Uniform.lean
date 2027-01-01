/-
Copyright (c) 2024 Josha Dekker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josha Dekker, Devon Tuma, Kexing Ying
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Uniform distributions and probability mass functions

This file defines two related notions of uniform distributions, which will be unified in the future.

## Uniform distributions

Defines the uniform distribution on any null-measurable set of positive finite measure.

### Main definitions
* `IsUniform X s P μ` : A random variable `X` has uniform distribution on `s` under `P` if `μ` can
  be conditioned on `s` and the push-forward measure agrees with the rescaled restricted measure
  `μ`.

## Uniform probability mass functions

This file defines a number of uniform `PMF` distributions from various inputs,
  uniformly drawing from the corresponding object.

### Main definitions
`PMF.uniformOfFinset` gives each element in the set equal probability,
  with `0` probability for elements not in the set.

`PMF.uniformOfFintype` gives all elements equal probability,
  equal to the inverse of the size of the `Fintype`.

`PMF.ofMultiset` draws randomly from the given `Multiset`, treating duplicate values as distinct.
  Each probability is given by the count of the element divided by the size of the `Multiset`

## TODO
* Refactor the `PMF` definitions to come from a `uniformMeasure` on a `Finset`/`Fintype`/`Multiset`.
-/

@[expose] public section

open scoped Finset MeasureTheory NNReal ENNReal

-- TODO: We can't `open ProbabilityTheory` without opening the `ProbabilityTheory` scope :(
open TopologicalSpace MeasureTheory.Measure PMF ProbabilityTheory

noncomputable section

namespace MeasureTheory

variable {E : Type*} [SigmaAlgebra E] {μ : Measure E}

namespace pdf

variable {Ω : Type*}
variable {_ : SigmaAlgebra Ω} {P : Measure Ω}

/-- A random variable `X` has uniform distribution on `s` if `μ` can be conditioned on `s`, that is,
`s` is null-measurable and has positive finite measure, and the push-forward measure of `X` is
`(μ s)⁻¹ • μ.restrict s`. -/
def IsUniform (X : Ω → E) (s : Set E) (P : Measure Ω) (μ : Measure E) : Prop :=
  ∃ hs : IsConditionable μ s, HasLaw X μ[|s] P

/-- The normalized indicator of a set of positive finite measure. For a null-measurable
support this is an a.e. representative. On a measurable support it is a measurable density
(`MeasureTheory.pdf.IsUniform.isPDF`). -/
def uniformPDF (s : Set E) (μ : Measure E) (_hs : IsConditionable μ s) : E → ℝ≥0∞ :=
  s.indicator ((μ s)⁻¹ • (1 : E → ℝ≥0∞))

open scoped Classical in
lemma uniformPDF_ite {s : Set E} {x : E} (hs : IsConditionable μ s) :
    uniformPDF s μ hs x = if x ∈ s then (μ s)⁻¹ else 0 := by
  norm_num [uniformPDF, Set.indicator]

namespace IsUniform

/-- The measure can be conditioned on the support of a uniform distribution. -/
theorem isConditionable {X : Ω → E} {s : Set E} (hu : IsUniform X s P μ) :
    IsConditionable μ s :=
  hu.1

/-- A uniform random variable has the conditional measure on its support as its law. -/
theorem hasLaw {X : Ω → E} {s : Set E} (hu : IsUniform X s P μ) :
    HasLaw X (ProbabilityTheory.cond μ s hu.isConditionable) P :=
  hu.2

@[fun_prop] theorem aemeasurable {X : Ω → E} {s : Set E} (hu : IsUniform X s P μ) :
    AEMeasurable X P :=
  hu.hasLaw.aemeasurable

theorem map_eq {X : Ω → E} {s : Set E} (hu : IsUniform X s P μ) :
    P.map X hu.aemeasurable = ProbabilityTheory.cond μ s hu.isConditionable :=
  hu.hasLaw.map_eq

theorem absolutelyContinuous {X : Ω → E} {s : Set E} (hu : IsUniform X s P μ) :
    map X P hu.aemeasurable ≪ μ := by
  rw [hu.map_eq]; exact ProbabilityTheory.cond_absolutelyContinuous hu.isConditionable

theorem measure_preimage {X : Ω → E} {s : Set E} (hu : IsUniform X s P μ) {A : Set E}
    (hA : MeasurableSet A) :
    P (X ⁻¹' A) =
      ENNReal.div (μ (s ∩ A)) (μ s)
        ⟨hu.isConditionable.measure_ne_zero, Or.inr hu.isConditionable.measure_ne_top⟩ := by
  rw [← map_apply hA hu.aemeasurable, hu.map_eq, ProbabilityTheory.cond_apply hu.isConditionable,
    ENNReal.div_eq_mul_inv, mul_comm]

theorem isProbabilityMeasure {X : Ω → E} {s : Set E} (hu : IsUniform X s P μ) :
    IsProbabilityMeasure P :=
  ⟨by
    have : X ⁻¹' Set.univ = Set.univ := Set.preimage_univ
    rw [← this, hu.measure_preimage MeasurableSet.univ, ENNReal.div_eq_mul_inv, Set.inter_univ]
    exact ENNReal.mul_inv_cancel hu.isConditionable.measure_ne_zero
      hu.isConditionable.measure_ne_top⟩

/-- A uniform distribution on a null-measurable set is uniform on its measurable hull. A random
variable that is uniform on the measurable hull of a set that is not null-measurable is not
uniform on the set itself, since the conditional measure needs a null-measurable event. -/
theorem toMeasurable_iff {X : Ω → E} {s : Set E} (hs : NullMeasurableSet s μ) :
    IsUniform X (toMeasurable μ s) P μ ↔ IsUniform X s P μ := by
  refine ⟨fun ⟨h, hX⟩ ↦ ?_, fun ⟨h, hX⟩ ↦ ⟨h.toMeasurable, ?_⟩⟩
  · have hs' : IsConditionable μ s := ⟨hs, measure_toMeasurable (μ := μ) s ▸ h.measure_ne_zero,
      measure_toMeasurable (μ := μ) s ▸ h.measure_ne_top⟩
    refine ⟨hs', ?_⟩
    rwa [← ProbabilityTheory.cond_toMeasurable_eq μ hs']
  · rwa [ProbabilityTheory.cond_toMeasurable_eq μ h]

protected theorem toMeasurable {X : Ω → E} {s : Set E} (hu : IsUniform X s P μ) :
    IsUniform X (toMeasurable μ s) P μ :=
  (toMeasurable_iff hu.isConditionable.nullMeasurableSet).mpr hu

/-- On a measurable support the normalized indicator is a measurable density. -/
theorem isPDF {X : Ω → E} {s : Set E} (hu : IsUniform X s P μ) (hs : MeasurableSet s) :
    IsPDF X P μ (uniformPDF s μ hu.isConditionable) := by
  unfold uniformPDF
  refine ⟨hu.aemeasurable, (measurable_one.const_smul (μ s)⁻¹).indicator hs, ?_⟩
  rw [hu.map_eq, withDensity_indicator hs, withDensity_smul _ measurable_one, withDensity_one,
    ProbabilityTheory.cond]

theorem hasPDF {X : Ω → E} {s : Set E} (hu : IsUniform X s P μ) : HasPDF X P μ :=
  (hu.toMeasurable.isPDF (measurableSet_toMeasurable μ s)).hasPDF

/-- The normalized indicator represents the density class even for a null-measurable support. -/
theorem pdf_eq {X : Ω → E} {s : Set E} (hu : IsUniform X s P μ) :
    let _ := hu.isProbabilityMeasure
    let _ := hu.hasPDF
    pdf X P μ = (uniformPDF s μ hu.isConditionable : (ae μ).Germ ℝ≥0∞) := by
  have := hu.isProbabilityMeasure
  have := hu.hasPDF
  refine Filter.Germ.eq_of_mem (hu.toMeasurable.isPDF (measurableSet_toMeasurable μ s)).mem_pdf
    (Filter.Germ.mem_coe.mpr ?_)
  unfold uniformPDF
  rw [measure_toMeasurable]
  exact indicator_ae_eq_of_ae_eq_set hu.isConditionable.nullMeasurableSet.toMeasurable_ae_eq

theorem pdf_toReal_ae_eq {X : Ω → E} {s : Set E} {f : E → ℝ≥0∞}
    (hu : IsUniform X s P μ) (hf : IsPDF X P μ f) :
    (fun x ↦ (f x).toReal) =ᵐ[μ] fun x ↦ (uniformPDF s μ hu.isConditionable x).toReal := by
  have := hu.isProbabilityMeasure
  have := hu.hasPDF
  have h := hf.mem_pdf
  rw [hu.pdf_eq] at h
  exact Filter.EventuallyEq.fun_comp (Filter.Germ.mem_coe.mp h) ENNReal.toReal

variable {X : Ω → ℝ} {s : Set ℝ}

/-- Integrability under a real uniform law is equivalent to a finite first absolute moment
over the support. Finiteness of the support's measure by itself is insufficient. -/
theorem integrable_iff (huX : IsUniform X s P volume) :
    Integrable X P ↔ IntegrableOn (id : ℝ → ℝ) s volume := by
  change Integrable (id ∘ X) P ↔ _
  rw [← integrable_map_measure huX.aemeasurable aestronglyMeasurable_id, huX.map_eq,
    ProbabilityTheory.cond, integrable_smul_measure]
  · rfl
  · exact ENNReal.inv_ne_zero.mpr huX.isConditionable.measure_ne_top
  · exact ENNReal.inv_ne_top.mpr huX.isConditionable.measure_ne_zero

/-- The uniform mean is the first moment of the support divided by its mass. -/
theorem integral_eq (huX : IsUniform X s P volume) (hi : IntegrableOn (id : ℝ → ℝ) s volume) :
    integral P X ((huX.integrable_iff).mpr hi).bochnerIntegralExists =
      (volume s)⁻¹.toReal * integral (volume.restrict s) id hi.bochnerIntegralExists := by
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  exact huX.hasLaw.hasBochnerIntegral_comp
    ((hasBochnerIntegral_integral hi.bochnerIntegralExists).smul_measure
      (ENNReal.inv_ne_top.mpr huX.isConditionable.measure_ne_zero))

/-- For compact support the first moment integrand is integrable for every density version. -/
theorem mul_pdf_integrable {p : ℝ → ℝ≥0∞} (hcs : IsCompact s)
    (hu : IsUniform X s P volume) (hp : IsPDF X P volume p) :
    Integrable (fun x ↦ x * (p x).toReal) volume := by
  have := hu.isProbabilityMeasure
  have hi : Integrable (id ∘ X) P :=
    hu.integrable_iff.mpr (continuous_id.continuousOn.integrableOn_compact hcs)
  simpa only [id, smul_eq_mul, mul_comm] using
    (hp.integrable_smul_iff aestronglyMeasurable_id hp.ae_lt_top).mpr hi

end IsUniform

lemma IsUniform.cond {s : Set E} (hs : IsConditionable μ s) :
    IsUniform (id : E → E) s μ[|s] μ :=
  ⟨hs, .id⟩

end pdf

end MeasureTheory

namespace PMF

variable {α : Type*}

open scoped NNReal ENNReal

section UniformOfFinset

/-- Uniform distribution taking the same non-zero probability on the nonempty finset `s` -/
def uniformOfFinset (s : Finset α) (hs : s.Nonempty) : PMF α := by
  classical
  refine ofFinset (fun a => if a ∈ s then s.card⁻¹ else 0) s ?_ ?_
  · simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
    have : (s.card : ℝ≥0∞) ≠ 0 := by
      simpa only [Ne, Nat.cast_eq_zero, Finset.card_eq_zero] using
        Finset.nonempty_iff_ne_empty.1 hs
    exact ENNReal.mul_inv_cancel this <| ENNReal.natCast_ne_top s.card
  · exact fun x hx => by simp only [hx, ite_false]

variable {s : Finset α} (hs : s.Nonempty) {a : α}

open scoped Classical in
@[simp]
theorem uniformOfFinset_apply (a : α) :
    uniformOfFinset s hs a = if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 :=
  rfl

theorem uniformOfFinset_apply_of_mem (ha : a ∈ s) : uniformOfFinset s hs a = (s.card : ℝ≥0∞)⁻¹ := by
  simp [ha]

theorem uniformOfFinset_apply_of_notMem (ha : a ∉ s) : uniformOfFinset s hs a = 0 := by simp [ha]

@[simp]
theorem support_uniformOfFinset : (uniformOfFinset s hs).support = s := by
  ext a
  simp [mem_support_iff]

theorem mem_support_uniformOfFinset_iff (a : α) : a ∈ (uniformOfFinset s hs).support ↔ a ∈ s := by
  simp

section Measure

variable (t : Set α)

open scoped Classical in
@[simp]
theorem toOuterMeasure_uniformOfFinset_apply :
    (uniformOfFinset s hs).toOuterMeasure t =
      (#{x ∈ s | x ∈ t} : ℝ≥0∞) / (#s : ℝ≥0∞) :=
  calc
    (uniformOfFinset s hs).toOuterMeasure t = ∑' x, if x ∈ t then uniformOfFinset s hs x else 0 :=
      toOuterMeasure_apply (uniformOfFinset s hs) t
    _ = ∑' x, if x ∈ s ∧ x ∈ t then (#s : ℝ≥0∞)⁻¹ else 0 :=
      tsum_congr fun x => by simp_rw [uniformOfFinset_apply, ← ite_and, and_comm]
    _ = ∑ x ∈ s with x ∈ t, if x ∈ s ∧ x ∈ t then (#s : ℝ≥0∞)⁻¹ else 0 :=
      tsum_eq_sum fun _ hx => ite_eq_right fun h => hx (Finset.mem_filter.2 h)
    _ = ∑ x ∈ s with x ∈ t, (#s : ℝ≥0∞)⁻¹ :=
      Finset.sum_congr rfl fun x hx => by
        have : x ∈ s ∧ x ∈ t := by simpa using hx
        simp only [this, and_self_iff, ite_true]
    _ = _ := by
        simp only [ENNReal.div_eq_mul_inv,
          Finset.sum_const, nsmul_eq_mul]

open scoped Classical in
@[simp]
theorem toMeasure_uniformOfFinset_apply [SigmaAlgebra α] (ht : MeasurableSet t) :
    (uniformOfFinset s hs).toMeasure t =
      (#{x ∈ s | x ∈ t} : ℝ≥0∞) / (#s : ℝ≥0∞) :=
  (toMeasure_apply_eq_toOuterMeasure_apply _ ht).trans (toOuterMeasure_uniformOfFinset_apply hs t)

end Measure

end UniformOfFinset

section UniformOfFintype

/-- The uniform pmf taking the same uniform value on all of the fintype `α` -/
def uniformOfFintype (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  uniformOfFinset Finset.univ Finset.univ_nonempty

variable [Fintype α] [Nonempty α]

@[simp]
theorem uniformOfFintype_apply (a : α) : uniformOfFintype α a = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  simp [uniformOfFintype, Finset.mem_univ, uniformOfFinset_apply]

@[simp]
theorem support_uniformOfFintype (α : Type*) [Fintype α] [Nonempty α] :
    (uniformOfFintype α).support = ⊤ :=
  Set.ext fun x => by simp [mem_support_iff]

theorem mem_support_uniformOfFintype (a : α) : a ∈ (uniformOfFintype α).support := by simp

section Measure

variable (s : Set α)

theorem toOuterMeasure_uniformOfFintype_apply [Fintype s] :
    (uniformOfFintype α).toOuterMeasure s =
      (Fintype.card s : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) := by
  classical
  simp only [uniformOfFintype, toOuterMeasure_uniformOfFinset_apply, ENNReal.div_eq_mul_inv,
    Fintype.card_subtype, Finset.card_univ]

theorem toMeasure_uniformOfFintype_apply [SigmaAlgebra α] (hs : MeasurableSet s) [Fintype s] :
    (uniformOfFintype α).toMeasure s =
      (Fintype.card s : ℝ≥0∞) / (Fintype.card α : ℝ≥0∞) := by
  classical
  simp [uniformOfFintype, Fintype.card_subtype, ENNReal.div_eq_mul_inv, hs]

end Measure

end UniformOfFintype

section OfMultiset

open scoped Classical in
/-- Given a non-empty multiset `s` we construct the `PMF` which sends `a` to the fraction of
  elements in `s` that are `a`. -/
def ofMultiset (s : Multiset α) (hs : s ≠ 0) : PMF α :=
  ⟨fun a => (s.count a : ℝ≥0∞) / (s.card : ℝ≥0∞),
    ENNReal.summable.hasSum_iff.2
      (calc
        (∑' b : α, (s.count b : ℝ≥0∞) * (s.card : ℝ≥0∞)⁻¹)
          = (Multiset.card s : ℝ≥0∞)⁻¹ * ∑' b, (s.count b : ℝ≥0∞) := by
            rw [ENNReal.tsum_mul_right, mul_comm]
        _ = (Multiset.card s : ℝ≥0∞)⁻¹ * ∑ b ∈ s.toFinset, (s.count b : ℝ≥0∞) :=
          (congr_arg (fun x => (Multiset.card s : ℝ≥0∞)⁻¹ * x)
            (tsum_eq_sum fun a ha =>
              Nat.cast_eq_zero.2 <| by rwa [Multiset.count_eq_zero, ← Multiset.mem_toFinset]))
        _ = 1 := by
          rw [← Nat.cast_sum, Multiset.toFinset_sum_count_eq s,
            ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (hs ∘ Multiset.card_eq_zero.1))
              (ENNReal.natCast_ne_top _)]
        )⟩

variable {s : Multiset α} (hs : s ≠ 0)

open scoped Classical in
@[simp]
theorem ofMultiset_apply (a : α) :
    ofMultiset s hs a = (s.count a : ℝ≥0∞) / (s.card : ℝ≥0∞) :=
  rfl

open scoped Classical in
@[simp]
theorem support_ofMultiset : (ofMultiset s hs).support = s.toFinset :=
  Set.ext (by simp [mem_support_iff, ENNReal.div_eq_mul_inv])

open scoped Classical in
theorem mem_support_ofMultiset_iff (a : α) : a ∈ (ofMultiset s hs).support ↔ a ∈ s.toFinset := by
  simp

theorem ofMultiset_apply_of_notMem {a : α} (ha : a ∉ s) : ofMultiset s hs a = 0 := by
  simpa only [ofMultiset_apply, ENNReal.div_eq_mul_inv, mul_eq_zero, ENNReal.inv_eq_zero,
    Nat.cast_eq_zero, Multiset.count_eq_zero, ENNReal.natCast_ne_top, or_false] using ha

section Measure

variable (t : Set α)

open scoped Classical in
@[simp]
theorem toOuterMeasure_ofMultiset_apply :
    (ofMultiset s hs).toOuterMeasure t =
      (∑' x, (s.filter (· ∈ t)).count x : ℝ≥0∞) / (s.card : ℝ≥0∞) := by
  simp_rw [ENNReal.div_eq_mul_inv,
    ← ENNReal.tsum_mul_right, toOuterMeasure_apply]
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ t <;>
    simp [Set.indicator, hx, ENNReal.div_eq_mul_inv]

open scoped Classical in
@[simp]
theorem toMeasure_ofMultiset_apply [SigmaAlgebra α] (ht : MeasurableSet t) :
    (ofMultiset s hs).toMeasure t =
      (∑' x, (s.filter (· ∈ t)).count x : ℝ≥0∞) / (s.card : ℝ≥0∞) :=
  (toMeasure_apply_eq_toOuterMeasure_apply _ ht).trans (toOuterMeasure_ofMultiset_apply hs t)

end Measure

end OfMultiset

end PMF
