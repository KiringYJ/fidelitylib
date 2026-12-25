/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.HasIntegral
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Algebra.InfiniteSum.GroupCompletion

/-!
# Integral with respect to a sum of measures

In this file we prove that a function `f` is integrable with respect to a countable sum of measures
`Measure.sum μ` if and only if `f` is integrable with respect to each `μ i` and the sequence
`fun i ↦ ∫ x, ‖f x‖ ∂μ i` is summable. In a complete target this gives
`∫ x, f x ∂Measure.sum μ = ∑' i, ∫ f x ∂μ i`.

For Dirac masses `μ i = (c i) • .dirac (x i)` of finite weight, we also characterize
existence of an integral in a possibly incomplete target. Integrability gives a sum in
the completion. The same series must converge in the original space for the integral to
belong to that space.

Finally we compute integrals over countable and finite spaces or sets.

## Main statements

* `integrable_sum_measure_iff`: A function `f` is integrable with respect to a countable sum
  of measures `Measure.sum μ` if and only if `f` is integrable with respect to each `μ i` and the
  sequence `fun i ↦ ∫ x, ‖f x‖ ∂μ i` is summable.
* `integrable_sum_dirac_iff`: A function `f` is integrable with respect to a countable sum
  of Dirac masses `Measure.sum (fun i ↦ (c i) • Measure.dirac (x i))` if and only if
  the sequence `fun i ↦ (c i).toReal * ‖f (x i)‖` is summable.
* `hasSum_integral_measure`: If `f` is integrable with respect to `Measure.sum μ`,
  then the sequence `fun i ↦ ∫ x, f x ∂μ i` is summable and its sum is `∫ x, f x ∂Measure.sum μ`.
* `hasBochnerIntegral_sum_dirac_iff`: For finite weights and a possibly incomplete target,
  the function must be integrable and the weighted values must have the indicated sum in the target.
* `integral_sum_dirac_eq_tsum`: In a complete target, if `fun i ↦ (c i).toReal * ‖f (x i)‖`
  is summable,
  then `∑' i, (c i).toReal • f (x i) = ∫ x, f x, ∂Measure.sum (fun i ↦ (c i) • .dirac (x i))`.

## Tags

sum of measures, integral, Dirac mass
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {ι X E : Type*} [Countable ι] {mX : SigmaAlgebra X} [NormedAddCommGroup E]
  {μ : ι → Measure X} {f : X → E}

section Integrable

lemma integrable_sum_measure
    (hf : ∀ i, Integrable f (μ i)) (h : Summable (fun i ↦ ∫ x, ‖f x‖ ∂μ i)) :
    Integrable f (Measure.sum μ) := by
  refine ⟨aestronglyMeasurable_sum_measure_iff.mpr fun i ↦ (hf i).aestronglyMeasurable, ?_⟩
  · rw [HasFiniteIntegral, ← (hasSum_lintegral_measure (fun x ↦ ‖f x‖ₑ) μ).tsum_eq]
    refine lt_of_eq_of_lt (tsum_congr ?_) h.tsum_ofReal_lt_top
    intro i
    rw [ofReal_integral_eq_lintegral_ofReal (hf i).norm]
    · simp_rw [ofReal_norm]
    · exact ae_of_all _ fun _ ↦ by positivity

omit [Countable ι] in
lemma Integrable.summable_integral (hf : Integrable f (Measure.sum μ)) :
    Summable (fun i ↦ ∫ x, ‖f x‖ ∂μ i) := by
  convert! ENNReal.summable_toReal (f := fun i ↦ ∫⁻ x, ‖f x‖ₑ ∂μ i) ?_ with i
  · rw [← integral_toReal ?_ (by simp)]
    · simp
    · exact (hf.aestronglyMeasurable.mono_measure (Measure.le_sum _ i)).enorm
  exact ne_of_eq_of_ne (hasSum_lintegral_measure _ μ).tsum_eq hf.2.ne

/-- A function `f` is integrable with respect to a countable sum of measures `Measure.sum μ`
if and only if `f` is integrable with respect to each `μ i` and
the sequence `fun i ↦ ∫ x, ‖f x‖ ∂μ i` is summable. -/
lemma integrable_sum_measure_iff :
    Integrable f (Measure.sum μ) ↔
      (∀ i, Integrable f (μ i)) ∧ Summable (fun i ↦ ∫ x, ‖f x‖ ∂μ i) where
  mp h := ⟨fun i ↦ h.mono_measure (Measure.le_sum _ i), h.summable_integral⟩
  mpr h := integrable_sum_measure h.1 h.2

section Dirac

variable [MeasurableSingletonClass X] {x : ι → X} {c : ι → ℝ≥0∞}

lemma integrable_sum_dirac (hc : ∀ i, c i ≠ ∞) (h : Summable (fun i ↦ (c i).toReal * ‖f (x i)‖)) :
    Integrable f (Measure.sum (fun i ↦ (c i) • .dirac (x i))) :=
  integrable_sum_measure (fun i ↦ (integrable_dirac (by simp)).smul_measure (hc i))
    (by simpa using h)

omit [Countable ι] in
lemma Integrable.summable_of_dirac
    (hf : Integrable f (Measure.sum (fun i ↦ (c i) • .dirac (x i)))) :
    Summable (fun i ↦ (c i).toReal * ‖f (x i)‖) := by
  simpa using hf.summable_integral

/-- A function `f` is integrable with respect to a countable sum of
Dirac masses `Measure.sum (fun i ↦ (c i) • Measure.dirac (x i))` if and only if
the sequence `fun i ↦ (c i).toReal * ‖f (x i)‖` is summable. -/
lemma integrable_sum_dirac_iff (hc : ∀ i, c i ≠ ∞) :
    Integrable f (Measure.sum (fun i ↦ (c i) • .dirac (x i))) ↔
      Summable (fun i ↦ (c i).toReal * ‖f (x i)‖) where
  mp h := h.summable_of_dirac
  mpr h := integrable_sum_dirac hc h

end Dirac

end Integrable

section Integral

variable [NormedSpace ℝ E]

omit [Countable ι] in
/-- If `f` is integrable with respect to `Measure.sum μ`, then the sequence
`fun i ↦ ∫ x, f x ∂μ i` is summable and its sum is `∫ x, f x ∂Measure.sum μ`. -/
theorem hasSum_integral_measure (hf : Integrable f (Measure.sum μ)) :
    HasSum (fun i ↦ ∫ x, f x ∂μ i) (∫ x, f x ∂Measure.sum μ) := by
  have hfi : ∀ i, Integrable f (μ i) := fun i ↦ hf.mono_measure (Measure.le_sum _ _)
  simp only [HasSum, ← integral_finsetSum_measure fun i _ ↦ hfi i]
  refine Metric.nhds_basis_ball.tendsto_right_iff.mpr fun ε ε0 ↦ ?_
  lift ε to ℝ≥0 using ε0.le
  have hf_lt : (∫⁻ x, ‖f x‖ₑ ∂Measure.sum μ) < ∞ := hf.2
  have hmem : ∀ᶠ y in 𝓝 (∫⁻ x, ‖f x‖ₑ ∂Measure.sum μ), (∫⁻ x, ‖f x‖ₑ ∂Measure.sum μ) < y + ε := by
    refine tendsto_id.add tendsto_const_nhds (lt_mem_nhds (α := ℝ≥0∞) <| ENNReal.lt_add_right ?_ ?_)
    exacts [hf_lt.ne, ENNReal.coe_ne_zero.2 (NNReal.coe_ne_zero.1 ε0.ne')]
  refine ((hasSum_lintegral_measure (fun x ↦ ‖f x‖ₑ) μ).eventually hmem).mono fun s hs ↦ ?_
  obtain ⟨ν, hν⟩ : ∃ ν, (∑ i ∈ s, μ i) + ν = Measure.sum μ := by
    refine ⟨Measure.sum fun i : ↥(sᶜ : Set ι) ↦ μ i, ?_⟩
    simpa only [← Measure.sum_coe_finset] using! Measure.sum_add_sum_compl (s : Set ι) μ
  rw [Metric.mem_ball, ← coe_nndist, NNReal.coe_lt_coe, ← ENNReal.coe_lt_coe, ← hν]
  rw [← hν, integrable_add_measure] at hf
  refine (nndist_integral_add_measure_le_lintegral hf.1 hf.2).trans_lt ?_
  rw [← hν, lintegral_add_measure, lintegral_finsetSum_measure] at hs
  exact lt_of_add_lt_add_left hs

omit [Countable ι] in
/-- In a complete target the integrals are summable by comparison with the integrals
of the norms, even for an uncountable family of measures. -/
theorem summable_integral_measure [CompleteSpace E] (hf : Integrable f (Measure.sum μ)) :
    Summable (fun i ↦ ∫ x, f x ∂μ i) :=
  hf.summable_integral.of_norm_bounded fun _ ↦ norm_integral_le_integral_norm f

omit [Countable ι] in
theorem integral_sum_measure [CompleteSpace E] (hf : Integrable f (Measure.sum μ)) :
    ∫ x, f x ∂Measure.sum μ =
      tsum _ _ (summable_integral_measure hf).hasUniqueSum :=
  (hasSum_integral_measure hf).tsum_eq.symm

section Dirac

variable [MeasurableSingletonClass X] {x : ι → X} {c : ι → ℝ≥0∞}

lemma hasSum_integral_sum_dirac [CompleteSpace E] (hc : ∀ i, c i ≠ ∞)
    (hf : Summable (fun i ↦ (c i).toReal * ‖f (x i)‖)) :
    HasSum (fun i ↦ (c i).toReal • f (x i))
      (∫ x, f x ∂Measure.sum (fun i ↦ (c i) • .dirac (x i))) := by
  simpa using hasSum_integral_measure (integrable_sum_dirac hc hf)

open UniformSpace in
private lemma Integrable.hasSum_completedIntegral_sum_dirac (hc : ∀ i, c i ≠ ∞)
    (hf : Integrable f (Measure.sum (fun i ↦ (c i) • .dirac (x i)))) :
    HasSum (Completion.toCompl ∘ fun i ↦ (c i).toReal • f (x i))
      (L1.completedIntegral (hf.toL1 f)) := by
  let T : E →L[ℝ] Completion E := Completion.toComplL
  have hT := T.integrable_comp hf
  have h := hasSum_integral_sum_dirac (f := T ∘ f) (x := x) hc hT.summable_of_dirac
  rw [integral_eq (T ∘ f) hT] at h
  rw [L1.completedIntegral_apply]
  exact h.congr_fun fun i ↦ map_smul T (c i).toReal (f (x i))

/-- The Bochner integral against countably many finite Dirac masses has value `v` exactly
when the function is integrable and its weighted values sum to `v` in the original space.
The norm condition in `integrable_sum_dirac_iff` ensures summability in the completion. -/
lemma hasBochnerIntegral_sum_dirac_iff {v : E} (hc : ∀ i, c i ≠ ∞) :
    HasBochnerIntegral f v (Measure.sum (fun i ↦ (c i) • .dirac (x i))) ↔
      Integrable f (Measure.sum (fun i ↦ (c i) • .dirac (x i))) ∧
        HasSum (fun i ↦ (c i).toReal • f (x i)) v := by
  constructor
  · intro h
    refine ⟨h.integrable, (hasSum_iff_hasSum_compl _ _).mp ?_⟩
    rw [← h.completedIntegral_eq]
    exact h.integrable.hasSum_completedIntegral_sum_dirac hc
  · rintro ⟨hf, hs⟩
    exact ⟨hf, (hf.hasSum_completedIntegral_sum_dirac hc).unique
      ((hasSum_iff_hasSum_compl _ _).mpr hs)⟩

/-- For an integrable function, existence in the target amounts to summability of the
weighted values there, even when the target is incomplete. -/
lemma bochnerIntegralExists_sum_dirac_iff (hc : ∀ i, c i ≠ ∞) :
    BochnerIntegralExists f (Measure.sum (fun i ↦ (c i) • .dirac (x i))) ↔
      Integrable f (Measure.sum (fun i ↦ (c i) • .dirac (x i))) ∧
        Summable (fun i ↦ (c i).toReal • f (x i)) := by
  simp only [BochnerIntegralExists, hasBochnerIntegral_sum_dirac_iff hc, exists_and_left, Summable]

/-- If the sequence `fun i ↦ (c i).toReal * ‖f (x i)‖` is summable, then
`∫ x, f x, ∂Measure.sum (fun i ↦ (c i) • .dirac (x i)) = ∑' i, (c i).toReal • f (x i)`. -/
lemma integral_sum_dirac_eq_tsum [CompleteSpace E] (hc : ∀ i, c i ≠ ∞)
    (hf : Summable (fun i ↦ (c i).toReal * ‖f (x i)‖)) :
    ∫ x, f x ∂Measure.sum (fun i ↦ (c i) • .dirac (x i)) =
      tsum _ _ (hasSum_integral_sum_dirac hc hf).hasUniqueSum :=
  (hasSum_integral_sum_dirac hc hf).tsum_eq.symm

end Dirac

section DiscreteSpace

variable [CompleteSpace E] [MeasurableSingletonClass X] {μ : Measure X}

theorem hasSum_integral_countable [Countable X] (hf : Integrable f μ) :
    HasSum (fun x ↦ μ.real {x} • f x) (∫ x, f x ∂μ) := by
  rw [← Measure.sum_smul_dirac μ] at hf
  simpa only [integral_smul_measure, integral_dirac, Measure.sum_smul_dirac, measureReal_def]
    using hasSum_integral_measure hf

theorem integral_countable [Countable X] (hf : Integrable f μ) :
    ∫ x, f x ∂μ = tsum _ _ (hasSum_integral_countable hf).hasUniqueSum :=
  (hasSum_integral_countable hf).tsum_eq.symm

@[deprecated (since := "2026-03-09")] alias integral_countable' := integral_countable

theorem hasSum_setIntegral_countable (f : X → E) {s : Set X} (hs : s.Countable)
    (hf : IntegrableOn f s μ) :
    HasSum (fun x : s ↦ μ.real {(x : X)} • f x) (∫ x in s, f x ∂μ) := by
  have hi : Countable { x // x ∈ s } := Iff.mpr countable_coe_iff hs
  have hf' : Integrable (fun (x : s) ↦ f x) (Measure.comap Subtype.val μ) := by
    rw [IntegrableOn] at hf
    have hcoe : AEMeasurable ((↑) : s → X) (Measure.comap Subtype.val μ) :=
      measurable_subtype_coe.aemeasurable
    have hfi : Integrable f
        ((Measure.comap Subtype.val μ).map ((↑) : s → X) hcoe) := by
      rw [map_comap_subtype_coe (Countable.measurableSet hs) μ]
      exact hf
    exact (integrable_map_measure (μ := Measure.comap Subtype.val μ)
      (f := ((↑) : s → X)) (g := f) hcoe hfi.aestronglyMeasurable).1 hfi
  rw [← integral_subtype_comap hs.measurableSet]
  refine (hasSum_integral_countable hf').congr_fun fun a ↦ ?_
  simp only [measureReal_def]
  rw [Measure.comap_apply Subtype.val Subtype.coe_injective
    (fun s' hs' ↦ MeasurableSet.subtype_image (Countable.measurableSet hs) hs') _
    (MeasurableSet.singleton a)]
  simp

theorem setIntegral_countable (f : X → E) {s : Set X} (hs : s.Countable) (hf : IntegrableOn f s μ) :
    ∫ x in s, f x ∂μ = tsum _ _ (hasSum_setIntegral_countable f hs hf).hasUniqueSum :=
  (hasSum_setIntegral_countable f hs hf).tsum_eq.symm

theorem setIntegral_finset (s : Finset X) (hf : IntegrableOn f s μ) :
    ∫ x in s, f x ∂μ = ∑ x ∈ s, μ.real {x} • f x := by
  exact (hasSum_setIntegral_countable f s.countable_toSet hf).unique
    (s.hasSum fun x ↦ μ.real {x} • f x)

@[deprecated (since := "2026-03-09")] alias integral_finset := setIntegral_finset

theorem integral_fintype [Fintype X] (hf : Integrable f μ) :
    ∫ x, f x ∂μ = ∑ x, μ.real {x} • f x := by
  -- NB: Integrable f does not follow from Fintype, because the measure itself could be non-finite
  rw [← setIntegral_finset .univ, Finset.coe_univ, Measure.restrict_univ]
  simp [Finset.coe_univ, hf]

@[simp] lemma integral_count [Fintype X] (f : X → E) :
    ∫ x, f x ∂.count = ∑ a, f a := by simp [integral_fintype]

end DiscreteSpace

end Integral

end MeasureTheory
