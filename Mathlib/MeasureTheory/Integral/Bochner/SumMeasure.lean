/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion, Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.EvaluateMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Series
public import Mathlib.MeasureTheory.Integral.Bochner.ChangeMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Countable

/-!
# Integration over sums of measures

The norm condition makes the function integrable for the sum. For existence in an
incomplete target one must additionally check the limit of the series in that target.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {ι X E : Type*} [Countable ι] {mX : SigmaAlgebra X} [NormedAddCommGroup E]
  {μ : ι → Measure X} {f : X → E}

lemma integrable_sum_measure (hf : ∀ i, Integrable f (μ i))
    (h : Summable (fun i ↦ integral (μ i) (fun x ↦ ‖f x‖) (hf i).norm.bochnerIntegralExists)) :
    Integrable f (Measure.sum μ) := by
  refine ⟨aestronglyMeasurable_sum_measure_iff.mpr fun i ↦ (hf i).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, ← (hasSum_lintegral_measure (fun x ↦ ‖f x‖ₑ) μ).tsum_eq]
  refine lt_of_eq_of_lt (tsum_congr ?_) h.tsum_ofReal_lt_top
  intro i
  exact (ofReal_integral_norm_eq_lintegral_enorm (hf i)).symm

omit [Countable ι] in
lemma Integrable.summable_integral (hf : Integrable f (Measure.sum μ)) :
    Summable (fun i ↦ integral (μ i) (fun x ↦ ‖f x‖)
      (hf.mono_measure (Measure.le_sum _ i)).norm.bochnerIntegralExists) := by
  refine (ENNReal.summable_toReal (f := fun i ↦ ∫⁻ x, ‖f x‖ₑ ∂μ i)
    (ne_of_eq_of_ne (hasSum_lintegral_measure _ μ).tsum_eq hf.2.ne)).congr fun i ↦ ?_
  exact (integral_norm_eq_lintegral_enorm (hf.mono_measure (Measure.le_sum _ i))).symm

lemma integrable_sum_measure_iff :
    Integrable f (Measure.sum μ) ↔ ∃ hi : ∀ i, Integrable f (μ i),
      Summable (fun i ↦ integral (μ i) (fun x ↦ ‖f x‖) (hi i).norm.bochnerIntegralExists) where
  mp h := ⟨fun i ↦ h.mono_measure (Measure.le_sum _ i), h.summable_integral⟩
  mpr h := integrable_sum_measure h.choose h.choose_spec

variable [NormedSpace ℝ E]

omit [Countable ι] in
theorem hasSum_integral_measure (hf : BochnerIntegralExists f (Measure.sum μ))
    (hi : ∀ i, BochnerIntegralExists f (μ i)) :
    HasSum (fun i ↦ integral (μ i) f (hi i)) (integral (Measure.sum μ) f hf) :=
  (hasBochnerIntegral_integral hf).hasSum_measure fun i ↦ hasBochnerIntegral_integral (hi i)

omit [Countable ι] in
theorem integral_sum_measure (hf : BochnerIntegralExists f (Measure.sum μ))
    (hi : ∀ i, BochnerIntegralExists f (μ i)) :
    integral (Measure.sum μ) f hf = tsum _ _ (hasSum_integral_measure hf hi).hasUniqueSum :=
  (hasSum_integral_measure hf hi).tsum_eq.symm

section Dirac

variable [MeasurableSingletonClass X] {x : ι → X} {c : ι → ℝ≥0∞}

omit [Countable ι] in
lemma hasBochnerIntegral_sum_dirac_iff {v : E} (hc : ∀ i, c i ≠ ∞) :
    HasBochnerIntegral f v (Measure.sum (fun i ↦ (c i) • .dirac (x i))) ↔
      Integrable f (Measure.sum (fun i ↦ (c i) • .dirac (x i))) ∧
        HasSum (fun i ↦ (c i).toReal • f (x i)) v := by
  have hi (i : ι) := (HasBochnerIntegral.dirac f (x i)).smul_measure (hc i)
  exact ⟨fun h ↦ ⟨h.integrable, h.hasSum_measure hi⟩,
    fun h ↦ (h.1.hasBochnerIntegral_sum_iff hi).mpr h.2⟩

omit [Countable ι] in
lemma bochnerIntegralExists_sum_dirac_iff (hc : ∀ i, c i ≠ ∞) :
    BochnerIntegralExists f (Measure.sum (fun i ↦ (c i) • .dirac (x i))) ↔
      Integrable f (Measure.sum (fun i ↦ (c i) • .dirac (x i))) ∧
        Summable (fun i ↦ (c i).toReal • f (x i)) := by
  simp only [BochnerIntegralExists, hasBochnerIntegral_sum_dirac_iff hc, exists_and_left, Summable]
omit [NormedSpace ℝ E] in
lemma integrable_sum_dirac_iff (hc : ∀ i, c i ≠ ∞) :
    Integrable f (Measure.sum (fun i ↦ (c i) • .dirac (x i))) ↔
      Summable (fun i ↦ (c i).toReal * ‖f (x i)‖) := by
  have h (i : ι) := (HasBochnerIntegral.dirac (fun a ↦ ‖f a‖) (x i)).smul_measure (hc i)
  have hi (i : ι) : Integrable f (c i • Measure.dirac (x i)) :=
    (integrable_dirac (by simp)).smul_measure (hc i)
  rw [integrable_sum_measure_iff]
  constructor
  · rintro ⟨_, hs⟩
    exact hs.congr fun i ↦ (h i).integral_eq
  · exact fun hs ↦ ⟨hi, hs.congr fun i ↦ (h i).integral_eq.symm⟩

omit [NormedSpace ℝ E] in
lemma integrable_sum_dirac (hc : ∀ i, c i ≠ ∞)
    (h : Summable (fun i ↦ (c i).toReal * ‖f (x i)‖)) :
    Integrable f (Measure.sum (fun i ↦ (c i) • .dirac (x i))) :=
  (integrable_sum_dirac_iff hc).mpr h

omit [Countable ι] in
lemma hasSum_integral_sum_dirac (hc : ∀ i, c i ≠ ∞)
    (hf : BochnerIntegralExists f (Measure.sum (fun i ↦ (c i) • .dirac (x i)))) :
    HasSum (fun i ↦ (c i).toReal • f (x i))
      (integral (Measure.sum (fun i ↦ (c i) • .dirac (x i))) f hf) :=
  ((hasBochnerIntegral_sum_dirac_iff hc).mp (hasBochnerIntegral_integral hf)).2

omit [Countable ι] in
lemma integral_sum_dirac_eq_tsum (hc : ∀ i, c i ≠ ∞)
    (hf : BochnerIntegralExists f (Measure.sum (fun i ↦ (c i) • .dirac (x i)))) :
    integral (Measure.sum (fun i ↦ (c i) • .dirac (x i))) f hf =
      tsum _ _ (hasSum_integral_sum_dirac hc hf).hasUniqueSum :=
  (hasSum_integral_sum_dirac hc hf).tsum_eq.symm

end Dirac

/-- On a countable set, integrability ensures that every atom of infinite mass
has zero value, so that only finite masses contribute. -/
theorem hasBochnerIntegral_countable_iff [MeasurableSingletonClass X]
    {μ : Measure X} {s : Set X} (hs : s.Countable) (hf : IntegrableOn f s μ) {v : E} :
    HasBochnerIntegral f v (μ.restrict s) ↔ HasSum (fun x : s ↦ μ.real {x.val} • f x.val) v := by
  have : Countable s := countable_coe_iff.mpr hs
  have he : μ.restrict s = Measure.sum fun x : s ↦ μ.restrict {x.val} := by
    rw [← Measure.restrict_iUnion (fun i j hij ↦ Set.disjoint_singleton.mpr
      (fun he ↦ hij (Subtype.ext he))) (fun x ↦ measurableSet_singleton x.val)]
    congr 1
    ext x
    simp
  rw [IntegrableOn, he] at hf
  rw [he]
  refine hf.hasBochnerIntegral_sum_iff fun x ↦ ?_
  by_cases hx : μ {x.val} = ∞
  · have hi : Integrable f (μ.restrict {x.val}) :=
      hf.mono_measure (Measure.le_sum (fun y : s ↦ μ.restrict {y.val}) x)
    rw [Measure.restrict_singleton, hx] at hi
    have hzero := integrable_top_smul_measure_iff.mp hi
    have hfx : f x.val = 0 := by simpa [Filter.EventuallyEq, ae_dirac_eq] using hzero
    exact (hasBochnerIntegral_singleton_of_measure_eq_top hx (ae_eq_dirac f)).mpr
      ⟨hfx, by rw [hfx, smul_zero]⟩
  · exact HasBochnerIntegral.singleton f _ hx

section DiscreteSpace

variable [MeasurableSingletonClass X] {μ : Measure X}

theorem hasSum_setIntegral_countable (f : X → E) {s : Set X} (hs : s.Countable)
    (hf : BochnerIntegralExists f (μ.restrict s)) :
    HasSum (fun x : s ↦ μ.real {x.val} • f x.val) (integral (μ.restrict s) f hf) :=
  (hasBochnerIntegral_countable_iff hs hf.integrable).mp (hasBochnerIntegral_integral hf)

theorem setIntegral_countable (f : X → E) {s : Set X} (hs : s.Countable)
    (hf : BochnerIntegralExists f (μ.restrict s)) :
    integral (μ.restrict s) f hf = tsum _ _ (hasSum_setIntegral_countable f hs hf).hasUniqueSum :=
  (hasSum_setIntegral_countable f hs hf).tsum_eq.symm

theorem hasSum_integral_countable [Countable X] (hf : BochnerIntegralExists f μ) :
    HasSum (fun x ↦ μ.real {x} • f x) (integral μ f hf) := by
  have h : HasBochnerIntegral f (integral μ f hf) (μ.restrict univ) := by
    rw [Measure.restrict_univ]
    exact hasBochnerIntegral_integral hf
  exact (Equiv.Set.univ X).hasSum_iff.mp
    ((hasBochnerIntegral_countable_iff countable_univ h.integrable).mp h)

theorem integral_countable [Countable X] (hf : BochnerIntegralExists f μ) :
    integral μ f hf = tsum _ _ (hasSum_integral_countable hf).hasUniqueSum :=
  (hasSum_integral_countable hf).tsum_eq.symm

theorem HasBochnerIntegral.finset (s : Finset X) (hf : IntegrableOn f s μ) :
    HasBochnerIntegral f (∑ x ∈ s, μ.real {x} • f x) (μ.restrict s) :=
  (hasBochnerIntegral_countable_iff s.countable_toSet hf).mpr
    (s.hasSum fun x ↦ μ.real {x} • f x)

theorem setIntegral_finset (s : Finset X) (hf : IntegrableOn f s μ) :
    integral (μ.restrict s) f (HasBochnerIntegral.finset s hf).bochnerIntegralExists =
      ∑ x ∈ s, μ.real {x} • f x :=
  (HasBochnerIntegral.finset s hf).integral_eq

theorem HasBochnerIntegral.fintype [Fintype X] (hf : Integrable f μ) :
    HasBochnerIntegral f (∑ x, μ.real {x} • f x) μ := by
  have hi : IntegrableOn f (Finset.univ : Finset X) μ := hf.integrableOn
  simpa only [Finset.coe_univ, Measure.restrict_univ] using HasBochnerIntegral.finset _ hi

theorem integral_fintype [Fintype X] (hf : Integrable f μ) :
    integral μ f (HasBochnerIntegral.fintype hf).bochnerIntegralExists =
      ∑ x, μ.real {x} • f x :=
  (HasBochnerIntegral.fintype hf).integral_eq

@[simp] lemma integral_count [Fintype X] (f : X → E) :
    integral Measure.count f
      (HasBochnerIntegral.fintype (Integrable.of_finite ..)).bochnerIntegralExists =
      ∑ x, f x := by
  rw [integral_fintype (Integrable.of_finite ..)]
  simp [measureReal_def]

end DiscreteSpace

end MeasureTheory
