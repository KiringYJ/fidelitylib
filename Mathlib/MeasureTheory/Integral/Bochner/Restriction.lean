/-
Copyright (c) 2020 Zhouhang Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhouhang Zhou, Yury Kudryashov, Yi-Jing Tseng
-/
module

public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.MeasureTheory.Integral.Bochner.CheckedBasic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Bochner integrals on restrictions

The domain of `∫ x in s, f x ∂μ` is exactly `BochnerIntegralExists f (μ.restrict s)`.
For a complete target this is equivalent to `IntegrableOn f s μ`. In an incomplete target
the integral on a union can exist by cancellation while neither piece has an integral in
the target. The splitting formulas use the values on the actual pieces.

For a null-measurable set, `hasBochnerIntegral_indicator_iff₀` identifies the relation
on the restriction with that for the indicator on the whole space. A change on a null set
preserves both the domain and the value.
-/

@[expose] public section

assert_not_exists InnerProductSpace

open Filter Function MeasureTheory Set
open scoped ENNReal Finset

variable {X Y E : Type*}

namespace MeasureTheory

variable {mX : SigmaAlgebra X}

section NormedAddCommGroup

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : X → E} {s t : Set X} {μ : Measure X}
  {v w : E}

theorem HasBochnerIntegral.congr_set (hf : HasBochnerIntegral f v (μ.restrict s))
    (hst : s =ᵐ[μ] t) : HasBochnerIntegral f v (μ.restrict t) := by
  rwa [← Measure.restrict_congr_set hst]

theorem BochnerIntegralExists.congr_set (hf : BochnerIntegralExists f (μ.restrict s))
    (hst : s =ᵐ[μ] t) : BochnerIntegralExists f (μ.restrict t) :=
  (hf.choose_spec.congr_set hst).bochnerIntegralExists

theorem setIntegral_congr_ae₀ (hs : NullMeasurableSet s μ) (h : ∀ᵐ x ∂μ, x ∈ s → f x = g x)
    (hf : BochnerIntegralExists f (μ.restrict s) := by bochner_integral_exists) :
    integral (μ.restrict s) f hf =
      integral (μ.restrict s) g (hf.congr ((ae_restrict_iff'₀ hs).2 h)) :=
  integral_congr_ae ((ae_restrict_iff'₀ hs).2 h) hf

theorem setIntegral_congr_fun₀ (hs : NullMeasurableSet s μ) (h : EqOn f g s)
    (hf : BochnerIntegralExists f (μ.restrict s) := by bochner_integral_exists) :
    integral (μ.restrict s) f hf =
      integral (μ.restrict s) g (hf.congr ((ae_restrict_iff'₀ hs).2 (.of_forall h))) :=
  setIntegral_congr_ae₀ hs (.of_forall h) hf

theorem setIntegral_congr_ae (hs : MeasurableSet s) (h : ∀ᵐ x ∂μ, x ∈ s → f x = g x)
    (hf : BochnerIntegralExists f (μ.restrict s) := by bochner_integral_exists) :
    integral (μ.restrict s) f hf =
      integral (μ.restrict s) g (hf.congr ((ae_restrict_iff' hs).2 h)) :=
  integral_congr_ae ((ae_restrict_iff' hs).2 h) hf

theorem setIntegral_congr_fun (hs : MeasurableSet s) (h : EqOn f g s)
    (hf : BochnerIntegralExists f (μ.restrict s) := by bochner_integral_exists) :
    integral (μ.restrict s) f hf =
      integral (μ.restrict s) g (hf.congr ((ae_restrict_iff' hs).2 (.of_forall h))) :=
  setIntegral_congr_ae hs (.of_forall h) hf

theorem setIntegral_congr_set (hst : s =ᵐ[μ] t)
    (hf : BochnerIntegralExists f (μ.restrict s) := by bochner_integral_exists) :
    integral (μ.restrict s) f hf = integral (μ.restrict t) f (hf.congr_set hst) :=
  ((hasBochnerIntegral_integral hf).congr_set hst).integral_eq.symm

namespace HasBochnerIntegral

theorem union₀ (hs : HasBochnerIntegral f v (μ.restrict s))
    (ht : HasBochnerIntegral f w (μ.restrict t)) (hst : AEDisjoint μ s t)
    (hmt : NullMeasurableSet t μ) : HasBochnerIntegral f (v + w) (μ.restrict (s ∪ t)) := by
  rw [Measure.restrict_union₀ hst hmt]
  exact hs.add_measure ht

theorem sdiff₀ (hs : HasBochnerIntegral f v (μ.restrict s))
    (ht : HasBochnerIntegral f w (μ.restrict t)) (hmt : NullMeasurableSet t μ) (hts : t ⊆ s) :
    HasBochnerIntegral f (v - w) (μ.restrict (s \ t)) := by
  have he : μ.restrict (s \ t) + μ.restrict t = μ.restrict s := by
    rw [← Measure.restrict_union₀ disjoint_sdiff_self_left.aedisjoint hmt,
      sdiff_union_of_subset hts]
  rw [← he] at hs
  exact hs.left_of_add_measure ht

theorem inter_add_sdiff₀ (ht : NullMeasurableSet t μ)
    (hi : HasBochnerIntegral f v (μ.restrict (s ∩ t)))
    (hd : HasBochnerIntegral f w (μ.restrict (s \ t))) :
    HasBochnerIntegral f (v + w) (μ.restrict s) := by
  rw [← Measure.restrict_inter_add_sdiff₀ s ht]
  exact hi.add_measure hd

theorem add_compl₀ (hs : NullMeasurableSet s μ) (hi : HasBochnerIntegral f v (μ.restrict s))
    (hc : HasBochnerIntegral f w (μ.restrict sᶜ)) : HasBochnerIntegral f (v + w) μ := by
  simpa only [union_compl_self, Measure.restrict_univ] using
    hi.union₀ hc disjoint_compl_right.aedisjoint hs.compl

theorem compl₀ (hf : HasBochnerIntegral f v μ) (hs : NullMeasurableSet s μ)
    (hi : HasBochnerIntegral f w (μ.restrict s)) :
    HasBochnerIntegral f (v - w) (μ.restrict sᶜ) := by
  have he : μ.restrict s + μ.restrict sᶜ = μ := by
    rw [← Measure.restrict_union₀ disjoint_compl_right.aedisjoint hs.compl,
      union_compl_self, Measure.restrict_univ]
  rw [← he] at hf
  exact hf.right_of_add_measure hi

theorem empty : HasBochnerIntegral f 0 (μ.restrict ∅) := by
  rw [Measure.restrict_empty]
  exact hasBochnerIntegral_zero_measure _

theorem univ_iff : HasBochnerIntegral f v (μ.restrict univ) ↔ HasBochnerIntegral f v μ := by
  rw [Measure.restrict_univ]

theorem biUnion_finset {ι : Type*} {s : ι → Set X} {z : ι → E} (t : Finset ι)
    (hs : ∀ i ∈ t, MeasurableSet (s i)) (hd : Set.Pairwise (↑t) (Disjoint on s))
    (hf : ∀ i ∈ t, HasBochnerIntegral f (z i) (μ.restrict (s i))) :
    HasBochnerIntegral f (∑ i ∈ t, z i) (μ.restrict (⋃ i ∈ t, s i)) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, Finset.sum_empty]
    exact empty
  | @insert i t hi ih =>
    simp only [Finset.coe_insert, Finset.forall_mem_insert, Set.pairwise_insert,
      Finset.set_biUnion_insert, Finset.sum_insert hi] at hs hf hd ⊢
    refine hf.1.union (ih hs.2 hd.1 hf.2) ?_ (Finset.measurableSet_biUnion _ hs.2)
    simp only [disjoint_iUnion_right]
    exact fun j hj ↦ (hd.2 j hj (ne_of_mem_of_not_mem hj hi).symm).1

theorem iUnion_fintype {ι : Type*} [Fintype ι] {s : ι → Set X} {z : ι → E}
    (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Disjoint on s))
    (hf : ∀ i, HasBochnerIntegral f (z i) (μ.restrict (s i))) :
    HasBochnerIntegral f (∑ i, z i) (μ.restrict (⋃ i, s i)) := by
  simpa using biUnion_finset (z := z) Finset.univ (fun i _ ↦ hs i)
    (fun _ _ _ _ hij ↦ hd hij) (fun i _ ↦ hf i)

end HasBochnerIntegral

theorem setIntegral_union₀ (hst : AEDisjoint μ s t) (ht : NullMeasurableSet t μ)
    (hf : BochnerIntegralExists f (μ.restrict s))
    (hg : BochnerIntegralExists f (μ.restrict t)) :
    integral (μ.restrict (s ∪ t)) f
      (hf.choose_spec.union₀ hg.choose_spec hst ht).bochnerIntegralExists =
      integral (μ.restrict s) f hf + integral (μ.restrict t) f hg :=
  ((hasBochnerIntegral_integral hf).union₀ (hasBochnerIntegral_integral hg) hst ht).integral_eq

theorem setIntegral_sdiff₀ (ht : NullMeasurableSet t μ)
    (hf : BochnerIntegralExists f (μ.restrict s)) (hts : t ⊆ s)
    (hg : BochnerIntegralExists f (μ.restrict t)) :
    integral (μ.restrict (s \ t)) f
      (hf.choose_spec.sdiff₀ hg.choose_spec ht hts).bochnerIntegralExists =
      integral (μ.restrict s) f hf - integral (μ.restrict t) f hg :=
  ((hasBochnerIntegral_integral hf).sdiff₀ (hasBochnerIntegral_integral hg)
    ht hts).integral_eq

theorem integral_inter_add_sdiff₀ (ht : NullMeasurableSet t μ)
    (hi : BochnerIntegralExists f (μ.restrict (s ∩ t)))
    (hd : BochnerIntegralExists f (μ.restrict (s \ t))) :
    integral (μ.restrict (s ∩ t)) f hi + integral (μ.restrict (s \ t)) f hd =
      integral (μ.restrict s) f
        (HasBochnerIntegral.inter_add_sdiff₀ ht
          hi.choose_spec hd.choose_spec).bochnerIntegralExists :=
  (HasBochnerIntegral.inter_add_sdiff₀ ht (hasBochnerIntegral_integral hi)
    (hasBochnerIntegral_integral hd)).integral_eq.symm

theorem integral_add_compl₀ (hs : NullMeasurableSet s μ)
    (hi : BochnerIntegralExists f (μ.restrict s))
    (hc : BochnerIntegralExists f (μ.restrict sᶜ)) :
    integral (μ.restrict s) f hi + integral (μ.restrict sᶜ) f hc =
      integral μ f (HasBochnerIntegral.add_compl₀ hs
        hi.choose_spec hc.choose_spec).bochnerIntegralExists :=
  (HasBochnerIntegral.add_compl₀ hs (hasBochnerIntegral_integral hi)
    (hasBochnerIntegral_integral hc)).integral_eq.symm

theorem setIntegral_compl₀ (hs : NullMeasurableSet s μ)
    (hf : BochnerIntegralExists f μ) (hi : BochnerIntegralExists f (μ.restrict s)) :
    integral (μ.restrict sᶜ) f
      (hf.choose_spec.compl₀ hs hi.choose_spec).bochnerIntegralExists =
      integral μ f hf - integral (μ.restrict s) f hi :=
  ((hasBochnerIntegral_integral hf).compl₀ hs (hasBochnerIntegral_integral hi)).integral_eq

theorem setIntegral_union (hst : Disjoint s t) (ht : MeasurableSet t)
    (hf : BochnerIntegralExists f (μ.restrict s))
    (hg : BochnerIntegralExists f (μ.restrict t)) :
    integral (μ.restrict (s ∪ t)) f
      (hf.choose_spec.union hg.choose_spec hst ht).bochnerIntegralExists =
      integral (μ.restrict s) f hf + integral (μ.restrict t) f hg :=
  ((hasBochnerIntegral_integral hf).union (hasBochnerIntegral_integral hg) hst ht).integral_eq

theorem setIntegral_sdiff (ht : MeasurableSet t)
    (hf : BochnerIntegralExists f (μ.restrict s)) (hts : t ⊆ s)
    (hg : BochnerIntegralExists f (μ.restrict t)) :
    integral (μ.restrict (s \ t)) f
      (hf.choose_spec.sdiff₀ hg.choose_spec ht.nullMeasurableSet hts).bochnerIntegralExists =
      integral (μ.restrict s) f hf - integral (μ.restrict t) f hg :=
  ((hasBochnerIntegral_integral hf).sdiff₀ (hasBochnerIntegral_integral hg)
    ht.nullMeasurableSet hts).integral_eq

theorem integral_inter_add_sdiff (ht : MeasurableSet t)
    (hi : BochnerIntegralExists f (μ.restrict (s ∩ t)))
    (hd : BochnerIntegralExists f (μ.restrict (s \ t))) :
    integral (μ.restrict (s ∩ t)) f hi + integral (μ.restrict (s \ t)) f hd =
      integral (μ.restrict s) f
        (HasBochnerIntegral.inter_add_sdiff₀ ht.nullMeasurableSet
          hi.choose_spec hd.choose_spec).bochnerIntegralExists :=
  (HasBochnerIntegral.inter_add_sdiff₀ ht.nullMeasurableSet (hasBochnerIntegral_integral hi)
    (hasBochnerIntegral_integral hd)).integral_eq.symm

theorem integral_add_compl (hs : MeasurableSet s)
    (hi : BochnerIntegralExists f (μ.restrict s))
    (hc : BochnerIntegralExists f (μ.restrict sᶜ)) :
    integral (μ.restrict s) f hi + integral (μ.restrict sᶜ) f hc =
      integral μ f (HasBochnerIntegral.add_compl₀ hs.nullMeasurableSet
        hi.choose_spec hc.choose_spec).bochnerIntegralExists :=
  (HasBochnerIntegral.add_compl₀ hs.nullMeasurableSet (hasBochnerIntegral_integral hi)
    (hasBochnerIntegral_integral hc)).integral_eq.symm

theorem setIntegral_compl (hs : MeasurableSet s)
    (hf : BochnerIntegralExists f μ) (hi : BochnerIntegralExists f (μ.restrict s)) :
    integral (μ.restrict sᶜ) f
      (hf.choose_spec.compl₀ hs.nullMeasurableSet hi.choose_spec).bochnerIntegralExists =
      integral μ f hf - integral (μ.restrict s) f hi :=
  ((hasBochnerIntegral_integral hf).compl₀ hs.nullMeasurableSet
    (hasBochnerIntegral_integral hi)).integral_eq

theorem setIntegral_empty :
    integral (μ.restrict ∅) f HasBochnerIntegral.empty.bochnerIntegralExists = 0 :=
  HasBochnerIntegral.empty.integral_eq

theorem setIntegral_univ (h : BochnerIntegralExists f μ) :
    integral (μ.restrict univ) f
      (HasBochnerIntegral.univ_iff.mpr h.choose_spec).bochnerIntegralExists = integral μ f h :=
  (HasBochnerIntegral.univ_iff.mpr (hasBochnerIntegral_integral h)).integral_eq

lemma integral_eq_setIntegral (hs : ∀ᵐ x ∂μ, x ∈ s) (f : X → E)
    (hf : BochnerIntegralExists f μ := by bochner_integral_exists) :
    integral μ f hf = integral (μ.restrict s) f
      (by rwa [Measure.restrict_eq_self_of_ae_mem hs]) := by
  symm
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  rw [Measure.restrict_eq_self_of_ae_mem hs]
  exact hasBochnerIntegral_integral hf

/-- On a null-measurable event, indicator and restriction agree in domain and value. -/
theorem hasBochnerIntegral_indicator_iff₀ (hs : NullMeasurableSet s μ) :
    HasBochnerIntegral (s.indicator f) v μ ↔ HasBochnerIntegral f v (μ.restrict s) := by
  have hz : HasBochnerIntegral (s.indicator f) 0 (μ.restrict sᶜ) := by
    apply HasBochnerIntegral.zero.congr
    filter_upwards [ae_restrict_mem₀ hs.compl] with x hx using (indicator_of_notMem hx f).symm
  have he : s.indicator f =ᵐ[μ.restrict s] f := by
    filter_upwards [ae_restrict_mem₀ hs] with x hx using indicator_of_mem hx _
  constructor
  · intro h
    have hd := h.compl₀ hs.compl hz
    rw [compl_compl, sub_zero] at hd
    exact hd.congr he
  · intro h
    simpa only [add_zero] using HasBochnerIntegral.add_compl₀ hs (h.congr he.symm) hz

theorem hasBochnerIntegral_indicator_iff (hs : MeasurableSet s) :
    HasBochnerIntegral (s.indicator f) v μ ↔ HasBochnerIntegral f v (μ.restrict s) :=
  hasBochnerIntegral_indicator_iff₀ hs.nullMeasurableSet

theorem bochnerIntegralExists_indicator_iff (hs : MeasurableSet s) :
    BochnerIntegralExists (s.indicator f) μ ↔ BochnerIntegralExists f (μ.restrict s) :=
  exists_congr fun _ ↦ hasBochnerIntegral_indicator_iff hs

theorem HasBochnerIntegral.indicator (h : HasBochnerIntegral f v (μ.restrict s))
    (hs : MeasurableSet s) : HasBochnerIntegral (s.indicator f) v μ :=
  (hasBochnerIntegral_indicator_iff hs).mpr h

theorem BochnerIntegralExists.indicator (h : BochnerIntegralExists f (μ.restrict s))
    (hs : MeasurableSet s) : BochnerIntegralExists (s.indicator f) μ :=
  (bochnerIntegralExists_indicator_iff hs).mpr h

theorem integral_indicator (hs : MeasurableSet s)
    (hf : BochnerIntegralExists f (μ.restrict s) := by bochner_integral_exists) :
    integral μ (s.indicator f) (hf.indicator hs) = integral (μ.restrict s) f hf :=
  ((hasBochnerIntegral_integral hf).indicator hs).integral_eq

theorem integral_indicator₀ (hs : NullMeasurableSet s μ)
    (hf : BochnerIntegralExists f (μ.restrict s) := by bochner_integral_exists) :
    integral μ (s.indicator f)
        ((hasBochnerIntegral_indicator_iff₀ hs).mpr hf.choose_spec).bochnerIntegralExists =
      integral (μ.restrict s) f hf :=
  ((hasBochnerIntegral_indicator_iff₀ hs).mpr (hasBochnerIntegral_integral hf)).integral_eq

theorem hasBochnerIntegral_restrict_indicator_iff (ht : MeasurableSet t) :
    HasBochnerIntegral (t.indicator f) v (μ.restrict s) ↔
      HasBochnerIntegral f v (μ.restrict (s ∩ t)) := by
  rw [hasBochnerIntegral_indicator_iff ht, Measure.restrict_restrict ht, Set.inter_comm]

theorem setIntegral_indicator (ht : MeasurableSet t)
    (hf : BochnerIntegralExists f (μ.restrict (s ∩ t)) := by bochner_integral_exists) :
    integral (μ.restrict s) (t.indicator f)
        ((hasBochnerIntegral_restrict_indicator_iff ht).mpr hf.choose_spec).bochnerIntegralExists =
      integral (μ.restrict (s ∩ t)) f hf :=
  ((hasBochnerIntegral_restrict_indicator_iff ht).mpr (hasBochnerIntegral_integral hf)).integral_eq

theorem HasBochnerIntegral.piecewise [DecidablePred (· ∈ s)] (hs : MeasurableSet s)
    (hf : HasBochnerIntegral f v (μ.restrict s)) (hg : HasBochnerIntegral g w (μ.restrict sᶜ)) :
    HasBochnerIntegral (s.piecewise f g) (v + w) μ := by
  rw [← Set.indicator_add_compl_eq_piecewise]
  exact (hf.indicator hs).add (hg.indicator hs.compl)

theorem integral_piecewise [DecidablePred (· ∈ s)] (hs : MeasurableSet s)
    (hf : BochnerIntegralExists f (μ.restrict s)) (hg : BochnerIntegralExists g (μ.restrict sᶜ)) :
    integral μ (s.piecewise f g)
        (HasBochnerIntegral.piecewise hs hf.choose_spec hg.choose_spec).bochnerIntegralExists =
      integral (μ.restrict s) f hf + integral (μ.restrict sᶜ) g hg :=
  (HasBochnerIntegral.piecewise hs (hasBochnerIntegral_integral hf)
    (hasBochnerIntegral_integral hg)).integral_eq

/-- Only the inner integrals on the event are needed for a parameterized indicator. -/
theorem hasBochnerIntegral_indicator₂ {mY : SigmaAlgebra Y} {ν : Measure Y} {f : X → Y → E}
    {u : X → E} (hi : ∀ x ∈ s, HasBochnerIntegral (f x) (u x) ν) (x : X) :
    HasBochnerIntegral (fun y ↦ s.indicator (f · y) x) (s.indicator u x) ν := by
  by_cases hx : x ∈ s
  · simpa only [indicator_of_mem hx] using hi x hx
  · simp only [indicator_of_notMem hx]
    exact HasBochnerIntegral.zero

lemma integral_integral_indicator {mY : SigmaAlgebra Y} {ν : Measure Y} (f : X → Y → E)
    {u : X → E} (hs : MeasurableSet s) (hi : ∀ x ∈ s, HasBochnerIntegral (f x) (u x) ν)
    (hu : BochnerIntegralExists u (μ.restrict s)) :
    integral μ (fun x ↦ integral ν (fun y ↦ s.indicator (f · y) x)
        (hasBochnerIntegral_indicator₂ hi x).bochnerIntegralExists)
        ((hu.indicator hs).congr (.of_forall fun x ↦
          (hasBochnerIntegral_indicator₂ hi x).integral_eq.symm)) =
      integral (μ.restrict s) u hu := by
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  exact ((hasBochnerIntegral_integral hu).indicator hs).congr
    (.of_forall fun x ↦ (hasBochnerIntegral_indicator₂ hi x).integral_eq.symm)

/-- The integral over a finite disjoint union is the sum of the specified integrals. -/
theorem hasBochnerIntegral_biUnion_finset {ι : Type*} (t : Finset ι) {s : ι → Set X}
    (hs : ∀ i ∈ t, MeasurableSet (s i)) (hd : Set.Pairwise (↑t) (Disjoint on s))
    (h : ∀ i ∈ t, BochnerIntegralExists f (μ.restrict (s i))) :
    HasBochnerIntegral f (∑ i : t, integral (μ.restrict (s i)) f (h i i.property))
      (μ.restrict (⋃ i ∈ t, s i)) := by
  have he : (⋃ i ∈ t, s i) = ⋃ i : t, s i := by ext x; simp
  rw [he]
  exact HasBochnerIntegral.iUnion_fintype (s := fun i : t ↦ s i)
    (fun i ↦ hs _ i.property) (fun i j hij ↦ hd i.property j.property
      (fun he ↦ hij (Subtype.ext he))) (fun i ↦ hasBochnerIntegral_integral (h i i.property))

theorem integral_biUnion_finset {ι : Type*} (t : Finset ι) {s : ι → Set X}
    (hs : ∀ i ∈ t, MeasurableSet (s i)) (hd : Set.Pairwise (↑t) (Disjoint on s))
    (h : ∀ i ∈ t, BochnerIntegralExists f (μ.restrict (s i))) :
    integral (μ.restrict (⋃ i ∈ t, s i)) f
        (hasBochnerIntegral_biUnion_finset t hs hd h).bochnerIntegralExists =
      ∑ i : t, integral (μ.restrict (s i)) f (h i i.property) :=
  (hasBochnerIntegral_biUnion_finset t hs hd h).integral_eq

theorem integral_iUnion_fintype {ι : Type*} [Fintype ι] {s : ι → Set X}
    (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Disjoint on s))
    (h : ∀ i, BochnerIntegralExists f (μ.restrict (s i))) :
    integral (μ.restrict (⋃ i, s i)) f
        (HasBochnerIntegral.iUnion_fintype hs hd
          (fun i ↦ (h i).choose_spec)).bochnerIntegralExists =
      ∑ i, integral (μ.restrict (s i)) f (h i) :=
  (HasBochnerIntegral.iUnion_fintype hs hd (fun i ↦ hasBochnerIntegral_integral (h i))).integral_eq

/-- Constants have a finite-mass formula in any normed space. On an event of infinite
mass the zero function is still covered by `integral_zero`. -/
theorem hasBochnerIntegral_const_restrict (c : E) (hs : μ s ≠ ∞) :
    HasBochnerIntegral (fun _ ↦ c) (μ.real s • c) (μ.restrict s) := by
  have : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hs.lt_top⟩
  simpa only [measureReal_restrict_apply_univ] using
    (hasBochnerIntegral_const (μ := μ.restrict s) c)

theorem setIntegral_const (c : E) (hs : μ s ≠ ∞ := by finiteness) :
    integral (μ.restrict s) (fun _ ↦ c)
      (hasBochnerIntegral_const_restrict c hs).bochnerIntegralExists = μ.real s • c :=
  (hasBochnerIntegral_const_restrict c hs).integral_eq

@[simp]
theorem integral_indicator_const (e : E) (hs : MeasurableSet s) (hμs : μ s ≠ ∞ := by finiteness) :
    integral μ (s.indicator (fun _ ↦ e))
      ((hasBochnerIntegral_const_restrict e hμs).indicator hs).bochnerIntegralExists =
        μ.real s • e :=
  ((hasBochnerIntegral_const_restrict e hμs).indicator hs).integral_eq

theorem hasBochnerIntegral_one_restrict (hs : μ s ≠ ∞) :
    HasBochnerIntegral (fun _ ↦ (1 : ℝ)) (μ.real s) (μ.restrict s) := by
  simpa only [smul_eq_mul, mul_one] using hasBochnerIntegral_const_restrict (1 : ℝ) hs

@[simp]
theorem integral_indicator_one (hs : MeasurableSet s) (hμs : μ s ≠ ∞ := by finiteness) :
    integral μ (s.indicator 1)
      ((hasBochnerIntegral_one_restrict hμs).indicator hs).bochnerIntegralExists = μ.real s :=
  ((hasBochnerIntegral_one_restrict hμs).indicator hs).integral_eq

theorem setIntegral_one_eq_measureReal (hs : μ s ≠ ∞ := by finiteness) :
    integral (μ.restrict s) (fun _ ↦ (1 : ℝ))
        (hasBochnerIntegral_one_restrict hs).bochnerIntegralExists = μ.real s :=
  (hasBochnerIntegral_one_restrict hs).integral_eq

theorem ofReal_setIntegral_one_of_measure_ne_top (hs : μ s ≠ ∞ := by finiteness) :
    ENNReal.ofReal (integral (μ.restrict s) (fun _ ↦ (1 : ℝ))
      (hasBochnerIntegral_one_restrict hs).bochnerIntegralExists) = μ s := by
  rw [setIntegral_one_eq_measureReal hs, measureReal_def, ENNReal.ofReal_toReal hs]

theorem ofReal_setIntegral_one (μ : Measure X) [IsFiniteMeasure μ] (s : Set X) :
    ENNReal.ofReal (∫ _ in s, (1 : ℝ) ∂μ) = μ s :=
  ofReal_setIntegral_one_of_measure_ne_top (measure_ne_top _ _)

/-- Inclusion-exclusion for a possibly incomplete target. Certify the integrals of
all nonempty intersections, since integrability on the individual sets does not
determine values on those intersections. -/
theorem HasBochnerIntegral.biUnion_eq_sum_powerset {ι : Type*} {t : Finset ι}
    {s : ι → Set X} {z : Finset ι → E} (hs : ∀ i ∈ t, MeasurableSet (s i))
    (hz : ∀ u ∈ t.powerset.filter (·.Nonempty),
      HasBochnerIntegral f (z u) (μ.restrict (⋂ i ∈ u, s i))) :
    HasBochnerIntegral f (∑ u ∈ t.powerset with u.Nonempty, (-1 : ℝ) ^ (#u + 1) • z u)
      (μ.restrict (⋃ i ∈ t, s i)) := by
  apply (hasBochnerIntegral_indicator_iff (Finset.measurableSet_biUnion _ hs)).mp
  have he : Set.indicator (⋃ i ∈ t, s i) f =
      ∑ u ∈ t.powerset with u.Nonempty,
        (-1 : ℝ) ^ (#u + 1) • Set.indicator (⋂ i ∈ u, s i) f := by
    ext x
    rw [Finset.sum_apply]
    convert! Finset.indicator_biUnion_eq_sum_powerset t s f x with u hu
    rw [Pi.smul_apply]
    norm_cast
  rw [he]
  refine HasBochnerIntegral.sum fun u hu ↦ ?_
  exact ((hz u hu).indicator (u.measurableSet_biInter fun i hi ↦
    hs i (Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1 hi))).smul _

theorem integral_biUnion_eq_sum_powerset {ι : Type*} {t : Finset ι}
    {s : ι → Set X} {z : Finset ι → E} (hs : ∀ i ∈ t, MeasurableSet (s i))
    (hz : ∀ u ∈ t.powerset.filter (·.Nonempty),
      HasBochnerIntegral f (z u) (μ.restrict (⋂ i ∈ u, s i)))
    {hU : BochnerIntegralExists f (μ.restrict (⋃ i ∈ t, s i))} :
    integral _ f hU = ∑ u ∈ t.powerset with u.Nonempty, (-1 : ℝ) ^ (#u + 1) • z u := by
  apply (integral_eq_iff_hasBochnerIntegral hU).mpr
  exact HasBochnerIntegral.biUnion_eq_sum_powerset (z := z) hs hz

/-- **Inclusion-exclusion principle** for the measure of a union of sets of finite measure.

The measure of the union of the `s i` over `i ∈ t` is the alternating sum of the measures of the
intersections of the `s i`. -/
theorem measureReal_biUnion_eq_sum_powerset {ι : Type*} {t : Finset ι} {s : ι → Set X}
    (hs : ∀ i ∈ t, MeasurableSet (s i)) (hf : ∀ i ∈ t, μ (s i) ≠ ∞ := by finiteness) :
    μ.real (⋃ i ∈ t, s i) = ∑ u ∈ t.powerset with u.Nonempty,
      (-1 : ℝ) ^ (#u + 1) * μ.real (⋂ i ∈ u, s i) := by
  have H : HasBochnerIntegral (fun _ ↦ (1 : ℝ))
      (∑ u ∈ t.powerset with u.Nonempty, (-1 : ℝ) ^ (#u + 1) • μ.real (⋂ i ∈ u, s i))
      (μ.restrict (⋃ i ∈ t, s i)) := by
    apply HasBochnerIntegral.biUnion_eq_sum_powerset (z := fun u ↦ μ.real (⋂ i ∈ u, s i)) hs
    intro u hu
    obtain ⟨hu, i, hi⟩ := Finset.mem_filter.mp hu
    exact hasBochnerIntegral_one_restrict
      (ne_top_of_le_ne_top (hf i (Finset.mem_powerset.mp hu hi))
        (measure_mono (biInter_subset_of_mem hi)))
  exact (hasBochnerIntegral_one_restrict (measure_biUnion_ne_top t.finite_toSet hf)).unique H

end NormedAddCommGroup

end MeasureTheory
