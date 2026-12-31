/-
Copyright (c) 2027 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.Probability.Kernel.Disintegration.Unique
public import Mathlib.Probability.Kernel.Disintegration.Versions
public import Mathlib.Probability.Kernel.Disintegration.FiniteReference
public import Mathlib.Probability.Kernel.Disintegration.InfiniteStrip
public import Mathlib.Probability.Kernel.Disintegration.Tilt
public import Mathlib.Probability.Kernel.Composition.WithDensity

/-!
# Markov disintegrations of s-finite kernels

Let `κ` be a countable sum of finite kernels with nonempty standard Borel output.
Assume the parameter is countable or the base has a countably generated σ-algebra.
Write `μ` for the first marginal at a fixed
parameter. The complement of `μ.sigmaFiniteSet` is its maximal zero-infinity part up to null sets.
A Markov disintegration exists exactly when the joint measure takes only the values zero and
infinity on **every measurable subset** above that part. Rectangles alone do not suffice.

The proof uses one finite joint reference with the same row null sets. A measurable marginal
density `g` identifies the infinite strip simultaneously at all parameters. Off the strip we
divide the joint by `1 + g`. On the strip we keep the reference. This produces a uniformly
finite joint, and multiplication by `1 + g` recovers the original joint on all measurable sets.
The weight depends only on the base. Every Markov disintegration of the finite joint
therefore disintegrates `κ`, which can have additional versions on the infinite strip.

The infinite part determines only the null sets of the conditional probabilities. Hence a
unique Markov class exists precisely when a version exists and has Dirac rows almost everywhere
there. The class `Kernel.condKernel` and the CDF germ `Kernel.condKernelCDF` use this uniqueness
domain. The existence criterion uses joint s-finiteness, not merely s-finiteness of every row.
-/

public section

open MeasureTheory Set SigmaAlgebra
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {α β Ω : Type*} [SigmaAlgebra α] [SigmaAlgebra β] [SigmaAlgebra Ω]

/-- The joint law has no event of finite positive mass above the zero-infinity part of any
first marginal. -/
def IsZeroOrTopOnInfiniteStrip (κ : Kernel α (β × Ω)) : Prop :=
  ∀ a, ∀ s : Set (β × Ω), MeasurableSet s →
    s ⊆ Prod.fst ⁻¹' (κ a).fst.sigmaFiniteSetᶜ → κ a s = 0 ∨ κ a s = ∞

variable (κ : Kernel α (β × Ω)) [IsSFiniteKernel κ]

/-- Necessity tests all joint events, including events with varying sections. -/
lemma IsCondKernel.isZeroOrTopOnInfiniteStrip (P : Kernel (α × β) Ω)
    [IsSFiniteKernel P] [κ.IsCondKernel P] : κ.IsZeroOrTopOnInfiniteStrip := by
  intro a s hs hsub
  have h := IsCondKernel.isCondKernel_sectR κ P a
  have he := Measure.compProd_apply_eq_zero_or_top_of_subset (κ a).fst (sectR P a) hs hsub
  rwa [h.disintegrate] at he

private lemma isCondKernel_of_sections (P : Kernel (α × β) Ω) [IsMarkovKernel P]
    (h : ∀ a, (κ a).fst ⊗ₘ sectR P a = κ a) : κ.IsCondKernel P := by
  refine ⟨inferInstance, Kernel.ext fun a ↦ ?_⟩
  rw [compProd_apply_eq_compProd_sectR, Measure.compProd_congr_measure (fst_apply_eq_fst κ a)]
  exact h a

variable [CountableOrCountablyGenerated α β]

private lemma exists_reference_density :
    ∃ L : Kernel α (β × Ω), IsFiniteKernel L ∧ (∀ a, κ a ≪ L a ∧ L a ≪ κ a) ∧
      ∃ g : α → β → ℝ≥0∞, Measurable (Function.uncurry g) ∧
        ∀ a, (L a).fst.withDensity (g a) = (κ a).fst := by
  obtain ⟨L, hL, hac⟩ := exists_finite_reference κ
  have hf (a : α) : κ.fst a ≪ L.fst a := by
    rw [fst_apply_eq_fst, fst_apply_eq_fst]
    exact (hac a).1.map measurable_fst
  obtain ⟨g, hg, hd⟩ := exists_density_of_isSFiniteKernel κ.fst L.fst hf
  refine ⟨L, hL, hac, g, hg, fun a ↦ ?_⟩
  simpa only [fst_apply_eq_fst] using hd a

/-- A measurable choice of the infinite strip, simultaneously at every parameter. -/
theorem exists_measurableSet_infiniteStrip :
    ∃ T : Set (α × β), MeasurableSet T ∧
      ∀ a, Prod.mk a ⁻¹' T =ᵐ[(κ a).fst] (κ a).fst.sigmaFiniteSetᶜ := by
  obtain ⟨L, _, _, g, hg, hd⟩ := exists_reference_density κ
  refine ⟨Function.uncurry g ⁻¹' {∞}, hg (measurableSet_singleton _), fun a ↦ ?_⟩
  exact Measure.ae_eq_compl_sigmaFiniteSet_of_withDensity
    (g := g a) (hg.comp measurable_prodMk_left) (hd a)

variable [StandardBorelSpace Ω]

/-- Exact existence criterion for a Markov kernel reconstructing the original joint at every
parameter. The countability hypothesis allows arbitrary measurable parameter spaces when the
base is standard Borel. -/
theorem exists_isMarkovKernel_isCondKernel_iff [Nonempty Ω] :
    (∃ P : Kernel (α × β) Ω, IsMarkovKernel P ∧ κ.IsCondKernel P) ↔
      κ.IsZeroOrTopOnInfiniteStrip := by
  constructor
  · rintro ⟨P, _, _⟩
    exact IsCondKernel.isZeroOrTopOnInfiniteStrip κ P
  intro h
  obtain ⟨L, _, hac, g, hg, hd⟩ := exists_reference_density κ
  obtain ⟨J, _, hJ⟩ := exists_finite_weighted_joint κ L hg hd
  obtain ⟨P, hP, _⟩ := exists_isMarkovKernel_isCondKernel J
  refine ⟨P, hP, isCondKernel_of_sections κ P fun a ↦ ?_⟩
  have hga : Measurable (g a) := hg.comp measurable_prodMk_left
  have hw : Measurable (fun b ↦ 1 + g a b) := measurable_const.add hga
  have hrec : (J a).withDensity (fun p ↦ 1 + g a p.1) = κ a := by
    rw [hJ a]
    exact Measure.recover_infinite_strip hga (hac a).1 (hac a).2 fun _ hs hsub ↦
      Measure.zero_or_top_of_subset_infinite_strip hga (hd a) (h a) hs hsub
  have hm : (J a).fst.withDensity (fun b ↦ 1 + g a b) = (κ a).fst := by
    rw [← Measure.fst_withDensity_fst hw, hrec]
  have hcond := IsCondKernel.isCondKernel_sectR J P a
  rw [← hm, Measure.withDensity_compProd hw, hcond.disintegrate, hrec]

omit [CountableOrCountablyGenerated α β] in
/-- The full joint law determines the conditional probabilities off the infinite strip and
their measure classes on it. All equalities and absolute continuities concern whole rows. -/
theorem compProd_eq_iff_fiberwise (P Q : Kernel (α × β) Ω)
    [IsMarkovKernel P] [IsMarkovKernel Q] :
    κ.fst ⊗ₖ P = κ.fst ⊗ₖ Q ↔ ∀ a,
      (∀ᵐ b ∂(κ a).fst.restrict (κ a).fst.sigmaFiniteSet, P (a, b) = Q (a, b)) ∧
      ∀ᵐ b ∂(κ a).fst.restrict (κ a).fst.sigmaFiniteSetᶜ,
        P (a, b) ≪ Q (a, b) ∧ Q (a, b) ≪ P (a, b) := by
  rw [Kernel.ext_iff]
  refine forall_congr' fun a ↦ ?_
  rw [compProd_apply_eq_compProd_sectR, compProd_apply_eq_compProd_sectR,
    Measure.compProd_congr_measure (fst_apply_eq_fst κ a),
    Measure.compProd_congr_measure (fst_apply_eq_fst κ a)]
  exact Measure.compProd_eq_iff_ae_eq_and_mutuallyAbsolutelyContinuous _ (sectR P a) (sectR Q a)

private lemma eq_dirac_of_ac (ν : Measure Ω) [IsProbabilityMeasure ν] (y : Ω)
    (h : ν ≪ Measure.dirac y) : ν = Measure.dirac y := by
  ext s hs
  by_cases hy : y ∈ s
  · have hz : Measure.dirac y sᶜ = 0 := by simp [Measure.dirac_apply, hy]
    rw [(prob_compl_eq_zero_iff hs).mp (h hz)]
    simp [hy]
  · have hz : Measure.dirac y s = 0 := by simp [Measure.dirac_apply, hy]
    exact (h hz).trans hz.symm

/-- A version determines a unique Markov class precisely when its rows are Dirac almost
everywhere on the infinite strip. Positive tilts there preserve the entire joint law. -/
theorem hasUniqueCondKernel_iff_ae_dirac (P : Kernel (α × β) Ω)
    [IsMarkovKernel P] [κ.IsCondKernel P] :
    κ.HasUniqueCondKernel ↔ ∀ a, ∀ᵐ b ∂(κ a).fst.restrict (κ a).fst.sigmaFiniteSetᶜ,
      ∃ y, P (a, b) = Measure.dirac y := by
  classical
  constructor
  · intro hu a
    obtain ⟨T, hT, he⟩ := exists_measurableSet_infiniteStrip κ
    refine ae_eq_dirac_of_forall_tilt P _ (Prod.mk a) fun Q hQ hac ↦ ?_
    let R := piecewise hT Q P
    have hR : IsMarkovKernel R := inferInstance
    have hcomp : κ.fst ⊗ₖ P = κ.fst ⊗ₖ R := by
      refine (compProd_eq_iff_fiberwise κ P R).2 fun x ↦ ⟨?_, ?_⟩
      · apply (ae_restrict_iff' measurableSet_sigmaFiniteSet).2
        filter_upwards [he x] with b hb hmem
        have hn : (x, b) ∉ T := fun ht ↦ (Eq.mp hb ht) hmem
        simp [R, piecewise_apply, hn]
      · exact ae_of_all _ fun b ↦ by
          by_cases hb : (x, b) ∈ T
          · simpa only [R, piecewise_apply, ite_eq_left hb] using hac (x, b)
          · simp [R, piecewise_apply, hb, Measure.AbsolutelyContinuous.rfl]
    have : κ.IsCondKernel R := ⟨inferInstance, hcomp.symm.trans (κ.disintegrate P)⟩
    have h := hu.ae_eq_of_isCondKernel P R a
    rw [fst_apply_eq_fst] at h
    apply (ae_restrict_iff' measurableSet_sigmaFiniteSet.compl).2
    filter_upwards [he a, h] with b hb hPR hmem
    have ht : (a, b) ∈ T := Eq.mpr hb hmem
    simpa only [R, piecewise_apply, ite_eq_left ht] using hPR
  intro hd
  have hall (Q : Kernel (α × β) Ω) [IsMarkovKernel Q] [κ.IsCondKernel Q] (a : α) :
      ∀ᵐ b ∂κ.fst a, P (a, b) = Q (a, b) := by
    obtain ⟨he, hac⟩ := (compProd_eq_iff_fiberwise κ P Q).1
      ((κ.disintegrate P).trans (κ.disintegrate Q).symm) a
    rw [fst_apply_eq_fst]
    have hs : MeasurableSet (κ a).fst.sigmaFiniteSet := measurableSet_sigmaFiniteSet
    filter_upwards [(ae_restrict_iff' hs).1 he, (ae_restrict_iff' hs.compl).1 hac,
      (ae_restrict_iff' hs.compl).1 (hd a)] with b he' hac' hd'
    by_cases hb : b ∈ (κ a).fst.sigmaFiniteSet
    · exact he' hb
    obtain ⟨y, hy⟩ := hd' hb
    have hqp := (hac' hb).2
    rw [hy] at hqp ⊢
    exact (eq_dirac_of_ac _ y hqp).symm
  refine ⟨⟨P, inferInstance, inferInstance⟩, ?_⟩
  intro Q R _ _ _ _ a
  filter_upwards [hall Q a, hall R a] with b hq hr using hq.symm.trans hr

/-- A unique conditional law exists iff there is a Markov disintegration that is Dirac
almost everywhere on the infinite strip of each marginal. -/
theorem hasUniqueCondKernel_iff_exists_ae_dirac :
    κ.HasUniqueCondKernel ↔ ∃ P : Kernel (α × β) Ω, IsMarkovKernel P ∧ κ.IsCondKernel P ∧
      ∀ a, ∀ᵐ b ∂(κ a).fst.restrict (κ a).fst.sigmaFiniteSetᶜ,
        ∃ y, P (a, b) = Measure.dirac y := by
  constructor
  · intro h
    obtain ⟨P, hp, hc⟩ := h.exists_isMarkovKernel_isCondKernel
    exact ⟨P, hp, hc, (hasUniqueCondKernel_iff_ae_dirac κ P).1 h⟩
  rintro ⟨P, _, _, hd⟩
  exact (hasUniqueCondKernel_iff_ae_dirac κ P).2 hd

/-- With σ-finite marginal fibers, all infinite strips are null. The disintegration still
has to be jointly measurable, which follows here from the s-finite kernel construction. -/
instance (priority := 90) hasUniqueCondKernel_of_sigmaFinite_fst [Nonempty Ω]
    [∀ a, SigmaFinite (κ.fst a)] : κ.HasUniqueCondKernel := by
  have h : κ.IsZeroOrTopOnInfiniteStrip := by
    intro a s _ hs
    have : SigmaFinite (κ a).fst := by rw [← fst_apply_eq_fst]; infer_instance
    left
    apply measure_mono_null hs
    rw [← Measure.fst_apply measurableSet_sigmaFiniteSet.compl]
    exact measure_compl_sigmaFiniteSet _
  obtain ⟨P, hp, hc⟩ := (exists_isMarkovKernel_isCondKernel_iff κ).2 h
  exact ⟨⟨P, hp, hc⟩, fun Q R _ _ _ _ a ↦ IsCondKernel.ae_eq Q R a⟩

/-- The exact existence test for full-joint conditional CDFs. A unique germ is not required. -/
theorem exists_isMarkovCondKernelCDF_iff_isZeroOrTopOnInfiniteStrip
    (K : Kernel α (β × ℝ)) [IsSFiniteKernel K] :
    (∃ f, IsMarkovCondKernelCDF f K) ↔ K.IsZeroOrTopOnInfiniteStrip :=
  exists_isMarkovCondKernelCDF_iff.trans (exists_isMarkovKernel_isCondKernel_iff K)

end ProbabilityTheory.Kernel
