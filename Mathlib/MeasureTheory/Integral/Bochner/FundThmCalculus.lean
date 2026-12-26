/-
Copyright (c) 2020 Zhouhang Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhouhang Zhou, Yury Kudryashov
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Fundamental theorem of calculus for set integrals

This file proves a version of the
[Fundamental theorem of calculus](https://en.wikipedia.org/wiki/Fundamental_theorem_of_calculus)
for set integrals. See `Filter.Tendsto.integral_sub_linear_isLittleO_ae` and its corollaries.

If `f` has a finite limit `b` at `l ⊓ ae μ` and `μ` is finite at `l`, the integrals on
sets tending to `l.smallSets` are asymptotic to the masses times `b`. More precisely,
the difference is little-o of the mass. Only eventual values of the set integrals enter
the assertion. This allows incomplete targets and arbitrary initial sets. For complete
targets, strong measurability at the filter supplies the required local existence.
-/

public section

open Filter MeasureTheory Asymptotics Metric

open scoped Topology

variable {X E ι : Type*} [SigmaAlgebra X] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Asymptotic linearity of set integrals at a filter. Both the target integral and
the finite real mass are required only eventually along `li`. -/
theorem Filter.Tendsto.integral_sub_linear_isLittleO_ae
    {μ : Measure X} {l : Filter X} {f : X → E} {b : E}
    (h : Tendsto f (l ⊓ ae μ) (𝓝 b)) (hμ : μ.FiniteAtFilter l)
    {s : ι → Set X} {li : Filter ι} (hs : Tendsto s li l.smallSets)
    {I : ι → E} (hi : ∀ᶠ i in li, HasBochnerIntegral f (I i) (μ.restrict (s i)))
    (m : ι → ℝ := fun i ↦ μ.real (s i))
    (hsμ : (fun i ↦ μ.real (s i)) =ᶠ[li] m := by rfl) :
    (fun i ↦ I i - m i • b) =o[li] m := by
  refine isLittleO_iff.2 fun ε ε₀ ↦ ?_
  have he : ∀ᶠ u in l.smallSets, ∀ᵐ x ∂μ, x ∈ u → f x ∈ closedBall b ε :=
    eventually_smallSets_eventually.2 (h.eventually <| closedBall_mem_nhds _ ε₀)
  filter_upwards [hs.eventually hμ.eventually, hi, hs.eventually he, hsμ] with i hm hv hn heq
  rw [← heq, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  have hd := hv.sub (hasBochnerIntegral_const_restrict b hm.ne)
  rw [← hd.integral_eq]
  refine norm_setIntegral_le_of_norm_le_const_ae' hm ?_ hd.bochnerIntegralExists
  simpa only [mem_closedBall, dist_eq_norm, Pi.sub_apply] using hn

/-- In a complete target the integral exists eventually. Any choice agreeing with it
on that tail satisfies the same first-order estimate. -/
theorem Filter.Tendsto.exists_integral_sub_linear_isLittleO_ae [CompleteSpace E]
    {μ : Measure X} {l : Filter X} [l.IsMeasurablyGenerated] {f : X → E} {b : E}
    (h : Tendsto f (l ⊓ ae μ) (𝓝 b)) (hfm : StronglyMeasurableAtFilter f l μ)
    (hμ : μ.FiniteAtFilter l) {s : ι → Set X} {li : Filter ι} (hs : Tendsto s li l.smallSets)
    (m : ι → ℝ := fun i ↦ μ.real (s i))
    (hsμ : (fun i ↦ μ.real (s i)) =ᶠ[li] m := by rfl) :
    ∃ I : ι → E, (∀ᶠ i in li, HasBochnerIntegral f (I i) (μ.restrict (s i))) ∧
      (fun i ↦ I i - m i • b) =o[li] m := by
  let S := {i | BochnerIntegralExists f (μ.restrict (s i))}
  let g : S → E := fun i ↦ integral (μ.restrict (s i)) f i.property
  obtain ⟨I, hI⟩ := Subtype.val_injective.surjective_comp_right g
  have hi : ∀ᶠ i in li, HasBochnerIntegral f (I i) (μ.restrict (s i)) := by
    filter_upwards [hs.eventually (hμ.integrableAtFilter_of_tendsto_ae hfm h).eventually] with i hi
    have hval : I i = integral _ f hi.bochnerIntegralExists :=
      congrFun hI ⟨i, hi.bochnerIntegralExists⟩
    rw [hval]
    exact hasBochnerIntegral_integral _
  exact ⟨I, hi, h.integral_sub_linear_isLittleO_ae hμ hs hi m hsμ⟩

theorem ContinuousWithinAt.integral_sub_linear_isLittleO_ae [TopologicalSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {x : X} {t : Set X} {f : X → E}
    (hx : ContinuousWithinAt f t x) {s : ι → Set X} {li : Filter ι}
    (hs : Tendsto s li (𝓝[t] x).smallSets)
    {I : ι → E} (hi : ∀ᶠ i in li, HasBochnerIntegral f (I i) (μ.restrict (s i)))
    (m : ι → ℝ := fun i ↦ μ.real (s i))
    (hsμ : (fun i ↦ μ.real (s i)) =ᶠ[li] m := by rfl) :
    (fun i ↦ I i - m i • f x) =o[li] m :=
  (hx.mono_left inf_le_left).integral_sub_linear_isLittleO_ae
    (μ.finiteAt_nhdsWithin x t) hs hi m hsμ

theorem ContinuousAt.integral_sub_linear_isLittleO_ae [TopologicalSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {x : X} {f : X → E}
    (hx : ContinuousAt f x) {s : ι → Set X} {li : Filter ι} (hs : Tendsto s li (𝓝 x).smallSets)
    {I : ι → E} (hi : ∀ᶠ i in li, HasBochnerIntegral f (I i) (μ.restrict (s i)))
    (m : ι → ℝ := fun i ↦ μ.real (s i))
    (hsμ : (fun i ↦ μ.real (s i)) =ᶠ[li] m := by rfl) :
    (fun i ↦ I i - m i • f x) =o[li] m :=
  (hx.mono_left inf_le_left).integral_sub_linear_isLittleO_ae (μ.finiteAt_nhds x) hs hi m hsμ

theorem ContinuousOn.integral_sub_linear_isLittleO_ae [TopologicalSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {x : X} {t : Set X} {f : X → E}
    (hft : ContinuousOn f t) (hx : x ∈ t)
    {s : ι → Set X} {li : Filter ι} (hs : Tendsto s li (𝓝[t] x).smallSets)
    {I : ι → E} (hi : ∀ᶠ i in li, HasBochnerIntegral f (I i) (μ.restrict (s i)))
    (m : ι → ℝ := fun i ↦ μ.real (s i))
    (hsμ : (fun i ↦ μ.real (s i)) =ᶠ[li] m := by rfl) :
    (fun i ↦ I i - m i • f x) =o[li] m :=
  (hft x hx).integral_sub_linear_isLittleO_ae hs hi m hsμ
