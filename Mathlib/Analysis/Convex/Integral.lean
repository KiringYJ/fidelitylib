/-
Copyright (c) 2020 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov, Yi-Jing Tseng
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.Average

/-!
# Jensen's inequality for integrals

In this file we prove several forms of Jensen's inequality for integrals.

- for convex sets: `Convex.average_mem`, `Convex.set_average_mem`, `Convex.integral_mem`;

- for convex functions: `ConvexOn.average_mem_epigraph`, `ConvexOn.map_average_le`,
  `ConvexOn.set_average_mem_epigraph`, `ConvexOn.map_set_average_le`, `ConvexOn.map_integral_le`;

- for strictly convex sets: `StrictConvex.ae_eq_const_or_average_mem_interior`;

- for a closed ball in a strictly convex normed space:
  `ae_eq_const_or_norm_integral_lt_of_norm_le_const`;

- for strictly convex functions: `StrictConvexOn.ae_eq_const_or_map_average_lt`.

## TODO

- Use a typeclass for strict convexity of a closed ball.

## Tags

convex, integral, center mass, average value, Jensen's inequality
-/

public section


open MeasureTheory MeasureTheory.Measure Metric Set Filter TopologicalSpace Function

open scoped Topology ENNReal Convex

variable {α E : Type*} {m0 : SigmaAlgebra α} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure α} {s : Set E} {t : Set α} {f : α → E} {g : E → ℝ} {C : ℝ}

/-!
### Non-strict Jensen's inequality
-/


/-- If `μ` is a probability measure on `α`, `s` is a convex closed set in `E`, and `f` is an
integrable function sending `μ`-a.e. points to `s`, then the expected value of `f` belongs to `s`:
`∫ x, f x ∂μ ∈ s`. See also `Convex.sum_mem` for a finite sum version of this lemma. -/
theorem Convex.integral_mem [IsProbabilityMeasure μ] (hs : Convex ℝ s) (hsc : IsClosed s)
    (hf : ∀ᵐ x ∂μ, f x ∈ s) (hfi : BochnerIntegralExists f μ) : (∫ x, f x ∂μ) ∈ s := by
  classical
  borelize E
  rcases hfi.integrable.aestronglyMeasurable with ⟨g, hgm, hfg⟩
  have : SeparableSpace (range g ∩ s : Set E) :=
    (hgm.isSeparable_range.mono inter_subset_left).separableSpace
  obtain ⟨y₀, h₀⟩ : (range g ∩ s).Nonempty := by
    rcases (hf.and hfg).exists with ⟨x₀, h₀⟩
    exact ⟨f x₀, by simp only [h₀.2, mem_range_self], h₀.1⟩
  have hgi := hfi.congr hfg
  rw [integral_congr_ae hfg hfi]
  have hg : ∀ᵐ x ∂μ, g x ∈ closure (range g ∩ s) := by
    filter_upwards [hfg.rw (fun _ y => y ∈ s) hf] with x hx
    apply subset_closure
    exact ⟨mem_range_self _, hx⟩
  set G : ℕ → SimpleFunc α E := SimpleFunc.approxOn _ hgm.measurable (range g ∩ s) y₀ h₀
  have : Tendsto (fun n ↦ (G n).integral μ
      (G n).integrable_of_isFiniteMeasure) atTop (𝓝 <| ∫ x, g x ∂μ) :=
    tendsto_integral_approxOn_of_measurable hgi _ hg _ (integrable_const _)
  refine hsc.mem_of_tendsto this (Eventually.of_forall fun n ↦ ?_)
  rw [SimpleFunc.integral_eq_sum_filter, Finset.sum_filter_of_ne]
  swap
  · intro x _ hx h
    exact hx (by simp [h])
  refine hs.sum_mem ?_ ?_ ?_
  · exact fun _ _ => ENNReal.toReal_nonneg
  · simp_rw [measureReal_def]
    rw [← ENNReal.toReal_sum, (G n).sum_range_measure_preimage_singleton, measure_univ,
      ENNReal.toReal_one]
    finiteness
  · simp only [SimpleFunc.mem_range, forall_mem_range]
    intro x
    apply (range g).inter_subset_right
    exact SimpleFunc.approxOn_mem hgm.measurable h₀ _ _

/-- If `μ` is a non-zero finite measure on `α`, `s` is a convex closed set in `E`, and `f` is an
integrable function sending `μ`-a.e. points to `s`, then the average value of `f` belongs to `s`:
`⨍ x, f x ∂μ ∈ s`. See also `Convex.centerMass_mem` for a finite sum version of this lemma. -/
theorem Convex.average_mem [IsFiniteMeasure μ] [NeZero μ] (hs : Convex ℝ s) (hsc : IsClosed s)
    (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hfi : BochnerIntegralExists f μ) : (⨍ x, f x ∂μ) ∈ s :=
  hs.integral_mem hsc (ae_mono' smul_absolutelyContinuous hfs)
    (AverageExists.of_finite (NeZero.ne _) hfi).normalized

/-- If `μ` is a non-zero finite measure on `α`, `s` is a convex closed set in `E`, and `f` is an
integrable function sending `μ`-a.e. points to `s`, then the average value of `f` belongs to `s`:
`⨍ x, f x ∂μ ∈ s`. See also `Convex.centerMass_mem` for a finite sum version of this lemma. -/
theorem Convex.set_average_mem (hs : Convex ℝ s) (hsc : IsClosed s) (h0 : μ t ≠ 0) (ht : μ t ≠ ∞)
    (hfs : ∀ᵐ x ∂μ.restrict t, f x ∈ s) (hfi : BochnerIntegralExists f (μ.restrict t)) :
    (⨍ x in t, f x ∂μ) ∈ s :=
  have := Fact.mk ht.lt_top
  have := NeZero.mk h0
  hs.average_mem hsc hfs hfi

/-- If `μ` is a non-zero finite measure on `α`, `s` is a convex set in `E`, and `f` is an integrable
function sending `μ`-a.e. points to `s`, then the average value of `f` belongs to `closure s`:
`⨍ x, f x ∂μ ∈ s`. See also `Convex.centerMass_mem` for a finite sum version of this lemma. -/
theorem Convex.set_average_mem_closure (hs : Convex ℝ s) (h0 : μ t ≠ 0) (ht : μ t ≠ ∞)
    (hfs : ∀ᵐ x ∂μ.restrict t, f x ∈ s) (hfi : BochnerIntegralExists f (μ.restrict t)) :
    (⨍ x in t, f x ∂μ) ∈ closure s :=
  hs.closure.set_average_mem isClosed_closure h0 ht (hfs.mono fun _ hx => subset_closure hx) hfi

theorem ConvexOn.average_mem_epigraph [IsFiniteMeasure μ] [NeZero μ] (hg : ConvexOn ℝ s g)
    (hgc : ContinuousOn g s) (hsc : IsClosed s) (hfs : ∀ᵐ x ∂μ, f x ∈ s)
    (hfi : BochnerIntegralExists f μ) (hgi : Integrable (g ∘ f) μ) :
    (⨍ x, f x ∂μ, ⨍ x, g (f x) ∂μ) ∈ {p : E × ℝ | p.1 ∈ s ∧ g p.1 ≤ p.2} := by
  have ht_mem : ∀ᵐ x ∂μ, (f x, g (f x)) ∈ {p : E × ℝ | p.1 ∈ s ∧ g p.1 ≤ p.2} :=
    hfs.mono fun x hx => ⟨hx, le_rfl⟩
  have hi := AverageExists.of_finite (NeZero.ne _) hfi
  have hj : AverageExists (fun x ↦ g (f x)) μ :=
    AverageExists.of_finite (NeZero.ne _) hgi.bochnerIntegralExists
  rw [← average_pair hi hj]
  exact hg.convex_epigraph.average_mem (hsc.epigraph hgc) ht_mem
    (hfi.prodMk hgi.bochnerIntegralExists)

theorem ConcaveOn.average_mem_hypograph [IsFiniteMeasure μ] [NeZero μ] (hg : ConcaveOn ℝ s g)
    (hgc : ContinuousOn g s) (hsc : IsClosed s) (hfs : ∀ᵐ x ∂μ, f x ∈ s)
    (hfi : BochnerIntegralExists f μ) (hgi : Integrable (g ∘ f) μ) :
    (⨍ x, f x ∂μ, ⨍ x, g (f x) ∂μ) ∈ {p : E × ℝ | p.1 ∈ s ∧ p.2 ≤ g p.1} := by
  have hj : AverageExists (fun x ↦ g (f x)) μ :=
    AverageExists.of_finite (NeZero.ne _) hgi.bochnerIntegralExists
  simpa [Function.comp_def, average_fun_neg hj] using
    hg.neg.average_mem_epigraph hgc.neg hsc hfs hfi hgi.neg

/-- **Jensen's inequality**: if a function `g : E → ℝ` is convex and continuous on a convex closed
set `s`, `μ` is a finite non-zero measure on `α`, and `f : α → E` is a function sending
`μ`-a.e. points to `s`, then the value of `g` at the average value of `f` is less than or equal to
the average value of `g ∘ f` provided that both `f` and `g ∘ f` are integrable. See also
`ConvexOn.map_centerMass_le` for a finite sum version of this lemma. -/
theorem ConvexOn.map_average_le [IsFiniteMeasure μ] [NeZero μ]
    (hg : ConvexOn ℝ s g) (hgc : ContinuousOn g s) (hsc : IsClosed s)
    (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hfi : BochnerIntegralExists f μ) (hgi : Integrable (g ∘ f) μ) :
    g (⨍ x, f x ∂μ) ≤ ⨍ x, g (f x) ∂μ :=
  (hg.average_mem_epigraph hgc hsc hfs hfi hgi).2

/-- **Jensen's inequality**: if a function `g : E → ℝ` is concave and continuous on a convex closed
set `s`, `μ` is a finite non-zero measure on `α`, and `f : α → E` is a function sending
`μ`-a.e. points to `s`, then the average value of `g ∘ f` is less than or equal to the value of `g`
at the average value of `f` provided that both `f` and `g ∘ f` are integrable. See also
`ConcaveOn.le_map_centerMass` for a finite sum version of this lemma. -/
theorem ConcaveOn.le_map_average [IsFiniteMeasure μ] [NeZero μ]
    (hg : ConcaveOn ℝ s g) (hgc : ContinuousOn g s) (hsc : IsClosed s)
    (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hfi : BochnerIntegralExists f μ) (hgi : Integrable (g ∘ f) μ) :
    (⨍ x, g (f x) ∂μ) ≤ g (⨍ x, f x ∂μ) :=
  (hg.average_mem_hypograph hgc hsc hfs hfi hgi).2

/-- **Jensen's inequality**: if a function `g : E → ℝ` is convex and continuous on a convex closed
set `s`, `μ` is a finite non-zero measure on `α`, and `f : α → E` is a function sending
`μ`-a.e. points of a set `t` to `s`, then the value of `g` at the average value of `f` over `t` is
less than or equal to the average value of `g ∘ f` over `t` provided that both `f` and `g ∘ f` are
integrable. -/
theorem ConvexOn.set_average_mem_epigraph (hg : ConvexOn ℝ s g) (hgc : ContinuousOn g s)
    (hsc : IsClosed s) (h0 : μ t ≠ 0) (ht : μ t ≠ ∞) (hfs : ∀ᵐ x ∂μ.restrict t, f x ∈ s)
    (hfi : BochnerIntegralExists f (μ.restrict t)) (hgi : IntegrableOn (g ∘ f) t μ) :
    (⨍ x in t, f x ∂μ, ⨍ x in t, g (f x) ∂μ) ∈ {p : E × ℝ | p.1 ∈ s ∧ g p.1 ≤ p.2} :=
  have := Fact.mk ht.lt_top
  have := NeZero.mk h0
  hg.average_mem_epigraph hgc hsc hfs hfi hgi

/-- **Jensen's inequality**: if a function `g : E → ℝ` is concave and continuous on a convex closed
set `s`, `μ` is a finite non-zero measure on `α`, and `f : α → E` is a function sending
`μ`-a.e. points of a set `t` to `s`, then the average value of `g ∘ f` over `t` is less than or
equal to the value of `g` at the average value of `f` over `t` provided that both `f` and `g ∘ f`
are integrable. -/
theorem ConcaveOn.set_average_mem_hypograph (hg : ConcaveOn ℝ s g) (hgc : ContinuousOn g s)
    (hsc : IsClosed s) (h0 : μ t ≠ 0) (ht : μ t ≠ ∞) (hfs : ∀ᵐ x ∂μ.restrict t, f x ∈ s)
    (hfi : BochnerIntegralExists f (μ.restrict t)) (hgi : IntegrableOn (g ∘ f) t μ) :
    (⨍ x in t, f x ∂μ, ⨍ x in t, g (f x) ∂μ) ∈ {p : E × ℝ | p.1 ∈ s ∧ p.2 ≤ g p.1} := by
  have hj : AverageExists (fun x ↦ g (f x)) (μ.restrict t) :=
    AverageExists.restrict h0 ht hgi.bochnerIntegralExists
  simpa [Function.comp_def, average_fun_neg hj] using
    hg.neg.set_average_mem_epigraph hgc.neg hsc h0 ht hfs hfi hgi.neg

/-- **Jensen's inequality**: if a function `g : E → ℝ` is convex and continuous on a convex closed
set `s`, `μ` is a finite non-zero measure on `α`, and `f : α → E` is a function sending
`μ`-a.e. points of a set `t` to `s`, then the value of `g` at the average value of `f` over `t` is
less than or equal to the average value of `g ∘ f` over `t` provided that both `f` and `g ∘ f` are
integrable. -/
theorem ConvexOn.map_set_average_le (hg : ConvexOn ℝ s g) (hgc : ContinuousOn g s)
    (hsc : IsClosed s) (h0 : μ t ≠ 0) (ht : μ t ≠ ∞) (hfs : ∀ᵐ x ∂μ.restrict t, f x ∈ s)
    (hfi : BochnerIntegralExists f (μ.restrict t)) (hgi : IntegrableOn (g ∘ f) t μ) :
    g (⨍ x in t, f x ∂μ) ≤ ⨍ x in t, g (f x) ∂μ :=
  (hg.set_average_mem_epigraph hgc hsc h0 ht hfs hfi hgi).2

/-- **Jensen's inequality**: if a function `g : E → ℝ` is concave and continuous on a convex closed
set `s`, `μ` is a finite non-zero measure on `α`, and `f : α → E` is a function sending
`μ`-a.e. points of a set `t` to `s`, then the average value of `g ∘ f` over `t` is less than or
equal to the value of `g` at the average value of `f` over `t` provided that both `f` and `g ∘ f`
are integrable. -/
theorem ConcaveOn.le_map_set_average (hg : ConcaveOn ℝ s g) (hgc : ContinuousOn g s)
    (hsc : IsClosed s) (h0 : μ t ≠ 0) (ht : μ t ≠ ∞) (hfs : ∀ᵐ x ∂μ.restrict t, f x ∈ s)
    (hfi : BochnerIntegralExists f (μ.restrict t)) (hgi : IntegrableOn (g ∘ f) t μ) :
    (⨍ x in t, g (f x) ∂μ) ≤ g (⨍ x in t, f x ∂μ) :=
  (hg.set_average_mem_hypograph hgc hsc h0 ht hfs hfi hgi).2

/-- **Jensen's inequality**: if a function `g : E → ℝ` is convex and continuous on a convex closed
set `s`, `μ` is a probability measure on `α`, and `f : α → E` is a function sending `μ`-a.e.  points
to `s`, then the value of `g` at the expected value of `f` is less than or equal to the expected
value of `g ∘ f` provided that both `f` and `g ∘ f` are integrable. See also
`ConvexOn.map_centerMass_le` for a finite sum version of this lemma. -/
theorem ConvexOn.map_integral_le [IsProbabilityMeasure μ] (hg : ConvexOn ℝ s g)
    (hgc : ContinuousOn g s) (hsc : IsClosed s) (hfs : ∀ᵐ x ∂μ, f x ∈ s)
    (hfi : BochnerIntegralExists f μ) (hgi : Integrable (g ∘ f) μ) :
    g (∫ x, f x ∂μ) ≤ ∫ x, g (f x) ∂μ := by
  simpa only [average_eq_integral] using hg.map_average_le hgc hsc hfs hfi hgi

/-- **Jensen's inequality**: if a function `g : E → ℝ` is concave and continuous on a convex closed
set `s`, `μ` is a probability measure on `α`, and `f : α → E` is a function sending `μ`-a.e.  points
to `s`, then the expected value of `g ∘ f` is less than or equal to the value of `g` at the expected
value of `f` provided that both `f` and `g ∘ f` are integrable. -/
theorem ConcaveOn.le_map_integral [IsProbabilityMeasure μ] (hg : ConcaveOn ℝ s g)
    (hgc : ContinuousOn g s) (hsc : IsClosed s) (hfs : ∀ᵐ x ∂μ, f x ∈ s)
    (hfi : BochnerIntegralExists f μ) (hgi : Integrable (g ∘ f) μ) :
    (∫ x, g (f x) ∂μ) ≤ g (∫ x, f x ∂μ) := by
  simpa only [average_eq_integral] using hg.le_map_average hgc hsc hfs hfi hgi

/-!
### Strict Jensen's inequality
-/
variable [CompleteSpace E]

/-- For a nonzero finite measure, a nonconstant function has distinct means on some
measurable set and its complement, both of positive measure. -/
theorem ae_eq_const_or_exists_average_ne_compl [IsFiniteMeasure μ] [NeZero μ]
    (hfi : Integrable f μ) :
    f =ᵐ[μ] const α (⨍ x, f x ∂μ) ∨
      ∃ t : Set α, MeasurableSet t ∧ ∃ ht : μ t ≠ 0, ∃ hc : μ tᶜ ≠ 0,
        average (μ.restrict t) f (.restrict ht (measure_ne_top _ _)
          hfi.integrableOn.bochnerIntegralExists) ≠
        average (μ.restrict tᶜ) f (.restrict hc (measure_ne_top _ _)
          hfi.integrableOn.bochnerIntegralExists) := by
  refine or_iff_not_imp_right.mpr fun H ↦ ?_
  push Not at H
  have h := AverageExists.of_finite (NeZero.ne _) hfi.bochnerIntegralExists
  refine hfi.ae_eq_of_forall_setIntegral_eq _ _ (integrable_const _) fun t ht _ ↦ ?_
  by_cases h₀ : μ t = 0
  · rw [restrict_eq_zero.mpr h₀]
    exact HasBochnerIntegral.zero_measure
  have h₁ := AverageExists.restrict h₀ (measure_ne_top _ _) hfi.integrableOn.bochnerIntegralExists
  have he : average μ f h = average (μ.restrict t) f h₁ := by
    by_cases h₀' : μ tᶜ = 0
    · have ht' : t =ᵐ[μ] univ := ae_eq_univ.mpr h₀'
      congr 1
      rw [restrict_congr_set ht', restrict_univ]
    have h₂ := AverageExists.restrict h₀' (measure_ne_top _ _)
      hfi.integrableOn.bochnerIntegralExists
    have ha := average_mem_openSegment_compl_self ht.nullMeasurableSet h₁ h₂
    rw [← H t ht h₀ h₀', openSegment_same, mem_singleton_iff] at ha
    exact ha
  have hc := hasBochnerIntegral_const (μ := μ.restrict t) (average μ f h)
  rw [he, measureReal_restrict_apply_univ, measure_smul_setAverage h₁] at hc
  simpa only [sub_self, he, Function.const_def] using
    (hasBochnerIntegral_integral h₁.integralExists).sub hc

/-- If a positive-mass piece has average in the interior of a convex set containing the
function almost everywhere, so does the whole function. -/
theorem Convex.average_mem_interior_of_set [IsFiniteMeasure μ] (hs : Convex ℝ s) (h0 : μ t ≠ 0)
    (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hfi : Integrable f μ)
    (ht : average (μ.restrict t) f (.restrict h0 (measure_ne_top _ _)
      hfi.integrableOn.bochnerIntegralExists) ∈ interior s) :
    average μ f (.of_finite (fun h ↦ h0 (by simp [h])) hfi.bochnerIntegralExists) ∈
      interior s := by
  let u := toMeasurable μ t
  have hm : MeasurableSet u := measurableSet_toMeasurable μ t
  have hu : μ u ≠ 0 := by simpa only [u, measure_toMeasurable] using h0
  have ha := AverageExists.restrict hu (measure_ne_top _ _) hfi.integrableOn.bochnerIntegralExists
  have he : average (μ.restrict u) f ha =
      average (μ.restrict t) f (.restrict h0 (measure_ne_top _ _)
        hfi.integrableOn.bochnerIntegralExists) := by
    congr 1
    exact μ.restrict_toMeasurable (measure_ne_top _ _)
  rw [← he] at ht
  by_cases hc : μ uᶜ = 0
  · have hμ : μ.restrict u = μ := by rw [restrict_congr_set (ae_eq_univ.mpr hc), restrict_univ]
    simpa only [hμ] using ht
  have hc' := AverageExists.restrict hc (measure_ne_top _ _)
    hfi.integrableOn.bochnerIntegralExists
  exact hs.openSegment_interior_closure_subset_interior ht
    (hs.set_average_mem_closure hc (measure_ne_top _ _)
      (ae_restrict_of_ae hfs) hc'.integralExists)
    (average_mem_openSegment_compl_self hm.nullMeasurableSet ha hc')

theorem StrictConvex.ae_eq_const_or_average_mem_interior [IsFiniteMeasure μ] [NeZero μ]
    (hs : StrictConvex ℝ s) (hsc : IsClosed s) (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hfi : Integrable f μ) :
    f =ᵐ[μ] const α (⨍ x, f x ∂μ) ∨ (⨍ x, f x ∂μ) ∈ interior s := by
  refine (ae_eq_const_or_exists_average_ne_compl hfi).imp_right ?_
  rintro ⟨t, hm, h₀, h₀', hne⟩
  have h₁ := AverageExists.restrict h₀ (measure_ne_top _ _) hfi.integrableOn.bochnerIntegralExists
  have h₂ := AverageExists.restrict h₀' (measure_ne_top _ _)
    hfi.integrableOn.bochnerIntegralExists
  exact hs.openSegment_subset
    (hs.convex.set_average_mem hsc h₀ (measure_ne_top _ _)
      (ae_restrict_of_ae hfs) h₁.integralExists)
    (hs.convex.set_average_mem hsc h₀' (measure_ne_top _ _)
      (ae_restrict_of_ae hfs) h₂.integralExists)
    hne (average_mem_openSegment_compl_self hm.nullMeasurableSet h₁ h₂)

/-- The strict form of Jensen's inequality for a nonzero finite measure. -/
theorem StrictConvexOn.ae_eq_const_or_map_average_lt [IsFiniteMeasure μ] [NeZero μ]
    (hg : StrictConvexOn ℝ s g) (hgc : ContinuousOn g s) (hsc : IsClosed s)
    (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hfi : Integrable f μ) (hgi : Integrable (g ∘ f) μ) :
    f =ᵐ[μ] const α (⨍ x, f x ∂μ) ∨ g (⨍ x, f x ∂μ) < ⨍ x, g (f x) ∂μ := by
  refine (ae_eq_const_or_exists_average_ne_compl hfi).imp_right ?_
  rintro ⟨t, hm, h₀, h₀', hne⟩
  have h₁ := AverageExists.restrict h₀ (measure_ne_top _ _) hfi.integrableOn.bochnerIntegralExists
  have h₂ := AverageExists.restrict h₀' (measure_ne_top _ _) hfi.integrableOn.bochnerIntegralExists
  have h₃ := AverageExists.restrict h₀ (measure_ne_top _ _) hgi.integrableOn.bochnerIntegralExists
  have h₄ := AverageExists.restrict h₀' (measure_ne_top _ _) hgi.integrableOn.bochnerIntegralExists
  have h₅ := AverageExists.of_finite (NeZero.ne _) hfi.bochnerIntegralExists
  have h₆ := AverageExists.of_finite (NeZero.ne _) hgi.bochnerIntegralExists
  have h₇ := AverageExists.restrict h₀ (measure_ne_top _ _)
    (h₁.integralExists.prodMk h₃.integralExists)
  have h₈ := AverageExists.restrict h₀' (measure_ne_top _ _)
    (h₂.integralExists.prodMk h₄.integralExists)
  have ha := hg.convexOn.set_average_mem_epigraph hgc hsc h₀ (measure_ne_top _ _)
    (ae_restrict_of_ae hfs) h₁.integralExists hgi.integrableOn
  have hb := hg.convexOn.set_average_mem_epigraph hgc hsc h₀' (measure_ne_top _ _)
    (ae_restrict_of_ae hfs) h₂.integralExists hgi.integrableOn
  rcases average_mem_openSegment_compl_self hm.nullMeasurableSet h₇ h₈ with
    ⟨a, b, hapos, hbpos, hab, he⟩
  rw [average_pair h₁ h₃, average_pair h₂ h₄, average_pair h₅ h₆, Prod.smul_mk,
    Prod.smul_mk, Prod.mk_add_mk, Prod.mk_inj] at he
  change g (average μ f h₅) < average μ (g ∘ f) h₆
  rw [← he.1, ← he.2]
  exact (hg.map_combo_lt ha.1 hb.1 hne hapos hbpos hab).trans_le
    (add_le_add (mul_le_mul_of_nonneg_left ha.2 hapos.le)
      (mul_le_mul_of_nonneg_left hb.2 hbpos.le))

theorem StrictConcaveOn.ae_eq_const_or_lt_map_average [IsFiniteMeasure μ] [NeZero μ]
    (hg : StrictConcaveOn ℝ s g) (hgc : ContinuousOn g s) (hsc : IsClosed s)
    (hfs : ∀ᵐ x ∂μ, f x ∈ s) (hfi : Integrable f μ) (hgi : Integrable (g ∘ f) μ) :
    f =ᵐ[μ] const α (⨍ x, f x ∂μ) ∨ (⨍ x, g (f x) ∂μ) < g (⨍ x, f x ∂μ) := by
  have hj : AverageExists (fun x ↦ g (f x)) μ :=
    AverageExists.of_finite (NeZero.ne _) hgi.bochnerIntegralExists
  simpa [Function.comp_def, average_fun_neg hj] using
    hg.neg.ae_eq_const_or_map_average_lt hgc.neg hsc hfs hfi hgi.neg

/-- A function bounded in norm strictly reduces that bound under averaging in a strictly
convex space, unless it agrees almost everywhere with its mean. -/
theorem ae_eq_const_or_norm_average_lt_of_norm_le_const [StrictConvexSpace ℝ E]
    (h_le : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) (h : AverageExists f μ := by average_exists) :
    f =ᵐ[μ] const α (average μ f h) ∨ ‖average μ f h‖ < C := by
  rcases le_or_gt C 0 with hC0 | hC0
  · have hf : f =ᵐ[μ] 0 := h_le.mono fun x hx ↦ norm_le_zero_iff.mp (hx.trans hC0)
    rw [average_congr hf h, average_zero (h.congr hf)]
    exact Or.inl hf
  have := h.isFiniteMeasure
  have : NeZero μ := ⟨measure_univ_ne_zero.mp h.mass_ne_zero⟩
  replace h_le : ∀ᵐ x ∂μ, f x ∈ closedBall (0 : E) C := by simpa only [mem_closedBall_zero_iff]
  simpa only [interior_closedBall _ hC0.ne', mem_ball_zero_iff] using
    (strictConvex_closedBall ℝ (0 : E) C).ae_eq_const_or_average_mem_interior
      isClosed_closedBall h_le h.integralExists.integrable

theorem ae_eq_const_or_norm_integral_lt_of_norm_le_const [StrictConvexSpace ℝ E]
    (h_le : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) (h : AverageExists f μ := by average_exists) :
    f =ᵐ[μ] const α (average μ f h) ∨ ‖integral μ f h.integralExists‖ < μ.real univ * C := by
  refine (ae_eq_const_or_norm_average_lt_of_norm_le_const h_le h).imp_right fun H ↦ ?_
  rw [← measure_smul_average h, norm_smul, Real.norm_eq_abs, abs_of_pos h.mass_pos]
  exact mul_lt_mul_of_pos_left H h.mass_pos

theorem ae_eq_const_or_norm_setIntegral_lt_of_norm_le_const [StrictConvexSpace ℝ E]
    (h_le : ∀ᵐ x ∂μ.restrict t, ‖f x‖ ≤ C)
    (h : AverageExists f (μ.restrict t) := by average_exists) :
    f =ᵐ[μ.restrict t] const α (average (μ.restrict t) f h) ∨
      ‖integral (μ.restrict t) f h.integralExists‖ < μ.real t * C := by
  simpa only [measureReal_restrict_apply_univ] using
    ae_eq_const_or_norm_integral_lt_of_norm_le_const h_le h
