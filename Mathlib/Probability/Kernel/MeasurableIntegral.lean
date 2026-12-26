/-
Copyright (c) 2023 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Evaluation
public import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Measurability of the integral against a kernel

For a strongly measurable integrand, simple approximation gives measurable functions
that converge at every parameter where the target-valued integral exists. This yields
strong measurability for pointwise families and a.e. strong measurability when section
integrals are specified only almost everywhere.
-/

public section

open MeasureTheory ProbabilityTheory Function Set Filter

open scoped MeasureTheory ENNReal Topology

variable {α β γ : Type*} {mα : SigmaAlgebra α} {mβ : SigmaAlgebra β} {mγ : SigmaAlgebra γ}
  {κ : Kernel α β} {η : Kernel β γ} {a : α} {E : Type*} [NormedAddCommGroup E]

theorem ProbabilityTheory.measurableSet_integrable ⦃f : β → E⦄ (hf : StronglyMeasurable f) :
    MeasurableSet {a | Integrable f (κ a)} := by
  simp_rw [Integrable, hf.aestronglyMeasurable, true_and]
  exact measurableSet_lt hf.enorm.lintegral_kernel measurable_const

variable [IsSFiniteKernel κ] {η : Kernel (α × β) γ} [IsSFiniteKernel η]

theorem ProbabilityTheory.measurableSet_kernel_integrable ⦃f : α → β → E⦄
    (hf : StronglyMeasurable (uncurry f)) :
    MeasurableSet {x | Integrable (f x) (κ x)} := by
  simp_rw [Integrable, hf.of_uncurry_left.aestronglyMeasurable, true_and]
  exact measurableSet_lt (Measurable.lintegral_kernel_prod_right hf.enorm) measurable_const

open ProbabilityTheory.Kernel

namespace MeasureTheory

variable [NormedSpace ℝ E]

/-- Given a measurable family of section masses, one sequence of strongly measurable
functions approximates all section values wherever they exist. -/
theorem StronglyMeasurable.exists_section_integral_approximation {δ : Type*} [SigmaAlgebra δ]
    {f : δ → E} (hf : StronglyMeasurable f) (K : α → Measure β) (T : α → β → δ)
    (hT : ∀ x, Measurable (T x))
    (hK : ∀ s : Set δ, MeasurableSet s → Measurable fun x ↦ K x (T x ⁻¹' s)) :
    ∃ u : ℕ → α → E, (∀ n, StronglyMeasurable (u n)) ∧
      ∀ x z, HasBochnerIntegral (f ∘ T x) z (K x) → Tendsto (fun n ↦ u n x) atTop (𝓝 z) := by
  classical
  borelize E
  have : TopologicalSpace.SeparableSpace (range f ∪ {0} : Set E) :=
    hf.separableSpace_range_union_singleton
  let s := SimpleFunc.approxOn f hf.measurable (range f ∪ {0}) 0 (by simp)
  let u (n : ℕ) (x : α) :=
    ∑ c ∈ (s n).range with c ≠ 0, (K x).real (T x ⁻¹' (s n ⁻¹' {c})) • c
  refine ⟨u, fun n ↦ ?_, fun x z hz ↦ ?_⟩
  · apply Finset.stronglyMeasurable_fun_sum
    intro c _
    exact (hK _ ((s n).measurableSet_fiber c)).ennreal_toReal.stronglyMeasurable.smul_const _
  · have hb := hz.integrable.norm.add hz.integrable.norm
    have hb' (n y) : ‖s n (T x y)‖ ≤ ‖f (T x y)‖ + ‖f (T x y)‖ :=
      SimpleFunc.norm_approxOn_zero_le _ _ (T x y) n
    have hi (n) : HasBochnerIntegral (fun y ↦ s n (T x y)) (u n x) (K x) := by
      let t := (s n).comp (T x) (hT x)
      have ht : Integrable t (K x) := hb.mono' t.aestronglyMeasurable (ae_of_all _ (hb' n))
      have hsub : {c ∈ t.range | c ≠ 0} ⊆ (s n).range := by
        intro c hc
        obtain ⟨y, hy⟩ := SimpleFunc.mem_range.mp (Finset.mem_filter.mp hc).1
        exact SimpleFunc.mem_range.mpr ⟨T x y, hy⟩
      have he := t.hasBochnerIntegral ht
      rw [SimpleFunc.integral_eq_sum_of_subset hsub] at he
      exact he
    refine (hasBochnerIntegral_iff_tendsto_of_dominated_convergence hi hb
      (fun n ↦ ae_of_all _ (hb' n)) ?_).mp hz
    filter_upwards with y
    apply SimpleFunc.tendsto_approxOn
    exact subset_closure (Or.inl (mem_range_self _))

omit [IsSFiniteKernel κ] in
theorem StronglyMeasurable.of_hasBochnerIntegral_kernel {f : β → E} {g : α → E}
    (hf : StronglyMeasurable f) (hg : ∀ x, HasBochnerIntegral f (g x) (κ x)) :
    StronglyMeasurable g := by
  obtain ⟨u, hu, ht⟩ := hf.exists_section_integral_approximation κ (fun _ ↦ id)
    (fun _ ↦ measurable_id) (fun _ hs ↦ κ.measurable_coe hs)
  exact stronglyMeasurable_of_tendsto _ hu (tendsto_pi_nhds.mpr fun x ↦ ht _ _ (hg x))

omit [IsSFiniteKernel κ] in
@[fun_prop]
theorem StronglyMeasurable.integral_kernel {f : β → E} (hf : StronglyMeasurable f)
    (he : ∀ x, BochnerIntegralExists f (κ x)) :
    StronglyMeasurable fun x ↦ integral (κ x) f (he x) :=
  hf.of_hasBochnerIntegral_kernel (fun x ↦ hasBochnerIntegral_integral (he x))

theorem StronglyMeasurable.integral_kernel_prod_right {f : α → β → E}
    (hf : StronglyMeasurable (uncurry f)) (he : ∀ x, BochnerIntegralExists (f x) (κ x)) :
    StronglyMeasurable fun x ↦ integral (κ x) (f x) (he x) := by
  obtain ⟨u, hu, ht⟩ := hf.exists_section_integral_approximation κ Prod.mk
    (fun _ ↦ measurable_prodMk_left) (fun _ hs ↦ Kernel.measurable_kernel_prodMk_left hs)
  exact stronglyMeasurable_of_tendsto _ hu (tendsto_pi_nhds.mpr
    fun x ↦ ht _ _ (hasBochnerIntegral_integral (he x)))

theorem StronglyMeasurable.integral_kernel_prod_right' {f : α × β → E}
    (hf : StronglyMeasurable f) (he : ∀ x, BochnerIntegralExists (fun y ↦ f (x, y)) (κ x)) :
    StronglyMeasurable fun x ↦ integral (κ x) (fun y ↦ f (x, y)) (he x) :=
  StronglyMeasurable.integral_kernel_prod_right (f := curry f) hf he

theorem StronglyMeasurable.integral_kernel_prod_right'' {f : β × γ → E}
    (hf : StronglyMeasurable f) (he : ∀ x, BochnerIntegralExists (fun y ↦ f (x, y)) (η (a, x))) :
    StronglyMeasurable fun x ↦ integral (η (a, x)) (fun y ↦ f (x, y)) (he x) := by
  obtain ⟨u, hu, ht⟩ := hf.exists_section_integral_approximation (fun x ↦ η (a, x)) Prod.mk
    (fun _ ↦ measurable_prodMk_left) (fun _ hs ↦
      (Kernel.measurable_kernel_prodMk_left (κ := η)
        ((measurable_fst.snd.prodMk measurable_snd) hs)).comp measurable_prodMk_left)
  exact stronglyMeasurable_of_tendsto _ hu (tendsto_pi_nhds.mpr
    fun x ↦ ht _ _ (hasBochnerIntegral_integral (he x)))

theorem StronglyMeasurable.integral_kernel_prod_left {f : β → α → E}
    (hf : StronglyMeasurable (uncurry f)) (he : ∀ y, BochnerIntegralExists (fun x ↦ f x y) (κ y)) :
    StronglyMeasurable fun y ↦ integral (κ y) (fun x ↦ f x y) (he y) :=
  (hf.comp_measurable measurable_swap).integral_kernel_prod_right' he

theorem StronglyMeasurable.integral_kernel_prod_left' {f : β × α → E}
    (hf : StronglyMeasurable f) (he : ∀ y, BochnerIntegralExists (fun x ↦ f (x, y)) (κ y)) :
    StronglyMeasurable fun y ↦ integral (κ y) (fun x ↦ f (x, y)) (he y) :=
  (hf.comp_measurable measurable_swap).integral_kernel_prod_right' he

theorem StronglyMeasurable.integral_kernel_prod_left'' {f : γ × β → E}
    (hf : StronglyMeasurable f) (he : ∀ y, BochnerIntegralExists (fun x ↦ f (x, y)) (η (a, y))) :
    StronglyMeasurable fun y ↦ integral (η (a, y)) (fun x ↦ f (x, y)) (he y) :=
  (hf.comp_measurable measurable_swap).integral_kernel_prod_right'' he

end MeasureTheory
