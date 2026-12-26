/-
Copyright (c) 2020 Floris van Doorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn, Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Fubini
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integration on a product

Use `HasBochnerSectionIntegrals f g μ ν` to specify the inner integrals up to a.e. equality.
The theorems `integral_prod` and `integral_integral` evaluate in either direction from one
target-existence proof. In particular the product need not have a complete target and no
section value is required on the exceptional set. The relational Fubini theorem and the
construction of the unique section class are in `Mathlib.MeasureTheory.Integral.Bochner.Fubini`.

The extended nonnegative integral always gives the corresponding Tonelli formula in
`lintegral_productBySections`.
-/

public section

noncomputable section

open Filter Set Function TopologicalSpace UniformSpace
open scoped Topology ENNReal MeasureTheory

namespace MeasureTheory

variable {α β E : Type*} [SigmaAlgebra α] [SigmaAlgebra β] {μ : Measure α} {ν : Measure β}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f f' : α × β → E} {g g' : α → E} {k : β → E} {v : E}

section Measurability

private theorem exists_section_approximation [SFinite ν] (hf : StronglyMeasurable f) :
    ∃ u : ℕ → α → E, (∀ n, StronglyMeasurable (u n)) ∧
      ∀ x z, HasBochnerIntegral (fun y ↦ f (x, y)) z ν →
        Tendsto (fun n ↦ u n x) atTop (𝓝 z) := by
  classical
  borelize E
  have : SeparableSpace (range f ∪ {0} : Set E) := hf.separableSpace_range_union_singleton
  let s := SimpleFunc.approxOn f hf.measurable (range f ∪ {0}) 0 (by simp)
  let u (n : ℕ) (x : α) :=
    ∑ c ∈ (s n).range with c ≠ 0, ν.real (Prod.mk x ⁻¹' (s n ⁻¹' {c})) • c
  refine ⟨u, fun n ↦ ?_, fun x z hz ↦ ?_⟩
  · apply Finset.stronglyMeasurable_fun_sum
    intro c _
    exact (measurable_measure_prodMk_left
      ((s n).measurableSet_fiber c)).ennreal_toReal.stronglyMeasurable.smul_const _
  · have hb := hz.integrable.norm.add hz.integrable.norm
    have hb' (n y) : ‖s n (x, y)‖ ≤ ‖f (x, y)‖ + ‖f (x, y)‖ :=
      SimpleFunc.norm_approxOn_zero_le _ _ (x, y) n
    have hi (n) : HasBochnerIntegral (fun y ↦ s n (x, y)) (u n x) ν := by
      let t := (s n).comp (Prod.mk x) measurable_prodMk_left
      have ht : Integrable t ν := hb.mono' t.aestronglyMeasurable (ae_of_all _ (hb' n))
      have hsub : {c ∈ t.range | c ≠ 0} ⊆ (s n).range := by
        intro c hc
        obtain ⟨y, hy⟩ := SimpleFunc.mem_range.mp (Finset.mem_filter.mp hc).1
        exact SimpleFunc.mem_range.mpr ⟨(x, y), hy⟩
      have he := t.hasBochnerIntegral ht
      rw [SimpleFunc.integral_eq_sum_of_subset hsub] at he
      exact he
    refine (hasBochnerIntegral_iff_tendsto_of_dominated_convergence hi hb
      (fun n ↦ ae_of_all _ (hb' n)) ?_).mp hz
    filter_upwards with y
    apply SimpleFunc.tendsto_approxOn
    exact subset_closure (Or.inl (mem_range_self _))

theorem StronglyMeasurable.integral_prod_right' [SFinite ν] (hf : StronglyMeasurable f)
    (hg : ∀ x, HasBochnerIntegral (fun y ↦ f (x, y)) (g x) ν) :
    StronglyMeasurable g := by
  obtain ⟨u, hu, ht⟩ := exists_section_approximation (ν := ν) hf
  exact stronglyMeasurable_of_tendsto _ hu (tendsto_pi_nhds.mpr fun x ↦ ht _ _ (hg x))

theorem StronglyMeasurable.integral_prod_right [SFinite ν] {f : α → β → E}
    (hf : StronglyMeasurable (uncurry f)) (hg : ∀ x, HasBochnerIntegral (f x) (g x) ν) :
    StronglyMeasurable g :=
  hf.integral_prod_right' hg

theorem StronglyMeasurable.integral_prod_left' [SFinite μ] (hf : StronglyMeasurable f)
    (hk : ∀ y, HasBochnerIntegral (fun x ↦ f (x, y)) (k y) μ) : StronglyMeasurable k :=
  (hf.comp_measurable measurable_swap).integral_prod_right' hk

theorem StronglyMeasurable.integral_prod_left [SFinite μ] {f : α → β → E}
    (hf : StronglyMeasurable (uncurry f)) (hk : ∀ y, HasBochnerIntegral (fun x ↦ f x y) (k y) μ) :
    StronglyMeasurable k :=
  hf.integral_prod_left' hk

theorem AEStronglyMeasurable.integral_prod_right' [SFinite ν]
    (hf : AEStronglyMeasurable f (μ.productBySections ν))
    (hg : HasBochnerSectionIntegrals f g μ ν) : AEStronglyMeasurable g μ := by
  obtain ⟨u, hu, ht⟩ := exists_section_approximation (ν := ν) hf.stronglyMeasurable_mk
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
    (fun n ↦ (hu n).aestronglyMeasurable) ?_
  filter_upwards [hg.congr_ae hf.ae_eq_mk] with x hx using ht x _ hx

end Measurability

variable [SFinite ν]

omit [NormedSpace ℝ E] in
theorem Integrable.integral_norm_prod_left (hf : Integrable f (μ.productBySections ν))
    {b : α → ℝ} (hb : HasBochnerSectionIntegrals (fun z ↦ ‖f z‖) b μ ν) : Integrable b μ :=
  hb.integrable hf.norm

omit [NormedSpace ℝ E] in
theorem Integrable.integral_norm_prod_right [SFinite μ]
    (hf : Integrable f (μ.productBySections ν))
    {b : β → ℝ} (hb : HasBochnerSectionIntegrals (fun z ↦ ‖f z.swap‖) b ν μ) : Integrable b ν :=
  hb.integrable hf.swap.norm

theorem Integrable.integral_prod_left (hf : Integrable f (μ.productBySections ν))
    (hg : HasBochnerSectionIntegrals f g μ ν) : Integrable g μ :=
  hg.integrable hf

theorem Integrable.integral_prod_right [SFinite μ] (hf : Integrable f (μ.productBySections ν))
    (hk : HasBochnerSectionIntegrals (f ∘ Prod.swap) k ν μ) : Integrable k ν :=
  hk.integrable hf.swap

/-- Fubini's theorem for a specified class of section integrals. -/
theorem integral_prod (f : α × β → E) (hf : Integrable f (μ.productBySections ν))
    (hg : HasBochnerSectionIntegrals f g μ ν)
    (hp : BochnerIntegralExists f (μ.productBySections ν) := by bochner_integral_exists) :
    integral (μ.productBySections ν) f hp =
      integral μ g ((hg.bochnerIntegralExists_iff hf).mp hp) :=
  ((hg.hasBochnerIntegral_iff hf).mp (hasBochnerIntegral_integral hp)).integral_eq.symm

theorem integral_integral {f : α → β → E} (hf : Integrable (uncurry f) (μ.productBySections ν))
    (hg : HasBochnerSectionIntegrals (uncurry f) g μ ν)
    (ho : BochnerIntegralExists g μ := by bochner_integral_exists) :
    integral μ g ho = integral (μ.productBySections ν) (uncurry f)
      ((hg.bochnerIntegralExists_iff hf).mpr ho) :=
  ((hg.hasBochnerIntegral_iff hf).mpr (hasBochnerIntegral_integral ho)).integral_eq.symm

/-- Fubini on a rectangle identifies the two possible target values. -/
theorem HasBochnerSectionIntegrals.hasBochnerIntegral_restrict_prod_iff [SFinite μ]
    {s : Set α} {t : Set β} (hg : HasBochnerSectionIntegrals f g (μ.restrict s) (ν.restrict t))
    (hf : IntegrableOn f (s ×ˢ t) (μ.productBySections ν)) :
    HasBochnerIntegral f v ((μ.productBySections ν).restrict (s ×ˢ t)) ↔
      HasBochnerIntegral g v (μ.restrict s) := by
  rw [IntegrableOn, ← Measure.productBySections_restrict] at hf
  rw [← Measure.productBySections_restrict]
  exact hg.hasBochnerIntegral_iff hf

theorem setIntegral_prod [SFinite μ] (f : α × β → E) {s : Set α} {t : Set β}
    (hf : IntegrableOn f (s ×ˢ t) (μ.productBySections ν))
    (hg : HasBochnerSectionIntegrals f g (μ.restrict s) (ν.restrict t))
    (hp : BochnerIntegralExists f ((μ.productBySections ν).restrict (s ×ˢ t)) := by
      bochner_integral_exists) :
    integral ((μ.productBySections ν).restrict (s ×ˢ t)) f hp =
      integral (μ.restrict s) g
        ((hg.hasBochnerIntegral_restrict_prod_iff hf).mp hp.choose_spec).bochnerIntegralExists :=
  ((hg.hasBochnerIntegral_restrict_prod_iff hf).mp
    (hasBochnerIntegral_integral hp)).integral_eq.symm

section

omit [SFinite ν]

theorem integral_fn_integral_add {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (F : E → E') {u : α → E} (hg : HasBochnerSectionIntegrals f g μ ν)
    (hg' : HasBochnerSectionIntegrals f' g' μ ν)
    (hu : HasBochnerSectionIntegrals (f + f') u μ ν) (h : BochnerIntegralExists (F ∘ u) μ) :
    integral μ (F ∘ u) h =
      integral μ (F ∘ (g + g')) (h.congr ((hu.ae_eq (hg.add hg')).fun_comp F)) :=
  integral_congr_ae ((hu.ae_eq (hg.add hg')).fun_comp F) h

theorem integral_integral_add {u : α → E} (hg : HasBochnerSectionIntegrals f g μ ν)
    (hg' : HasBochnerSectionIntegrals f' g' μ ν) (hu : HasBochnerSectionIntegrals (f + f') u μ ν)
    (h : BochnerIntegralExists g μ) (h' : BochnerIntegralExists g' μ) :
    integral μ u ((h.add h').congr ((hg.add hg').ae_eq hu)) =
      integral μ g h + integral μ g' h' :=
  ((hasBochnerIntegral_integral h).add (hasBochnerIntegral_integral h') |>.congr
    ((hg.add hg').ae_eq hu)).integral_eq

theorem integral_integral_add' (hg : HasBochnerSectionIntegrals f g μ ν)
    (hg' : HasBochnerSectionIntegrals f' g' μ ν)
    (h : BochnerIntegralExists g μ) (h' : BochnerIntegralExists g' μ) :
    integral μ (g + g') (h.add h') = integral μ g h + integral μ g' h' :=
  integral_integral_add hg hg' (hg.add hg') h h'

theorem integral_fn_integral_sub {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (F : E → E') {u : α → E} (hg : HasBochnerSectionIntegrals f g μ ν)
    (hg' : HasBochnerSectionIntegrals f' g' μ ν)
    (hu : HasBochnerSectionIntegrals (f - f') u μ ν) (h : BochnerIntegralExists (F ∘ u) μ) :
    integral μ (F ∘ u) h =
      integral μ (F ∘ (g - g')) (h.congr ((hu.ae_eq (hg.sub hg')).fun_comp F)) :=
  integral_congr_ae ((hu.ae_eq (hg.sub hg')).fun_comp F) h

theorem integral_integral_sub {u : α → E} (hg : HasBochnerSectionIntegrals f g μ ν)
    (hg' : HasBochnerSectionIntegrals f' g' μ ν) (hu : HasBochnerSectionIntegrals (f - f') u μ ν)
    (h : BochnerIntegralExists g μ) (h' : BochnerIntegralExists g' μ) :
    integral μ u ((h.sub h').congr ((hg.sub hg').ae_eq hu)) =
      integral μ g h - integral μ g' h' :=
  ((hasBochnerIntegral_integral h).sub (hasBochnerIntegral_integral h') |>.congr
    ((hg.sub hg').ae_eq hu)).integral_eq

theorem integral_integral_sub' (hg : HasBochnerSectionIntegrals f g μ ν)
    (hg' : HasBochnerSectionIntegrals f' g' μ ν)
    (h : BochnerIntegralExists g μ) (h' : BochnerIntegralExists g' μ) :
    integral μ (g - g') (h.sub h') = integral μ g h - integral μ g' h' :=
  integral_integral_sub hg hg' (hg.sub hg') h h'

theorem lintegral_fn_integral_sub (F : E → ℝ≥0∞) {u : α → E}
    (hg : HasBochnerSectionIntegrals f g μ ν) (hg' : HasBochnerSectionIntegrals f' g' μ ν)
    (hu : HasBochnerSectionIntegrals (f - f') u μ ν) :
    (∫⁻ x, F (u x) ∂μ) = ∫⁻ x, F (g x - g' x) ∂μ :=
  lintegral_congr_ae ((hu.ae_eq (hg.sub hg')).fun_comp F)

end

/-- Iterated integration is continuous on every family of integrable classes for which
the iterated integrals exist in the target. -/
theorem continuous_integral_integral {Z : Type*} [TopologicalSpace Z]
    {u : Z → α × β →₁[μ.productBySections ν] E} {b : Z → α → E} {w : Z → E}
    (hu : Continuous u) (hb : ∀ z, HasBochnerSectionIntegrals (u z) (b z) μ ν)
    (hw : ∀ z, HasBochnerIntegral (b z) (w z) μ) : Continuous w := by
  apply (Completion.isUniformInducing_coe E).isInducing.continuous_iff.mpr
  refine (L1.completedIntegral.continuous.comp hu).congr fun z ↦ ?_
  have h := ((hb z).hasBochnerIntegral_iff (L1.integrable_coeFn _)).mpr (hw z)
  have he := h.completedIntegral_eq
  rw [Integrable.toL1_coeFn] at he
  exact he

variable [SFinite μ]

theorem integral_prod_swap (f : α × β → E) (hp : BochnerIntegralExists f (μ.productBySections ν)) :
    integral (ν.productBySections μ) (f ∘ Prod.swap)
      ((hasBochnerIntegral_prod_swap_iff hp.integrable).mpr hp.choose_spec).bochnerIntegralExists =
        integral (μ.productBySections ν) f hp :=
  ((hasBochnerIntegral_prod_swap_iff hp.integrable).mpr
    (hasBochnerIntegral_integral hp)).integral_eq

/-- Swapping the two factors of a rectangle preserves the specified integral. -/
theorem HasBochnerIntegral.restrict_prod_swap {s : Set α} {t : Set β}
    (h : HasBochnerIntegral f v ((μ.productBySections ν).restrict (s ×ˢ t))) :
    HasBochnerIntegral (f ∘ Prod.swap) v ((ν.productBySections μ).restrict (t ×ˢ s)) := by
  rw [← Measure.productBySections_restrict] at h ⊢
  exact (hasBochnerIntegral_prod_swap_iff h.integrable).mpr h

theorem setIntegral_prod_swap (s : Set α) (t : Set β) (f : α × β → E)
    (hp : BochnerIntegralExists f ((μ.productBySections ν).restrict (s ×ˢ t)) := by
      bochner_integral_exists) :
    integral ((ν.productBySections μ).restrict (t ×ˢ s)) (f ∘ Prod.swap)
      hp.choose_spec.restrict_prod_swap.bochnerIntegralExists =
        integral ((μ.productBySections ν).restrict (s ×ˢ t)) f hp :=
  (hasBochnerIntegral_integral hp).restrict_prod_swap.integral_eq

theorem integral_prod_symm (f : α × β → E) (hf : Integrable f (μ.productBySections ν))
    (hk : HasBochnerSectionIntegrals (f ∘ Prod.swap) k ν μ)
    (hp : BochnerIntegralExists f (μ.productBySections ν) := by bochner_integral_exists) :
    integral (μ.productBySections ν) f hp =
      integral ν k ((hk.bochnerIntegralExists_iff hf.swap).mp
        ((hasBochnerIntegral_prod_swap_iff hf).mpr hp.choose_spec).bochnerIntegralExists) :=
  ((hk.hasBochnerIntegral_iff hf.swap).mp ((hasBochnerIntegral_prod_swap_iff hf).mpr
    (hasBochnerIntegral_integral hp))).integral_eq.symm

theorem integral_integral_symm {f : α → β → E}
    (hf : Integrable (uncurry f) (μ.productBySections ν))
    (hg : HasBochnerSectionIntegrals (uncurry f) g μ ν)
    (ho : BochnerIntegralExists g μ := by
      have := hg.integrable hf
      bochner_integral_exists) :
    integral μ g ho =
      integral (ν.productBySections μ) (uncurry f ∘ Prod.swap)
        ((hasBochnerIntegral_prod_swap_iff hf).mpr
          ((hg.hasBochnerIntegral_iff hf).mpr ho.choose_spec)).bochnerIntegralExists :=
  ((hasBochnerIntegral_prod_swap_iff hf).mpr ((hg.hasBochnerIntegral_iff hf).mpr
    (hasBochnerIntegral_integral ho))).integral_eq.symm

theorem integral_integral_swap {f : α → β → E}
    (hf : Integrable (uncurry f) (μ.productBySections ν))
    (hg : HasBochnerSectionIntegrals (uncurry f) g μ ν)
    (hk : HasBochnerSectionIntegrals (uncurry f ∘ Prod.swap) k ν μ)
    (ho : BochnerIntegralExists g μ := by
      have := hg.integrable hf
      bochner_integral_exists) :
    integral μ g ho =
      integral ν k ((hg.swap_iff hk hf).mp ho.choose_spec).bochnerIntegralExists :=
  ((hg.swap_iff hk hf).mp (hasBochnerIntegral_integral ho)).integral_eq.symm

omit [SFinite μ] [SFinite ν] in
private theorem hasBochnerIntegral_orient_iff (a b : ℝ) :
    HasBochnerIntegral (fun x ↦ if a ≤ b then g x else -g x) (if a ≤ b then v else -v) μ ↔
      HasBochnerIntegral g v μ := by
  by_cases hab : a ≤ b
  · simp [hab]
  · simp only [ite_eq_right hab, ← Pi.neg_def]
    exact ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

/-- A section integral over an oriented interval can be interchanged with a Bochner
integral once both section functions have been specified almost everywhere. -/
theorem hasIntervalIntegral_integral_swap_iff {a b : ℝ} {f : ℝ → α → E} {g : ℝ → E} {k : α → E}
    (hf : Integrable (uncurry f) ((volume.restrict (uIoc a b)).productBySections μ))
    (hg : HasBochnerSectionIntegrals (uncurry f) g (volume.restrict (uIoc a b)) μ)
    (hk : ∀ᵐ y ∂μ, HasIntervalIntegral (fun x ↦ f x y) (k y) volume a b) :
    HasIntervalIntegral g v volume a b ↔ HasBochnerIntegral k v μ := by
  have hk' : HasBochnerSectionIntegrals (uncurry f ∘ Prod.swap)
      (fun y ↦ if a ≤ b then k y else -k y) μ (volume.restrict (uIoc a b)) := hk
  exact (hg.swap_iff hk' hf).trans (hasBochnerIntegral_orient_iff a b)

/-- Swap an oriented interval integral with a Bochner integral, with section values
specified only almost everywhere. -/
lemma intervalIntegral_integral_swap {a b : ℝ} {f : ℝ → α → E} {g : ℝ → E} {k : α → E}
    (hf : Integrable (uncurry f) ((volume.restrict (uIoc a b)).productBySections μ))
    (hg : HasBochnerSectionIntegrals (uncurry f) g (volume.restrict (uIoc a b)) μ)
    (hk : ∀ᵐ y ∂μ, HasIntervalIntegral (fun x ↦ f x y) (k y) volume a b)
    (ho : IntervalIntegralExists g volume a b := by
      have := intervalIntegrable_iff.mpr (hg.integrable hf)
      interval_integral_exists) :
    intervalIntegral g a b volume ho = integral μ k
      ((hasIntervalIntegral_integral_swap_iff hf hg hk).mp ho.choose_spec).bochnerIntegralExists :=
  ((hasIntervalIntegral_integral_swap_iff hf hg hk).mp
    (hasIntervalIntegral_intervalIntegral ho)).integral_eq.symm

/-- A rectangle can be integrated in either order, including reversed orientations. -/
theorem hasIntervalIntegral_intervalIntegral_swap_iff {F : ℝ → ℝ → E} {a b c d : ℝ}
    {g k : ℝ → E} (hf : IntegrableOn F.uncurry (uIoc a b ×ˢ uIoc c d))
    (hg : ∀ᵐ x ∂volume.restrict (uIoc a b), HasIntervalIntegral (F x) (g x) volume c d)
    (hk : ∀ᵐ y ∂volume.restrict (uIoc c d), HasIntervalIntegral (fun x ↦ F x y) (k y) volume a b) :
    HasIntervalIntegral g v volume a b ↔ HasIntervalIntegral k v volume c d := by
  rw [IntegrableOn, Measure.volume_eq_productBySections, ← Measure.productBySections_restrict] at hf
  have hg' : HasBochnerSectionIntegrals F.uncurry (fun x ↦ if c ≤ d then g x else -g x)
      (volume.restrict (uIoc a b)) (volume.restrict (uIoc c d)) := hg
  have hk' : HasBochnerSectionIntegrals (F.uncurry ∘ Prod.swap)
      (fun y ↦ if a ≤ b then k y else -k y)
      (volume.restrict (uIoc c d)) (volume.restrict (uIoc a b)) := hk
  have he : (if c ≤ d then (if a ≤ b then v else -v) else -(if a ≤ b then v else -v)) =
      (if a ≤ b then (if c ≤ d then v else -v) else -(if c ≤ d then v else -v)) := by
    split_ifs <;> rfl
  unfold HasIntervalIntegral
  rw [← hasBochnerIntegral_orient_iff c d, hg'.swap_iff hk' hf, he,
    hasBochnerIntegral_orient_iff a b]

/-- Swap two oriented interval integrals on a rectangle. -/
lemma intervalIntegral_intervalIntegral_swap {F : ℝ → ℝ → E} {a b c d : ℝ}
    {g k : ℝ → E} (hf : IntegrableOn F.uncurry (uIoc a b ×ˢ uIoc c d))
    (hg : ∀ᵐ x ∂volume.restrict (uIoc a b), HasIntervalIntegral (F x) (g x) volume c d)
    (hk : ∀ᵐ y ∂volume.restrict (uIoc c d), HasIntervalIntegral (fun x ↦ F x y) (k y) volume a b)
    (ho : IntervalIntegralExists g volume a b := by interval_integral_exists) :
    intervalIntegral g a b volume ho =
      intervalIntegral k c d volume ((hasIntervalIntegral_intervalIntegral_swap_iff hf hg hk).mp
        ho.choose_spec).intervalIntegralExists :=
  ((hasIntervalIntegral_intervalIntegral_swap_iff hf hg hk).mp
    (hasIntervalIntegral_intervalIntegral ho)).intervalIntegral_eq.symm

section Bilinear

omit [SFinite μ]

theorem HasBochnerIntegral.prod_bilin {E F G 𝕜 : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace 𝕜 G]
    (B : E →L[𝕜] F →L[𝕜] G) {f : α → E} {g : β → F} {u : E} {v : F}
    (hf : HasBochnerIntegral f u μ) (hg : HasBochnerIntegral g v ν) :
    HasBochnerIntegral (fun z ↦ B (f z.1) (g z.2)) (B u v) (μ.productBySections ν) := by
  have hi : Integrable (fun z ↦ B (f z.1) (g z.2)) (μ.productBySections ν) :=
    hf.integrable.op_fst_snd (by fun_prop) ⟨‖B‖, B.le_opNorm₂⟩ hg.integrable
  have hs : HasBochnerSectionIntegrals (fun z ↦ B (f z.1) (g z.2))
      (fun x ↦ B (f x) v) μ ν :=
    ae_of_all _ fun x ↦ hg.continuousLinearMap ((B (f x)).restrictScalars ℝ)
  exact (hs.hasBochnerIntegral_iff hi).mpr (hf.continuousLinearMap ((B.flip v).restrictScalars ℝ))

theorem integral_prod_bilin {E F G 𝕜 : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace 𝕜 G]
    (B : E →L[𝕜] F →L[𝕜] G) {f : α → E} {g : β → F}
    (hf : BochnerIntegralExists f μ) (hg : BochnerIntegralExists g ν) :
    integral (μ.productBySections ν) (fun z ↦ B (f z.1) (g z.2))
      (HasBochnerIntegral.prod_bilin B hf.choose_spec hg.choose_spec).bochnerIntegralExists =
      B (integral μ f hf) (integral ν g hg) :=
  (HasBochnerIntegral.prod_bilin B (hasBochnerIntegral_integral hf)
    (hasBochnerIntegral_integral hg)).integral_eq

theorem HasBochnerIntegral.prod_smul {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    {f : α → 𝕜} {g : β → E} {u : 𝕜} {v : E}
    (hf : HasBochnerIntegral f u μ) (hg : HasBochnerIntegral g v ν) :
    HasBochnerIntegral (fun z ↦ f z.1 • g z.2) (u • v) (μ.productBySections ν) :=
  HasBochnerIntegral.prod_bilin (ContinuousLinearMap.lsmul 𝕜 𝕜) hf hg

theorem integral_prod_smul {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] (f : α → 𝕜) (g : β → E)
    (hf : BochnerIntegralExists f μ := by bochner_integral_exists)
    (hg : BochnerIntegralExists g ν := by bochner_integral_exists) :
    integral (μ.productBySections ν) (fun z ↦ f z.1 • g z.2)
      (hf.choose_spec.prod_smul hg.choose_spec).bochnerIntegralExists =
      integral μ f hf • integral ν g hg :=
  ((hasBochnerIntegral_integral hf).prod_smul (hasBochnerIntegral_integral hg)).integral_eq

theorem integral_prod_mul {L : Type*} [RCLike L] (f : α → L) (g : β → L)
    (hf : BochnerIntegralExists f μ := by bochner_integral_exists)
    (hg : BochnerIntegralExists g ν := by bochner_integral_exists) :
    integral (μ.productBySections ν) (fun z ↦ f z.1 * g z.2)
      (hf.choose_spec.prod_smul hg.choose_spec).bochnerIntegralExists =
      integral μ f hf * integral ν g hg :=
  integral_prod_smul f g hf hg

theorem HasBochnerIntegral.comp_snd [IsFiniteMeasure μ] {f : β → E}
    (hf : HasBochnerIntegral f v ν) :
    HasBochnerIntegral (fun z ↦ f z.2) (μ.real univ • v) (μ.productBySections ν) := by
  simpa using (hasBochnerIntegral_const (μ := μ) (1 : ℝ)).prod_smul hf

theorem integral_fun_snd [IsFiniteMeasure μ] (f : β → E)
    (hf : BochnerIntegralExists f ν := by bochner_integral_exists) :
    integral (μ.productBySections ν) (fun z ↦ f z.2)
      (hf.choose_spec.comp_snd (μ := μ)).bochnerIntegralExists = μ.real univ • integral ν f hf :=
  ((hasBochnerIntegral_integral hf).comp_snd (μ := μ)).integral_eq

end Bilinear

theorem setIntegral_prod_mul {L : Type*} [RCLike L] (f : α → L) (g : β → L) (s : Set α)
    (t : Set β) (hf : BochnerIntegralExists f (μ.restrict s))
    (hg : BochnerIntegralExists g (ν.restrict t)) :
    integral ((μ.productBySections ν).restrict (s ×ˢ t)) (fun z ↦ f z.1 * g z.2)
      (by rw [← Measure.productBySections_restrict]
          exact (hf.choose_spec.prod_smul hg.choose_spec).bochnerIntegralExists) =
      integral (μ.restrict s) f hf * integral (ν.restrict t) g hg := by
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  rw [← Measure.productBySections_restrict]
  exact (hasBochnerIntegral_integral hf).prod_smul (hasBochnerIntegral_integral hg)

theorem HasBochnerIntegral.comp_fst [IsFiniteMeasure ν] {f : α → E}
    (hf : HasBochnerIntegral f v μ) :
    HasBochnerIntegral (fun z ↦ f z.1) (ν.real univ • v) (μ.productBySections ν) := by
  have h := hf.comp_snd (μ := ν)
  exact (hasBochnerIntegral_prod_swap_iff h.integrable).mpr h

theorem integral_fun_fst [IsFiniteMeasure ν] (f : α → E)
    (hf : BochnerIntegralExists f μ := by bochner_integral_exists) :
    integral (μ.productBySections ν) (fun z ↦ f z.1)
      (hf.choose_spec.comp_fst (ν := ν)).bochnerIntegralExists = ν.real univ • integral μ f hf :=
  ((hasBochnerIntegral_integral hf).comp_fst (ν := ν)).integral_eq

section ContinuousLinearMap

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {mE : SigmaAlgebra E}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {mF : SigmaAlgebra F}
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {μ : Measure E} [IsProbabilityMeasure μ] {ν : Measure F} [IsProbabilityMeasure ν]
  {L : E × F →L[ℝ] G}

lemma integrable_continuousLinearMap_prod'
    (hLμ : Integrable (L.comp (.inl ℝ E F)) μ) (hLν : Integrable (L.comp (.inr ℝ E F)) ν) :
    Integrable L (μ.prod ν) := by
  rw [Measure.prod_eq_productBySections μ ν]
  change Integrable (fun v ↦ L v) (μ.productBySections ν)
  simp_rw [← L.comp_inl_add_comp_inr]
  exact (hLμ.comp_fst ν).add (hLν.comp_snd μ)

lemma integrable_continuousLinearMap_prod (hμ : Integrable id μ) (hν : Integrable id ν) :
    Integrable L (μ.prod ν) :=
  integrable_continuousLinearMap_prod' (ContinuousLinearMap.integrable_comp _ hμ)
    (ContinuousLinearMap.integrable_comp _ hν)

theorem HasBochnerIntegral.continuousLinearMap_prod {u v : G}
    (hLμ : HasBochnerIntegral (L.comp (.inl ℝ E F)) u μ)
    (hLν : HasBochnerIntegral (L.comp (.inr ℝ E F)) v ν) :
    HasBochnerIntegral L (u + v) (μ.prod ν) := by
  rw [Measure.prod_eq_productBySections μ ν]
  have h₁ := hLμ.comp_fst (ν := ν)
  have h₂ := hLν.comp_snd (μ := μ)
  rw [probReal_univ, one_smul] at h₁ h₂
  refine (h₁.add h₂).congr (ae_of_all _ fun p ↦ ?_)
  exact L.comp_inl_add_comp_inr p

lemma integral_continuousLinearMap_prod'
    (hLμ : BochnerIntegralExists (L.comp (.inl ℝ E F)) μ)
    (hLν : BochnerIntegralExists (L.comp (.inr ℝ E F)) ν) :
    integral (μ.prod ν) L (hLμ.choose_spec.continuousLinearMap_prod hLν.choose_spec
      |>.bochnerIntegralExists) = integral μ (L.comp (.inl ℝ E F)) hLμ +
        integral ν (L.comp (.inr ℝ E F)) hLν :=
  ((hasBochnerIntegral_integral hLμ).continuousLinearMap_prod
    (hasBochnerIntegral_integral hLν)).integral_eq

lemma integral_continuousLinearMap_prod (hμ : BochnerIntegralExists id μ)
    (hν : BochnerIntegralExists id ν) :
    integral (μ.prod ν) L
      (by
        have h₁ : BochnerIntegralExists (L.comp (.inl ℝ E F)) μ :=
          hμ.continuousLinearMap (L.comp (.inl ℝ E F))
        have h₂ : BochnerIntegralExists (L.comp (.inr ℝ E F)) ν :=
          hν.continuousLinearMap (L.comp (.inr ℝ E F))
        exact (h₁.choose_spec.continuousLinearMap_prod h₂.choose_spec).bochnerIntegralExists) =
      integral μ (L.comp (.inl ℝ E F)) (hμ.continuousLinearMap (L.comp (.inl ℝ E F))) +
        integral ν (L.comp (.inr ℝ E F)) (hν.continuousLinearMap (L.comp (.inr ℝ E F))) :=
  integral_continuousLinearMap_prod' (hμ.continuousLinearMap (L.comp (.inl ℝ E F)))
    (hν.continuousLinearMap (L.comp (.inr ℝ E F)))

end ContinuousLinearMap

section CompactSupport

omit [SFinite μ] [SFinite ν]

private theorem hasBochnerIntegral_restrict_iff_of_ae_zero {s : Set α} (hs : MeasurableSet s)
    (h : g =ᵐ[μ.restrict sᶜ] 0) :
    HasBochnerIntegral g v (μ.restrict s) ↔ HasBochnerIntegral g v μ := by
  have hz : HasBochnerIntegral g 0 (μ.restrict sᶜ) := HasBochnerIntegral.zero.congr h.symm
  constructor
  · intro hi
    simpa only [add_zero, Measure.restrict_add_restrict_compl hs] using hi.add_measure hz
  · intro hi
    have hsum : HasBochnerIntegral g v (μ.restrict s + μ.restrict sᶜ) := by
      rwa [Measure.restrict_add_restrict_compl hs]
    simpa only [sub_zero] using hsum.left_of_add_measure hz

variable {X Y : Type*} [SigmaAlgebra X] [SigmaAlgebra Y] {ρ : Measure X} {σ : Measure Y}

private theorem restrict_sections {u : X → Y → E} {b : X → E} {s : Set X} {t : Set Y}
    (h : HasBochnerSectionIntegrals u.uncurry b ρ σ)
    (ht : MeasurableSet t) (hu : ∀ x y, y ∉ t → u x y = 0) :
    HasBochnerSectionIntegrals u.uncurry b (ρ.restrict s) (σ.restrict t) := by
  filter_upwards [ae_restrict_of_ae h] with x hx
  exact (hasBochnerIntegral_restrict_iff_of_ae_zero ht
    (ae_restrict_of_forall_mem ht.compl fun y hy ↦ hu x y hy)).mpr hx

private theorem section_ae_zero {u : X → Y → E} {b : X → E} {s : Set X}
    (h : HasBochnerSectionIntegrals u.uncurry b ρ σ) (hs : MeasurableSet s)
    (hu : ∀ x y, x ∉ s → u x y = 0) :
    b =ᵐ[ρ.restrict sᶜ] 0 := by
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem hs.compl] with x hx hxs
  exact hx.unique (HasBochnerIntegral.zero.congr (ae_of_all _ fun y ↦ (hu x y hxs).symm))

variable [TopologicalSpace X] [TopologicalSpace Y] [OpensSigmaAlgebra X] [OpensSigmaAlgebra Y]

/-- Swap integrals with compact support. Restricting to finite measurable supersets of
the projected support avoids any σ-finiteness assumption on the ambient measures. -/
theorem hasBochnerIntegral_swap_iff_of_hasCompactSupport
    {f : X → Y → E} {g : X → E} {k : Y → E}
    (hf : Continuous f.uncurry) (h'f : HasCompactSupport f.uncurry)
    [IsFiniteMeasureOnCompacts ρ] [IsFiniteMeasureOnCompacts σ]
    (hg : HasBochnerSectionIntegrals f.uncurry g ρ σ)
    (hk : HasBochnerSectionIntegrals (f.uncurry ∘ Prod.swap) k σ ρ) :
    HasBochnerIntegral g v ρ ↔ HasBochnerIntegral k v σ := by
  let U := toMeasurable ρ (Prod.fst '' tsupport f.uncurry)
  let V := toMeasurable σ (Prod.snd '' tsupport f.uncurry)
  have hU : MeasurableSet U := measurableSet_toMeasurable _ _
  have hV : MeasurableSet V := measurableSet_toMeasurable _ _
  have : Fact (ρ U < ∞) :=
    ⟨(measure_toMeasurable _).trans_lt (IsCompact.image h'f continuous_fst).measure_lt_top⟩
  have : Fact (σ V < ∞) :=
    ⟨(measure_toMeasurable _).trans_lt (IsCompact.image h'f continuous_snd).measure_lt_top⟩
  have hu (x y) (hx : x ∉ U) : f x y = 0 := by
    by_contra hn
    exact hx (subset_toMeasurable _ _
      (mem_image_of_mem Prod.fst (subset_tsupport f.uncurry
        (show (x, y) ∈ support f.uncurry from hn))))
  have hv (x y) (hy : y ∉ V) : f x y = 0 := by
    by_contra hn
    exact hy (subset_toMeasurable _ _
      (mem_image_of_mem Prod.snd (subset_tsupport f.uncurry
        (show (x, y) ∈ support f.uncurry from hn))))
  have hi : Integrable f.uncurry ((ρ.restrict U).productBySections (σ.restrict V)) := by
    obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support h'f
    exact Integrable.of_bound (h'f.stronglyMeasurable_of_prod hf).aestronglyMeasurable C
      (ae_of_all _ hC)
  have hg' := restrict_sections (s := U) (u := f) hg hV hv
  have hk' := restrict_sections (s := V) (u := fun y x ↦ f x y) hk hU (fun y x ↦ hu x y)
  have hgl := hasBochnerIntegral_restrict_iff_of_ae_zero (v := v) hU
    (section_ae_zero (u := f) hg hU hu)
  have hkr := hasBochnerIntegral_restrict_iff_of_ae_zero (v := v) hV
    (section_ae_zero (u := fun y x ↦ f x y) hk hV (fun y x ↦ hv x y))
  exact hgl.symm.trans ((hg'.swap_iff hk' hi).trans hkr)

/-- For compactly supported continuous functions an outer value in one order
determines the outer value in the other order. -/
lemma integral_integral_swap_of_hasCompactSupport
    {f : X → Y → E} {g : X → E} {k : Y → E}
    (hf : Continuous f.uncurry) (h'f : HasCompactSupport f.uncurry)
    [IsFiniteMeasureOnCompacts ρ] [IsFiniteMeasureOnCompacts σ]
    (hg : HasBochnerSectionIntegrals f.uncurry g ρ σ)
    (hk : HasBochnerSectionIntegrals (f.uncurry ∘ Prod.swap) k σ ρ)
    (ho : BochnerIntegralExists g ρ := by bochner_integral_exists) :
    integral ρ g ho =
      integral σ k ((hasBochnerIntegral_swap_iff_of_hasCompactSupport hf h'f hg hk).mp
        ho.choose_spec).bochnerIntegralExists :=
  ((hasBochnerIntegral_swap_iff_of_hasCompactSupport hf h'f hg hk).mp
    (hasBochnerIntegral_integral ho)).integral_eq.symm

end CompactSupport

end MeasureTheory
