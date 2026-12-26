/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Evaluation

/-!
# Fubini's theorem for integrals in a normed space

`HasBochnerSectionIntegrals f g μ ν` specifies the values of the inner integrals almost
everywhere. When `f` is integrable, such a `g` determines a unique `L¹` class. The class
exists precisely when almost all sections have integrals in the target, which holds in
particular for complete targets.

The product and outer integrals agree in the completion. Thus, given the section relation,
each integral has a specified target value exactly when the other does. The product integral
alone need not determine any target-valued section integrals.
-/

@[expose] public section

open Filter UniformSpace Set TopologicalSpace
open scoped ENNReal Topology

namespace MeasureTheory

variable {α β E : Type*} {mα : SigmaAlgebra α} {mβ : SigmaAlgebra β}
  {μ : Measure α} {ν : Measure β} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f f' : α × β → E} {g g' : α → E} {v : E}

/-- Almost every section in the second variable has the specified integral in `E`. -/
def HasBochnerSectionIntegrals (f : α × β → E) (g : α → E) (μ : Measure α) (ν : Measure β) :
    Prop :=
  ∀ᵐ x ∂μ, HasBochnerIntegral (fun y ↦ f (x, y)) (g x) ν

theorem HasBochnerSectionIntegrals.ae_eq (h : HasBochnerSectionIntegrals f g μ ν)
    (h' : HasBochnerSectionIntegrals f g' μ ν) : g =ᵐ[μ] g' := by
  filter_upwards [h, h'] with x hx hx' using hx.unique hx'

theorem HasBochnerSectionIntegrals.congr (h : HasBochnerSectionIntegrals f g μ ν)
    (hgg' : g =ᵐ[μ] g') : HasBochnerSectionIntegrals f g' μ ν := by
  filter_upwards [h, hgg'] with x hx he
  rwa [← he]

theorem HasBochnerSectionIntegrals.ae_exists (h : HasBochnerSectionIntegrals f g μ ν) :
    ∀ᵐ x ∂μ, BochnerIntegralExists (fun y ↦ f (x, y)) ν := by
  filter_upwards [h] with x hx using hx.bochnerIntegralExists

theorem HasBochnerSectionIntegrals.add {h : α × β → E} {k : α → E}
    (hf : HasBochnerSectionIntegrals f g μ ν) (hh : HasBochnerSectionIntegrals h k μ ν) :
    HasBochnerSectionIntegrals (f + h) (g + k) μ ν := by
  filter_upwards [hf, hh] with x hx hy using hx.add hy

theorem HasBochnerSectionIntegrals.sub {h : α × β → E} {k : α → E}
    (hf : HasBochnerSectionIntegrals f g μ ν) (hh : HasBochnerSectionIntegrals h k μ ν) :
    HasBochnerSectionIntegrals (f - h) (g - k) μ ν := by
  filter_upwards [hf, hh] with x hx hy using hx.sub hy

theorem HasBochnerSectionIntegrals.continuousLinearMap {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (h : HasBochnerSectionIntegrals f g μ ν)
    (T : E →L[ℝ] F) : HasBochnerSectionIntegrals (T ∘ f) (T ∘ g) μ ν := by
  filter_upwards [h] with x hx using hx.continuousLinearMap T

private theorem hasBochnerIntegral_of_nonneg {u : α → ℝ} (hi : Integrable u μ)
    (hu : ∀ x, 0 ≤ u x) :
    HasBochnerIntegral u (∫⁻ x, ENNReal.ofReal (u x) ∂μ).toReal μ := by
  let z := hi.toL1 u
  have hp : Lp.posPart z = z := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_posPart z, hi.coeFn_toL1] with x hx hx'
    change z x = u x at hx'
    rw [hx, hx', max_eq_left (hu x)]
  have hn : Lp.negPart z = 0 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_negPart z, hi.coeFn_toL1, Lp.coeFn_zero ℝ 1 μ] with x hx hx' hzero
    change z x = u x at hx'
    rw [hx, hx', min_eq_right (hu x), neg_zero, hzero]
    rfl
  have he : L1.integral z = (∫⁻ x, ENNReal.ofReal (u x) ∂μ).toReal := by
    rw [L1.integral_eq_norm_posPart_sub, hp, hn, norm_zero, sub_zero]
    unfold z
    rw [Integrable.norm_toL1_eq_lintegral_norm]
    simp_rw [Real.norm_of_nonneg (hu _)]
  rw [← he]
  exact hi.hasBochnerIntegral

/-- The completed integral on the `L¹` class agrees with the checked integral of the
function embedded in the completion. -/
theorem Integrable.completedIntegral_eq_integral {u : α → E} (hu : Integrable u μ) :
    L1.completedIntegral (hu.toL1 u) = integral μ (fun x ↦ (u x : Completion E))
      ((Completion.toComplL : E →L[ℝ] Completion E).integrable_comp hu).bochnerIntegralExists := by
  have hi : Integrable (fun x ↦ (u x : Completion E)) μ :=
    (Completion.toComplL : E →L[ℝ] Completion E).integrable_comp hu
  rw [integral_eq _ hi]
  exact L1.completedIntegral_apply _

variable [SFinite ν]

omit [NormedSpace ℝ E] in
/-- A product-integrable function has an a.e.-equal representative whose sections are
integrable at every first coordinate. Changing it on the exceptional cylinder preserves
the product class and avoids evaluating any integral of a nonintegrable section. -/
theorem Integrable.exists_ae_eq_integrable_sections
    (hf : Integrable f (μ.productBySections ν)) :
    ∃ u : α × β → E, f =ᵐ[μ.productBySections ν] u ∧
      ∀ x, Integrable (fun y ↦ u (x, y)) ν := by
  classical
  let s := {x | Integrable (fun y ↦ f (x, y)) ν}
  have hs : ∀ᵐ x ∂μ, x ∈ s := hf.prod_right_ae
  refine ⟨(Prod.fst ⁻¹' s).indicator f, ?_, ?_⟩
  · filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := ν)).ae hs] with z hz
    exact (Set.indicator_of_mem (show z ∈ Prod.fst ⁻¹' s from hz) f).symm
  · intro x
    by_cases hx : x ∈ s
    · simpa [Set.indicator, hx] using (show Integrable (fun y ↦ f (x, y)) ν from hx)
    · simp [Set.indicator, hx]

theorem HasBochnerSectionIntegrals.congr_ae (h : HasBochnerSectionIntegrals f g μ ν)
    (hff' : f =ᵐ[μ.productBySections ν] f') : HasBochnerSectionIntegrals f' g μ ν := by
  filter_upwards [h, Measure.ae_ae_of_ae_prod hff'] with x hx he using hx.congr he

private theorem hasBochnerIntegral_section_mass {s : Set (α × β)} (hs : MeasurableSet s)
    (hfin : (μ.productBySections ν) s ≠ ∞) :
    HasBochnerIntegral (fun x ↦ ν.real (Prod.mk x ⁻¹' s)) ((μ.productBySections ν).real s) μ := by
  have h := hasBochnerIntegral_of_nonneg (Measure.integrable_measure_prodMk_left hs hfin)
    (fun _ ↦ measureReal_nonneg)
  have he : (∫⁻ x, ENNReal.ofReal (ν.real (Prod.mk x ⁻¹' s)) ∂μ) = (μ.productBySections ν) s := by
    rw [Measure.productBySections_apply hs]
    apply lintegral_congr_ae
    filter_upwards [Measure.ae_measure_lt_top hs hfin] with x hx
    exact ENNReal.ofReal_toReal hx.ne
  rwa [he] at h

/-- For an integrable simple function the sum of the section masses, weighted by the
nonzero values, represents its section integrals. Each mass is finite almost everywhere. -/
private theorem simple_sections (s : SimpleFunc (α × β) E)
    (hs : Integrable s (μ.productBySections ν)) :
    ∃ u : α → E, HasBochnerSectionIntegrals s u μ ν ∧
      HasBochnerIntegral u (s.integral _ hs) μ := by
  classical
  let G := fun c : E ↦ fun x ↦ ν.real (Prod.mk x ⁻¹' (s ⁻¹' {c})) • c
  refine ⟨∑ c ∈ s.range with c ≠ 0, G c, ?_, ?_⟩
  · filter_upwards [hs.prod_right_ae] with x hx
    let t := s.comp (Prod.mk x) measurable_prodMk_left
    have ht : Integrable t ν := hx
    have hsub : {c ∈ t.range | c ≠ 0} ⊆ s.range := by
      intro c hc
      obtain ⟨y, hy⟩ := SimpleFunc.mem_range.mp (Finset.mem_filter.mp hc).1
      exact SimpleFunc.mem_range.mpr ⟨(x, y), hy⟩
    rw [Finset.sum_apply]
    have he := t.hasBochnerIntegral ht
    rw [SimpleFunc.integral_eq_sum_of_subset hsub] at he
    exact he
  · rw [SimpleFunc.integral_eq_sum_filter]
    refine HasBochnerIntegral.sum fun c hc ↦ ?_
    have hfin := s.measure_preimage_lt_top_of_integrable hs (Finset.mem_filter.mp hc).2
    exact (hasBochnerIntegral_section_mass (s.measurableSet_fiber c) hfin.ne).continuousLinearMap
      (ContinuousLinearMap.toSpanSingleton ℝ c)

omit [NormedSpace ℝ E] in
private theorem exists_approximation (hf : Integrable f (μ.productBySections ν)) :
    ∃ s : ℕ → SimpleFunc (α × β) E, (∀ n, Integrable (s n) (μ.productBySections ν)) ∧
      (∀ᵐ z ∂μ.productBySections ν, ∀ n, ‖s n z‖ ≤ ‖f z‖ + ‖f z‖) ∧
      ∀ᵐ z ∂μ.productBySections ν, Tendsto (fun n ↦ s n z) atTop (𝓝 (f z)) := by
  classical
  borelize E
  let u := hf.aestronglyMeasurable.mk f
  have hu : StronglyMeasurable u := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have : SeparableSpace (range u ∪ {0} : Set E) := hu.separableSpace_range_union_singleton
  let s := SimpleFunc.approxOn u hu.measurable (range u ∪ {0}) 0 (by simp)
  have he : f =ᵐ[μ.productBySections ν] u := hf.aestronglyMeasurable.ae_eq_mk
  have hb : ∀ᵐ z ∂μ.productBySections ν, ∀ n, ‖s n z‖ ≤ ‖f z‖ + ‖f z‖ := by
    filter_upwards [he] with z hz
    rw [hz]
    exact fun n ↦ SimpleFunc.norm_approxOn_zero_le _ _ z n
  refine ⟨s, fun n ↦ (hf.norm.add hf.norm).mono' (s n).aestronglyMeasurable
    (hb.mono fun _ hx ↦ hx n), hb, ?_⟩
  filter_upwards [he] with z hz
  rw [hz]
  apply SimpleFunc.tendsto_approxOn
  exact subset_closure (Or.inl (mem_range_self _))

/-- Fubini's theorem in a normed target. The proof compares the same sequence of
finite sums in both integrals. Only the inner sections require a.e. descent to the
original space. -/
theorem HasBochnerSectionIntegrals.hasBochnerIntegral_iff
    (h : HasBochnerSectionIntegrals f g μ ν) (hf : Integrable f (μ.productBySections ν)) :
    HasBochnerIntegral f v (μ.productBySections ν) ↔ HasBochnerIntegral g v μ := by
  obtain ⟨s, hs, hb, ht⟩ := exists_approximation hf
  choose u hu hu' using fun n ↦ simple_sections (s n) (hs n)
  refine (hasBochnerIntegral_iff_tendsto_of_dominated_convergence
    (fun n ↦ (s n).hasBochnerIntegral (hs n)) (hf.norm.add hf.norm)
      (fun n ↦ hb.mono fun _ hx ↦ hx n) ht).trans ?_
  let b := fun z ↦ ‖f z‖ + ‖f z‖
  have hi : Integrable b (μ.productBySections ν) := hf.norm.add hf.norm
  let B := fun x ↦ ∫⁻ y, ‖b (x, y)‖ₑ ∂ν
  have hm : AEMeasurable B μ := hi.aestronglyMeasurable.enorm.lintegral_prod_right'
  have hfin : (∫⁻ x, B x ∂μ) ≠ ∞ :=
    ((hasFiniteIntegral_prod_iff' hi.aestronglyMeasurable).mp hi.hasFiniteIntegral).ne
  refine (hasBochnerIntegral_iff_tendsto_of_dominated_convergence hu'
    (integrable_toReal_of_lintegral_ne_top hm hfin) ?_ ?_).symm
  · intro n
    filter_upwards [hu n, Measure.ae_ae_of_ae_prod hb, ae_lt_top' hm hfin] with x hx hx' hx''
    refine hx.norm_le.trans ?_
    rw [Integrable.norm_toL1_eq_lintegral_enorm]
    refine ENNReal.toReal_mono hx''.ne (lintegral_mono_ae ?_)
    filter_upwards [hx'] with y hy
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (show 0 ≤ b (x, y) from
      add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (hy n)
  · have huu : ∀ᵐ x ∂μ, ∀ n, HasBochnerIntegral (fun y ↦ s n (x, y)) (u n x) ν :=
      ae_all_iff.mpr hu
    filter_upwards [h, huu, Measure.ae_ae_of_ae_prod hb, Measure.ae_ae_of_ae_prod ht]
      with x hx hx' hx'' hxlim
    exact (hasBochnerIntegral_iff_tendsto_of_dominated_convergence hx'
      (hx.integrable.norm.add hx.integrable.norm)
        (fun n ↦ hx''.mono fun _ hy ↦ hy n) hxlim).mp hx

theorem HasBochnerSectionIntegrals.integrable (h : HasBochnerSectionIntegrals f g μ ν)
    (hf : Integrable f (μ.productBySections ν)) : Integrable g μ := by
  let j : E →L[ℝ] Completion E := Completion.toComplL
  have hcomp := j.integrable_comp hf
  have hj := (Completion.toComplₗᵢ : E →ₗᵢ[ℝ] Completion E).isometry
  apply (LipschitzWith.integrable_comp_iff_of_antilipschitz hj.lipschitzWith
    hj.antilipschitzWith j.map_zero).mp
  exact (((h.continuousLinearMap j).hasBochnerIntegral_iff hcomp).mp
    hcomp.hasBochnerIntegral).integrable

/-- The completed product and iterated integrals agree regardless of descent. -/
theorem HasBochnerSectionIntegrals.completedIntegral_eq
    (h : HasBochnerSectionIntegrals f g μ ν) (hf : Integrable f (μ.productBySections ν)) :
    L1.completedIntegral (hf.toL1 f) = L1.completedIntegral ((h.integrable hf).toL1 g) := by
  let j : E →L[ℝ] Completion E := Completion.toComplL
  have hi := j.integrable_comp hf
  rw [L1.completedIntegral_apply, L1.completedIntegral_apply]
  exact (((h.continuousLinearMap j).hasBochnerIntegral_iff hi).mp hi.hasBochnerIntegral).unique
    (j.integrable_comp (h.integrable hf)).hasBochnerIntegral

/-- Inner target-valued integrability almost everywhere is the exact condition for a
unique class of section integrals. -/
theorem Integrable.existsUnique_bochnerSectionIntegrals_iff
    (hf : Integrable f (μ.productBySections ν)) :
    (∃! u : α →₁[μ] E, HasBochnerSectionIntegrals f u μ ν) ↔
      ∀ᵐ x ∂μ, BochnerIntegralExists (fun y ↦ f (x, y)) ν := by
  constructor
  · rintro ⟨u, hu, _⟩
    exact hu.ae_exists
  · intro he
    classical
    have hp (x : α) : ∃ v, BochnerIntegralExists (fun y ↦ f (x, y)) ν →
        HasBochnerIntegral (fun y ↦ f (x, y)) v ν := by
      by_cases hx : BochnerIntegralExists (fun y ↦ f (x, y)) ν
      · exact ⟨hx.choose, fun _ ↦ hx.choose_spec⟩
      · exact ⟨0, fun h ↦ (hx h).elim⟩
    choose u hu using hp
    have h : HasBochnerSectionIntegrals f u μ ν := he.mono hu
    have hi := h.integrable hf
    have hu' := h.congr hi.coeFn_toL1.symm
    exact ⟨hi.toL1 u, hu', fun w hw ↦ Lp.ext (hw.ae_eq hu')⟩

theorem Integrable.ae_bochnerIntegralExists [CompleteSpace E]
    (hf : Integrable f (μ.productBySections ν)) :
    ∀ᵐ x ∂μ, BochnerIntegralExists (fun y ↦ f (x, y)) ν := by
  exact hf.prod_right_ae.mono fun _ hx ↦ hx.bochnerIntegralExists

/-- The unique `L¹` class of second-variable integrals. Completeness supplies the
a.e. existence proof in the usual Banach-space case. -/
noncomputable def Integrable.bochnerSectionIntegrals (hf : Integrable f (μ.productBySections ν))
    (he : ∀ᵐ x ∂μ, BochnerIntegralExists (fun y ↦ f (x, y)) ν) : α →₁[μ] E :=
  (hf.existsUnique_bochnerSectionIntegrals_iff.mpr he).exists.choose

theorem Integrable.hasBochnerSectionIntegrals (hf : Integrable f (μ.productBySections ν))
    (he : ∀ᵐ x ∂μ, BochnerIntegralExists (fun y ↦ f (x, y)) ν) :
    HasBochnerSectionIntegrals f (hf.bochnerSectionIntegrals he) μ ν :=
  (hf.existsUnique_bochnerSectionIntegrals_iff.mpr he).exists.choose_spec

theorem HasBochnerSectionIntegrals.bochnerIntegralExists_iff
    (h : HasBochnerSectionIntegrals f g μ ν) (hf : Integrable f (μ.productBySections ν)) :
    BochnerIntegralExists f (μ.productBySections ν) ↔ BochnerIntegralExists g μ :=
  exists_congr fun _ ↦ h.hasBochnerIntegral_iff hf

omit [SFinite ν] in
theorem MeasurePreserving.completedIntegral_comp {T : α → β} {u : β → E}
    (h : MeasurePreserving T μ ν) (hu : Integrable u ν) :
    L1.completedIntegral ((h.integrable_comp_of_integrable hu).toL1 (u ∘ T)) =
      L1.completedIntegral (hu.toL1 u) := by
  let P : (β →₁[ν] E) →ₗᵢ[ℝ] (α →₁[μ] E) := Lp.compMeasurePreservingₗᵢ ℝ T h
  have he (w : β →₁[ν] E) : L1.completedIntegral (P w) = L1.completedIntegral w := by
    induction w using Lp.induction ENNReal.one_ne_top with
    | @indicatorConst c s hs hνs =>
      rw [Lp.simpleFunc.coe_indicatorConst]
      change L1.completedIntegral (Lp.compMeasurePreserving T h _) = _
      rw [Lp.indicatorConstLp_compMeasurePreserving, L1.completedIntegral_indicatorConstLp,
        L1.completedIntegral_indicatorConstLp, measureReal_def, measureReal_def,
        h.measure_preimage hs.nullMeasurableSet]
    | add _ _ _ hf hg => rw [map_add, map_add, hf, hg, map_add]
    | isClosed =>
      exact isClosed_eq (L1.completedIntegral.continuous.comp P.continuous)
        L1.completedIntegral.continuous
  rw [← he (hu.toL1 u)]
  rfl

omit [NormedSpace ℝ E] in
/-- The section norm is checked almost everywhere. It may have no finite value
at exceptional first coordinates. -/
theorem integrable_prod_iff (hm : AEStronglyMeasurable f (μ.productBySections ν)) :
    Integrable f (μ.productBySections ν) ↔
      (∀ᵐ x ∂μ, Integrable (fun y ↦ f (x, y)) ν) ∧
        ∃ b : α → ℝ, HasBochnerSectionIntegrals (fun z ↦ ‖f z‖) b μ ν ∧ Integrable b μ := by
  constructor
  · intro hf
    have h := hf.norm.hasBochnerSectionIntegrals hf.norm.ae_bochnerIntegralExists
    exact ⟨hf.prod_right_ae, _, h, h.integrable hf.norm⟩
  rintro ⟨_, b, hb, hi⟩
  refine ⟨hm, (hasFiniteIntegral_prod_iff' hm).mpr ?_⟩
  have hfin := hi.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_enorm] at hfin
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hfin
  filter_upwards [hb] with x hx
  have he := hx.unique (hasBochnerIntegral_of_nonneg hx.integrable fun y ↦ norm_nonneg _)
  simp only [ofReal_norm] at he
  rw [he, Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal]
  have hy := hx.integrable.hasFiniteIntegral
  simpa only [hasFiniteIntegral_iff_enorm, enorm_norm, ne_eq, lt_top_iff_ne_top] using hy

omit [NormedSpace ℝ E] in
theorem integrable_prod_iff' [SFinite μ] (hm : AEStronglyMeasurable f (μ.productBySections ν)) :
    Integrable f (μ.productBySections ν) ↔
      (∀ᵐ y ∂ν, Integrable (fun x ↦ f (x, y)) μ) ∧
        ∃ b : β → ℝ, HasBochnerSectionIntegrals (fun z ↦ ‖f z.swap‖) b ν μ ∧ Integrable b ν :=
  integrable_swap_iff.symm.trans (integrable_prod_iff hm.prod_swap)

variable [SFinite μ]

theorem hasBochnerIntegral_prod_swap_iff (hf : Integrable f (μ.productBySections ν)) :
    HasBochnerIntegral (f ∘ Prod.swap) v (ν.productBySections μ) ↔
      HasBochnerIntegral f v (μ.productBySections ν) := by
  have he := Measure.measurePreserving_swap_productBySections.completedIntegral_comp hf
  exact ⟨fun h ↦ ⟨hf, he.symm.trans h.completedIntegral_eq⟩,
    fun h ↦ ⟨hf.swap, he.trans h.completedIntegral_eq⟩⟩

/-- Both orders of integration agree whenever the sections have target values
almost everywhere in each order. -/
theorem HasBochnerSectionIntegrals.swap_iff {k : β → E}
    (hg : HasBochnerSectionIntegrals f g μ ν)
    (hk : HasBochnerSectionIntegrals (f ∘ Prod.swap) k ν μ)
    (hf : Integrable f (μ.productBySections ν)) :
    HasBochnerIntegral g v μ ↔ HasBochnerIntegral k v ν :=
  (hg.hasBochnerIntegral_iff hf).symm.trans
    ((hasBochnerIntegral_prod_swap_iff hf).symm.trans (hk.hasBochnerIntegral_iff hf.swap))

end MeasureTheory
