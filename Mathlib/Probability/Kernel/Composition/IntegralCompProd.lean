/-
Copyright (c) 2023 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Yi-Jing Tseng, Etienne Marion
-/
module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.CheckedBasic
public import Mathlib.MeasureTheory.Integral.Bochner.ChangeMeasure

/-!
# Bochner integrals of kernels and composition-products

The section integral for a kernel `κ` may fail to exist on a null set of parameters.
We specify its values almost everywhere. For an integrable function, composition and
composition-product have the same target integrals as the corresponding outer function.
The equivalence holds even for an incomplete target and does not choose section values.
-/

public section

open Set Function Real ENNReal MeasureTheory Filter ProbabilityTheory ProbabilityTheory.Kernel
open scoped Topology ENNReal MeasureTheory

variable {α β γ E : Type*} {mα : SigmaAlgebra α} {mβ : SigmaAlgebra β}
  {mγ : SigmaAlgebra γ} [NormedAddCommGroup E] {a : α}

namespace MeasureTheory

variable {μ : Measure α} {κ : Kernel α β} {f : β → E}

theorem AEStronglyMeasurable.ae_of_measure_comp {δ : Type*} [TopologicalSpace δ]
    {u : β → δ} (hf : AEStronglyMeasurable u (κ ∘ₘ μ)) :
    ∀ᵐ x ∂μ, AEStronglyMeasurable u (κ x) := by
  filter_upwards [Measure.ae_ae_of_ae_comp hf.ae_eq_mk] with x hx
  exact ⟨hf.mk u, hf.stronglyMeasurable_mk, hx⟩

private theorem aemeasurable_section_norm (hf : AEStronglyMeasurable f (κ ∘ₘ μ)) :
    AEMeasurable (fun x ↦ ∫⁻ y, ‖f y‖ₑ ∂κ x) μ := by
  refine (hf.stronglyMeasurable_mk.enorm.lintegral_kernel (κ := κ)).aemeasurable.congr ?_
  filter_upwards [Measure.ae_ae_of_ae_comp hf.ae_eq_mk.symm] with x hx
  exact lintegral_congr_ae (EventuallyEq.fun_comp hx enorm)

theorem Measure.ae_integrable_of_integrable_comp (hf : Integrable f (κ ∘ₘ μ)) :
    ∀ᵐ x ∂μ, Integrable f (κ x) := by
  have hfin : (∫⁻ x, ∫⁻ y, ‖f y‖ₑ ∂κ x ∂μ) ≠ ∞ := by
    rw [← Measure.lintegral_bind κ.aemeasurable hf.aestronglyMeasurable.enorm]
    exact hf.hasFiniteIntegral.ne
  filter_upwards [hf.aestronglyMeasurable.ae_of_measure_comp,
    ae_lt_top' (aemeasurable_section_norm hf.aestronglyMeasurable) hfin] with x hx hi
  exact ⟨hx, hi⟩

variable [NormedSpace ℝ E] {g : α → E} {v : E}

private theorem kernel_mass_hasBochnerIntegral {s : Set β} (hs : MeasurableSet s)
    (hfin : (κ ∘ₘ μ) s ≠ ∞) :
    HasBochnerIntegral (fun x ↦ (κ x).real s) ((κ ∘ₘ μ).real s) μ := by
  have he : (κ ∘ₘ μ) s = ∫⁻ x, κ x s ∂μ := Measure.bind_apply hs κ.aemeasurable
  have hm := (κ.measurable_coe hs).aemeasurable (μ := μ)
  rw [he] at hfin
  have hi : Integrable (fun x ↦ (κ x).real s) μ := integrable_toReal_of_lintegral_ne_top hm hfin
  apply (integral_eq_iff_hasBochnerIntegral hi.bochnerIntegralExists).mp
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ measureReal_nonneg) hi,
    measureReal_def, he]
  apply congrArg ENNReal.toReal
  refine lintegral_congr_ae ?_
  filter_upwards [ae_lt_top' hm hfin] with x hx using ENNReal.ofReal_toReal hx.ne

private theorem simple_kernel_sections (s : SimpleFunc β E) (hs : Integrable s (κ ∘ₘ μ)) :
    ∃ u : α → E, (∀ᵐ x ∂μ, HasBochnerIntegral s (u x) (κ x)) ∧
      HasBochnerIntegral u (s.integral _ hs) μ := by
  classical
  let G := fun c : E ↦ fun x ↦ (κ x).real (s ⁻¹' {c}) • c
  refine ⟨∑ c ∈ s.range with c ≠ 0, G c, ?_, ?_⟩
  · filter_upwards [Measure.ae_integrable_of_integrable_comp hs] with x hx
    rw [Finset.sum_apply]
    have he := s.hasBochnerIntegral hx
    rw [SimpleFunc.integral_eq_sum_filter] at he
    exact he
  · rw [SimpleFunc.integral_eq_sum_filter]
    refine HasBochnerIntegral.sum fun c hc ↦ ?_
    have hfin := s.measure_preimage_lt_top_of_integrable hs (Finset.mem_filter.mp hc).2
    exact (kernel_mass_hasBochnerIntegral (s.measurableSet_fiber c) hfin.ne).continuousLinearMap
      (ContinuousLinearMap.toSpanSingleton ℝ c)

omit [NormedSpace ℝ E] in
private theorem exists_approximation (hf : Integrable f (κ ∘ₘ μ)) :
    ∃ s : ℕ → SimpleFunc β E, (∀ n, Integrable (s n) (κ ∘ₘ μ)) ∧
      (∀ᵐ z ∂(κ ∘ₘ μ), ∀ n, ‖s n z‖ ≤ ‖f z‖ + ‖f z‖) ∧
      ∀ᵐ z ∂(κ ∘ₘ μ), Tendsto (fun n ↦ s n z) atTop (𝓝 (f z)) := by
  classical
  borelize E
  let u := hf.aestronglyMeasurable.mk f
  have hu : StronglyMeasurable u := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have : TopologicalSpace.SeparableSpace (range u ∪ {0} : Set E) :=
    hu.separableSpace_range_union_singleton
  let s := SimpleFunc.approxOn u hu.measurable (range u ∪ {0}) 0 (by simp)
  have he : f =ᵐ[κ ∘ₘ μ] u := hf.aestronglyMeasurable.ae_eq_mk
  have hb : ∀ᵐ z ∂(κ ∘ₘ μ), ∀ n, ‖s n z‖ ≤ ‖f z‖ + ‖f z‖ := by
    filter_upwards [he] with z hz
    rw [hz]
    exact fun n ↦ SimpleFunc.norm_approxOn_zero_le _ _ z n
  refine ⟨s, fun n ↦ (hf.norm.add hf.norm).mono' (s n).aestronglyMeasurable
    (hb.mono fun _ hx ↦ hx n), hb, ?_⟩
  filter_upwards [he] with z hz
  rw [hz]
  apply SimpleFunc.tendsto_approxOn
  exact subset_closure (Or.inl (mem_range_self _))

/-- For a kernel and a measure, a target-valued integral of the composition agrees
with the integral of any a.e. family of fiber integrals. -/
theorem Measure.hasBochnerIntegral_comp_iff (hf : Integrable f (κ ∘ₘ μ))
    (h : ∀ᵐ x ∂μ, HasBochnerIntegral f (g x) (κ x)) :
    HasBochnerIntegral f v (κ ∘ₘ μ) ↔ HasBochnerIntegral g v μ := by
  obtain ⟨s, hs, hb, ht⟩ := exists_approximation hf
  choose u hu hu' using fun n ↦ simple_kernel_sections (s n) (hs n)
  refine (hasBochnerIntegral_iff_tendsto_of_dominated_convergence
    (fun n ↦ (s n).hasBochnerIntegral (hs n)) (hf.norm.add hf.norm)
      (fun n ↦ hb.mono fun _ hx ↦ hx n) ht).trans ?_
  let b := fun z ↦ ‖f z‖ + ‖f z‖
  have hi : Integrable b (κ ∘ₘ μ) := hf.norm.add hf.norm
  let B := fun x ↦ ∫⁻ y, ‖b y‖ₑ ∂κ x
  have hm : AEMeasurable B μ := aemeasurable_section_norm hi.aestronglyMeasurable
  have hfin : (∫⁻ x, B x ∂μ) ≠ ∞ := by
    unfold B
    rw [← Measure.lintegral_bind κ.aemeasurable hi.aestronglyMeasurable.enorm]
    exact hi.hasFiniteIntegral.ne
  refine (hasBochnerIntegral_iff_tendsto_of_dominated_convergence hu'
    (integrable_toReal_of_lintegral_ne_top hm hfin) ?_ ?_).symm
  · intro n
    filter_upwards [hu n, Measure.ae_ae_of_ae_comp hb, ae_lt_top' hm hfin] with x hx hx' hx''
    refine hx.norm_le.trans ?_
    rw [Integrable.norm_toL1_eq_lintegral_enorm]
    refine ENNReal.toReal_mono hx''.ne (lintegral_mono_ae ?_)
    filter_upwards [hx'] with y hy
    rw [← ofReal_norm, ← ofReal_norm, Real.norm_of_nonneg (show 0 ≤ b y from
      add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (hy n)
  · have huu : ∀ᵐ x ∂μ, ∀ n, HasBochnerIntegral (s n) (u n x) (κ x) :=
      ae_all_iff.mpr hu
    filter_upwards [h, huu, Measure.ae_ae_of_ae_comp hb, Measure.ae_ae_of_ae_comp ht]
      with x hx hx' hx'' hxlim
    exact (hasBochnerIntegral_iff_tendsto_of_dominated_convergence hx'
      (hx.integrable.norm.add hx.integrable.norm)
        (fun n ↦ hx''.mono fun _ hy ↦ hy n) hxlim).mp hx

theorem Measure.integrable_section_of_comp (hf : Integrable f (κ ∘ₘ μ))
    (hg : ∀ᵐ x ∂μ, HasBochnerIntegral f (g x) (κ x)) : Integrable g μ := by
  let j : E →L[ℝ] UniformSpace.Completion E := UniformSpace.Completion.toComplL
  have hcomp := j.integrable_comp hf
  have hj := (UniformSpace.Completion.toComplₗᵢ : E →ₗᵢ[ℝ] UniformSpace.Completion E).isometry
  apply (LipschitzWith.integrable_comp_iff_of_antilipschitz hj.lipschitzWith
    hj.antilipschitzWith j.map_zero).mp
  exact ((Measure.hasBochnerIntegral_comp_iff (g := j ∘ g) hcomp
    (hg.mono fun _ h ↦ h.continuousLinearMap j)).mp hcomp.hasBochnerIntegral).integrable

private theorem ae_id_prod_fibers [IsSFiniteKernel κ] {u : α × β → E}
    (hf : AEStronglyMeasurable u (μ ⊗ₘ κ)) :
    ∀ᵐ x ∂μ, ∀ v, HasBochnerIntegral u v ((Kernel.id ×ₖ κ) x) ↔
      HasBochnerIntegral (fun y ↦ u (x, y)) v (κ x) := by
  rw [Measure.compProd_eq_comp_prod] at hf
  filter_upwards [hf.ae_of_measure_comp] with x hx
  intro v
  rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_productBySections] at hx ⊢
  exact hasBochnerIntegral_map_iff measurable_prodMk_left.aemeasurable hx

theorem Measure.hasBochnerIntegral_compProd_iff [IsSFiniteKernel κ] {u : α × β → E}
    (hf : Integrable u (μ ⊗ₘ κ))
    (hg : ∀ᵐ x ∂μ, HasBochnerIntegral (fun y ↦ u (x, y)) (g x) (κ x)) :
    HasBochnerIntegral u v (μ ⊗ₘ κ) ↔ HasBochnerIntegral g v μ := by
  have he := ae_id_prod_fibers hf.aestronglyMeasurable
  rw [Measure.compProd_eq_comp_prod] at hf ⊢
  refine Measure.hasBochnerIntegral_comp_iff hf ?_
  filter_upwards [he, hg] with x hx hx' using (hx _).mpr hx'

theorem Measure.integrable_section_of_compProd [IsSFiniteKernel κ] {u : α × β → E}
    (hf : Integrable u (μ ⊗ₘ κ))
    (hg : ∀ᵐ x ∂μ, HasBochnerIntegral (fun y ↦ u (x, y)) (g x) (κ x)) :
    Integrable g μ := by
  have he := ae_id_prod_fibers hf.aestronglyMeasurable
  rw [Measure.compProd_eq_comp_prod] at hf
  refine Measure.integrable_section_of_comp hf ?_
  filter_upwards [he, hg] with x hx hx' using (hx _).mpr hx'

end MeasureTheory

namespace MeasureTheory.Measure

variable {μ : Measure α} {κ : Kernel α β} {f : β → E} {u : α × β → E}

protected theorem integrable_comp_iff (hf : AEStronglyMeasurable f (κ ∘ₘ μ)) :
    Integrable f (κ ∘ₘ μ) ↔ (∀ᵐ x ∂μ, Integrable f (κ x)) ∧
      ∃ b : α → ℝ, (∀ᵐ x ∂μ, HasBochnerIntegral (fun y ↦ ‖f y‖) (b x) (κ x)) ∧ Integrable b μ := by
  constructor
  · intro h
    have he := ae_integrable_of_integrable_comp h
    let b := fun x ↦ (∫⁻ y, ‖f y‖ₑ ∂κ x).toReal
    have hb : ∀ᵐ x ∂μ, HasBochnerIntegral (fun y ↦ ‖f y‖) (b x) (κ x) := by
      filter_upwards [he] with x hx
      unfold b
      rw [← integral_norm_eq_lintegral_enorm hx]
      exact hasBochnerIntegral_integral _
    exact ⟨he, b, hb, integrable_section_of_comp h.norm hb⟩
  rintro ⟨he, b, hb, hi⟩
  refine ⟨hf, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, Measure.lintegral_bind κ.aemeasurable hf.enorm]
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hi.hasFiniteIntegral
  filter_upwards [he, hb] with x hx h
  rw [← ofReal_integral_norm_eq_lintegral_enorm hx, h.integral_eq, Real.enorm_eq_ofReal]
  rw [← h.integral_eq]
  exact integral_nonneg fun _ ↦ norm_nonneg _

theorem integrable_compProd_iff [IsSFiniteKernel κ] (hf : AEStronglyMeasurable u (μ ⊗ₘ κ)) :
    Integrable u (μ ⊗ₘ κ) ↔ (∀ᵐ x ∂μ, Integrable (fun y ↦ u (x, y)) (κ x)) ∧
      ∃ b : α → ℝ, (∀ᵐ x ∂μ, HasBochnerIntegral (fun y ↦ ‖u (x, y)‖) (b x) (κ x)) ∧
        Integrable b μ := by
  have hnorm := ae_id_prod_fibers hf.norm
  rw [compProd_eq_comp_prod] at hf ⊢
  rw [Measure.integrable_comp_iff hf]
  apply and_congr
  · apply eventually_congr
    filter_upwards [hf.ae_of_measure_comp] with x hx
    rw [Kernel.prod_apply, Kernel.id_apply, dirac_productBySections] at hx ⊢
    exact integrable_map_measure measurable_prodMk_left.aemeasurable hx
  · refine exists_congr fun b ↦ and_congr (eventually_congr ?_) Iff.rfl
    filter_upwards [hnorm] with x hx using hx (b x)

theorem integrable_integral_norm_of_integrable_comp (hf : Integrable f (κ ∘ₘ μ))
    {g : α → ℝ} (hg : ∀ᵐ x ∂μ, HasBochnerIntegral (fun y ↦ ‖f y‖) (g x) (κ x)) :
    Integrable g μ := integrable_section_of_comp hf.norm hg

theorem integral_compProd [IsSFiniteKernel κ] [NormedSpace ℝ E] {g : α → E}
    (hf : Integrable u (μ ⊗ₘ κ))
    (hg : ∀ᵐ x ∂μ, HasBochnerIntegral (fun y ↦ u (x, y)) (g x) (κ x))
    (hp : BochnerIntegralExists u (μ ⊗ₘ κ)) :
    integral (μ ⊗ₘ κ) u hp = integral μ g
      ((hasBochnerIntegral_compProd_iff hf hg).mp hp.choose_spec).bochnerIntegralExists :=
  ((hasBochnerIntegral_compProd_iff hf hg).mp (hasBochnerIntegral_integral hp)).integral_eq.symm

lemma integrable_compProd_snd_iff [IsSFiniteKernel κ]
    (hf : AEStronglyMeasurable f (κ ∘ₘ μ)) :
    Integrable (fun p ↦ f p.2) (μ ⊗ₘ κ) ↔ Integrable f (κ ∘ₘ μ) := by
  have hf' : AEStronglyMeasurable f ((μ ⊗ₘ κ).map Prod.snd) := by
    change AEStronglyMeasurable f ((μ ⊗ₘ κ).snd)
    rwa [Measure.snd_compProd]
  rw [← Measure.snd_compProd, Measure.snd,
    integrable_map_measure measurable_snd.aemeasurable hf',
    Function.comp_def]

end MeasureTheory.Measure

namespace ProbabilityTheory

section compProd

variable {κ : Kernel α β} [IsSFiniteKernel κ] {η : Kernel (α × β) γ} [IsSFiniteKernel η]

theorem hasFiniteIntegral_prodMk_left (a : α) {s : Set (β × γ)} (h2s : (κ ⊗ₖ η) a s ≠ ∞) :
    HasFiniteIntegral (fun b => (η (a, b)).real (Prod.mk b ⁻¹' s)) (κ a) := by
  let t := toMeasurable ((κ ⊗ₖ η) a) s
  simp_rw [hasFiniteIntegral_iff_enorm, measureReal_def, enorm_eq_ofReal toReal_nonneg]
  calc
    ∫⁻ b, ENNReal.ofReal (η (a, b) (Prod.mk b ⁻¹' s)).toReal ∂κ a
    _ ≤ ∫⁻ b, η (a, b) (Prod.mk b ⁻¹' t) ∂κ a := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_kernel_lt_top a h2s] with b hb
      rw [ofReal_toReal hb.ne]
      exact measure_mono (preimage_mono (subset_toMeasurable _ _))
    _ ≤ (κ ⊗ₖ η) a t := le_compProd_apply _ _ _ _
    _ = (κ ⊗ₖ η) a s := measure_toMeasurable s
    _ < ⊤ := h2s.lt_top

theorem integrable_kernel_prodMk_left (a : α) {s : Set (β × γ)} (hs : MeasurableSet s)
    (h2s : (κ ⊗ₖ η) a s ≠ ∞) : Integrable (fun b => (η (a, b)).real (Prod.mk b ⁻¹' s)) (κ a) := by
  constructor
  · exact (measurable_kernel_prodMk_left' hs a).ennreal_toReal.aestronglyMeasurable
  · exact hasFiniteIntegral_prodMk_left a h2s

theorem _root_.MeasureTheory.AEStronglyMeasurable.integral_kernel_compProd [NormedSpace ℝ E]
    {f : β × γ → E} {g : β → E} (hf : AEStronglyMeasurable f ((κ ⊗ₖ η) a))
    (hg : ∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ f (x, y)) (g x) (η (a, x))) :
    AEStronglyMeasurable g (κ a) := by
  obtain ⟨u, hu, ht⟩ := hf.stronglyMeasurable_mk.exists_section_integral_approximation
    (fun x ↦ η (a, x)) Prod.mk (fun _ ↦ measurable_prodMk_left)
    (fun _ hs ↦ measurable_kernel_prodMk_left' hs a)
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
    (fun n ↦ (hu n).aestronglyMeasurable) ?_
  filter_upwards [hg, ae_ae_of_ae_compProd hf.ae_eq_mk] with x hx he using ht x _ (hx.congr he)

theorem _root_.MeasureTheory.AEStronglyMeasurable.compProd_mk_left {δ : Type*} [TopologicalSpace δ]
    {f : β × γ → δ} (hf : AEStronglyMeasurable f ((κ ⊗ₖ η) a)) :
    ∀ᵐ x ∂κ a, AEStronglyMeasurable (fun y => f (x, y)) (η (a, x)) := by
  filter_upwards [ae_ae_of_ae_compProd hf.ae_eq_mk] with x hx using
    ⟨fun y => hf.mk f (x, y), hf.stronglyMeasurable_mk.comp_measurable measurable_prodMk_left, hx⟩


theorem hasFiniteIntegral_compProd_iff' {f : β × γ → E}
    (hf : AEStronglyMeasurable f ((κ ⊗ₖ η) a)) :
    HasFiniteIntegral f ((κ ⊗ₖ η) a) ↔
      (∫⁻ x, ∫⁻ y, ‖f (x, y)‖ₑ ∂η (a, x) ∂κ a) < ∞ := by
  rw [hasFiniteIntegral_iff_enorm, lintegral_compProd₀ _ _ _ hf.enorm]

theorem hasFiniteIntegral_compProd_iff {f : β × γ → E} (hf : StronglyMeasurable f) :
    HasFiniteIntegral f ((κ ⊗ₖ η) a) ↔
      (∫⁻ x, ∫⁻ y, ‖f (x, y)‖ₑ ∂η (a, x) ∂κ a) < ∞ :=
  hasFiniteIntegral_compProd_iff' hf.aestronglyMeasurable

theorem integrable_compProd_iff {f : β × γ → E} (hf : AEStronglyMeasurable f ((κ ⊗ₖ η) a)) :
    Integrable f ((κ ⊗ₖ η) a) ↔ (∀ᵐ x ∂κ a, Integrable (fun y ↦ f (x, y)) (η (a, x))) ∧
      ∃ b : β → ℝ, (∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ ‖f (x, y)‖) (b x) (η (a, x))) ∧
        Integrable b (κ a) := by
  rw [compProd_apply_eq_compProd_sectR] at hf ⊢
  exact Measure.integrable_compProd_iff hf

theorem _root_.MeasureTheory.Integrable.ae_of_compProd ⦃f : β × γ → E⦄
    (hf : Integrable f ((κ ⊗ₖ η) a)) : ∀ᵐ x ∂κ a, Integrable (fun y => f (x, y)) (η (a, x)) :=
  ((integrable_compProd_iff hf.aestronglyMeasurable).mp hf).1

theorem _root_.MeasureTheory.Integrable.integral_norm_compProd {f : β × γ → E} {g : β → ℝ}
    (hf : Integrable f ((κ ⊗ₖ η) a))
    (hg : ∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ ‖f (x, y)‖) (g x) (η (a, x))) :
    Integrable g (κ a) := by
  rw [compProd_apply_eq_compProd_sectR] at hf
  exact Measure.integrable_section_of_compProd hf.norm hg

variable [NormedSpace ℝ E] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {f f' : β × γ → E} {g g' : β → E} {v : E}

theorem _root_.MeasureTheory.Integrable.integral_compProd
    (hf : Integrable f ((κ ⊗ₖ η) a))
    (hg : ∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ f (x, y)) (g x) (η (a, x))) :
    Integrable g (κ a) := by
  rw [compProd_apply_eq_compProd_sectR] at hf
  exact Measure.integrable_section_of_compProd hf hg

theorem hasBochnerIntegral_compProd_iff (hf : Integrable f ((κ ⊗ₖ η) a))
    (hg : ∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ f (x, y)) (g x) (η (a, x))) :
    HasBochnerIntegral f v ((κ ⊗ₖ η) a) ↔ HasBochnerIntegral g v (κ a) := by
  rw [compProd_apply_eq_compProd_sectR] at hf ⊢
  exact Measure.hasBochnerIntegral_compProd_iff hf hg

theorem integral_compProd (hf : Integrable f ((κ ⊗ₖ η) a))
    (hg : ∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ f (x, y)) (g x) (η (a, x)))
    (hp : BochnerIntegralExists f ((κ ⊗ₖ η) a)) :
    integral ((κ ⊗ₖ η) a) f hp = integral (κ a) g
      ((hasBochnerIntegral_compProd_iff hf hg).mp hp.choose_spec).bochnerIntegralExists :=
  ((hasBochnerIntegral_compProd_iff hf hg).mp (hasBochnerIntegral_integral hp)).integral_eq.symm

theorem hasBochnerIntegral_restrict_compProd_iff {s : Set β} {t : Set γ}
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hf : IntegrableOn f (s ×ˢ t) ((κ ⊗ₖ η) a))
    (hg : ∀ᵐ x ∂(κ a).restrict s,
      HasBochnerIntegral (fun y ↦ f (x, y)) (g x) ((η (a, x)).restrict t)) :
    HasBochnerIntegral f v (((κ ⊗ₖ η) a).restrict (s ×ˢ t)) ↔
      HasBochnerIntegral g v ((κ a).restrict s) := by
  rw [IntegrableOn, ← Kernel.restrict_apply (κ ⊗ₖ η) (hs.prod ht), ← compProd_restrict hs ht] at hf
  rw [← Kernel.restrict_apply (κ ⊗ₖ η) (hs.prod ht), ← compProd_restrict hs ht,
    ← Kernel.restrict_apply κ hs]
  apply hasBochnerIntegral_compProd_iff hf
  simpa only [Kernel.restrict_apply] using hg

theorem setIntegral_compProd {s : Set β} {t : Set γ} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hf : IntegrableOn f (s ×ˢ t) ((κ ⊗ₖ η) a))
    (hg : ∀ᵐ x ∂(κ a).restrict s,
      HasBochnerIntegral (fun y ↦ f (x, y)) (g x) ((η (a, x)).restrict t))
    (hp : BochnerIntegralExists f (((κ ⊗ₖ η) a).restrict (s ×ˢ t))) :
    integral (((κ ⊗ₖ η) a).restrict (s ×ˢ t)) f hp = integral ((κ a).restrict s) g
      ((hasBochnerIntegral_restrict_compProd_iff hs ht hf hg).mp hp.choose_spec
        |>.bochnerIntegralExists) :=
  ((hasBochnerIntegral_restrict_compProd_iff hs ht hf hg).mp
    (hasBochnerIntegral_integral hp)).integral_eq.symm

theorem setIntegral_compProd_univ_right {s : Set β} (hs : MeasurableSet s)
    (hf : IntegrableOn f (s ×ˢ univ) ((κ ⊗ₖ η) a))
    (hg : ∀ᵐ x ∂(κ a).restrict s, HasBochnerIntegral (fun y ↦ f (x, y)) (g x) (η (a, x)))
    (hp : BochnerIntegralExists f (((κ ⊗ₖ η) a).restrict (s ×ˢ univ)))
    (ho : BochnerIntegralExists g ((κ a).restrict s)) :
    integral (((κ ⊗ₖ η) a).restrict (s ×ˢ univ)) f hp = integral ((κ a).restrict s) g ho :=
  setIntegral_compProd hs MeasurableSet.univ hf (by simpa using hg) hp

theorem setIntegral_compProd_univ_left {t : Set γ} (ht : MeasurableSet t)
    (hf : IntegrableOn f (univ ×ˢ t) ((κ ⊗ₖ η) a))
    (hg : ∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ f (x, y)) (g x) ((η (a, x)).restrict t))
    (hp : BochnerIntegralExists f (((κ ⊗ₖ η) a).restrict (univ ×ˢ t)))
    (ho : BochnerIntegralExists g (κ a)) :
    integral (((κ ⊗ₖ η) a).restrict (univ ×ˢ t)) f hp = integral (κ a) g ho := by
  apply (integral_eq_iff_hasBochnerIntegral hp).mpr
  apply (hasBochnerIntegral_restrict_compProd_iff MeasurableSet.univ ht hf
    (g := g) (by simpa using hg)).mpr
  simpa using hasBochnerIntegral_integral ho

namespace Kernel

section

omit [IsSFiniteKernel κ] [IsSFiniteKernel η]

theorem ae_eq_add_of_hasBochnerIntegral {u : β → E}
    (h : ∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ f (x, y)) (g x) (η (a, x)))
    (h' : ∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ f' (x, y)) (g' x) (η (a, x)))
    (hu : ∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ (f + f') (x, y)) (u x) (η (a, x))) :
    u =ᵐ[κ a] g + g' := by
  filter_upwards [h, h', hu] with x hx hx' hx'' using hx''.unique (hx.add hx')

theorem integral_fn_integral_add {u : β → E} (L : E → E')
    (h : ∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ f (x, y)) (g x) (η (a, x)))
    (h' : ∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ f' (x, y)) (g' x) (η (a, x)))
    (hu : ∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ (f + f') (x, y)) (u x) (η (a, x)))
    (hv : BochnerIntegralExists (L ∘ u) (κ a)) :
    integral (κ a) (L ∘ u) hv = integral (κ a) (L ∘ (g + g'))
      (hv.congr ((ae_eq_add_of_hasBochnerIntegral h h' hu).fun_comp L)) :=
  integral_congr_ae ((ae_eq_add_of_hasBochnerIntegral h h' hu).fun_comp L) hv

theorem integral_integral_add {u : β → E}
    (h : ∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ f (x, y)) (g x) (η (a, x)))
    (h' : ∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ f' (x, y)) (g' x) (η (a, x)))
    (hu : ∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ (f + f') (x, y)) (u x) (η (a, x)))
    (hv : BochnerIntegralExists g (κ a)) (hw : BochnerIntegralExists g' (κ a)) :
    integral (κ a) u ((hv.add hw).congr (ae_eq_add_of_hasBochnerIntegral h h' hu).symm) =
      integral (κ a) g hv + integral (κ a) g' hw :=
  (((hasBochnerIntegral_integral hv).add (hasBochnerIntegral_integral hw)).congr
    (ae_eq_add_of_hasBochnerIntegral h h' hu).symm).integral_eq

theorem integral_integral_add'
    (h : ∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ f (x, y)) (g x) (η (a, x)))
    (h' : ∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ f' (x, y)) (g' x) (η (a, x)))
    (hv : BochnerIntegralExists g (κ a)) (hw : BochnerIntegralExists g' (κ a)) :
    integral (κ a) (g + g') (hv.add hw) =
      integral (κ a) g hv + integral (κ a) g' hw :=
  integral_integral_add h h' ((h.and h').mono fun _ he ↦ he.1.add he.2) hv hw

theorem ae_eq_sub_of_hasBochnerIntegral {u : β → E}
    (h : ∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ f (x, y)) (g x) (η (a, x)))
    (h' : ∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ f' (x, y)) (g' x) (η (a, x)))
    (hu : ∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ (f - f') (x, y)) (u x) (η (a, x))) :
    u =ᵐ[κ a] g - g' := by
  filter_upwards [h, h', hu] with x hx hx' hx'' using hx''.unique (hx.sub hx')

theorem integral_fn_integral_sub {u : β → E} (L : E → E')
    (h : ∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ f (x, y)) (g x) (η (a, x)))
    (h' : ∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ f' (x, y)) (g' x) (η (a, x)))
    (hu : ∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ (f - f') (x, y)) (u x) (η (a, x)))
    (hv : BochnerIntegralExists (L ∘ u) (κ a)) :
    integral (κ a) (L ∘ u) hv = integral (κ a) (L ∘ (g - g'))
      (hv.congr ((ae_eq_sub_of_hasBochnerIntegral h h' hu).fun_comp L)) :=
  integral_congr_ae ((ae_eq_sub_of_hasBochnerIntegral h h' hu).fun_comp L) hv

theorem integral_integral_sub {u : β → E}
    (h : ∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ f (x, y)) (g x) (η (a, x)))
    (h' : ∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ f' (x, y)) (g' x) (η (a, x)))
    (hu : ∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ (f - f') (x, y)) (u x) (η (a, x)))
    (hv : BochnerIntegralExists g (κ a)) (hw : BochnerIntegralExists g' (κ a)) :
    integral (κ a) u ((hv.sub hw).congr (ae_eq_sub_of_hasBochnerIntegral h h' hu).symm) =
      integral (κ a) g hv - integral (κ a) g' hw :=
  (((hasBochnerIntegral_integral hv).sub (hasBochnerIntegral_integral hw)).congr
    (ae_eq_sub_of_hasBochnerIntegral h h' hu).symm).integral_eq

theorem integral_integral_sub'
    (h : ∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ f (x, y)) (g x) (η (a, x)))
    (h' : ∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ f' (x, y)) (g' x) (η (a, x)))
    (hv : BochnerIntegralExists g (κ a)) (hw : BochnerIntegralExists g' (κ a)) :
    integral (κ a) (g - g') (hv.sub hw) =
      integral (κ a) g hv - integral (κ a) g' hw :=
  integral_integral_sub h h' ((h.and h').mono fun _ he ↦ he.1.sub he.2) hv hw

theorem lintegral_fn_integral_sub {u : β → E} (L : E → ℝ≥0∞)
    (h : ∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ f (x, y)) (g x) (η (a, x)))
    (h' : ∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ f' (x, y)) (g' x) (η (a, x)))
    (hu : ∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ (f - f') (x, y)) (u x) (η (a, x))) :
    (∫⁻ x, L (u x) ∂κ a) = ∫⁻ x, L (g x - g' x) ∂κ a :=
  lintegral_congr_ae ((ae_eq_sub_of_hasBochnerIntegral h h' hu).fun_comp L)

end

theorem continuous_integral_integral {X : Type*} [TopologicalSpace X]
    {u : X → β × γ →₁[((κ ⊗ₖ η) a)] E} {b : X → β → E} {w : X → E}
    (hu : Continuous u)
    (hb : ∀ i, ∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ u i (x, y)) (b i x) (η (a, x)))
    (hw : ∀ i, HasBochnerIntegral (b i) (w i) (κ a)) : Continuous w := by
  apply (UniformSpace.Completion.isUniformInducing_coe E).isInducing.continuous_iff.mpr
  refine (L1.completedIntegral.continuous.comp hu).congr fun i ↦ ?_
  have h := (hasBochnerIntegral_compProd_iff (L1.integrable_coeFn (u i)) (hb i)).mpr (hw i)
  have he := h.completedIntegral_eq
  rw [Integrable.toL1_coeFn] at he
  exact he

end Kernel

end compProd

section comp

variable {κ : Kernel α β} {η : Kernel β γ}

theorem _root_.MeasureTheory.AEStronglyMeasurable.integral_kernel_comp [NormedSpace ℝ E]
    {f : γ → E} {g : β → E} (hf : AEStronglyMeasurable f ((η ∘ₖ κ) a))
    (hg : ∀ᵐ x ∂κ a, HasBochnerIntegral f (g x) (η x)) : AEStronglyMeasurable g (κ a) := by
  obtain ⟨u, hu, ht⟩ := hf.stronglyMeasurable_mk.exists_section_integral_approximation
    η (fun _ ↦ _root_.id) (fun _ ↦ measurable_id) (fun _ hs ↦ η.measurable_coe hs)
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
    (fun n ↦ (hu n).aestronglyMeasurable) ?_
  filter_upwards [hg, ae_ae_of_ae_comp hf.ae_eq_mk] with x hx he using ht x _ (hx.congr he)

theorem _root_.MeasureTheory.AEStronglyMeasurable.comp {δ : Type*} [TopologicalSpace δ]
    {f : γ → δ} (hf : AEStronglyMeasurable f ((η ∘ₖ κ) a)) :
    ∀ᵐ x ∂κ a, AEStronglyMeasurable f (η x) :=
  AEStronglyMeasurable.ae_of_measure_comp (μ := κ a) (κ := η) hf

theorem hasFiniteIntegral_comp_iff' {f : γ → E} (hf : AEStronglyMeasurable f ((η ∘ₖ κ) a)) :
    HasFiniteIntegral f ((η ∘ₖ κ) a) ↔ (∫⁻ x, ∫⁻ y, ‖f y‖ₑ ∂η x ∂κ a) < ∞ := by
  rw [hasFiniteIntegral_iff_enorm]
  rw [Kernel.comp_apply, Measure.lintegral_bind η.aemeasurable hf.enorm]

theorem hasFiniteIntegral_comp_iff {f : γ → E} (hf : StronglyMeasurable f) :
    HasFiniteIntegral f ((η ∘ₖ κ) a) ↔ (∫⁻ x, ∫⁻ y, ‖f y‖ₑ ∂η x ∂κ a) < ∞ :=
  hasFiniteIntegral_comp_iff' hf.aestronglyMeasurable

theorem integrable_comp_iff {f : γ → E} (hf : AEStronglyMeasurable f ((η ∘ₖ κ) a)) :
    Integrable f ((η ∘ₖ κ) a) ↔ (∀ᵐ x ∂κ a, Integrable f (η x)) ∧
      ∃ b : β → ℝ, (∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ ‖f y‖) (b x) (η x)) ∧
        Integrable b (κ a) :=
  Measure.integrable_comp_iff (μ := κ a) (κ := η) hf

theorem _root_.MeasureTheory.Integrable.ae_of_comp {f : γ → E} (hf : Integrable f ((η ∘ₖ κ) a)) :
    ∀ᵐ x ∂κ a, Integrable f (η x) :=
  Measure.ae_integrable_of_integrable_comp (μ := κ a) (κ := η) hf

theorem _root_.MeasureTheory.Integrable.integral_norm_comp {f : γ → E} {g : β → ℝ}
    (hf : Integrable f ((η ∘ₖ κ) a))
    (hg : ∀ᵐ x ∂κ a, HasBochnerIntegral (fun y ↦ ‖f y‖) (g x) (η x)) :
    Integrable g (κ a) :=
  Measure.integrable_section_of_comp (μ := κ a) (κ := η) hf.norm hg

variable [NormedSpace ℝ E] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {f f' : γ → E} {g g' : β → E} {v : E}

theorem _root_.MeasureTheory.Integrable.integral_comp (hf : Integrable f ((η ∘ₖ κ) a))
    (hg : ∀ᵐ x ∂κ a, HasBochnerIntegral f (g x) (η x)) : Integrable g (κ a) :=
  Measure.integrable_section_of_comp (μ := κ a) (κ := η) hf hg

theorem hasBochnerIntegral_comp_iff (hf : Integrable f ((η ∘ₖ κ) a))
    (hg : ∀ᵐ x ∂κ a, HasBochnerIntegral f (g x) (η x)) :
    HasBochnerIntegral f v ((η ∘ₖ κ) a) ↔ HasBochnerIntegral g v (κ a) :=
  Measure.hasBochnerIntegral_comp_iff (μ := κ a) (κ := η) hf hg

theorem Kernel.integral_comp (hf : Integrable f ((η ∘ₖ κ) a))
    (hg : ∀ᵐ x ∂κ a, HasBochnerIntegral f (g x) (η x)) (hp : BochnerIntegralExists f ((η ∘ₖ κ) a)) :
    integral ((η ∘ₖ κ) a) f hp = integral (κ a) g
      ((hasBochnerIntegral_comp_iff hf hg).mp hp.choose_spec).bochnerIntegralExists :=
  ((hasBochnerIntegral_comp_iff hf hg).mp (hasBochnerIntegral_integral hp)).integral_eq.symm

theorem Kernel.setIntegral_comp {s : Set γ} (hs : MeasurableSet s)
    (hf : IntegrableOn f s ((η ∘ₖ κ) a))
    (hg : ∀ᵐ x ∂κ a, HasBochnerIntegral f (g x) ((η x).restrict s))
    (hp : BochnerIntegralExists f (((η ∘ₖ κ) a).restrict s)) (ho : BochnerIntegralExists g (κ a)) :
    integral (((η ∘ₖ κ) a).restrict s) f hp = integral (κ a) g ho := by
  apply (integral_eq_iff_hasBochnerIntegral hp).mpr
  rw [IntegrableOn, ← restrict_apply (η ∘ₖ κ) hs, ← comp_restrict hs] at hf
  rw [← restrict_apply (η ∘ₖ κ) hs, ← comp_restrict hs]
  exact (hasBochnerIntegral_comp_iff hf (g := g) (by simpa only [restrict_apply] using hg)).mpr
    (hasBochnerIntegral_integral ho)

namespace Kernel

theorem ae_eq_add_of_hasBochnerIntegral_comp {u : β → E}
    (h : ∀ᵐ x ∂κ a, HasBochnerIntegral f (g x) (η x))
    (h' : ∀ᵐ x ∂κ a, HasBochnerIntegral f' (g' x) (η x))
    (hu : ∀ᵐ x ∂κ a, HasBochnerIntegral (f + f') (u x) (η x)) :
    u =ᵐ[κ a] g + g' := by
  filter_upwards [h, h', hu] with x hx hx' hx'' using hx''.unique (hx.add hx')

theorem integral_fn_integral_add_comp {u : β → E} (L : E → E')
    (h : ∀ᵐ x ∂κ a, HasBochnerIntegral f (g x) (η x))
    (h' : ∀ᵐ x ∂κ a, HasBochnerIntegral f' (g' x) (η x))
    (hu : ∀ᵐ x ∂κ a, HasBochnerIntegral (f + f') (u x) (η x))
    (hv : BochnerIntegralExists (L ∘ u) (κ a)) :
    integral (κ a) (L ∘ u) hv = integral (κ a) (L ∘ (g + g'))
      (hv.congr ((ae_eq_add_of_hasBochnerIntegral_comp h h' hu).fun_comp L)) :=
  integral_congr_ae ((ae_eq_add_of_hasBochnerIntegral_comp h h' hu).fun_comp L) hv

theorem integral_integral_add_comp {u : β → E}
    (h : ∀ᵐ x ∂κ a, HasBochnerIntegral f (g x) (η x))
    (h' : ∀ᵐ x ∂κ a, HasBochnerIntegral f' (g' x) (η x))
    (hu : ∀ᵐ x ∂κ a, HasBochnerIntegral (f + f') (u x) (η x))
    (hv : BochnerIntegralExists g (κ a)) (hw : BochnerIntegralExists g' (κ a)) :
    integral (κ a) u ((hv.add hw).congr (ae_eq_add_of_hasBochnerIntegral_comp h h' hu).symm) =
      integral (κ a) g hv + integral (κ a) g' hw :=
  (((hasBochnerIntegral_integral hv).add (hasBochnerIntegral_integral hw)).congr
    (ae_eq_add_of_hasBochnerIntegral_comp h h' hu).symm).integral_eq

theorem integral_integral_add'_comp
    (h : ∀ᵐ x ∂κ a, HasBochnerIntegral f (g x) (η x))
    (h' : ∀ᵐ x ∂κ a, HasBochnerIntegral f' (g' x) (η x))
    (hv : BochnerIntegralExists g (κ a)) (hw : BochnerIntegralExists g' (κ a)) :
    integral (κ a) (g + g') (hv.add hw) =
      integral (κ a) g hv + integral (κ a) g' hw :=
  integral_integral_add_comp h h' ((h.and h').mono fun _ he ↦ he.1.add he.2) hv hw

theorem ae_eq_sub_of_hasBochnerIntegral_comp {u : β → E}
    (h : ∀ᵐ x ∂κ a, HasBochnerIntegral f (g x) (η x))
    (h' : ∀ᵐ x ∂κ a, HasBochnerIntegral f' (g' x) (η x))
    (hu : ∀ᵐ x ∂κ a, HasBochnerIntegral (f - f') (u x) (η x)) :
    u =ᵐ[κ a] g - g' := by
  filter_upwards [h, h', hu] with x hx hx' hx'' using hx''.unique (hx.sub hx')

theorem integral_fn_integral_sub_comp {u : β → E} (L : E → E')
    (h : ∀ᵐ x ∂κ a, HasBochnerIntegral f (g x) (η x))
    (h' : ∀ᵐ x ∂κ a, HasBochnerIntegral f' (g' x) (η x))
    (hu : ∀ᵐ x ∂κ a, HasBochnerIntegral (f - f') (u x) (η x))
    (hv : BochnerIntegralExists (L ∘ u) (κ a)) :
    integral (κ a) (L ∘ u) hv = integral (κ a) (L ∘ (g - g'))
      (hv.congr ((ae_eq_sub_of_hasBochnerIntegral_comp h h' hu).fun_comp L)) :=
  integral_congr_ae ((ae_eq_sub_of_hasBochnerIntegral_comp h h' hu).fun_comp L) hv

theorem integral_integral_sub_comp {u : β → E}
    (h : ∀ᵐ x ∂κ a, HasBochnerIntegral f (g x) (η x))
    (h' : ∀ᵐ x ∂κ a, HasBochnerIntegral f' (g' x) (η x))
    (hu : ∀ᵐ x ∂κ a, HasBochnerIntegral (f - f') (u x) (η x))
    (hv : BochnerIntegralExists g (κ a)) (hw : BochnerIntegralExists g' (κ a)) :
    integral (κ a) u ((hv.sub hw).congr (ae_eq_sub_of_hasBochnerIntegral_comp h h' hu).symm) =
      integral (κ a) g hv - integral (κ a) g' hw :=
  (((hasBochnerIntegral_integral hv).sub (hasBochnerIntegral_integral hw)).congr
    (ae_eq_sub_of_hasBochnerIntegral_comp h h' hu).symm).integral_eq

theorem integral_integral_sub'_comp
    (h : ∀ᵐ x ∂κ a, HasBochnerIntegral f (g x) (η x))
    (h' : ∀ᵐ x ∂κ a, HasBochnerIntegral f' (g' x) (η x))
    (hv : BochnerIntegralExists g (κ a)) (hw : BochnerIntegralExists g' (κ a)) :
    integral (κ a) (g - g') (hv.sub hw) =
      integral (κ a) g hv - integral (κ a) g' hw :=
  integral_integral_sub_comp h h' ((h.and h').mono fun _ he ↦ he.1.sub he.2) hv hw

theorem lintegral_fn_integral_sub_comp {u : β → E} (L : E → ℝ≥0∞)
    (h : ∀ᵐ x ∂κ a, HasBochnerIntegral f (g x) (η x))
    (h' : ∀ᵐ x ∂κ a, HasBochnerIntegral f' (g' x) (η x))
    (hu : ∀ᵐ x ∂κ a, HasBochnerIntegral (f - f') (u x) (η x)) :
    (∫⁻ x, L (u x) ∂κ a) = ∫⁻ x, L (g x - g' x) ∂κ a :=
  lintegral_congr_ae ((ae_eq_sub_of_hasBochnerIntegral_comp h h' hu).fun_comp L)

theorem continuous_integral_integral_comp {X : Type*} [TopologicalSpace X]
    {u : X → γ →₁[((η ∘ₖ κ) a)] E} {b : X → β → E} {w : X → E}
    (hu : Continuous u)
    (hb : ∀ i, ∀ᵐ x ∂κ a, HasBochnerIntegral (u i) (b i x) (η x))
    (hw : ∀ i, HasBochnerIntegral (b i) (w i) (κ a)) : Continuous w := by
  apply (UniformSpace.Completion.isUniformInducing_coe E).isInducing.continuous_iff.mpr
  refine (L1.completedIntegral.continuous.comp hu).congr fun i ↦ ?_
  have h := (hasBochnerIntegral_comp_iff (L1.integrable_coeFn (u i)) (hb i)).mpr (hw i)
  have he := h.completedIntegral_eq
  rw [Integrable.toL1_coeFn] at he
  exact he

end Kernel

end comp

end ProbabilityTheory

namespace MeasureTheory

namespace Measure

variable {α β E : Type*} {mα : SigmaAlgebra α} {mβ : SigmaAlgebra β}
  [NormedAddCommGroup E] {a : α} {κ : Kernel α β} {μ : Measure α} {f : β → E}

section Integral

lemma _root_.MeasureTheory.AEStronglyMeasurable.ae_of_compProd [SFinite μ] [IsSFiniteKernel κ]
    {E : Type*} [NormedAddCommGroup E] {f : α → β → E}
    (hf : AEStronglyMeasurable f.uncurry (μ ⊗ₘ κ)) :
    ∀ᵐ x ∂μ, AEStronglyMeasurable (f x) (κ x) := by
  rw [compProd_eq_compProd_const_apply] at hf
  simpa using hf.compProd_mk_left

lemma setIntegral_compProd [SFinite μ] [IsSFiniteKernel κ] [NormedSpace ℝ E]
    {s : Set α} (hs : MeasurableSet s) {t : Set β} (ht : MeasurableSet t)
    {u : α × β → E} {g : α → E} (hf : IntegrableOn u (s ×ˢ t) (μ ⊗ₘ κ))
    (hg : ∀ᵐ x ∂μ.restrict s, HasBochnerIntegral (fun y ↦ u (x, y)) (g x) ((κ x).restrict t))
    (hp : BochnerIntegralExists u ((μ ⊗ₘ κ).restrict (s ×ˢ t)))
    (ho : BochnerIntegralExists g (μ.restrict s)) :
    integral ((μ ⊗ₘ κ).restrict (s ×ˢ t)) u hp = integral (μ.restrict s) g ho := by
  apply (integral_eq_iff_hasBochnerIntegral hp).mpr
  rw [compProd_eq_compProd_const_apply] at hf ⊢
  apply (ProbabilityTheory.hasBochnerIntegral_restrict_compProd_iff hs ht hf
    (g := g) (by simpa using hg)).mpr
  simpa using hasBochnerIntegral_integral ho

end Integral

end Measure

end MeasureTheory
