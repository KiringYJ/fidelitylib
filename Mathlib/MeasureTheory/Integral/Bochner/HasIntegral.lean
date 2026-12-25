/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Completion

/-!
# Existence of a Bochner integral in the original space

For a real normed space `E`, `Integrable f μ` places the a.e. class of `f` in `L¹(μ; E)`.
Its integral in the completion need not come from a vector in `E`.
`HasBochnerIntegral f v μ` states that it comes from the specified vector `v`.
`BochnerIntegralExists f μ` is the exact condition for evaluating the integral in `E`.

Equivalently, the integrals of any sequence of integrable simple functions approximating
`f` in `L¹` converge to `v` in `E`. One such sequence suffices.
-/

@[expose] public section

open Filter UniformSpace
open scoped Topology

namespace MeasureTheory

variable {α E F : Type*} {m : SigmaAlgebra α} {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : α → E} {v w : E}

/-- An integrable function has Bochner integral `v` when the canonical embedding sends `v`
to the integral of its a.e. class in the completion. -/
structure HasBochnerIntegral (f : α → E) (v : E) (μ : Measure α) : Prop where
  /-- Strong measurability up to a null set and integrability of the norm. -/
  integrable : Integrable f μ
  /-- The value agrees with the integral in the completion. -/
  completedIntegral_eq : L1.completedIntegral (integrable.toL1 f) = (v : Completion E)

/-- Existence of the Bochner integral in the given target space. -/
def BochnerIntegralExists (f : α → E) (μ : Measure α) : Prop :=
  ∃ v, HasBochnerIntegral f v μ

namespace HasBochnerIntegral

theorem unique (h : HasBochnerIntegral f v μ) (h' : HasBochnerIntegral f w μ) : v = w :=
  Completion.coe_injective E (h.completedIntegral_eq.symm.trans h'.completedIntegral_eq)

theorem bochnerIntegralExists (h : HasBochnerIntegral f v μ) : BochnerIntegralExists f μ := ⟨v, h⟩

theorem congr (h : HasBochnerIntegral f v μ) (hfg : f =ᵐ[μ] g) : HasBochnerIntegral g v μ := by
  refine ⟨h.integrable.congr hfg, ?_⟩
  rw [← (Integrable.toL1_eq_toL1_iff f g h.integrable _).mpr hfg, h.completedIntegral_eq]

theorem norm_le (h : HasBochnerIntegral f v μ) : ‖v‖ ≤ ‖h.integrable.toL1 f‖ := by
  rw [← Completion.norm_coe v, ← h.completedIntegral_eq]
  exact L1.norm_completedIntegral_le _

theorem zero : HasBochnerIntegral (0 : α → E) 0 μ :=
  ⟨integrable_zero _ _ _, by rw [Integrable.toL1_zero, map_zero, Completion.coe_zero]⟩

theorem add (h : HasBochnerIntegral f v μ) (h' : HasBochnerIntegral g w μ) :
    HasBochnerIntegral (f + g) (v + w) μ := by
  refine ⟨h.integrable.add h'.integrable, ?_⟩
  rw [Integrable.toL1_add _ _ h.integrable h'.integrable, map_add, h.completedIntegral_eq,
    h'.completedIntegral_eq, Completion.coe_add]

theorem neg (h : HasBochnerIntegral f v μ) : HasBochnerIntegral (-f) (-v) μ := by
  refine ⟨h.integrable.neg, ?_⟩
  rw [Integrable.toL1_neg _ h.integrable, map_neg, h.completedIntegral_eq, Completion.coe_neg]

theorem sub (h : HasBochnerIntegral f v μ) (h' : HasBochnerIntegral g w μ) :
    HasBochnerIntegral (f - g) (v - w) μ := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem smul (h : HasBochnerIntegral f v μ) (c : ℝ) : HasBochnerIntegral (c • f) (c • v) μ := by
  refine ⟨h.integrable.smul c, ?_⟩
  rw [Integrable.toL1_smul' _ h.integrable, map_smul, h.completedIntegral_eq, Completion.coe_smul]

theorem sum {ι : Type*} {s : Finset ι} {u : ι → α → E} {z : ι → E}
    (h : ∀ i ∈ s, HasBochnerIntegral (u i) (z i) μ) :
    HasBochnerIntegral (∑ i ∈ s, u i) (∑ i ∈ s, z i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (α := α) (E := E) (μ := μ))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end HasBochnerIntegral

theorem Integrable.hasBochnerIntegral [CompleteSpace E] (hf : Integrable f μ) :
    HasBochnerIntegral f (L1.integral (hf.toL1 f)) μ :=
  ⟨hf, L1.completedIntegral_eq _⟩

theorem Integrable.bochnerIntegralExists [CompleteSpace E] (hf : Integrable f μ) :
    BochnerIntegralExists f μ :=
  hf.hasBochnerIntegral.bochnerIntegralExists

theorem SimpleFunc.hasBochnerIntegral (s : SimpleFunc α E) (hs : Integrable s μ) :
    HasBochnerIntegral s (s.integral μ hs) μ := by
  refine ⟨hs, ?_⟩
  rw [← L1.SimpleFunc.toLp_one_eq_toL1, L1.completedIntegral_simpleFunc,
    L1.SimpleFunc.integral_eq_integral]
  exact congrArg (fun x : E ↦ (x : Completion E))
    (SimpleFunc.integral_congr (L1.SimpleFunc.integrable _) (Lp.simpleFunc.toSimpleFunc_toLp _ _))

theorem SimpleFunc.bochnerIntegralExists (s : SimpleFunc α E) (hs : Integrable s μ) :
    BochnerIntegralExists s μ :=
  (s.hasBochnerIntegral hs).bochnerIntegralExists

theorem BochnerIntegralExists.integrable (h : BochnerIntegralExists f μ) : Integrable f μ :=
  h.choose_spec.integrable

theorem Integrable.bochnerIntegralExists_iff (hf : Integrable f μ) :
    BochnerIntegralExists f μ ↔ hf.toL1 f ∈ L1.integralDomain := by
  rw [L1.mem_integralDomain_iff]
  exact ⟨fun ⟨v, h⟩ ↦ ⟨v, h.completedIntegral_eq.symm⟩, fun ⟨v, h⟩ ↦ ⟨v, hf, h.symm⟩⟩

theorem BochnerIntegralExists.congr (h : BochnerIntegralExists f μ) (hfg : f =ᵐ[μ] g) :
    BochnerIntegralExists g μ :=
  (h.choose_spec.congr hfg).bochnerIntegralExists

theorem BochnerIntegralExists.add (h : BochnerIntegralExists f μ)
    (h' : BochnerIntegralExists g μ) : BochnerIntegralExists (f + g) μ :=
  (h.choose_spec.add h'.choose_spec).bochnerIntegralExists

theorem BochnerIntegralExists.neg (h : BochnerIntegralExists f μ) :
    BochnerIntegralExists (-f) μ :=
  h.choose_spec.neg.bochnerIntegralExists

theorem BochnerIntegralExists.sub (h : BochnerIntegralExists f μ)
    (h' : BochnerIntegralExists g μ) : BochnerIntegralExists (f - g) μ :=
  (h.choose_spec.sub h'.choose_spec).bochnerIntegralExists

theorem BochnerIntegralExists.smul (h : BochnerIntegralExists f μ) (c : ℝ) :
    BochnerIntegralExists (c • f) μ :=
  (h.choose_spec.smul c).bochnerIntegralExists

theorem Integrable.completedIntegral_comp (hf : Integrable f μ) (T : E →L[ℝ] F) :
    L1.completedIntegral ((T.integrable_comp hf).toL1 (T ∘ f)) =
      T.completion (L1.completedIntegral (hf.toL1 f)) := by
  rw [← L1.completedIntegral_compLpL]
  rfl

theorem HasBochnerIntegral.continuousLinearMap (h : HasBochnerIntegral f v μ) (T : E →L[ℝ] F) :
    HasBochnerIntegral (T ∘ f) (T v) μ :=
  ⟨T.integrable_comp h.integrable, by
    rw [h.integrable.completedIntegral_comp, h.completedIntegral_eq,
      ContinuousLinearMap.completion_apply_coe]⟩

theorem BochnerIntegralExists.continuousLinearMap (h : BochnerIntegralExists f μ) (T : E →L[ℝ] F) :
    BochnerIntegralExists (T ∘ f) μ :=
  (h.choose_spec.continuousLinearMap T).bochnerIntegralExists

/-- Reflection requires control of the preimage of the target inside the completions.
Even the embedding of an incomplete space into its completion need not reflect existence. -/
theorem Integrable.bochnerIntegralExists_of_comp (hf : Integrable f μ) (T : E →L[ℝ] F)
    (hT : T.completion ⁻¹' Set.range ((↑) : F → Completion F) ⊆
      Set.range ((↑) : E → Completion E)) (h : BochnerIntegralExists (T ∘ f) μ) :
    BochnerIntegralExists f μ := by
  apply hf.bochnerIntegralExists_iff.mpr
  rw [L1.mem_integralDomain_iff]
  exact hT (show T.completion (L1.completedIntegral (hf.toL1 f)) ∈
    Set.range ((↑) : F → Completion F) from
    ⟨h.choose, h.choose_spec.completedIntegral_eq.symm.trans (hf.completedIntegral_comp T)⟩)

section Approximation

/-- The error in a simple integral is bounded by the error of the approximation in `L¹`. -/
theorem norm_simpleFunc_integral_sub_completedIntegral_le (s : α →₁ₛ[μ] E) (u : α →₁[μ] E) :
    ‖(↑(L1.SimpleFunc.integral s) : Completion E) - L1.completedIntegral u‖ ≤
      ‖(s : α →₁[μ] E) - u‖ := by
  rw [← L1.completedIntegral_simpleFunc, ← map_sub]
  exact L1.norm_completedIntegral_le _

/-- For any fixed simple approximation, convergence of the integrals in the original space
characterizes the integral there. -/
theorem hasBochnerIntegral_iff_tendsto_of_approximation (hf : Integrable f μ)
    {s : ℕ → α →₁ₛ[μ] E}
    (hs : Tendsto (fun n ↦ (s n : α →₁[μ] E)) atTop (𝓝 (hf.toL1 f))) :
    HasBochnerIntegral f v μ ↔ Tendsto (fun n ↦ L1.SimpleFunc.integral (s n)) atTop (𝓝 v) := by
  have ht := (L1.completedIntegral (E := E) (μ := μ)).continuous.continuousAt.tendsto.comp hs
  simp only [Function.comp_def, L1.completedIntegral_simpleFunc] at ht
  rw [(Completion.isUniformInducing_coe E).isInducing.tendsto_nhds_iff]
  exact ⟨fun h ↦ h.completedIntegral_eq ▸ ht, fun h ↦ ⟨hf, tendsto_nhds_unique ht h⟩⟩

theorem hasBochnerIntegral_iff_exists_approximation (hf : Integrable f μ) :
    HasBochnerIntegral f v μ ↔ ∃ s : ℕ → α →₁ₛ[μ] E,
      Tendsto (fun n ↦ (s n : α →₁[μ] E)) atTop (𝓝 (hf.toL1 f)) ∧
      Tendsto (fun n ↦ L1.SimpleFunc.integral (s n)) atTop (𝓝 v) := by
  constructor
  · intro h
    obtain ⟨u, hu, hu'⟩ := mem_closure_iff_seq_limit.mp
      (Lp.simpleFunc.dense ENNReal.one_ne_top (hf.toL1 f))
    exact ⟨fun n ↦ ⟨u n, hu n⟩, hu', (hasBochnerIntegral_iff_tendsto_of_approximation hf
      (s := fun n ↦ ⟨u n, hu n⟩) hu').mp h⟩
  · rintro ⟨s, hs, hs'⟩
    exact (hasBochnerIntegral_iff_tendsto_of_approximation hf hs).mpr hs'

end Approximation

omit [NormedSpace ℝ E] in
/-- Dominated convergence in `L¹` does not require a complete target. -/
theorem tendsto_toL1_of_dominated_convergence {fs : ℕ → α → E} {bound : α → ℝ}
    (hs : ∀ n, Integrable (fs n) μ) (hf : Integrable f μ) (hb : Integrable bound μ)
    (hbound : ∀ n, ∀ᵐ a ∂μ, ‖fs n a‖ ≤ bound a)
    (hlim : ∀ᵐ a ∂μ, Tendsto (fun n ↦ fs n a) atTop (𝓝 (f a))) :
    Tendsto (fun n ↦ (hs n).toL1 (fs n)) atTop (𝓝 (hf.toL1 f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [← Integrable.toL1_sub, Integrable.norm_toL1_eq_lintegral_norm, Pi.sub_apply]
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_lintegral_norm_of_dominated_convergence (fun n ↦ (hs n).aestronglyMeasurable)
      hb.hasFiniteIntegral hbound hlim)

/-- When the functions converge in `L¹`, their target-valued integrals converge to `v`
exactly when the limiting function has target-valued integral `v`. -/
theorem hasBochnerIntegral_iff_tendsto_of_tendsto_toL1 {ι : Type*} {l : Filter ι} [l.NeBot]
    {fs : ι → α → E} {vs : ι → E} (hs : ∀ i, HasBochnerIntegral (fs i) (vs i) μ)
    (hf : Integrable f μ)
    (hlim : Tendsto (fun i ↦ (hs i).integrable.toL1 (fs i)) l (𝓝 (hf.toL1 f))) :
    HasBochnerIntegral f v μ ↔ Tendsto vs l (𝓝 v) := by
  have ht := (L1.completedIntegral (E := E) (μ := μ)).continuous.continuousAt.tendsto.comp hlim
  simp only [Function.comp_def, fun i ↦ (hs i).completedIntegral_eq] at ht
  rw [(Completion.isUniformInducing_coe E).isInducing.tendsto_nhds_iff]
  exact ⟨fun h ↦ h.completedIntegral_eq ▸ ht, fun h ↦ ⟨hf, tendsto_nhds_unique ht h⟩⟩

/-- Dominated convergence of target-valued integrals, with the exact condition on the limit. -/
theorem hasBochnerIntegral_iff_tendsto_of_dominated_convergence {fs : ℕ → α → E}
    {vs : ℕ → E} {bound : α → ℝ} (hs : ∀ n, HasBochnerIntegral (fs n) (vs n) μ)
    (hb : Integrable bound μ) (hbound : ∀ n, ∀ᵐ a ∂μ, ‖fs n a‖ ≤ bound a)
    (hlim : ∀ᵐ a ∂μ, Tendsto (fun n ↦ fs n a) atTop (𝓝 (f a))) :
    HasBochnerIntegral f v μ ↔ Tendsto vs atTop (𝓝 v) := by
  have hf : Integrable f μ :=
    ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n ↦ (hs n).integrable.aestronglyMeasurable) hlim,
      hasFiniteIntegral_of_dominated_convergence hb.hasFiniteIntegral hbound hlim⟩
  exact hasBochnerIntegral_iff_tendsto_of_tendsto_toL1 hs hf
    (tendsto_toL1_of_dominated_convergence (fun n ↦ (hs n).integrable) hf hb hbound hlim)

end MeasureTheory
