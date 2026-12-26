/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.MeasureTheory.Integral.Bochner.L1

/-!
# The Bochner integral on its exact linear domain

An integrable function with values in a real normed space `E` always has an integral in its
completion. The classes whose integrals lie in the image of `E` form a dense linear subspace
`MeasureTheory.L1.integralDomain` of `L¹`. On this subspace `MeasureTheory.L1.integralOnDomain`
takes values in `E` and has operator norm at most one. Completeness makes the domain all of
`L¹`, while the finite-sum formula for simple functions applies in every target.
-/

@[expose] public section

noncomputable section

open Filter UniformSpace
open scoped ENNReal

namespace MeasureTheory.L1

variable {α E F : Type*} {m : SigmaAlgebra α} {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The integral after applying the canonical embedding into the completion. -/
def completedIntegral : (α →₁[μ] E) →L[ℝ] Completion E :=
  integralCLM.comp ((Completion.toComplL : E →L[ℝ] Completion E).compLpL 1 μ)

theorem completedIntegral_apply (f : α →₁[μ] E) :
    completedIntegral f = integral ((Completion.toComplL : E →L[ℝ] Completion E).compLpL 1 μ f) :=
  (integral_eq _).symm

theorem norm_completedIntegral_le (f : α →₁[μ] E) : ‖completedIntegral f‖ ≤ ‖f‖ := by
  rw [completedIntegral_apply]
  refine (norm_integral_le _).trans (Lp.norm_le_norm_of_ae_le ?_)
  filter_upwards [(Completion.toComplL : E →L[ℝ] Completion E).coeFn_compLpL f] with x hx
  rw [hx]
  exact (Completion.norm_coe _).le

private theorem compLpL_indicatorConstLp (T : E →L[ℝ] F) {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (x : E) :
    T.compLpL 1 μ (indicatorConstLp 1 hs hμs x) = indicatorConstLp 1 hs hμs (T x) := by
  apply Lp.ext
  refine (T.coeFn_compLpL _).trans (EventuallyEq.trans ?_ indicatorConstLp_coeFn.symm)
  filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := hμs) (c := x)] with a ha
  rw [ha]
  by_cases h : a ∈ s <;> simp [h]

theorem completedIntegral_indicatorConstLp {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞)
    (x : E) :
    completedIntegral (indicatorConstLp 1 hs hμs x) = (↑(μ.real s • x) : Completion E) := by
  rw [completedIntegral_apply, compLpL_indicatorConstLp, integral_eq]
  let A : μ.FiniteEvent := .ofSet s hs hμs
  exact ((Measure.FiniteEvent.dominated_weightedSMul (Completion E) μ).toL1_indicatorConstLp A
    (x : Completion E)).trans (Completion.coe_smul _ _).symm

theorem completedIntegral_simpleFunc (f : α →₁ₛ[μ] E) :
    completedIntegral (f : α →₁[μ] E) = (↑(SimpleFunc.integral f) : Completion E) := by
  induction f using Lp.simpleFunc.induction one_ne_zero ENNReal.one_ne_top with
  | @indicatorConst x s hs hμs =>
    rw [Lp.simpleFunc.coe_indicatorConst, completedIntegral_indicatorConstLp,
      show SimpleFunc.integral (Lp.simpleFunc.indicatorConst 1 hs hμs.ne x) = μ.real s • x from
        (Measure.FiniteEvent.dominated_weightedSMul E μ).toL1Simple_indicatorConst
          (.ofSet _ hs hμs.ne) x]
  | add _ _ _ hf hg =>
    rw [AddSubgroup.coe_add, map_add, hf, hg, SimpleFunc.integral_add, Completion.coe_add]

theorem completedIntegral_eq [CompleteSpace E] (f : α →₁[μ] E) :
    completedIntegral f = (↑(integral f) : Completion E) := by
  refine (Lp.simpleFunc.denseRange ENNReal.one_ne_top).induction_on f
    (isClosed_eq completedIntegral.continuous
      ((Completion.continuous_coe E).comp continuous_integral)) ?_
  intro s
  rw [completedIntegral_simpleFunc, SimpleFunc.integral_L1_eq_integral]

/-- Naturality holds without completeness of either space. -/
theorem completedIntegral_compLpL (T : E →L[ℝ] F) (f : α →₁[μ] E) :
    completedIntegral (T.compLpL 1 μ f) = T.completion (completedIntegral f) := by
  induction f using Lp.induction ENNReal.one_ne_top with
  | indicatorConst x hs hμs =>
    rw [Lp.simpleFunc.coe_indicatorConst, compLpL_indicatorConstLp,
      completedIntegral_indicatorConstLp, completedIntegral_indicatorConstLp,
      T.completion_apply_coe, map_smul]
  | add _ _ _ hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | isClosed =>
    exact isClosed_eq (completedIntegral.continuous.comp (T.compLpL 1 μ).continuous)
      (T.completion.continuous.comp completedIntegral.continuous)

/-- The subspace of classes admitting a target-valued integral. -/
def integralDomain : Submodule ℝ (α →₁[μ] E) :=
  (LinearMap.range (Completion.toComplₗᵢ : E →ₗᵢ[ℝ] Completion E).toLinearMap).comap
    completedIntegral.toLinearMap

theorem mem_integralDomain_iff (f : α →₁[μ] E) :
    f ∈ integralDomain ↔ ∃ x : E, (x : Completion E) = completedIntegral f :=
  Iff.rfl

theorem simpleFunc_mem_integralDomain (f : α →₁ₛ[μ] E) :
    (f : α →₁[μ] E) ∈ integralDomain :=
  (mem_integralDomain_iff _).mpr ⟨_, (completedIntegral_simpleFunc f).symm⟩

theorem dense_integralDomain : Dense (integralDomain (E := E) (μ := μ) : Set (α →₁[μ] E)) :=
  (Lp.simpleFunc.dense ENNReal.one_ne_top).mono fun f hf ↦ simpleFunc_mem_integralDomain ⟨f, hf⟩

theorem integralDomain_eq_top [CompleteSpace E] :
    (integralDomain : Submodule ℝ (α →₁[μ] E)) = ⊤ :=
  eq_top_iff.mpr fun f _ ↦ (mem_integralDomain_iff _).mpr ⟨_, (completedIntegral_eq f).symm⟩

theorem compLpL_mem_integralDomain (T : E →L[ℝ] F) {f : α →₁[μ] E} (hf : f ∈ integralDomain) :
    T.compLpL 1 μ f ∈ integralDomain := by
  obtain ⟨x, hx⟩ := (mem_integralDomain_iff _).mp hf
  refine (mem_integralDomain_iff _).mpr ⟨T x, ?_⟩
  rw [completedIntegral_compLpL, ← hx, T.completion_apply_coe]

/-- A map reflects existence when its extension sends no new point of the completion
into the original target. Even an isometric embedding need not have this property. -/
theorem compLpL_mem_integralDomain_iff (T : E →L[ℝ] F)
    (hT : T.completion ⁻¹' Set.range ((↑) : F → Completion F) = Set.range ((↑) : E → Completion E))
    (f : α →₁[μ] E) : T.compLpL 1 μ f ∈ integralDomain ↔ f ∈ integralDomain := by
  rw [mem_integralDomain_iff, mem_integralDomain_iff, completedIntegral_compLpL]
  change completedIntegral f ∈ T.completion ⁻¹' Set.range ((↑) : F → Completion F) ↔
    completedIntegral f ∈ Set.range ((↑) : E → Completion E)
  rw [hT]

/-- The unique target-valued integral on its linear domain. -/
def integralOnDomain : integralDomain (E := E) (μ := μ) →L[ℝ] E :=
  let e := (Completion.toComplₗᵢ : E →ₗᵢ[ℝ] Completion E).equivRange
  e.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((completedIntegral.domRestrict integralDomain).codRestrict _ fun f ↦ f.property)

theorem coe_integralOnDomain (f : integralDomain (E := E) (μ := μ)) :
    (↑(integralOnDomain f) : Completion E) = completedIntegral f.val := by
  let e := (Completion.toComplₗᵢ : E →ₗᵢ[ℝ] Completion E).equivRange
  exact congrArg Subtype.val (e.apply_symm_apply ⟨_, f.property⟩)

theorem norm_integralOnDomain_le (f : integralDomain (E := E) (μ := μ)) :
    ‖integralOnDomain f‖ ≤ ‖f‖ := by
  rw [← Completion.norm_coe (integralOnDomain f), coe_integralOnDomain]
  exact norm_completedIntegral_le f.val

theorem norm_integralOnDomain_le_one : ‖integralOnDomain (E := E) (μ := μ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul]
    exact norm_integralOnDomain_le f

theorem integralOnDomain_eq [CompleteSpace E] (f : integralDomain (E := E) (μ := μ)) :
    integralOnDomain f = integral f.val :=
  (Completion.coe_injective E) ((coe_integralOnDomain f).trans (completedIntegral_eq f.val))

theorem integralOnDomain_compLpL (T : E →L[ℝ] F) (f : integralDomain (E := E) (μ := μ)) :
    integralOnDomain ⟨T.compLpL 1 μ f.val, compLpL_mem_integralDomain T f.property⟩ =
      T (integralOnDomain f) := by
  apply Completion.coe_injective F
  rw [coe_integralOnDomain, ← T.completion_apply_coe, coe_integralOnDomain]
  exact completedIntegral_compLpL T f.val

end MeasureTheory.L1
