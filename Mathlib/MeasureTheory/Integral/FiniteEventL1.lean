/-
Copyright (c) 2021 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhouhang Zhou, Yury Kudryashov, Sébastien Gouëzel, Rémy Degenne, Yi-Jing Tseng
-/
module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Integral.FiniteEventSimpleFunc

/-!
# Continuous linear extensions of actions on finite events

A dominated additive action on finite events defines a bounded linear map on integrable
simple classes. In a complete target its unique continuous linear extension to all of L¹
is determined by its values on indicators of finite events.
-/

@[expose] public section

noncomputable section

open Filter ENNReal

namespace MeasureTheory.Measure.FiniteEvent.Dominated

open Lp Lp.simpleFunc

variable {α E F 𝕜 : Type*} {m : SigmaAlgebra α} {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {T U : μ.FiniteEvent → E →L[ℝ] F} {C C' : ℝ}

attribute [local instance] Lp.simpleFunc.module Lp.simpleFunc.normedSpace

/-- The action on a simple class is independent of the representative. -/
theorem applySimple_congr (hT : Dominated T C) {f g : SimpleFunc α E}
    (hf : Integrable f μ) (h : f =ᵐ[μ] g) :
    applySimple T f hf = applySimple T g (hf.congr h) :=
  hT.additive.applySimple_congr (fun _ ↦ hT.eq_zero_of_measure_zero) hf h

/-- The continuous linear action on integrable simple functions modulo a.e. equality. -/
def toL1Simple (hT : Dominated T C) : (α →₁ₛ[μ] E) →L[ℝ] F := by
  refine LinearMap.mkContinuous
    ⟨⟨fun f ↦ applySimple T (toSimpleFunc f) (L1.SimpleFunc.integrable f), ?_⟩, ?_⟩ C ?_
  · intro f g
    refine (hT.applySimple_congr (g := toSimpleFunc f + toSimpleFunc g)
      (L1.SimpleFunc.integrable (f + g)) (add_toSimpleFunc f g)).trans ?_
    exact hT.additive.applySimple_add (L1.SimpleFunc.integrable f) (L1.SimpleFunc.integrable g)
  · intro c f
    refine (hT.applySimple_congr (g := c • toSimpleFunc f)
      (L1.SimpleFunc.integrable (c • f)) (smul_toSimpleFunc c f)).trans ?_
    exact hT.additive.applySimple_smul (L1.SimpleFunc.integrable f) c
  · intro f
    have he : (L1.SimpleFunc.integrable f).toL1 (toSimpleFunc f) = (f : α →₁[μ] E) := by
      exact Lp.ext ((L1.SimpleFunc.integrable f).coeFn_toL1.trans (toSimpleFunc_eq_toFun f))
    have h := hT.norm_applySimple_le (L1.SimpleFunc.integrable f)
    rw [he] at h
    exact h

theorem toL1Simple_apply (hT : Dominated T C) (f : α →₁ₛ[μ] E) :
    hT.toL1Simple f = applySimple T (toSimpleFunc f) (L1.SimpleFunc.integrable f) :=
  rfl

theorem norm_toL1Simple_le (hT : Dominated T C) (hC : 0 ≤ C) : ‖hT.toL1Simple‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

theorem toL1Simple_indicatorConst (hT : Dominated T C) (A : μ.FiniteEvent) (x : E) :
    hT.toL1Simple (simpleFunc.indicatorConst 1 A.measurableSet A.measure_ne_top x) = T A x := by
  rw [toL1Simple_apply]
  refine (hT.applySimple_congr (L1.SimpleFunc.integrable _)
    (toSimpleFunc_indicatorConst A.measurableSet A.measure_ne_top x)).trans ?_
  exact hT.additive.applySimple_indicator A x _ rfl

variable [CompleteSpace F]

/-- The continuous linear extension of a dominated additive action to L¹. -/
def toL1 (hT : Dominated T C) : (α →₁[μ] E) →L[ℝ] F :=
  hT.toL1Simple.extend (coeToLp α E ℝ) (simpleFunc.denseRange one_ne_top)
    simpleFunc.isUniformInducing

theorem toL1_simpleFunc (hT : Dominated T C) (f : α →₁ₛ[μ] E) :
    hT.toL1 (f : α →₁[μ] E) = hT.toL1Simple f := by
  apply ContinuousLinearMap.extend_eq

theorem toL1_indicatorConstLp (hT : Dominated T C) (A : μ.FiniteEvent) (x : E) :
    hT.toL1 (indicatorConstLp 1 A.measurableSet A.measure_ne_top x) = T A x := by
  rw [← Lp.simpleFunc.coe_indicatorConst, hT.toL1_simpleFunc, hT.toL1Simple_indicatorConst]

/-- The values on finite-event indicators uniquely determine the continuous linear extension. -/
theorem toL1_unique (hT : Dominated T C) {L : (α →₁[μ] E) →L[ℝ] F}
    (hL : ∀ A : μ.FiniteEvent, ∀ x : E,
      L (indicatorConstLp 1 A.measurableSet A.measure_ne_top x) = T A x) : hT.toL1 = L := by
  ext1 f
  induction f using Lp.induction (hp_ne_top := one_ne_top) with
  | @indicatorConst c s hs hμs =>
    let A : μ.FiniteEvent := .ofSet s hs hμs.ne
    exact (hT.toL1_indicatorConstLp A c).trans (hL A c).symm
  | add _ _ _ hf hg => rw [map_add, map_add, hf, hg]
  | isClosed => exact isClosed_eq hT.toL1.continuous L.continuous

theorem norm_toL1_le (hT : Dominated T C) (hC : 0 ≤ C) : ‖hT.toL1‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro f
  refine (Lp.simpleFunc.denseRange one_ne_top).induction_on f
    (isClosed_le hT.toL1.continuous.norm (continuous_const.mul continuous_norm)) ?_
  intro g
  rw [toL1_simpleFunc]
  exact ContinuousLinearMap.le_of_opNorm_le _ (hT.norm_toL1Simple_le hC) _

theorem toL1_smul [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    [Module 𝕜 F] [IsBoundedSMul 𝕜 F] (hT : Dominated T C)
    (hsmul : ∀ c : 𝕜, ∀ A x, T A (c • x) = c • T A x) (c : 𝕜) (f : α →₁[μ] E) :
    hT.toL1 (c • f) = c • hT.toL1 f := by
  refine (Lp.simpleFunc.denseRange one_ne_top).induction_on f
    (isClosed_eq (hT.toL1.continuous.comp (continuous_const_smul c))
      (hT.toL1.continuous.const_smul c)) ?_
  intro g
  change hT.toL1 ((c • g : α →₁ₛ[μ] E) : α →₁[μ] E) = c • hT.toL1 (g : α →₁[μ] E)
  rw [toL1_simpleFunc, toL1_simpleFunc, toL1Simple_apply, toL1Simple_apply]
  refine (hT.applySimple_congr (g := c • toSimpleFunc g) (L1.SimpleFunc.integrable _)
    (smul_toSimpleFunc c g)).trans ?_
  exact hT.additive.applySimple_smul_of_comm hsmul (L1.SimpleFunc.integrable g) c _

theorem toL1_add (hT : Dominated T C) (hU : Dominated U C') :
    (hT.add hU).toL1 = hT.toL1 + hU.toL1 := by
  apply toL1_unique
  intro A x
  simp only [_root_.add_apply, toL1_indicatorConstLp, Pi.add_apply]

theorem toL1_smul_left (hT : Dominated T C) (c : ℝ) :
    (hT.smul c).toL1 = c • hT.toL1 := by
  apply toL1_unique
  intro A x
  simp only [_root_.smul_apply, toL1_indicatorConstLp]

section Order

variable [PartialOrder E] [PartialOrder F] [IsOrderedAddMonoid F] [ClosedIciTopology F]

theorem toL1_nonneg (hT : Dominated T C) (hpos : ∀ A x, 0 ≤ x → 0 ≤ T A x)
    {f : α →₁[μ] E} (hf : 0 ≤ f) : 0 ≤ hT.toL1 f := by
  suffices ∀ g : {g : α →₁[μ] E // 0 ≤ g}, 0 ≤ hT.toL1 g from
    this (⟨f, hf⟩ : {g : α →₁[μ] E // 0 ≤ g})
  refine fun g ↦
    @isClosed_property {g : α →₁ₛ[μ] E // 0 ≤ g} {g : α →₁[μ] E // 0 ≤ g} _ _
      (fun g ↦ 0 ≤ hT.toL1 g)
      (denseRange_coeSimpleFuncNonnegToLpNonneg 1 μ E one_ne_top) ?_ ?_ g
  · exact (isClosed_Ici (a := 0)).preimage (hT.toL1.continuous.comp continuous_induced_dom)
  · intro g
    change 0 ≤ hT.toL1 ((g : α →₁ₛ[μ] E) : α →₁[μ] E)
    rw [toL1_simpleFunc, toL1Simple_apply]
    obtain ⟨s, hs, he⟩ := exists_simpleFunc_nonneg_ae_eq g.2
    have h : toSimpleFunc g.val =ᵐ[μ] s := (toSimpleFunc_eq_toFun g.val).trans he
    rw [hT.applySimple_congr (L1.SimpleFunc.integrable _) h]
    exact applySimple_nonneg hpos _ hs

theorem toL1_mono [IsOrderedAddMonoid E] (hT : Dominated T C)
    (hpos : ∀ A x, 0 ≤ x → 0 ≤ T A x) {f g : α →₁[μ] E} (hfg : f ≤ g) :
    hT.toL1 f ≤ hT.toL1 g := by
  rw [← sub_nonneg] at hfg ⊢
  rw [← map_sub]
  exact hT.toL1_nonneg hpos hfg

end Order

end MeasureTheory.Measure.FiniteEvent.Dominated
