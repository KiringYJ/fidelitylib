/-
Copyright (c) 2021 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhouhang Zhou, Yury Kudryashov, Sébastien Gouëzel, Rémy Degenne, Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Integral.FiniteEventChangeMeasure

/-!
# Change of variables for finite-event actions

A measurable map pulls back every event of finite pushforward mass to a finite event.
For an action controlled by the pushforward or a smaller measure, this gives the change of
variables formula by agreement on indicators. In an incomplete target the formula identifies
both the existence conditions and the possible values on the integrable domain.
-/

@[expose] public section

noncomputable section

open Filter Set TopologicalSpace UniformSpace
open scoped ENNReal Topology

namespace MeasureTheory

variable {α β E F : Type*} {m : SigmaAlgebra α} {m' : SigmaAlgebra β}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure α} {ν : Measure β} {φ : α → β}

namespace Measure.FiniteEvent

/-- A finite event of the pushforward pulls back to a finite event of the original measure. -/
def preimage (hφ : Measurable φ) (s : (μ.map φ hφ.aemeasurable).FiniteEvent) : μ.FiniteEvent :=
  ofSet (φ ⁻¹' (s : Set β)) (s.measurableSet.preimage hφ) (by
    rw [← Measure.map_apply s.measurableSet hφ.aemeasurable]
    exact s.measure_ne_top)

@[simp]
theorem coe_preimage (hφ : Measurable φ) (s : (μ.map φ hφ.aemeasurable).FiniteEvent) :
    (preimage hφ s : Set α) = φ ⁻¹' (s : Set β) := rfl

namespace Dominated

variable {T : μ.FiniteEvent → E →L[ℝ] F} {U : ν.FiniteEvent → E →L[ℝ] F}
  {C D : ℝ} {f : β → E} {v : F}

/-- Equality in the completion under the preimage identity for indicators. -/
theorem completedAlong_map (hT : Dominated T C) (hU : Dominated U D) (hφ : Measurable φ)
    (hν : ν ≤ μ.map φ hφ.aemeasurable)
    (he : ∀ s : (μ.map φ hφ.aemeasurable).FiniteEvent, U (s.ofLE hν) = T (preimage hφ s)) :
    hU.completedAlong hν = hT.completedToL1.comp
      (Lp.compMeasurePreservingₗᵢ ℝ φ
          (show MeasurePreserving φ μ (μ.map φ hφ.aemeasurable) from
          ⟨hφ, rfl⟩)).toContinuousLinearMap := by
  ext1 u
  induction u using Lp.induction (hp_ne_top := ENNReal.one_ne_top) with
  | @indicatorConst x s hs hμs =>
    let A : (μ.map φ hφ.aemeasurable).FiniteEvent := .ofSet s hs hμs.ne
    exact (hU.completedAlong_indicatorConstLp hν A x).trans
      ((congrArg (fun L : E →L[ℝ] F ↦ (L x : Completion F)) (he A)).trans
        (hT.completedToL1_indicatorConstLp (preimage hφ A) x).symm)
  | add _ _ _ hf hg => rw [_root_.map_add, _root_.map_add, hf, hg]
  | isClosed =>
    exact isClosed_eq (hU.completedAlong hν).continuous (ContinuousLinearMap.continuous _)

theorem hasIntegral_iff_of_le_map (hT : Dominated T C) (hU : Dominated U D) (hφ : Measurable φ)
    (hν : ν ≤ μ.map φ hφ.aemeasurable)
    (he : ∀ s : (μ.map φ hφ.aemeasurable).FiniteEvent, U (s.ofLE hν) = T (preimage hφ s))
    (hf : Integrable (f ∘ φ) μ) (hfm : AEStronglyMeasurable f (μ.map φ hφ.aemeasurable)) :
    hU.HasIntegral f v ↔ hT.HasIntegral (f ∘ φ) v := by
  have hi := (integrable_map_measure hφ.aemeasurable hfm).mpr hf
  have h : hU.completedToL1 ((hi.mono_measure hν).toL1 f) =
      hT.completedToL1 (hf.toL1 (f ∘ φ)) := by
    rw [← hU.completedAlong_toL1 hν hi, hT.completedAlong_map hU hφ hν he]
    rfl
  exact ⟨fun hv ↦ ⟨hf, h.symm.trans hv.completedToL1_eq⟩,
    fun hv ↦ ⟨hi.mono_measure hν, h.trans hv.completedToL1_eq⟩⟩

theorem HasIntegral.of_le_map {hT : Dominated T C} (hf : hT.HasIntegral (f ∘ φ) v)
    (hU : Dominated U D) (hφ : Measurable φ) (hν : ν ≤ μ.map φ hφ.aemeasurable)
    (he : ∀ s : (μ.map φ hφ.aemeasurable).FiniteEvent, U (s.ofLE hν) = T (preimage hφ s))
    (hfm : AEStronglyMeasurable f (μ.map φ hφ.aemeasurable)) : hU.HasIntegral f v :=
  (hT.hasIntegral_iff_of_le_map hU hφ hν he hf.integrable hfm).mpr hf

theorem setToFun_of_le_map (hT : Dominated T C) (hU : Dominated U D) (hφ : Measurable φ)
    (hν : ν ≤ μ.map φ hφ.aemeasurable)
    (he : ∀ s : (μ.map φ hφ.aemeasurable).FiniteEvent, U (s.ofLE hν) = T (preimage hφ s))
    (hfm : AEStronglyMeasurable f (μ.map φ hφ.aemeasurable)) (hf : hT.IntegralExists (f ∘ φ)) :
    hU.setToFun f (hf.choose_spec.of_le_map hU hφ hν he hfm).integralExists =
      hT.setToFun (f ∘ φ) hf :=
  (hU.setToFun_eq_iff _).mpr ((hT.hasIntegral_setToFun hf).of_le_map hU hφ hν he hfm)

section Approximation

variable {f : α → E}

/-- A sequence of integrable simple approximations in L¹ computes the action precisely when
its finite sums converge to the specified value in the output space. -/
theorem hasIntegral_iff_tendsto_applySimple (hT : Dominated T C) (hf : Integrable f μ)
    {s : ℕ → SimpleFunc α E} (hs : ∀ n, Integrable (s n) μ)
    (ht : Tendsto (fun n ↦ (hs n).toL1 (s n)) atTop (𝓝 (hf.toL1 f))) :
    hT.HasIntegral f v ↔ Tendsto (fun n ↦ applySimple T (s n) (hs n)) atTop (𝓝 v) := by
  have h := hT.completedToL1.continuous.continuousAt.tendsto.comp ht
  simp only [Function.comp_def, fun n ↦ (hT.hasIntegral_simple (s n) (hs n)).completedToL1_eq] at h
  rw [(Completion.isUniformInducing_coe F).isInducing.tendsto_nhds_iff]
  exact ⟨fun hv ↦ hv.completedToL1_eq ▸ h, fun hv ↦ ⟨hf, tendsto_nhds_unique h hv⟩⟩

theorem HasIntegral.tendsto_approxOn_of_measurable [SigmaAlgebra E] [BorelSpace E]
    {hT : Dominated T C} (hf : hT.HasIntegral f v) {s : Set E} [SeparableSpace s]
    (hfm : Measurable f) (hs : ∀ᵐ x ∂μ, f x ∈ closure s) {y₀ : E}
    (h₀ : y₀ ∈ s) (h₀i : Integrable (fun _ : α ↦ y₀) μ) :
    Tendsto (fun n ↦ applySimple T (SimpleFunc.approxOn f hfm s y₀ h₀ n)
      (SimpleFunc.integrable_approxOn hfm hf.integrable h₀ h₀i n)) atTop (𝓝 v) := by
  refine (hT.hasIntegral_iff_tendsto_applySimple hf.integrable
    (SimpleFunc.integrable_approxOn hfm hf.integrable h₀ h₀i) ?_).mp hf
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [← Integrable.toL1_sub, Integrable.norm_toL1_eq_lintegral_enorm, Pi.sub_apply]
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (SimpleFunc.tendsto_approxOn_L1_enorm hfm h₀ hs (hf.integrable.sub h₀i).2)

end Approximation

end Dominated

end Measure.FiniteEvent

end MeasureTheory
