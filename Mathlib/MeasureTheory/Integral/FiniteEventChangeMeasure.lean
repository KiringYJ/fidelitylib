/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Integral.FiniteEventIntegral

/-!
# Changing the measure controlling a finite-event action

The same action may be bounded with respect to two different measures. The sum of the
measures provides a common domain of finite events. Agreement there identifies the two
completed integrals whenever the function is integrable for both measures. In particular,
the existence of an integral in the original space is then independent of the chosen bound.
-/

@[expose] public section

noncomputable section

open UniformSpace
open scoped ENNReal

namespace MeasureTheory

variable {α E F ι : Type*} {m : SigmaAlgebra α} {μ ν ρ σ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : α → E} {v w : F} {c : ℝ≥0∞}

namespace L1

/-- View an L¹ class as a class for a measure bounded by a finite multiple of the original one. -/
def toL1OfMeasureLE (hc : c ≠ ∞) (h : ρ ≤ c • σ) :
    (α →₁[σ] E) →L[ℝ] (α →₁[ρ] E) := by
  let L : (α →₁[σ] E) →ₗ[ℝ] (α →₁[ρ] E) := {
    toFun u := ((L1.integrable_coeFn u).of_measure_le_smul hc h).toL1 u
    map_add' u v := by
      apply Lp.ext
      refine (Integrable.coeFn_toL1 _).trans ?_
      refine ((Measure.absolutelyContinuous_of_le_smul h).ae_eq (Lp.coeFn_add u v)).trans ?_
      exact ((Integrable.coeFn_toL1 _).add (Integrable.coeFn_toL1 _)).symm.trans
        (Lp.coeFn_add _ _).symm
    map_smul' r u := by
      apply Lp.ext
      refine (Integrable.coeFn_toL1 _).trans ?_
      refine ((Measure.absolutelyContinuous_of_le_smul h).ae_eq (Lp.coeFn_smul r u)).trans ?_
      exact ((Integrable.coeFn_toL1 _).const_smul r).symm.trans (Lp.coeFn_smul _ _).symm }
  refine L.mkContinuous c.toReal fun u ↦ ?_
  have hu := L1.integrable_coeFn u
  change ‖(hu.of_measure_le_smul hc h).toL1 u‖ ≤ c.toReal * ‖u‖
  rw [Integrable.norm_toL1_eq_lintegral_enorm, Lp.norm_def, eLpNorm_one_eq_lintegral_enorm,
    ← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (ENNReal.mul_ne_top hc hu.hasFiniteIntegral.ne)
  simpa only [lintegral_smul_measure, smul_eq_mul] using
    lintegral_mono' h (le_refl (fun x ↦ ‖u x‖ₑ))

theorem toL1OfMeasureLE_toL1 (hc : c ≠ ∞) (h : ρ ≤ c • σ) (hf : Integrable f σ) :
    toL1OfMeasureLE hc h (hf.toL1 f) = (hf.of_measure_le_smul hc h).toL1 f := by
  apply Lp.ext
  exact ((L1.integrable_coeFn (hf.toL1 f)).of_measure_le_smul hc h).coeFn_toL1.trans
    (((Measure.absolutelyContinuous_of_le_smul h).ae_eq hf.coeFn_toL1).trans
      (Integrable.coeFn_toL1 _).symm)

theorem toL1OfMeasureLE_indicatorConstLp (hc : c ≠ ∞) (h : ρ ≤ c • σ)
    (s : σ.FiniteEvent) (x : E) :
    toL1OfMeasureLE hc h (indicatorConstLp 1 s.measurableSet s.measure_ne_top x) =
      indicatorConstLp 1 s.measurableSet ((s.smulMeasure hc).ofLE h).measure_ne_top x := by
  apply Lp.ext
  let u := indicatorConstLp 1 s.measurableSet s.measure_ne_top x
  exact ((L1.integrable_coeFn u).of_measure_le_smul hc h).coeFn_toL1.trans
    (((Measure.absolutelyContinuous_of_le_smul h).ae_eq indicatorConstLp_coeFn).trans
      indicatorConstLp_coeFn.symm)

end L1

namespace Measure.FiniteEvent.Dominated

variable {T : μ.FiniteEvent → E →L[ℝ] F} {U : ν.FiniteEvent → E →L[ℝ] F} {C D : ℝ}
  {hT : Dominated T C} {hU : Dominated U D}

theorem completedToL1_eq_comp_of_measure_le_smul (hT : Dominated T C) (hU : Dominated U D)
    (hc : c ≠ ∞) (h : ν ≤ c • μ) (he : ∀ s : μ.FiniteEvent, T s = U ((s.smulMeasure hc).ofLE h)) :
    hT.completedToL1 = hU.completedToL1.comp (L1.toL1OfMeasureLE hc h) := by
  apply hT.completed.toL1_unique
  intro s x
  rw [ContinuousLinearMap.comp_apply, L1.toL1OfMeasureLE_indicatorConstLp, he]
  exact hU.completedToL1_indicatorConstLp ((s.smulMeasure hc).ofLE h) x

/-- Changing the controlling measure preserves an integral when both actions agree on the
finite events of the original measure. -/
theorem HasIntegral.of_measure_le_smul (hf : hT.HasIntegral f v) (hU : Dominated U D)
    (hc : c ≠ ∞) (h : ν ≤ c • μ) (he : ∀ s : μ.FiniteEvent, T s = U ((s.smulMeasure hc).ofLE h)) :
    hU.HasIntegral f v := by
  refine ⟨hf.integrable.of_measure_le_smul hc h, ?_⟩
  rw [← L1.toL1OfMeasureLE_toL1 hc h hf.integrable, ← ContinuousLinearMap.comp_apply,
    ← hT.completedToL1_eq_comp_of_measure_le_smul hU hc h he, hf.completedToL1_eq]

/-- The completed action on L¹ for a larger measure, by restriction of L¹ classes. -/
def completedAlong (hT : Dominated T C) (h : μ ≤ ρ) :
    (α →₁[ρ] E) →L[ℝ] Completion F :=
  hT.completedToL1.comp
    (L1.toL1OfMeasureLE ENNReal.one_ne_top (show μ ≤ (1 : ℝ≥0∞) • ρ by rwa [one_smul]))

theorem completedAlong_toL1 (hT : Dominated T C) (h : μ ≤ ρ) (hf : Integrable f ρ) :
    hT.completedAlong h (hf.toL1 f) = hT.completedToL1 ((hf.mono_measure h).toL1 f) := by
  rw [completedAlong, ContinuousLinearMap.comp_apply, L1.toL1OfMeasureLE_toL1]

theorem completedAlong_indicatorConstLp (hT : Dominated T C) (h : μ ≤ ρ)
    (s : ρ.FiniteEvent) (x : E) :
    hT.completedAlong h (indicatorConstLp 1 s.measurableSet s.measure_ne_top x) =
      (T (s.ofLE h) x : Completion F) := by
  rw [completedAlong, ContinuousLinearMap.comp_apply, L1.toL1OfMeasureLE_indicatorConstLp]
  exact hT.completedToL1_indicatorConstLp (s.ofLE h) x

theorem completedAlong_eq_of_agree (hT : Dominated T C) (hU : Dominated U D)
    (hμ : μ ≤ ρ) (hν : ν ≤ ρ)
    (he : ∀ s : ρ.FiniteEvent, T (s.ofLE hμ) = U (s.ofLE hν)) :
    hT.completedAlong hμ = hU.completedAlong hν := by
  ext1 u
  induction u using Lp.induction (hp_ne_top := ENNReal.one_ne_top) with
  | @indicatorConst x s hs hρs =>
    let A : ρ.FiniteEvent := .ofSet s hs hρs.ne
    exact (hT.completedAlong_indicatorConstLp hμ A x).trans
      ((congrArg (fun L : E →L[ℝ] F ↦ (L x : Completion F)) (he A)).trans
        (hU.completedAlong_indicatorConstLp hν A x).symm)
  | add _ _ _ hf hg => rw [_root_.map_add, _root_.map_add, hf, hg]
  | isClosed =>
    exact isClosed_eq (hT.completedAlong hμ).continuous (hU.completedAlong hν).continuous

/-- For functions integrable with respect to both measures, equality of the actions on common
finite events suffices to transfer the integral, with no comparison between the measures. -/
theorem HasIntegral.congr_measure (hf : hT.HasIntegral f v) (hU : Dominated U D)
    (hν : Integrable f ν) (he : ∀ s : (μ + ν).FiniteEvent,
      T (s.ofLE (Measure.le_add_right le_rfl)) = U (s.ofLE (Measure.le_add_left le_rfl))) :
    hU.HasIntegral f v := by
  have hμ' : μ ≤ μ + ν := Measure.le_add_right le_rfl
  have hν' : ν ≤ μ + ν := Measure.le_add_left le_rfl
  have hi := hf.integrable.add_measure hν
  refine ⟨hν, ?_⟩
  rw [← hU.completedAlong_toL1 hν' hi, ← hT.completedAlong_eq_of_agree hU hμ' hν' he,
    hT.completedAlong_toL1, hf.completedToL1_eq]

theorem setToFun_congr_measure (hT : Dominated T C) (hU : Dominated U D)
    (hf : hT.IntegralExists f) (hg : hU.IntegralExists f) (he : ∀ s : (μ + ν).FiniteEvent,
      T (s.ofLE (Measure.le_add_right le_rfl)) = U (s.ofLE (Measure.le_add_left le_rfl))) :
    hT.setToFun f hf = hU.setToFun f hg :=
  ((hT.hasIntegral_setToFun hf).congr_measure hU hg.integrable he).unique
    (hU.hasIntegral_setToFun hg)

theorem completedToL1_add_measure (hT : Dominated T C) (hU : Dominated U D) :
    (hT.add_measure hU).completedToL1 =
      hT.completedAlong (show μ ≤ μ + ν from Measure.le_add_right le_rfl) +
      hU.completedAlong (show ν ≤ μ + ν from Measure.le_add_left le_rfl) := by
  apply (hT.add_measure hU).completed.toL1_unique
  intro s x
  rw [_root_.add_apply, completedAlong_indicatorConstLp, completedAlong_indicatorConstLp]
  exact (Completion.coe_add _ _).symm

theorem HasIntegral.add_measure (hf : hT.HasIntegral f v) (hg : hU.HasIntegral f w) :
    (hT.add_measure hU).HasIntegral f (v + w) := by
  refine ⟨hf.integrable.add_measure hg.integrable, ?_⟩
  rw [completedToL1_add_measure hT hU, _root_.add_apply, completedAlong_toL1, completedAlong_toL1,
    hf.completedToL1_eq, hg.completedToL1_eq, Completion.coe_add]

theorem setToFun_add_measure (hT : Dominated T C) (hU : Dominated U D)
    (hf : hT.IntegralExists f) (hg : hU.IntegralExists f) :
    (hT.add_measure hU).setToFun f (hf.choose_spec.add_measure hg.choose_spec).integralExists =
      hT.setToFun f hf + hU.setToFun f hg :=
  (setToFun_eq_iff _ _).mpr ((hT.hasIntegral_setToFun hf).add_measure (hU.hasIntegral_setToFun hg))

theorem completedToL1_sub_measure (hT : Dominated T C) (hU : Dominated U D) :
    (hT.sub_measure hU).completedToL1 =
      hT.completedAlong (show μ ≤ μ + ν from Measure.le_add_right le_rfl) -
      hU.completedAlong (show ν ≤ μ + ν from Measure.le_add_left le_rfl) := by
  apply (hT.sub_measure hU).completed.toL1_unique
  intro s x
  rw [_root_.sub_apply, completedAlong_indicatorConstLp, completedAlong_indicatorConstLp]
  exact (Completion.coe_sub _ _).symm

theorem HasIntegral.sub_measure (hf : hT.HasIntegral f v) (hg : hU.HasIntegral f w) :
    (hT.sub_measure hU).HasIntegral f (v - w) := by
  refine ⟨hf.integrable.add_measure hg.integrable, ?_⟩
  rw [completedToL1_sub_measure hT hU, _root_.sub_apply, completedAlong_toL1, completedAlong_toL1,
    hf.completedToL1_eq, hg.completedToL1_eq, Completion.coe_sub]

theorem setToFun_sub_measure (hT : Dominated T C) (hU : Dominated U D)
    (hf : hT.IntegralExists f) (hg : hU.IntegralExists f) :
    (hT.sub_measure hU).setToFun f (hf.choose_spec.sub_measure hg.choose_spec).integralExists =
      hT.setToFun f hf - hU.setToFun f hg :=
  (setToFun_eq_iff _ _).mpr ((hT.hasIntegral_setToFun hf).sub_measure (hU.hasIntegral_setToFun hg))

section Finset

variable {s : Finset ι} {M : ι → Measure α} {V : ∀ i, (M i).FiniteEvent → E →L[ℝ] F}
  {b : ι → ℝ}

theorem completedToL1_finsetSum_measure (hs : s.Nonempty) (hV : ∀ i, Dominated (V i) (b i)) :
    (finsetSum_measure hs hV).completedToL1 =
      ∑ i ∈ s.attach, (hV i.val).completedAlong
        (show M i.val ≤ ∑ j ∈ s, M j from Finset.single_le_sum (fun _ _ ↦ bot_le) i.property) := by
  apply (finsetSum_measure hs hV).completed.toL1_unique
  intro A x
  rw [_root_.sum_apply, ContinuousLinearMap.comp_apply, _root_.sum_apply, _root_.map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (hV i.val).completedAlong_indicatorConstLp _ A x

/-- Finite sums of actions use only the values indexed by the chosen finite set. -/
theorem HasIntegral.finsetSum_measure (hs : s.Nonempty) {hV : ∀ i, Dominated (V i) (b i)}
    {z : s → F} (h : ∀ i : s, (hV i.val).HasIntegral f (z i)) :
    (Dominated.finsetSum_measure hs hV).HasIntegral f (∑ i ∈ s.attach, z i) := by
  refine ⟨integrable_finsetSum_measure.mpr fun i hi ↦ (h ⟨i, hi⟩).integrable, ?_⟩
  rw [completedToL1_finsetSum_measure hs hV, _root_.sum_apply]
  change _ = (Completion.toComplL : F →L[ℝ] Completion F) (∑ i ∈ s.attach, z i)
  rw [_root_.map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [completedAlong_toL1]
  exact (h i).completedToL1_eq

theorem setToFun_finsetSum_measure (hs : s.Nonempty) (hV : ∀ i, Dominated (V i) (b i))
    (hf : ∀ i ∈ s, (hV i).IntegralExists f) :
    (finsetSum_measure hs hV).setToFun f
        (HasIntegral.finsetSum_measure hs (hV := hV)
          (z := fun i ↦ (hV i.val).setToFun f (hf i.val i.property))
          (fun i ↦ (hV i.val).hasIntegral_setToFun (hf i.val i.property))).integralExists =
      ∑ i ∈ s.attach, (hV i.val).setToFun f (hf i.val i.property) :=
  (setToFun_eq_iff _ _).mpr (HasIntegral.finsetSum_measure hs (hV := hV)
    (z := fun i ↦ (hV i.val).setToFun f (hf i.val i.property))
    (fun i ↦ (hV i.val).hasIntegral_setToFun (hf i.val i.property)))

end Finset

theorem HasIntegral.of_measure_le (hf : hT.HasIntegral f v) (hU : Dominated U D)
    (h : ν ≤ μ) (he : ∀ s : μ.FiniteEvent, T s = U (s.ofLE h)) : hU.HasIntegral f v :=
  hf.of_measure_le_smul hU ENNReal.one_ne_top (by rwa [one_smul]) he

theorem HasIntegral.smul_measure (hf : hT.HasIntegral f v)
    {V : (c • μ).FiniteEvent → E →L[ℝ] F} (hV : Dominated V D) (hc : c ≠ ∞)
    (he : ∀ s : μ.FiniteEvent, T s = V (s.smulMeasure hc)) : hV.HasIntegral f v :=
  hf.of_measure_le_smul hV hc le_rfl he

/-- All finite events for an infinite scalar multiple are null, so every integrable function
has integral zero against an action controlled by that measure. -/
theorem hasIntegral_top_smul_measure {V : ((∞ : ℝ≥0∞) • μ).FiniteEvent → E →L[ℝ] F}
    (hV : Dominated V D) (hf : Integrable f ((∞ : ℝ≥0∞) • μ)) : hV.HasIntegral f 0 := by
  have hL : hV.completedToL1 = 0 := by
    apply hV.completed.toL1_unique
    intro s x
    have h : ((∞ : ℝ≥0∞) • μ) s = 0 := by
      have hfin := s.measure_ne_top
      rw [Measure.smul_apply, smul_eq_mul] at hfin ⊢
      by_cases hzero : μ s = 0
      · rw [hzero, mul_zero]
      · exact (hfin (ENNReal.top_mul hzero)).elim
    rw [hV.eq_zero_of_measure_zero h]
    simp
  refine ⟨hf, ?_⟩
  rw [hL, Completion.coe_zero]
  rfl

end Measure.FiniteEvent.Dominated

end MeasureTheory
