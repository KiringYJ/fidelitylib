/-
Copyright (c) 2021 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.MeasureTheory.Integral.FiniteEventL1

/-! # Conditional expectation in L1

This file contains two more steps of the construction of the conditional expectation, which is
completed in `Mathlib/MeasureTheory/Function/ConditionalExpectation/Basic.lean`. See that file for a
description of the full process.

The conditional expectation of an `L²` function is defined in
`MeasureTheory.Function.ConditionalExpectation.CondexpL2`. In this file, we perform two steps.
* Show that the conditional expectation of the indicator of a measurable set with finite measure
  is integrable and define, for each such set, a continuous linear map `condExpInd` from `E` to
  `α →₁[μ] E`, which sends `x ∈ E` to the conditional expectation of the indicator of the set with
  value `x`.
* Extend these maps to `condExpL1CLM : (α →₁[μ] E) →L[ℝ] (α →₁[μ] E)` using
  `Measure.FiniteEvent.Dominated.toL1`. This construction takes exactly the finite events
  on which `condExpInd` is defined.

## Main definitions

* `condExpInd`: conditional expectation of the indicator of a measurable set of finite measure, as
  a continuous linear map from the values to `L1`.
* `condExpL1CLM`: conditional expectation as a continuous linear map from `L1` to itself.

-/

@[expose] public section


noncomputable section

open TopologicalSpace MeasureTheory.Lp Filter ContinuousLinearMap

open scoped NNReal ENNReal Topology MeasureTheory

namespace MeasureTheory

variable {α F F' G G' 𝕜 : Type*} [RCLike 𝕜]
  -- 𝕜 for ℝ or ℂ
  -- F for a Lp submodule
  [NormedAddCommGroup F]
  [NormedSpace 𝕜 F]
  -- F' for integrals on a Lp submodule
  [NormedAddCommGroup F']
  [NormedSpace 𝕜 F'] [NormedSpace ℝ F']
  -- G for a Lp add_subgroup
  [NormedAddCommGroup G]
  -- G' for integrals on a Lp add_subgroup
  [NormedAddCommGroup G']
  [NormedSpace ℝ G']

section CondexpInd

/-! ## Conditional expectation of an indicator as a continuous linear map.

For a finite event `A : μ.FiniteEvent`, the map `condExpInd G hm A : G →L[ℝ] α →₁[μ] G`
takes `x : G` to the conditional expectation of the indicator of `A` with value `x`, as an
element of `α →₁[μ] G`.
-/


variable {m m0 : SigmaAlgebra α} {μ : Measure α} {s t : Set α} [NormedSpace ℝ G]

section CondexpIndL1Fin


/-- Conditional expectation of the indicator of a measurable set with finite measure,
as a function in L1. -/
def condExpIndL1Fin (hm : m ≤ m0) [SigmaFinite (μ.trim hm)] (hs : MeasurableSet s) (hμs : μ s ≠ ∞)
    (x : G) : α →₁[μ] G :=
  (integrable_condExpIndSMul hm hs hμs x).toL1 _

theorem condExpIndL1Fin_ae_eq_condExpIndSMul (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (x : G) :
    condExpIndL1Fin hm hs hμs x =ᵐ[μ] condExpIndSMul hm hs hμs x :=
  (integrable_condExpIndSMul hm hs hμs x).coeFn_toL1

variable {hm : m ≤ m0} [SigmaFinite (μ.trim hm)]

-- Porting note: this lemma fills the hole in `refine' (MemLp.coeFn_toLp _) ...`
-- which is not automatically filled in Lean 4
private theorem q {hs : MeasurableSet s} {hμs : μ s ≠ ∞} {x : G} :
    MemLp (condExpIndSMul hm hs hμs x) 1 μ := by
  rw [memLp_one_iff_integrable]; apply integrable_condExpIndSMul

theorem condExpIndL1Fin_add (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (x y : G) :
    condExpIndL1Fin hm hs hμs (x + y) =
    condExpIndL1Fin hm hs hμs x + condExpIndL1Fin hm hs hμs y := by
  ext1
  unfold condExpIndL1Fin Integrable.toL1
  grw [Lp.coeFn_add, MemLp.coeFn_toLp, MemLp.coeFn_toLp, MemLp.coeFn_toLp, condExpIndSMul_add,
    Lp.coeFn_add]

theorem condExpIndL1Fin_smul (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (c : ℝ) (x : G) :
    condExpIndL1Fin hm hs hμs (c • x) = c • condExpIndL1Fin hm hs hμs x := by
  ext1
  grw [Lp.coeFn_smul, condExpIndL1Fin_ae_eq_condExpIndSMul, condExpIndL1Fin_ae_eq_condExpIndSMul,
    condExpIndSMul_smul, Lp.coeFn_smul]

theorem condExpIndL1Fin_smul' [NormedSpace ℝ F] [SMulCommClass ℝ 𝕜 F] (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (c : 𝕜) (x : F) :
    condExpIndL1Fin hm hs hμs (c • x) = c • condExpIndL1Fin hm hs hμs x := by
  ext1
  grw [Lp.coeFn_smul, condExpIndL1Fin_ae_eq_condExpIndSMul, condExpIndL1Fin_ae_eq_condExpIndSMul,
    condExpIndSMul_smul, Lp.coeFn_smul]

theorem norm_condExpIndL1Fin_le (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (x : G) :
    ‖condExpIndL1Fin hm hs hμs x‖ ≤ μ.real s * ‖x‖ := by
  rw [L1.norm_eq_integral_norm, ← ENNReal.toReal_ofReal (norm_nonneg x), measureReal_def,
    ← ENNReal.toReal_mul,
    ← ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top hμs ENNReal.ofReal_ne_top),
    ofReal_integral_norm_eq_lintegral_enorm]
  swap; · rw [← memLp_one_iff_integrable]; exact Lp.memLp _
  have h_eq :
    ∫⁻ a, ‖condExpIndL1Fin hm hs hμs x a‖ₑ ∂μ = ∫⁻ a, ‖condExpIndSMul hm hs hμs x a‖ₑ ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [condExpIndL1Fin_ae_eq_condExpIndSMul hm hs hμs x] with z hz
    rw [hz]
  rw [h_eq, ofReal_norm]
  exact lintegral_nnnorm_condExpIndSMul_le hm hs hμs x

theorem condExpIndL1Fin_disjoint_union (hs : MeasurableSet s) (ht : MeasurableSet t) (hμs : μ s ≠ ∞)
    (hμt : μ t ≠ ∞) (hst : Disjoint s t) (x : G) :
    condExpIndL1Fin hm (hs.union ht) ((measure_union_le s t).trans_lt
      (lt_top_iff_ne_top.mpr (ENNReal.add_ne_top.mpr ⟨hμs, hμt⟩))).ne x =
    condExpIndL1Fin hm hs hμs x + condExpIndL1Fin hm ht hμt x := by
  ext1
  grw [Lp.coeFn_add, condExpIndL1Fin_ae_eq_condExpIndSMul, condExpIndL1Fin_ae_eq_condExpIndSMul,
    condExpIndL1Fin_ae_eq_condExpIndSMul]
  rw [condExpIndSMul]
  rw [indicatorConstLp_disjoint_union hs ht hμs hμt hst (1 : ℝ)]
  rw [map_add]
  push_cast
  rw [map_add]
  grw [Lp.coeFn_add]
  rfl

theorem continuous_condExpIndL1Fin (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    Continuous fun x : G => condExpIndL1Fin hm hs hμs x :=
  continuous_of_linear_of_bound (condExpIndL1Fin_add hs hμs) (condExpIndL1Fin_smul hs hμs)
    (norm_condExpIndL1Fin_le hs hμs)

end CondexpIndL1Fin

variable (G)

/-- Conditional expectation of the indicator of a measurable set of finite measure, as a
continuous linear map from `G` to L1: it sends `x` to the conditional expectation of the indicator
of the set with value `x`. -/
def condExpInd {m m0 : SigmaAlgebra α} (hm : m ≤ m0) {μ : Measure α} [SigmaFinite (μ.trim hm)]
    (A : μ.FiniteEvent) : G →L[ℝ] α →₁[μ] G where
  toFun := condExpIndL1Fin hm A.measurableSet A.measure_ne_top
  map_add' := condExpIndL1Fin_add A.measurableSet A.measure_ne_top
  map_smul' := condExpIndL1Fin_smul A.measurableSet A.measure_ne_top
  cont := continuous_condExpIndL1Fin A.measurableSet A.measure_ne_top

variable {G}

theorem condExpInd_ae_eq_condExpIndSMul (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    (A : μ.FiniteEvent) (x : G) :
    condExpInd G hm A x =ᵐ[μ] condExpIndSMul hm A.measurableSet A.measure_ne_top x :=
  condExpIndL1Fin_ae_eq_condExpIndSMul hm A.measurableSet A.measure_ne_top x

variable {hm : m ≤ m0} [SigmaFinite (μ.trim hm)]

theorem aestronglyMeasurable_condExpInd (A : μ.FiniteEvent) (x : G) :
    AEStronglyMeasurable[m] (condExpInd G hm A x) μ :=
  (aestronglyMeasurable_condExpIndSMul hm A.measurableSet A.measure_ne_top x).congr
    (condExpInd_ae_eq_condExpIndSMul hm A x).symm

theorem condExpInd_smul' [NormedSpace ℝ F] [SMulCommClass ℝ 𝕜 F] (A : μ.FiniteEvent)
    (c : 𝕜) (x : F) :
    condExpInd F hm A (c • x) = c • condExpInd F hm A x :=
  condExpIndL1Fin_smul' A.measurableSet A.measure_ne_top c x

theorem norm_condExpInd_apply_le (A : μ.FiniteEvent) (x : G) :
    ‖condExpInd G hm A x‖ ≤ μ.real A * ‖x‖ :=
  norm_condExpIndL1Fin_le A.measurableSet A.measure_ne_top x

theorem norm_condExpInd_le (A : μ.FiniteEvent) :
    ‖condExpInd G hm A‖ ≤ μ.real A :=
  ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg (norm_condExpInd_apply_le A)

theorem condExpInd_disjoint_union_apply (A B : μ.FiniteEvent)
    (h : Disjoint (A : Set α) (B : Set α)) (x : G) :
    condExpInd G hm (A ∪ B) x = condExpInd G hm A x + condExpInd G hm B x :=
  condExpIndL1Fin_disjoint_union A.measurableSet B.measurableSet A.measure_ne_top
    B.measure_ne_top h x

theorem condExpInd_disjoint_union (A B : μ.FiniteEvent)
    (h : Disjoint (A : Set α) (B : Set α)) :
    condExpInd G hm (A ∪ B) = condExpInd G hm A + condExpInd G hm B :=
  ContinuousLinearMap.ext (condExpInd_disjoint_union_apply A B h)

variable (G) in
/-- The conditional expectations of finite-event indicators are additive on disjoint events,
with operator norm bounded by the mass of the event. -/
theorem dominated_condExpInd (hm : m ≤ m0) (μ : Measure α) [SigmaFinite (μ.trim hm)] :
    Measure.FiniteEvent.Dominated (condExpInd G hm (μ := μ)) 1 where
  additive := condExpInd_disjoint_union
  norm_le A := by rw [one_mul]; exact norm_condExpInd_le A

@[simp]
theorem condExpInd_empty : condExpInd G hm (∅ : μ.FiniteEvent) = 0 :=
  (dominated_condExpInd G hm μ).additive.map_empty_eq_zero

theorem hasBochnerIntegral_condExpInd (hs : s ∈ m) (hμs : μ s ≠ ∞) (A : μ.FiniteEvent)
    (x : G') : HasBochnerIntegral (condExpInd G' hm A x)
      (μ.real ((A : Set α) ∩ s) • x) (μ.restrict s) :=
  (hasBochnerIntegral_condExpIndSMul (hm := hm) hs A.measurableSet hμs A.measure_ne_top x).congr
    (ae_restrict_of_ae (condExpInd_ae_eq_condExpIndSMul hm A x).symm)

theorem setIntegral_condExpInd (hs : s ∈ m) (hμs : μ s ≠ ∞) (A : μ.FiniteEvent)
    (x : G') : integral (μ.restrict s) (condExpInd G' hm A x)
      (hasBochnerIntegral_condExpInd (hm := hm) hs hμs A x).bochnerIntegralExists =
        μ.real ((A : Set α) ∩ s) • x :=
  (hasBochnerIntegral_condExpInd (hm := hm) hs hμs A x).integral_eq

theorem condExpInd_of_measurable (hs : s ∈ m) (hμs : μ s ≠ ∞) (c : G) :
    condExpInd G hm (.ofSet s (measurableSet_iff_mem.mpr (hm hs)) hμs) c =
      indicatorConstLp 1 (measurableSet_iff_mem.mpr (hm hs)) hμs c := by
  ext1
  grw [indicatorConstLp_coeFn,
    condExpInd_ae_eq_condExpIndSMul hm (.ofSet s (measurableSet_iff_mem.mpr (hm hs)) hμs),
    condExpIndSMul_ae_eq_smul]
  erw [condExpL2_indicator_of_measurable hm hs hμs (1 : ℝ)]
  filter_upwards [@indicatorConstLp_coeFn α _ _ 2 μ _ s (measurableSet_iff_mem.mpr (hm hs)) hμs
    (1 : ℝ)] with x hx
  rw [hx]
  by_cases hx_mem : x ∈ s <;> simp [hx_mem]

theorem condExpInd_nonneg {E} [NormedAddCommGroup E] [PartialOrder E] [NormedSpace ℝ E]
    [IsOrderedModule ℝ E] (A : μ.FiniteEvent) (x : E) (hx : 0 ≤ x) :
    0 ≤ condExpInd E hm A x := by
  rw [← coeFn_le]
  refine EventuallyLE.trans_eq ?_ (condExpInd_ae_eq_condExpIndSMul hm A x).symm
  exact (coeFn_zero E 1 μ).trans_le (condExpIndSMul_nonneg A.measurableSet A.measure_ne_top x hx)

end CondexpInd

section CondexpL1


variable {m m0 : SigmaAlgebra α} {μ : Measure α} {hm : m ≤ m0} [SigmaFinite (μ.trim hm)]
  {f g : α → F'} {s : Set α}

section CondExpL1CLM

variable (F')

/-- Conditional expectation of a function as a linear map from `α →₁[μ] F'` to itself. -/
def condExpL1CLM (hm : m ≤ m0) (μ : Measure α) [CompleteSpace ↑(Lp F' 1 μ)]
    [SigmaFinite (μ.trim hm)] :
    (α →₁[μ] F') →L[ℝ] α →₁[μ] F' :=
  (dominated_condExpInd F' hm μ).toL1

variable {F'}
variable [CompleteSpace F']

theorem norm_condExpL1CLM_le : ‖condExpL1CLM F' hm μ‖ ≤ 1 :=
  (dominated_condExpInd F' hm μ).norm_toL1_le zero_le_one

theorem condExpL1CLM_smul (c : 𝕜) (f : α →₁[μ] F') :
    condExpL1CLM F' hm μ (c • f) = c • condExpL1CLM F' hm μ f :=
  (dominated_condExpInd F' hm μ).toL1_smul (𝕜 := 𝕜)
    (fun c A x ↦ condExpInd_smul' (hm := hm) A c x) c f

theorem condExpL1CLM_indicatorConstLp (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (x : F') :
    (condExpL1CLM F' hm μ) (indicatorConstLp 1 hs hμs x) =
      condExpInd F' hm (.ofSet s hs hμs) x :=
  (dominated_condExpInd F' hm μ).toL1_indicatorConstLp (.ofSet s hs hμs) x

theorem condExpL1CLM_indicatorConst (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (x : F') :
    (condExpL1CLM F' hm μ) ↑(simpleFunc.indicatorConst 1 hs hμs x) =
      condExpInd F' hm (.ofSet s hs hμs) x := by
  rw [Lp.simpleFunc.coe_indicatorConst]
  exact condExpL1CLM_indicatorConstLp hs hμs x

private theorem integral_restrict_add_L1 (f g : α →₁[μ] F') (s : Set α) :
    integral (μ.restrict s) (⇑(f + g)) (L1.integrable_coeFn _).restrict.bochnerIntegralExists =
      integral (μ.restrict s) f (L1.integrable_coeFn f).restrict.bochnerIntegralExists +
        integral (μ.restrict s) g (L1.integrable_coeFn g).restrict.bochnerIntegralExists :=
  (((hasBochnerIntegral_integral (L1.integrable_coeFn f).restrict.bochnerIntegralExists).add
    (hasBochnerIntegral_integral (L1.integrable_coeFn g).restrict.bochnerIntegralExists)).congr
      (ae_restrict_of_ae (Lp.coeFn_add f g).symm)).integral_eq

/-- The defining integral identity on finite conditioning events. -/
theorem setIntegral_condExpL1CLM_of_measure_ne_top (f : α →₁[μ] F') (hs : s ∈ m)
    (hμs : μ s ≠ ∞) :
    integral (μ.restrict s) (condExpL1CLM F' hm μ f)
      (L1.integrable_coeFn _).restrict.bochnerIntegralExists =
        integral (μ.restrict s) f (L1.integrable_coeFn f).restrict.bochnerIntegralExists := by
  refine @Lp.induction _ _ _ _ _ _ _ ENNReal.one_ne_top
    (fun f : α →₁[μ] F' ↦ integral (μ.restrict s) (condExpL1CLM F' hm μ f)
      (L1.integrable_coeFn _).restrict.bochnerIntegralExists =
      integral (μ.restrict s) f (L1.integrable_coeFn f).restrict.bochnerIntegralExists) ?_ ?_
    (isClosed_eq ?_ ?_) f
  · intro x t ht hμt
    rw [Lp.simpleFunc.coe_indicatorConst, condExpL1CLM_indicatorConstLp]
    exact (setIntegral_condExpInd (hm := hm) hs hμs (.ofSet t ht hμt.ne) x).trans
      (setIntegral_indicatorConstLp (p := 1) s ht hμt.ne x).symm
  · intro f g hf_Lp hg_Lp _ hf hg
    rw [map_add, integral_restrict_add_L1, integral_restrict_add_L1, hf, hg]
  · exact (continuous_setIntegral s).comp (condExpL1CLM F' hm μ).continuous
  · exact continuous_setIntegral s

/-- The integral of the conditional expectation `condExpL1CLM` over an `m`-measurable set is equal
to the integral of `f` on that set. See also `MeasureTheory.IsCondExp.setIntegral_eq`, the defining
property of a conditional expectation. -/
theorem setIntegral_condExpL1CLM (f : α →₁[μ] F') (hs : s ∈ m) :
    integral (μ.restrict s) (condExpL1CLM F' hm μ f)
      (L1.integrable_coeFn _).restrict.bochnerIntegralExists =
        integral (μ.restrict s) f (L1.integrable_coeFn f).restrict.bochnerIntegralExists := by
  let S := spanningSets (μ.trim hm)
  have hS_meas : ∀ i, S i ∈ m := measurableSet_spanningSets (μ.trim hm)
  have hS_meas0 : ∀ i, MeasurableSet (S i) := fun i => hm (hS_meas i)
  have hs_eq : s = ⋃ i, S i ∩ s := by
    simp_rw [Set.inter_comm]
    rw [← Set.inter_iUnion, iUnion_spanningSets (μ.trim hm), Set.inter_univ]
  have hS_finite : ∀ i, μ (S i ∩ s) < ∞ := by
    refine fun i => (measure_mono Set.inter_subset_left).trans_lt ?_
    have hS_finite_trim := measure_spanningSets_lt_top (μ.trim hm) i
    rwa [trim_measurableSet_eq hm (hS_meas i)] at hS_finite_trim
  have h_mono : Monotone fun i => S i ∩ s := by
    intro i j hij x
    simp_rw [Set.mem_inter_iff]
    exact fun h => ⟨monotone_spanningSets (μ.trim hm) hij h.1, h.2⟩
  let I := fun i ↦ integral (μ.restrict (S i ∩ s)) f
    (L1.integrable_coeFn f).restrict.bochnerIntegralExists
  refine tendsto_nhds_unique (f := I) (l := atTop) ?_ ?_
  · refine tendsto_setIntegral_of_monotone (μ := μ) (f := ⇑(condExpL1CLM F' hm μ f))
      (fun i ↦ (hS_meas0 i).inter (hm hs)) h_mono ?_ (.of_forall fun i ↦ ?_)
    · rw [← hs_eq]
      exact hasBochnerIntegral_integral _
    · exact (integral_eq_iff_hasBochnerIntegral _).mp (setIntegral_condExpL1CLM_of_measure_ne_top
        (hm := hm) f (m.inter_mem (hS_meas i) hs) (hS_finite i).ne)
  · refine tendsto_setIntegral_of_monotone (μ := μ) (f := ⇑f)
      (fun i ↦ (hS_meas0 i).inter (hm hs)) h_mono ?_ (.of_forall fun i ↦ ?_)
    · rw [← hs_eq]
      exact hasBochnerIntegral_integral _
    · exact hasBochnerIntegral_integral _

theorem aestronglyMeasurable_condExpL1CLM (f : α →₁[μ] F') :
    AEStronglyMeasurable[m] (condExpL1CLM F' hm μ f) μ := by
  refine @Lp.induction _ _ _ _ _ _ _ ENNReal.one_ne_top
    (fun f : α →₁[μ] F' => AEStronglyMeasurable[m] (condExpL1CLM F' hm μ f) μ) ?_ ?_ ?_ f
  · intro c s hs hμs
    rw [condExpL1CLM_indicatorConst hs hμs.ne c]
    exact aestronglyMeasurable_condExpInd (.ofSet s hs hμs.ne) c
  · intro f g hf hg _ hfm hgm
    rw [(condExpL1CLM F' hm μ).map_add]
    exact (hfm.add hgm).congr (coeFn_add ..).symm
  · have : {f : Lp F' 1 μ | AEStronglyMeasurable[m] (condExpL1CLM F' hm μ f) μ} =
        condExpL1CLM F' hm μ ⁻¹' {f | AEStronglyMeasurable[m] f μ} := rfl
    rw [this]
    refine IsClosed.preimage (condExpL1CLM F' hm μ).continuous ?_
    exact isClosed_aestronglyMeasurable hm

theorem condExpL1CLM_lpMeas (f : lpMeas F' ℝ m 1 μ) :
    condExpL1CLM F' hm μ (f : α →₁[μ] F') = ↑f := by
  let g := lpMeasToLpTrimLie F' ℝ 1 μ hm f
  have hfg : f = (lpMeasToLpTrimLie F' ℝ 1 μ hm).symm g := by
    simp only [g, LinearIsometryEquiv.symm_apply_apply]
  rw [hfg]
  refine @Lp.induction α F' m _ 1 (μ.trim hm) _ ENNReal.coe_ne_top (fun g : α →₁[μ.trim hm] F' =>
    condExpL1CLM F' hm μ ((lpMeasToLpTrimLie F' ℝ 1 μ hm).symm g : α →₁[μ] F') =
    ↑((lpMeasToLpTrimLie F' ℝ 1 μ hm).symm g)) ?_ ?_ ?_ g
  · intro c s hs hμs
    rw [@Lp.simpleFunc.coe_indicatorConst _ _ m, lpMeasToLpTrimLie_symm_indicator hs hμs.ne c,
      condExpL1CLM_indicatorConstLp]
    exact condExpInd_of_measurable hs ((le_trim hm).trans_lt hμs).ne c
  · intro f g hf hg _ hf_eq hg_eq
    rw [LinearIsometryEquiv.map_add]
    push_cast
    rw [map_add, hf_eq, hg_eq]
  · refine isClosed_eq ?_ ?_
    · refine (condExpL1CLM F' hm μ).continuous.comp (continuous_induced_dom.comp ?_)
      exact LinearIsometryEquiv.continuous _
    · refine continuous_induced_dom.comp ?_
      exact LinearIsometryEquiv.continuous _

theorem condExpL1CLM_of_aestronglyMeasurable' (f : α →₁[μ] F') (hfm : AEStronglyMeasurable[m] f μ) :
    condExpL1CLM F' hm μ f = f :=
  condExpL1CLM_lpMeas (⟨f, hfm⟩ : lpMeas F' ℝ m 1 μ)

theorem condExpL1CLM_mono {E} [NormedAddCommGroup E] [PartialOrder E] [ClosedIciTopology E]
    [IsOrderedAddMonoid E] [NormedSpace ℝ E] [IsOrderedModule ℝ E] [CompleteSpace E]
    {f g : α →₁[μ] E} (hfg : f ≤ g) : condExpL1CLM E hm μ f ≤ condExpL1CLM E hm μ g :=
  (dominated_condExpInd E hm μ).toL1_mono (fun A x hx ↦ condExpInd_nonneg A x hx) hfg

end CondExpL1CLM

end CondexpL1

end MeasureTheory
