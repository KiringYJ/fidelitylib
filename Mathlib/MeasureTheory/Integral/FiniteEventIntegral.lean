/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.MeasureTheory.Integral.FiniteEventL1

/-!
# Target-valued integration against a finite-event action

A dominated additive action `T` on finite events extends continuously to integrable functions
with values in the completion of the output space. The relation
`MeasureTheory.Measure.FiniteEvent.Dominated.HasIntegral` asks whether the extended value is
the image of a specified vector. The projection `setToFun` takes a proof that such a vector
exists. Integrable simple functions have values in the original space by a finite sum.
-/

@[expose] public section

noncomputable section

open UniformSpace

namespace MeasureTheory.Measure.FiniteEvent.Dominated

variable {α E F : Type*} {m : SigmaAlgebra α} {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {T : μ.FiniteEvent → E →L[ℝ] F} {C : ℝ} {f g : α → E} {v w : F}

/-- Embedding the output in the completion preserves the domination constant. -/
theorem completed (hT : Dominated T C) :
    Dominated (fun s ↦ (Completion.toComplL : F →L[ℝ] Completion F).comp (T s)) C := by
  constructor
  · intro s t h
    ext x
    simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, hT.additive s t h, map_add]
  · intro s
    refine le_trans (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (T s)) ?_) (hT.norm_le s)
    intro x
    change ‖(T s x : Completion F)‖ ≤ ‖T s‖ * ‖x‖
    rw [Completion.norm_coe]
    exact (T s).le_opNorm _

/-- The unique continuous extension of the action to L¹ with output in the completion. -/
def completedToL1 (hT : Dominated T C) : (α →₁[μ] E) →L[ℝ] Completion F :=
  hT.completed.toL1

theorem completedToL1_indicatorConstLp (hT : Dominated T C) (A : μ.FiniteEvent) (x : E) :
    hT.completedToL1 (indicatorConstLp 1 A.measurableSet A.measure_ne_top x) =
      (T A x : Completion F) :=
  hT.completed.toL1_indicatorConstLp A x

theorem completedToL1_eq [CompleteSpace F] (hT : Dominated T C) (u : α →₁[μ] E) :
    hT.completedToL1 u = (hT.toL1 u : Completion F) := by
  have he : hT.completedToL1 = (Completion.toComplL : F →L[ℝ] Completion F).comp hT.toL1 := by
    apply hT.completed.toL1_unique
    intro A x
    rw [ContinuousLinearMap.comp_apply, hT.toL1_indicatorConstLp]
    rfl
  rw [he]
  rfl

/-- The integral of an integrable function under the action `T` is the vector `v`. -/
structure HasIntegral (hT : Dominated T C) (f : α → E) (v : F) : Prop where
  /-- The function represents an L¹ class for the measure controlling the action. -/
  integrable : Integrable f μ
  /-- The vector maps to the value of the extended action. -/
  completedToL1_eq : hT.completedToL1 (integrable.toL1 f) = (v : Completion F)

/-- Existence of the integral in the given output space. -/
def IntegralExists (hT : Dominated T C) (f : α → E) : Prop :=
  ∃ v, hT.HasIntegral f v

/-- The unique target value, given evidence that the completed integral belongs to the target. -/
def setToFun (hT : Dominated T C) (f : α → E) (h : hT.IntegralExists f) : F :=
  h.choose

namespace HasIntegral

variable {hT : Dominated T C}

theorem unique (h : hT.HasIntegral f v) (h' : hT.HasIntegral f w) : v = w :=
  Completion.coe_injective F (h.completedToL1_eq.symm.trans h'.completedToL1_eq)

theorem integralExists (h : hT.HasIntegral f v) : hT.IntegralExists f := ⟨v, h⟩

theorem congr (h : hT.HasIntegral f v) (hfg : f =ᵐ[μ] g) : hT.HasIntegral g v := by
  refine ⟨h.integrable.congr hfg, ?_⟩
  rw [← (Integrable.toL1_eq_toL1_iff f g h.integrable _).mpr hfg, h.completedToL1_eq]

theorem zero (hT : Dominated T C) : hT.HasIntegral (0 : α → E) 0 :=
  ⟨integrable_zero _ _ _, by rw [Integrable.toL1_zero, map_zero, Completion.coe_zero]⟩

theorem add (h : hT.HasIntegral f v) (h' : hT.HasIntegral g w) :
    hT.HasIntegral (f + g) (v + w) := by
  refine ⟨h.integrable.add h'.integrable, ?_⟩
  rw [Integrable.toL1_add _ _ h.integrable h'.integrable, map_add, h.completedToL1_eq,
    h'.completedToL1_eq, Completion.coe_add]

theorem neg (h : hT.HasIntegral f v) : hT.HasIntegral (-f) (-v) := by
  refine ⟨h.integrable.neg, ?_⟩
  rw [Integrable.toL1_neg _ h.integrable, map_neg, h.completedToL1_eq, Completion.coe_neg]

theorem sub (h : hT.HasIntegral f v) (h' : hT.HasIntegral g w) :
    hT.HasIntegral (f - g) (v - w) := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem smul (h : hT.HasIntegral f v) (c : ℝ) : hT.HasIntegral (c • f) (c • v) := by
  refine ⟨h.integrable.smul c, ?_⟩
  rw [Integrable.toL1_smul' _ h.integrable, map_smul, h.completedToL1_eq, Completion.coe_smul]

theorem norm_le (h : hT.HasIntegral f v) (hC : 0 ≤ C) :
    ‖v‖ ≤ C * ‖h.integrable.toL1 f‖ := by
  rw [← Completion.norm_coe v, ← h.completedToL1_eq]
  exact ContinuousLinearMap.le_of_opNorm_le _ (hT.completed.norm_toL1_le hC) _

end HasIntegral

theorem IntegralExists.integrable {hT : Dominated T C} (h : hT.IntegralExists f) :
    Integrable f μ :=
  h.choose_spec.integrable

theorem integralExists_iff (hT : Dominated T C) (hf : Integrable f μ) :
    hT.IntegralExists f ↔
      hT.completedToL1 (hf.toL1 f) ∈ Set.range ((↑) : F → Completion F) :=
  ⟨fun ⟨v, h⟩ ↦ ⟨v, h.completedToL1_eq.symm⟩, fun ⟨v, h⟩ ↦ ⟨v, hf, h.symm⟩⟩

theorem hasIntegral_setToFun (hT : Dominated T C) (h : hT.IntegralExists f) :
    hT.HasIntegral f (hT.setToFun f h) :=
  h.choose_spec

theorem setToFun_eq_iff (hT : Dominated T C) (h : hT.IntegralExists f) :
    hT.setToFun f h = v ↔ hT.HasIntegral f v :=
  ⟨fun he ↦ he ▸ hT.hasIntegral_setToFun h, (hT.hasIntegral_setToFun h).unique⟩

theorem hasIntegral_of_integrable [CompleteSpace F] (hT : Dominated T C) (hf : Integrable f μ) :
    hT.HasIntegral f (hT.toL1 (hf.toL1 f)) :=
  ⟨hf, hT.completedToL1_eq _⟩

theorem integralExists_iff_integrable [CompleteSpace F] (hT : Dominated T C) :
    hT.IntegralExists f ↔ Integrable f μ :=
  ⟨IntegralExists.integrable, fun hf ↦ (hT.hasIntegral_of_integrable hf).integralExists⟩

theorem setToFun_eq_toL1 [CompleteSpace F] (hT : Dominated T C) (h : hT.IntegralExists f) :
    hT.setToFun f h = hT.toL1 (h.integrable.toL1 f) :=
  (hT.setToFun_eq_iff h).mpr (hT.hasIntegral_of_integrable h.integrable)

/-- Finite-event indicators always admit an integral in the original target. -/
theorem hasIntegral_indicator (hT : Dominated T C) (A : μ.FiniteEvent) (x : E) :
    hT.HasIntegral ((A : Set α).indicator fun _ ↦ x) (T A x) := by
  let u := indicatorConstLp 1 A.measurableSet A.measure_ne_top x
  have hu : hT.HasIntegral u (T A x) := by
    refine ⟨L1.integrable_coeFn _, ?_⟩
    rw [Integrable.toL1_coeFn]
    exact hT.completedToL1_indicatorConstLp A x
  exact hu.congr indicatorConstLp_coeFn

/-- The extension takes the same value as the finite sum over nonzero fibers. -/
theorem hasIntegral_simple (hT : Dominated T C) (s : SimpleFunc α E) (hs : Integrable s μ) :
    hT.HasIntegral s (applySimple T s hs) := by
  refine ⟨hs, ?_⟩
  rw [← L1.SimpleFunc.toLp_one_eq_toL1, completedToL1, toL1_simpleFunc, toL1Simple_apply]
  refine (hT.completed.applySimple_congr (L1.SimpleFunc.integrable _)
    (Lp.simpleFunc.toSimpleFunc_toLp _ _)).trans ?_
  exact (_root_.map_sum (Completion.toComplL : F →L[ℝ] Completion F)
    (fun x : {x : E // x ≠ 0} ↦ T (s.finiteFiber hs x.val x.property) x.val)
    s.nonzeroRange).symm

theorem setToFun_indicator (hT : Dominated T C) (A : μ.FiniteEvent) (x : E)
    (h : hT.IntegralExists ((A : Set α).indicator fun _ ↦ x)) :
    hT.setToFun _ h = T A x :=
  (hT.setToFun_eq_iff h).mpr (hT.hasIntegral_indicator A x)

theorem setToFun_simple (hT : Dominated T C) (s : SimpleFunc α E) (h : hT.IntegralExists s) :
    hT.setToFun s h = applySimple T s h.integrable :=
  (hT.setToFun_eq_iff h).mpr (hT.hasIntegral_simple s h.integrable)

end MeasureTheory.Measure.FiniteEvent.Dominated
