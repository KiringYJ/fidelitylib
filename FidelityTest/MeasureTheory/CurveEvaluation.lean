/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-! Curve integrals and Cauchy's theorem in a target without a completeness assumption. -/

open MeasureTheory Metric Set
open scoped Topology unitInterval

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {a b : E} {ω : E → E →L[ℝ] F}
  {γ : Path a b} {v : F}

example : (∫ᶜ x in .refl a, ω x) = 0 := curveIntegral_refl ω a
example (h : HasCurveIntegral ω γ v) : (∫ᶜ x in γ, ω x) = v := h.curveIntegral_eq
example (h : HasCurveIntegral ω γ v) : HasCurveIntegral ω γ.symm (-v) := h.symm
example [CompleteSpace F] (h : CurveIntegrable ω γ) :
    HasCurveIntegral ω γ (∫ᶜ x in γ, ω x) := h.hasCurveIntegral

/--
error: expected a proof of CurveIntegralExists for this one-form and path
-/
#guard_msgs (substring := true) in
noncomputable example (_ : CurveIntegrable ω γ) : F := ∫ᶜ x in γ, ω x

example {f : ℂ → F} {c w : ℂ} {R : ℝ} (h : DiffContOnCl ℂ f (ball c R)) (hw : w ∈ ball c R) :
    HasCircleIntegralOn (cauchyIntegralKernel f c R ⟨w, hw⟩)
      ((2 * Real.pi * Complex.I : ℂ) • f w) c R :=
  h.circleIntegral_sub_inv_smul hw

example {f f' : ℝ → E} (hc : Continuous f) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hi : IntervalIntegrable f' volume 1 0) :
    HasIntervalIntegral f' (f 0 - f 1) volume 1 0 :=
  hasIntervalIntegral_of_hasDerivAt_off_countable f f' Set.countable_empty hc.continuousOn
    (fun x _ ↦ hd x) hi

example [CompleteSpace F] {u : ℝ → E} (hu : γ.HasVelocity u)
    (hi : IntervalIntegrable (curveIntegralFun ω γ u) volume 0 1) :
    HasCurveIntegral ω γ (∫ᶜ x in γ, ω x) :=
  ((curveIntegrable_iff_of_hasVelocity hu).mpr hi).hasCurveIntegral

-- A representative is only constrained almost everywhere.
example {u w : ℝ → E} (hu : γ.HasVelocity u) (hw : γ.HasVelocity w)
    (hi : HasIntervalIntegral (curveIntegralFun ω γ u) v volume 0 1) :
    HasIntervalIntegral (curveIntegralFun ω γ w) v volume 0 1 :=
  (hasCurveIntegral_iff_hasIntervalIntegral hw).mp
    ((hasCurveIntegral_iff_hasIntervalIntegral hu).mpr hi)

example {c : E} {δ : Path b c} {u w : ℝ → E} (hu : γ.HasVelocity u) (hw : δ.HasVelocity w) :
    (γ.trans δ).HasVelocity (Path.transVectorField u w) :=
  hu.trans hw

example {u : ℝ → E} (hu : γ.HasVelocity u) :
    (∫ᶜ _ in γ, (0 : E →L[ℝ] F)) = 0 :=
  (HasCurveIntegral.zero hu).curveIntegral_eq

/-- error: expected a proof of CurveIntegralExists for this one-form and path -/
#guard_msgs (substring := true) in
noncomputable example [CompleteSpace F]
    (_ : IntervalIntegrable (curveIntegralFun ω γ (derivWithin γ.extend I)) volume 0 1) :
    F := ∫ᶜ x in γ, ω x

/-! The path `t ↦ (x ↦ |t - x|)` is continuous in the uniform norm. At each interior
parameter, evaluation at the corresponding coordinate recovers the cusp of `abs`. -/

noncomputable section

private def movingCusp : C(I, C(I, ℝ)) :=
  ContinuousMap.curry ⟨fun p : I × I ↦ |(p.1 : ℝ) - p.2|, by fun_prop⟩

private def cuspPath : Path (movingCusp 0) (movingCusp 1) :=
  ⟨movingCusp, rfl, rfl⟩

private theorem cuspPath_not_differentiable {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ¬ DifferentiableWithinAt ℝ cuspPath.extend I t := by
  intro hd
  have h := hd.differentiableAt (Icc_mem_nhds ht.1 ht.2)
  let L : C(I, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ ⟨t, Ioo_subset_Icc_self ht⟩
  have he : DifferentiableAt ℝ (fun s ↦ |s - t|) t := by
    refine (L.differentiableAt.comp t h).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    rw [Function.comp_apply, Path.extend_apply _ hs]
    rfl
  have hz : DifferentiableAt ℝ (fun x : ℝ ↦ |x - t|) (0 + t) := by simpa using he
  have h' := hz.comp (0 : ℝ) (show DifferentiableAt ℝ (fun x : ℝ ↦ x + t) 0 by fun_prop)
  exact not_differentiableAt_abs_zero (by simpa [Function.comp_def] using! h')

private theorem no_cusp_integral {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (η : C(I, ℝ) → C(I, ℝ) →L[ℝ] W) : ¬ CurveIntegralExists η cuspPath := by
  intro h
  have hd := h.ae_differentiableWithinAt
  rw [← restrict_Ioo_eq_restrict_Ioc] at hd
  have : (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot :=
    ae_neBot.mpr (by simp)
  obtain ⟨t, ht, hdt⟩ := ((ae_restrict_mem measurableSet_Ioo).and hd).exists
  exact cuspPath_not_differentiable ht hdt

-- The primitive derivative projection is zero almost everywhere on this path. Its
-- integral exists but cannot serve as a curve integral of the identity one-form.
example :
    HasIntervalIntegral (derivWithin cuspPath.extend I) 0 volume 0 1 ∧
      ¬ CurveIntegralExists (fun _ ↦ ContinuousLinearMap.id ℝ C(I, ℝ)) cuspPath := by
  refine ⟨?_, no_cusp_integral _⟩
  rw [hasIntervalIntegral_iff_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
  refine HasBochnerIntegral.zero.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (derivWithin_zero_of_not_differentiableWithinAt (cuspPath_not_differentiable ht)).symm

-- Annihilating the integrand cannot supply a missing velocity.
example : ¬ CurveIntegralExists (0 : C(I, ℝ) → C(I, ℝ) →L[ℝ] ℝ) cuspPath :=
  no_cusp_integral _

end
