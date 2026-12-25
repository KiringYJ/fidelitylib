/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.HasIntegral

/-!
# Target-valued integrals along paths

The domain is tested on the pulled-back one-form. A prescribed velocity can be substituted
when it is a derivative almost everywhere on the parameter interval.
-/

@[expose] public section

open MeasureTheory Set

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {a b : E}
  {ω : E → E →L[𝕜] F} {γ : Path a b} {v w : F}

/-- The pullback of `ω` along `γ` has integral `v` in the original target. -/
def HasCurveIntegral (ω : E → E →L[𝕜] F) (γ : Path a b) (v : F) : Prop :=
  letI : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  HasIntervalIntegral (curveIntegralFun ω γ) v volume 0 1

/-- Existence of a target-valued integral of the pulled-back one-form. -/
def CurveIntegralExists (ω : E → E →L[𝕜] F) (γ : Path a b) : Prop :=
  ∃ v, HasCurveIntegral ω γ v

theorem hasCurveIntegral_iff [NormedSpace ℝ F] :
    HasCurveIntegral ω γ v ↔ HasBochnerIntegral (curveIntegralFun ω γ) v
      (volume.restrict (Ioc 0 1)) := by
  simp +instances only [HasCurveIntegral, NormedSpace.restrictScalars_eq,
    hasIntervalIntegral_iff_of_le zero_le_one]

theorem HasCurveIntegral.unique (h : HasCurveIntegral ω γ v) (h' : HasCurveIntegral ω γ w) :
    v = w := by
  let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  exact (hasCurveIntegral_iff.mp h).unique (hasCurveIntegral_iff.mp h')

theorem HasCurveIntegral.curveIntegrable (h : HasCurveIntegral ω γ v) : CurveIntegrable ω γ := by
  let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  exact HasIntervalIntegral.intervalIntegrable h

theorem HasCurveIntegral.refl (ω : E → E →L[𝕜] F) (a : E) :
    HasCurveIntegral ω (.refl a) 0 := by
  let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  rw [hasCurveIntegral_iff, curveIntegralFun_refl]
  exact HasBochnerIntegral.zero

theorem hasCurveIntegral_iff_of_hasDerivWithinAt [NormedSpace ℝ E] [NormedSpace ℝ F]
    {u : ℝ → E} (hu : ∀ᵐ t ∂volume.restrict (Ioc 0 1),
      HasDerivWithinAt γ.extend (u t) (Icc 0 1) t) :
    HasCurveIntegral ω γ v ↔ HasBochnerIntegral (fun t ↦ ω (γ.extend t) (u t)) v
      (volume.restrict (Ioc 0 1)) := by
  rw [hasCurveIntegral_iff]
  have he : curveIntegralFun ω γ =ᵐ[volume.restrict (Ioc 0 1)] fun t ↦ ω (γ.extend t) (u t) := by
    filter_upwards [hu, ae_restrict_mem measurableSet_Ioc] with t ht hmem
    rw [curveIntegralFun_def, ht.derivWithin
      (uniqueDiffOn_Icc zero_lt_one t (Ioc_subset_Icc_self hmem))]
  exact ⟨fun h ↦ h.congr he, fun h ↦ h.congr he.symm⟩

theorem CurveIntegrable.hasCurveIntegral [CompleteSpace F] (h : CurveIntegrable ω γ) :
    HasCurveIntegral ω γ (curveIntegral ω γ) := by
  let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  rw [curveIntegral_def]
  exact IntervalIntegrable.hasIntervalIntegral h

theorem HasCurveIntegral.curveIntegral_eq [CompleteSpace F] (h : HasCurveIntegral ω γ v) :
    curveIntegral ω γ = v :=
  h.curveIntegrable.hasCurveIntegral.unique h

theorem curveIntegralExists_iff_curveIntegrable [CompleteSpace F] :
    CurveIntegralExists ω γ ↔ CurveIntegrable ω γ :=
  ⟨fun ⟨_, h⟩ ↦ h.curveIntegrable, fun h ↦ ⟨_, h.hasCurveIntegral⟩⟩
