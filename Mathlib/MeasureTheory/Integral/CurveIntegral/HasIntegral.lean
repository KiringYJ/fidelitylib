/-
Copyright (c) 2025 Yury Kudryashov, 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov, Yi-Jing Tseng
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.HasIntegral

/-!
# Target-valued integrals along paths

A path must have a genuine velocity almost everywhere on the parameter interval.
`Path.HasVelocity` specifies such a velocity by the derivative relation. The derivative is
unique on this interval wherever it exists, so the integrability and the integral of the
pulled-back one-form are independent of the representative. The target may be incomplete.
-/

@[expose] public section

open MeasureTheory Set
open scoped unitInterval

namespace Path

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : E}
  {γ : Path a b} {u w : ℝ → E}

/-- A velocity of a path is a representative of its derivative almost everywhere along
the parameter interval. No value is prescribed at exceptional parameters. -/
def HasVelocity (γ : Path a b) (u : ℝ → E) : Prop :=
  ∀ᵐ t ∂volume.restrict (Ioc 0 1), HasDerivWithinAt γ.extend (u t) I t

theorem HasVelocity.ae_eq (hu : γ.HasVelocity u) (hw : γ.HasVelocity w) :
    u =ᵐ[volume.restrict (Ioc 0 1)] w := by
  filter_upwards [hu, hw, ae_restrict_mem measurableSet_Ioc] with t hut hwt ht
  have h := uniqueDiffOn_Icc zero_lt_one t (Ioc_subset_Icc_self ht)
  exact (hut.derivWithin h).symm.trans (hwt.derivWithin h)

theorem HasVelocity.congr (hu : γ.HasVelocity u) (h : u =ᵐ[volume.restrict (Ioc 0 1)] w) :
    γ.HasVelocity w := by
  filter_upwards [hu, h] with t ht he
  rwa [← he]

theorem HasVelocity.ae_differentiableWithinAt (hu : γ.HasVelocity u) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 1), DifferentiableWithinAt ℝ γ.extend I t :=
  Filter.Eventually.mono hu fun _ h ↦ h.differentiableWithinAt

theorem HasVelocity.derivWithin (hu : γ.HasVelocity u) :
    γ.HasVelocity (_root_.derivWithin γ.extend I) :=
  hu.ae_differentiableWithinAt.mono fun _ h ↦ h.hasDerivWithinAt

theorem hasVelocity_refl (a : E) : (Path.refl a).HasVelocity 0 := by
  refine ae_of_all _ fun t ↦ ?_
  simpa using! (hasDerivWithinAt_const t I a)

/-- The path admits a velocity exactly when it is differentiable almost everywhere on
the parameter interval. -/
theorem exists_hasVelocity_iff :
    (∃ u, γ.HasVelocity u) ↔
      ∀ᵐ t ∂volume.restrict (Ioc 0 1), DifferentiableWithinAt ℝ γ.extend I t :=
  ⟨fun ⟨_, hu⟩ ↦ hu.ae_differentiableWithinAt,
    fun h ↦ ⟨_root_.derivWithin γ.extend I, h.mono fun _ ht ↦ ht.hasDerivWithinAt⟩⟩

end Path

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {a b : E}
  {ω : E → E →L[𝕜] F} {γ : Path a b} {u w : ℝ → E} {v v' : F}

/-- Evaluate a one-form on a vector field along a path. To use this function as the
integrand of the curve integral, the field must satisfy `Path.HasVelocity`. -/
noncomputable def curveIntegralFun (ω : E → E →L[𝕜] F) (γ : Path a b) (u : ℝ → E) (t : ℝ) : F :=
  ω (γ.extend t) (u t)

theorem curveIntegralFun_def (ω : E → E →L[𝕜] F) (γ : Path a b) (u : ℝ → E) (t : ℝ) :
    curveIntegralFun ω γ u t = ω (γ.extend t) (u t) := rfl

@[simp]
theorem curveIntegralFun_refl (ω : E → E →L[𝕜] F) (a : E) :
    curveIntegralFun ω (.refl a) 0 = 0 := by ext; simp [curveIntegralFun]

theorem curveIntegralFun_congr [NormedSpace ℝ E] (ω : E → E →L[𝕜] F)
    (hu : γ.HasVelocity u) (hw : γ.HasVelocity w) :
    curveIntegralFun ω γ u =ᵐ[volume.restrict (Ioc 0 1)] curveIntegralFun ω γ w :=
  (hu.ae_eq hw).mono fun t he ↦ congrArg (ω (γ.extend t)) he

/-- A one-form is integrable along a path if the path has a velocity almost everywhere
and the form evaluated on this velocity is integrable on the parameter interval. -/
def CurveIntegrable (ω : E → E →L[𝕜] F) (γ : Path a b) : Prop :=
  letI : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  ∃ u, γ.HasVelocity u ∧ IntervalIntegrable (curveIntegralFun ω γ u) volume 0 1

/-- The path has an a.e. velocity, and the one-form evaluated on it has integral `v` in
the original target. -/
def HasCurveIntegral (ω : E → E →L[𝕜] F) (γ : Path a b) (v : F) : Prop :=
  letI : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  letI : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  ∃ u, γ.HasVelocity u ∧ HasIntervalIntegral (curveIntegralFun ω γ u) v volume 0 1

/-- Existence of a target-valued integral of the pulled-back one-form. -/
def CurveIntegralExists (ω : E → E →L[𝕜] F) (γ : Path a b) : Prop :=
  ∃ v, HasCurveIntegral ω γ v

theorem curveIntegrable_iff [NormedSpace ℝ E] :
    CurveIntegrable ω γ ↔
      ∃ u, γ.HasVelocity u ∧ IntervalIntegrable (curveIntegralFun ω γ u) volume 0 1 := by
  simp +instances only [CurveIntegrable, NormedSpace.restrictScalars_eq]

theorem hasCurveIntegral_iff [NormedSpace ℝ E] [NormedSpace ℝ F] :
    HasCurveIntegral ω γ v ↔
      ∃ u, γ.HasVelocity u ∧ HasIntervalIntegral (curveIntegralFun ω γ u) v volume 0 1 := by
  simp +instances only [HasCurveIntegral, NormedSpace.restrictScalars_eq]

theorem curveIntegrable_iff_of_hasVelocity [NormedSpace ℝ E] (hu : γ.HasVelocity u) :
    CurveIntegrable ω γ ↔ IntervalIntegrable (curveIntegralFun ω γ u) volume 0 1 := by
  rw [curveIntegrable_iff]
  refine ⟨?_, fun h ↦ ⟨_, hu, h⟩⟩
  rintro ⟨w, hw, h⟩
  exact h.congr_ae (by rw [uIoc_of_le zero_le_one]; exact curveIntegralFun_congr ω hw hu)

theorem hasCurveIntegral_iff_hasIntervalIntegral [NormedSpace ℝ E] [NormedSpace ℝ F]
    (hu : γ.HasVelocity u) :
    HasCurveIntegral ω γ v ↔ HasIntervalIntegral (curveIntegralFun ω γ u) v volume 0 1 := by
  rw [hasCurveIntegral_iff]
  refine ⟨?_, fun h ↦ ⟨_, hu, h⟩⟩
  rintro ⟨w, hw, h⟩
  exact h.congr_ae (by rw [uIoc_of_le zero_le_one]; exact curveIntegralFun_congr ω hw hu)

theorem hasCurveIntegral_iff_of_hasDerivWithinAt [NormedSpace ℝ E] [NormedSpace ℝ F]
    (hu : ∀ᵐ t ∂volume.restrict (Ioc 0 1), HasDerivWithinAt γ.extend (u t) I t) :
    HasCurveIntegral ω γ v ↔ HasBochnerIntegral (fun t ↦ ω (γ.extend t) (u t)) v
      (volume.restrict (Ioc 0 1)) :=
  (hasCurveIntegral_iff_hasIntervalIntegral (γ := γ) (u := u) hu).trans
    (hasIntervalIntegral_iff_of_le zero_le_one)

theorem CurveIntegrable.ae_differentiableWithinAt [NormedSpace ℝ E] (h : CurveIntegrable ω γ) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 1), DifferentiableWithinAt ℝ γ.extend I t := by
  obtain ⟨_, hu, _⟩ := curveIntegrable_iff.mp h
  exact hu.ae_differentiableWithinAt

theorem HasCurveIntegral.unique (h : HasCurveIntegral ω γ v) (h' : HasCurveIntegral ω γ v') :
    v = v' := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  obtain ⟨_, hu, hv⟩ := hasCurveIntegral_iff.mp h
  exact hv.unique ((hasCurveIntegral_iff_hasIntervalIntegral hu).mp h')

theorem HasCurveIntegral.curveIntegrable (h : HasCurveIntegral ω γ v) : CurveIntegrable ω γ := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  obtain ⟨_, hu, hv⟩ := hasCurveIntegral_iff.mp h
  exact curveIntegrable_iff.mpr ⟨_, hu, hv.intervalIntegrable⟩

theorem HasCurveIntegral.refl (ω : E → E →L[𝕜] F) (a : E) :
    HasCurveIntegral ω (.refl a) 0 := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  rw [hasCurveIntegral_iff_hasIntervalIntegral (Path.hasVelocity_refl a), curveIntegralFun_refl,
    hasIntervalIntegral_iff_of_le zero_le_one]
  exact HasBochnerIntegral.zero

/-- Even the zero one-form is integrated along a path with a genuine a.e. velocity. -/
theorem HasCurveIntegral.zero [NormedSpace ℝ E] (hu : γ.HasVelocity u) :
    HasCurveIntegral (0 : E → E →L[𝕜] F) γ 0 := by
  let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  rw [hasCurveIntegral_iff_hasIntervalIntegral hu, hasIntervalIntegral_iff_of_le zero_le_one]
  exact HasBochnerIntegral.zero

theorem HasCurveIntegral.curveIntegralExists (h : HasCurveIntegral ω γ v) :
    CurveIntegralExists ω γ := ⟨v, h⟩

theorem CurveIntegrable.curveIntegralExists [CompleteSpace F] (h : CurveIntegrable ω γ) :
    CurveIntegralExists ω γ := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  obtain ⟨_, hu, hi⟩ := curveIntegrable_iff.mp h
  exact ⟨_, (hasCurveIntegral_iff_hasIntervalIntegral hu).mpr hi.hasIntervalIntegral⟩

theorem curveIntegralExists_iff_curveIntegrable [CompleteSpace F] :
    CurveIntegralExists ω γ ↔ CurveIntegrable ω γ :=
  ⟨fun ⟨_, h⟩ ↦ h.curveIntegrable, CurveIntegrable.curveIntegralExists⟩

theorem CurveIntegralExists.ae_differentiableWithinAt [NormedSpace ℝ E]
    (h : CurveIntegralExists ω γ) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 1), DifferentiableWithinAt ℝ γ.extend I t :=
  h.choose_spec.curveIntegrable.ae_differentiableWithinAt

theorem CurveIntegralExists.intervalIntegralExists [NormedSpace ℝ E] [NormedSpace ℝ F]
    (h : CurveIntegralExists ω γ) (hu : γ.HasVelocity u) :
    IntervalIntegralExists (curveIntegralFun ω γ u) volume 0 1 :=
  ((hasCurveIntegral_iff_hasIntervalIntegral hu).mp h.choose_spec).intervalIntegralExists

theorem HasCurveIntegral.intervalIntegral_derivWithin [NormedSpace ℝ E] [NormedSpace ℝ F]
    (h : HasCurveIntegral ω γ v) :
    HasIntervalIntegral (curveIntegralFun ω γ (derivWithin γ.extend I)) v volume 0 1 := by
  have hd : γ.HasVelocity (derivWithin γ.extend I) :=
    h.curveIntegrable.ae_differentiableWithinAt.mono fun _ ht ↦ ht.hasDerivWithinAt
  exact (hasCurveIntegral_iff_hasIntervalIntegral hd).mp h
