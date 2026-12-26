/-
Copyright (c) 2025 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Algebra.Order.Field.Pointwise
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.MeasureTheory.Integral.CurveIntegral.HasIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integral of a 1-form along a path

In this file we define the integral of a 1-form along a path indexed by `[0, 1]`
and prove basic properties of this operation.

The integral `∫ᶜ x in γ, ω x` is defined as $\int_0^1 \omega(\gamma(t))(\gamma'(t))$.
A velocity `u` must satisfy `Path.HasVelocity γ u`, which requires an actual derivative
almost everywhere on the parameter interval. The integral is independent of the values of
`u` on exceptional sets. Derivatives are taken within the unit interval, using `Path.extend`
as a function on the real line.

The argument `ω : E → E →L[𝕜] F` is a `𝕜`-linear 1-form on `E` taking values in `F`,
where `𝕜` is `ℝ` or `ℂ`.
The definition does not depend on `𝕜`, see `curveIntegral_restrictScalars` and nearby lemmas.
However, the fact that `𝕜 = ℝ` is not hardcoded
allows us to avoid inserting `ContinuousLinearMap.restrictScalars` here and there.

## Main definitions

- `curveIntegral ω γ`, notation `∫ᶜ x in γ, ω x`, is the integral of a 1-form `ω` along a path `γ`.
- `CurveIntegralExists ω γ` requires an a.e. velocity and an integral in the original target.
- `CurveIntegrable ω γ` requires an a.e. velocity and integrability of the pullback.
  In a complete target this suffices for existence.

## Main results

We prove that `curveIntegral` behaves well with respect to

- operations on `Path`s, see `curveIntegral_refl`, `curveIntegral_symm`, `curveIntegral_trans` etc;
- algebraic operations on 1-forms, see `curveIntegral_add` etc.

The derivative of a function giving the segment integrals from `a` to nearby endpoints
is `ω a` at `a`. We prove this for convex sets and for open neighborhoods.

## Implementation notes

### Naming

In literature, the integral of a function or a 1-form along a path
is called “line integral”, “path integral”, “curve integral”, or “curvilinear integral”.

We use the name “curve integral” instead of other names for the following reasons:

- for many people whose mother tongue is not English,
  “line integral” sounds like an integral along a straight line;

- we reserve the name "path integral" for Feynman-style integrals over the space of paths.

### Usage of `ContinuousLinearMap`s for 1-forms

Similarly to the way `fderiv` uses continuous linear maps
while higher order derivatives use continuous multilinear maps,
this file uses `E → E →L[𝕜] F` instead of continuous alternating maps for 1-forms.

### Differentiability assumptions

A piecewise $C^1$ path has a velocity almost everywhere. At a corner the representatives
may differ, which does not affect the integral. For arbitrary continuous paths the existence
of such a velocity must be proved. The results for closed one-forms in
`Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare` use additional smoothness hypotheses
on the homotopy.

### Usage of an extra field

The definitions in this file deal with `𝕜`-linear 1-forms.
This allows us to avoid using `ContinuousLinearMap.restrictScalars`
in `HasFDerivWithinAt.curveIntegral_segment_source`
and the proof of the Poincaré lemma.
-/

@[expose] public section

open Metric MeasureTheory Set AffineMap Convex Filter

open scoped Topology Interval Pointwise unitInterval

section Defs

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {a b : E}

/-- Infer the exact curve-integral domain from local evidence. -/
syntax (name := curveIntegralExistsTac) "curve_integral_exists" : tactic

macro_rules
  | `(tactic| curve_integral_exists) => `(tactic| first
    | assumption
    | exact HasCurveIntegral.curveIntegralExists (by assumption)
    | exact (HasCurveIntegral.refl _ _).curveIntegralExists
    | exact (HasCurveIntegral.zero (by assumption)).curveIntegralExists
    | exact CurveIntegrable.curveIntegralExists (by assumption)
    | exact ((hasCurveIntegral_iff_hasIntervalIntegral (by assumption)).mpr
        (by assumption)).curveIntegralExists
    | exact ((curveIntegrable_iff_of_hasVelocity (by assumption)).mpr
        (by assumption)).curveIntegralExists
    | fail "expected a proof of CurveIntegralExists for this one-form and path")

/-- Integral of a 1-form `ω : E → E →L[𝕜] F` along a path `γ`,
defined as $\int_0^1 \omega(\gamma(t))(\gamma'(t))$.

The integrand is `curveIntegralFun ω γ u` for any velocity `u` of the path.
Its value is determined almost everywhere by `Path.HasVelocity`. -/
noncomputable def curveIntegral (ω : E → E →L[𝕜] F) (γ : Path a b)
    (h : CurveIntegralExists ω γ := by curve_integral_exists) : F :=
  h.choose

@[inherit_doc curveIntegral]
notation3 (prettyPrint := false) "∫ᶜ "(...)" in " γ ", "r:67:(scoped ω => curveIntegral ω γ) => r

/-- Display checked curve integrals using the usual binder. -/
@[app_unexpander curveIntegral]
meta def curveIntegralUnexpander : Lean.PrettyPrinter.Unexpander
  | `($_ (fun $x:ident ↦ $body) $γ $_) => `(∫ᶜ $x:ident in $γ, $body)
  | _ => throw ()

variable {ω : E → E →L[𝕜] F} {γ : Path a b} {v : F}

theorem CurveIntegralExists.hasCurveIntegral (h : CurveIntegralExists ω γ) :
    HasCurveIntegral ω γ (∫ᶜ x in γ, ω x) :=
  h.choose_spec

theorem CurveIntegrable.hasCurveIntegral [CompleteSpace F] (h : CurveIntegrable ω γ) :
    HasCurveIntegral ω γ (∫ᶜ x in γ, ω x) :=
  h.curveIntegralExists.hasCurveIntegral

theorem HasCurveIntegral.curveIntegral_eq (h : HasCurveIntegral ω γ v) :
    ∫ᶜ x in γ, ω x = v :=
  h.curveIntegralExists.hasCurveIntegral.unique h

/-- Compute the curve integral with any representative of the path velocity. -/
theorem curveIntegral_def [NormedSpace ℝ E] [NormedSpace ℝ F]
    (ω : E → E →L[𝕜] F) (γ : Path a b) {u : ℝ → E} (hu : γ.HasVelocity u)
    (h : CurveIntegralExists ω γ := by curve_integral_exists) :
    curveIntegral ω γ = intervalIntegral (curveIntegralFun ω γ u) 0 1 volume
      (h.intervalIntegralExists hu) :=
  ((hasCurveIntegral_iff_hasIntervalIntegral hu).mp h.hasCurveIntegral).intervalIntegral_eq.symm

theorem HasCurveIntegral.intervalIntegral_deriv [NormedSpace ℝ E] [NormedSpace ℝ F]
    (h : HasCurveIntegral ω γ v) :
    HasIntervalIntegral (fun t ↦ ω (γ.extend t) (deriv γ.extend t)) v volume 0 1 := by
  refine h.intervalIntegral_derivWithin.congr_ae ?_
  rw [uIoc_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem (by measurability)] with x hx
  rw [curveIntegralFun_def, derivWithin_of_mem_nhds (by simpa)]

theorem curveIntegral_eq_intervalIntegral_deriv [NormedSpace ℝ E] [NormedSpace ℝ F]
    (ω : E → E →L[𝕜] F) (γ : Path a b)
    (h : CurveIntegralExists ω γ := by curve_integral_exists) :
    ∫ᶜ x in γ, ω x = intervalIntegral (fun t ↦ ω (γ.extend t) (deriv γ.extend t)) 0 1 volume
      h.choose_spec.intervalIntegral_deriv.intervalIntegralExists :=
  h.hasCurveIntegral.intervalIntegral_deriv.intervalIntegral_eq.symm

end Defs

/-!
### Operations on paths
-/

namespace Path

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b c : E}
    {γ : Path a b} {δ : Path b c} {u w : ℝ → E}

/-- The endpoints have measure zero, so one may also test the ordinary derivative
on the open interval. -/
theorem hasVelocity_iff :
    γ.HasVelocity u ↔ ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) 1 → HasDerivAt γ.extend (u t) t := by
  rw [HasVelocity, ← restrict_Ioo_eq_restrict_Ioc, ae_restrict_iff' measurableSet_Ioo]
  exact ⟨fun h ↦ h.mono fun _ ht hmem ↦ (ht hmem).hasDerivAt (Icc_mem_nhds hmem.1 hmem.2),
    fun h ↦ h.mono fun _ ht hmem ↦ (ht hmem).hasDerivWithinAt⟩

private lemma ae_comp_affine {p : ℝ → Prop} (h : ∀ᵐ t ∂volume, p t) {r : ℝ}
    (hr : r ≠ 0) (d : ℝ) : ∀ᵐ t ∂volume, p (r * t + d) := by
  apply ae_of_ae_map (p := fun t ↦ p (t + d))
    (show AEMeasurable (fun t : ℝ ↦ r * t) volume by fun_prop)
  rw [Real.map_volume_mul_left hr]
  exact Measure.ae_smul_measure
    ((measurePreserving_add_right volume d).quasiMeasurePreserving.ae h) _

theorem HasVelocity.symm (h : γ.HasVelocity u) :
    γ.symm.HasVelocity (fun t ↦ -u (1 - t)) := by
  rw [hasVelocity_iff] at h ⊢
  have h' := ae_comp_affine h (by norm_num : (-1 : ℝ) ≠ 0) 1
  simp_rw [show ∀ t : ℝ, -1 * t + 1 = 1 - t from fun t ↦ by ring] at h'
  filter_upwards [h'] with t ht ht'
  rw [extend_symm]
  exact (ht ⟨by linarith [ht'.2], by linarith [ht'.1]⟩).comp_const_sub 1 t

/-- Rescale and concatenate two vector fields using the same division of the parameter
interval as `Path.trans`. At the midpoint use the first field, as for the path itself. -/
noncomputable def transVectorField (u w : ℝ → E) (t : ℝ) : E :=
  if t ≤ 1 / 2 then (2 : ℕ) • u (2 * t) else (2 : ℕ) • w (2 * t - 1)

/-- The two velocities of a concatenation are rescaled by two. The derivative need not
exist at the junction. -/
theorem HasVelocity.trans (hu : γ.HasVelocity u) (hw : δ.HasVelocity w) :
    (γ.trans δ).HasVelocity (transVectorField u w) := by
  rw [hasVelocity_iff] at hu hw ⊢
  have h₁ := ae_comp_affine hu (by norm_num : (2 : ℝ) ≠ 0) 0
  have h₂ := ae_comp_affine hw (by norm_num : (2 : ℝ) ≠ 0) (-1)
  simp only [add_zero] at h₁
  simp only [← sub_eq_add_neg] at h₂
  have hn : ∀ᵐ t ∂volume, t ≠ (1 / 2 : ℝ) := by simp [ae_iff]
  filter_upwards [h₁, h₂, hn] with t ht₁ ht₂ ht ht'
  rcases lt_or_gt_of_ne ht with hl | hr
  · have hmem : 2 * t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht'.1], by linarith⟩
    have hd : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul 2
    have he := HasDerivAt.scomp (𝕜 := ℝ) (coord' := @id ℝ)
      (h := fun x ↦ 2 * x) t (ht₁ hmem) hd
    rw [transVectorField, ite_eq_left hl.le, ← ofNat_smul_eq_nsmul ℝ]
    exact he.congr_of_eventuallyEq
      ((eventually_le_nhds hl).mono fun _ ↦ extend_trans_of_le_half _ _)
  · have hmem : 2 * t - 1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [ht'.2]⟩
    have hd : HasDerivAt (fun x : ℝ ↦ 2 * x - 1) 2 t := by
      simpa using ((hasDerivAt_id' t).const_mul 2).sub_const 1
    have he := HasDerivAt.scomp (𝕜 := ℝ) (coord' := @id ℝ)
      (h := fun x ↦ 2 * x - 1) t (ht₂ hmem) hd
    rw [transVectorField, ite_eq_right hr.not_ge, ← ofNat_smul_eq_nsmul ℝ]
    exact he.congr_of_eventuallyEq
      ((eventually_ge_nhds hr).mono fun _ ↦ extend_trans_of_half_le _ _)

theorem hasVelocity_segment (a b : E) :
    (Path.segment a b).HasVelocity (fun _ ↦ b - a) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hasDerivWithinAt_lineMap.congr (eqOn_extend_segment _ _)
    (eqOn_extend_segment _ _ (Ioc_subset_Icc_self ht))

end Path

section PathOperations

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {a b c d : E} {ω : E → E →L[𝕜] F}
  {γ γab : Path a b} {γbc : Path b c} {t : ℝ}
  {u v : F}

@[simp]
theorem curveIntegral_refl (ω : E → E →L[𝕜] F) (a : E) : ∫ᶜ x in .refl a, ω x = 0 :=
  (HasCurveIntegral.refl ω a).curveIntegral_eq

@[simp]
theorem CurveIntegrable.refl (ω : E → E →L[𝕜] F) (a : E) : CurveIntegrable ω (.refl a) :=
  (HasCurveIntegral.refl ω a).curveIntegrable

@[simp]
theorem curveIntegralFun_cast (ω : E → E →L[𝕜] F) (γ : Path a b) (hc : c = a) (hd : d = b) :
    curveIntegralFun ω (γ.cast hc hd) = curveIntegralFun ω γ := by
  subst c d
  rfl

theorem HasCurveIntegral.cast (h : HasCurveIntegral ω γ v) (hc : c = a) (hd : d = b) :
    HasCurveIntegral ω (γ.cast hc hd) v := by
  subst c d
  exact h

@[simp]
theorem curveIntegral_cast (ω : E → E →L[𝕜] F) (γ : Path a b) (hc : c = a) (hd : d = b)
    (h : CurveIntegralExists ω γ := by curve_integral_exists) :
    curveIntegral ω (γ.cast hc hd) (h.choose_spec.cast hc hd).curveIntegralExists =
      ∫ᶜ x in γ, ω x :=
  (h.hasCurveIntegral.cast hc hd).curveIntegral_eq

@[simp]
theorem curveIntegrable_cast_iff (hc : c = a) (hd : d = b) :
    CurveIntegrable ω (γ.cast hc hd) ↔ CurveIntegrable ω γ := by
  subst c d
  rfl

protected alias ⟨_, CurveIntegrable.cast⟩ := curveIntegrable_cast_iff

theorem curveIntegralFun_symm_apply (ω : E → E →L[𝕜] F) (γ : Path a b) (u : ℝ → E) (t : ℝ) :
    curveIntegralFun ω γ.symm (fun t ↦ -u (1 - t)) t = -curveIntegralFun ω γ u (1 - t) := by
  simp [curveIntegralFun]

@[simp]
theorem curveIntegralFun_symm (ω : E → E →L[𝕜] F) (γ : Path a b) (u : ℝ → E) :
    curveIntegralFun ω γ.symm (fun t ↦ -u (1 - t)) = fun t ↦ -curveIntegralFun ω γ u (1 - t) :=
  funext <| curveIntegralFun_symm_apply ω γ u

protected theorem CurveIntegrable.symm (h : CurveIntegrable ω γ) : CurveIntegrable ω γ.symm := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  obtain ⟨u, hu, hi⟩ := curveIntegrable_iff.mp h
  rw [curveIntegrable_iff_of_hasVelocity hu.symm, curveIntegralFun_symm]
  simpa using! (hi.comp_sub_left 1).neg.symm

@[simp]
theorem curveIntegrable_symm : CurveIntegrable ω γ.symm ↔ CurveIntegrable ω γ :=
  ⟨fun h ↦ by simpa using h.symm, .symm⟩

theorem HasCurveIntegral.symm (h : HasCurveIntegral ω γ v) :
    HasCurveIntegral ω γ.symm (-v) := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  obtain ⟨u, hu, hi⟩ := hasCurveIntegral_iff.mp h
  rw [hasCurveIntegral_iff_hasIntervalIntegral hu.symm, curveIntegralFun_symm]
  have h' : HasIntervalIntegral (curveIntegralFun ω γ u) v volume (1 - 1) (1 - 0) := by
    simpa using! hi
  exact (h'.comp_sub_left (d := 1)).neg

@[simp]
theorem curveIntegral_symm (ω : E → E →L[𝕜] F) (γ : Path a b)
    (h : CurveIntegralExists ω γ := by curve_integral_exists) :
    curveIntegral ω γ.symm h.choose_spec.symm.curveIntegralExists = -∫ᶜ x in γ, ω x :=
  h.hasCurveIntegral.symm.curveIntegral_eq

theorem curveIntegralFun_trans_of_lt_half (ω : E → E →L[𝕜] F) (γab : Path a b) (γbc : Path b c)
    (p q : ℝ → E) (ht : t < 1 / 2) :
    curveIntegralFun ω (γab.trans γbc) (Path.transVectorField p q) t =
      (2 : ℕ) • curveIntegralFun ω γab p (2 * t) := by
  simp only [curveIntegralFun, Path.extend_trans_of_le_half _ _ ht.le, Path.transVectorField,
    ite_eq_left ht.le, map_nsmul]

theorem curveIntegralFun_trans_aeeq_left (ω : E → E →L[𝕜] F) (γab : Path a b) (γbc : Path b c)
    (p q : ℝ → E) :
    curveIntegralFun ω (γab.trans γbc) (Path.transVectorField p q)
      =ᵐ[volume.restrict (Ι (0 : ℝ) (1 / 2))] fun t ↦
        (2 : ℕ) • curveIntegralFun ω γab p (2 * t) := by
  rw [uIoc_of_le (by positivity), ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact curveIntegralFun_trans_of_lt_half ω γab γbc p q ht.2

theorem curveIntegralFun_trans_of_half_lt (ω : E → E →L[𝕜] F) (γab : Path a b) (γbc : Path b c)
    (p q : ℝ → E) (ht : 1 / 2 < t) :
    curveIntegralFun ω (γab.trans γbc) (Path.transVectorField p q) t =
      (2 : ℕ) • curveIntegralFun ω γbc q (2 * t - 1) := by
  simp only [curveIntegralFun, Path.extend_trans_of_half_le _ _ ht.le, Path.transVectorField,
    ite_eq_right ht.not_ge, map_nsmul]

theorem curveIntegralFun_trans_aeeq_right (ω : E → E →L[𝕜] F) (γab : Path a b) (γbc : Path b c)
    (p q : ℝ → E) :
    curveIntegralFun ω (γab.trans γbc) (Path.transVectorField p q)
      =ᵐ[volume.restrict (Ι (1 / 2 : ℝ) 1)] fun t ↦
        (2 : ℕ) • curveIntegralFun ω γbc q (2 * t - 1) := by
  rw [uIoc_of_le (by linarith), ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact curveIntegralFun_trans_of_half_lt ω γab γbc p q ht.1

theorem CurveIntegrable.intervalIntegrable_curveIntegralFun_trans_left [NormedSpace ℝ E]
    (h : CurveIntegrable ω γab) (γbc : Path b c) {p : ℝ → E} (hp : γab.HasVelocity p)
    (q : ℝ → E) :
    IntervalIntegrable (curveIntegralFun ω (γab.trans γbc) (Path.transVectorField p q))
      volume 0 (1 / 2) := by
  have hi := (curveIntegrable_iff_of_hasVelocity hp).mp h
  refine .congr_ae ?_ (curveIntegralFun_trans_aeeq_left _ _ _ _ _).symm
  simpa [ofNat_smul_eq_nsmul] using! (hi.comp_mul_left (c := 2)).smul (2 : 𝕜)

theorem CurveIntegrable.intervalIntegrable_curveIntegralFun_trans_right [NormedSpace ℝ E]
    (γab : Path a b) (h : CurveIntegrable ω γbc) (p : ℝ → E) {q : ℝ → E}
    (hq : γbc.HasVelocity q) :
    IntervalIntegrable (curveIntegralFun ω (γab.trans γbc) (Path.transVectorField p q))
      volume (1 / 2) 1 := by
  have hi := (curveIntegrable_iff_of_hasVelocity hq).mp h
  refine .congr_ae ?_ (curveIntegralFun_trans_aeeq_right _ _ _ _ _).symm
  simpa [ofNat_smul_eq_nsmul] using! hi.comp_sub_right 1 |>.comp_mul_left (c := 2) |>.smul (2 : 𝕜)

protected theorem CurveIntegrable.trans (h₁ : CurveIntegrable ω γab) (h₂ : CurveIntegrable ω γbc) :
    CurveIntegrable ω (γab.trans γbc) := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  obtain ⟨p, hp, _⟩ := curveIntegrable_iff.mp h₁
  obtain ⟨q, hq, _⟩ := curveIntegrable_iff.mp h₂
  exact curveIntegrable_iff.mpr ⟨_, hp.trans hq,
    (h₁.intervalIntegrable_curveIntegralFun_trans_left γbc hp q).trans
      (h₂.intervalIntegrable_curveIntegralFun_trans_right γab p hq)⟩

theorem HasCurveIntegral.trans (h₁ : HasCurveIntegral ω γab u) (h₂ : HasCurveIntegral ω γbc v) :
    HasCurveIntegral ω (γab.trans γbc) (u + v) := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  obtain ⟨p, hp, hu⟩ := hasCurveIntegral_iff.mp h₁
  obtain ⟨q, hq, hv⟩ := hasCurveIntegral_iff.mp h₂
  have h₁' : HasIntervalIntegral (curveIntegralFun ω γab p) u volume (2 * 0) (2 * (1 / 2)) := by
    simpa using hu
  have h₂' : HasIntervalIntegral (curveIntegralFun ω γbc q) v volume
      (2 * (1 / 2) - 1) (2 * 1 - 1) := by
    norm_num
    exact hv
  rw [hasCurveIntegral_iff_hasIntervalIntegral (hp.trans hq)]
  refine HasIntervalIntegral.trans (b := 1 / 2) ?_ ?_
  · refine HasIntervalIntegral.congr_ae ?_ (curveIntegralFun_trans_aeeq_left _ _ _ _ _).symm
    have h := (h₁'.comp_mul_left (by norm_num)).smul (2 : ℝ)
    rw [smul_inv_smul₀] at h
    simpa only [ofNat_smul_eq_nsmul] using h
  · refine HasIntervalIntegral.congr_ae ?_ (curveIntegralFun_trans_aeeq_right _ _ _ _ _).symm
    have h := (h₂'.comp_mul_sub (by norm_num)).smul (2 : ℝ)
    rw [smul_inv_smul₀] at h
    simpa only [ofNat_smul_eq_nsmul] using h

theorem curveIntegral_trans (h₁ : CurveIntegralExists ω γab) (h₂ : CurveIntegralExists ω γbc) :
    curveIntegral ω (γab.trans γbc) (h₁.choose_spec.trans h₂.choose_spec).curveIntegralExists =
      (∫ᶜ x in γab, ω x) + ∫ᶜ x in γbc, ω x :=
  (h₁.hasCurveIntegral.trans h₂.hasCurveIntegral).curveIntegral_eq

theorem curveIntegralFun_segment [NormedSpace ℝ E] (ω : E → E →L[𝕜] F) (a b : E)
    {t : ℝ} (ht : t ∈ I) :
    curveIntegralFun ω (.segment a b) (fun _ ↦ b - a) t = ω (lineMap a b t) (b - a) := by
  rw [curveIntegralFun_def, Path.eqOn_extend_segment a b ht]

theorem curveIntegrable_segment [NormedSpace ℝ E] :
    CurveIntegrable ω (.segment a b) ↔
      IntervalIntegrable (fun t ↦ ω (lineMap a b t) (b - a)) volume 0 1 := by
  rw [curveIntegrable_iff_of_hasVelocity (Path.hasVelocity_segment a b), intervalIntegrable_congr]
  rw [uIoc_of_le zero_le_one]
  exact .mono Ioc_subset_Icc_self fun _t ↦ curveIntegralFun_segment ω a b

theorem hasCurveIntegral_segment [NormedSpace ℝ E] [NormedSpace ℝ F] :
    HasCurveIntegral ω (.segment a b) v ↔
      HasIntervalIntegral (fun t ↦ ω (lineMap a b t) (b - a)) v volume 0 1 := by
  rw [hasCurveIntegral_iff_hasIntervalIntegral (Path.hasVelocity_segment a b)]
  have he : curveIntegralFun ω (.segment a b) (fun _ ↦ b - a)
      =ᵐ[volume.restrict (Ι (0 : ℝ) 1)]
      fun t ↦ ω (lineMap a b t) (b - a) := by
    rw [uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact curveIntegralFun_segment ω a b (Ioc_subset_Icc_self ht)
  exact ⟨fun h ↦ h.congr_ae he, fun h ↦ h.congr_ae he.symm⟩

theorem curveIntegral_segment [NormedSpace ℝ E] [NormedSpace ℝ F] (ω : E → E →L[𝕜] F) (a b : E)
    (h : CurveIntegralExists ω (.segment a b) := by curve_integral_exists) :
    ∫ᶜ x in .segment a b, ω x = intervalIntegral (fun t ↦ ω (lineMap a b t) (b - a)) 0 1 volume
      (hasCurveIntegral_segment.mp h.choose_spec).intervalIntegralExists :=
  (hasCurveIntegral_segment.mp h.hasCurveIntegral).intervalIntegral_eq.symm

theorem HasCurveIntegral.segment_const [NormedSpace ℝ E] (ω : E →L[𝕜] F) (a b : E) :
    HasCurveIntegral (fun _ ↦ ω) (.segment a b) (ω (b - a)) := by
  let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  apply hasCurveIntegral_segment.mpr
  simpa using hasIntervalIntegral_intervalIntegral
    (hasIntervalIntegral_const (μ := volume) (a := 0) (b := 1) (ω (b - a))).intervalIntegralExists

@[simp]
theorem curveIntegral_segment_const [NormedSpace ℝ E] (ω : E →L[𝕜] F) (a b : E) :
    curveIntegral (fun _ ↦ ω) (.segment a b)
      (HasCurveIntegral.segment_const ω a b).curveIntegralExists = ω (b - a) :=
  (HasCurveIntegral.segment_const ω a b).curveIntegral_eq

/-- If `‖ω z‖ ≤ C` at all points of the segment `[a -[ℝ] b]`,
then the curve integral `∫ᶜ x in .segment a b, ω x` has norm at most `C * ‖b - a‖`. -/
theorem norm_curveIntegral_segment_le [NormedSpace ℝ E] {C : ℝ}
    (h : ∀ z ∈ [a -[ℝ] b], ‖ω z‖ ≤ C) (hi : CurveIntegralExists ω (.segment a b)) :
    ‖∫ᶜ x in .segment a b, ω x‖ ≤ C * ‖b - a‖ := calc
  ‖∫ᶜ x in .segment a b, ω x‖ ≤ C * ‖b - a‖ * |1 - 0| := by
    let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
    rw [curveIntegral_segment _ _ _ hi]
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht ↦ ?_) _
    rw [segment_eq_image_lineMap] at h
    rw [uIoc_of_le zero_le_one] at ht
    apply_rules [(ω _).le_of_opNorm_le, mem_image_of_mem, Ioc_subset_Icc_self]
  _ = C * ‖b - a‖ := by simp

/-- If a 1-form `ω` is continuous on a set `s`,
then it is curve integrable along any $C^1$ path in this set. -/
theorem ContinuousOn.curveIntegrable_of_contDiffOn [NormedSpace ℝ E] {s : Set E}
    (hω : ContinuousOn ω s) (hγ : ContDiffOn ℝ 1 γ.extend I) (hγs : ∀ t, γ t ∈ s) :
    CurveIntegrable ω γ := by
  have hv : γ.HasVelocity (derivWithin γ.extend I) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hγ.differentiableOn (by decide) t (Ioc_subset_Icc_self ht)).hasDerivWithinAt
  rw [curveIntegrable_iff_of_hasVelocity hv]
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  unfold curveIntegralFun
  apply ContinuousOn.clm_apply
  · exact hω.comp (by fun_prop) fun _ _ ↦ hγs _
  · exact hγ.continuousOn_derivWithin uniqueDiffOn_Icc_zero_one le_rfl

end PathOperations

/-!
### Algebraic operations on the 1-form
-/

section Algebra

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {a b : E}
  {ω ω₁ ω₂ : E → E →L[𝕜] F} {γ : Path a b} {p : ℝ → E}

@[simp]
theorem curveIntegralFun_add :
    curveIntegralFun (ω₁ + ω₂) γ p = curveIntegralFun ω₁ γ p + curveIntegralFun ω₂ γ p := by
  ext; simp [curveIntegralFun]

protected theorem CurveIntegrable.add (h₁ : CurveIntegrable ω₁ γ) (h₂ : CurveIntegrable ω₂ γ) :
    CurveIntegrable (ω₁ + ω₂) γ := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  obtain ⟨p, hp, hi⟩ := curveIntegrable_iff.mp h₁
  rw [curveIntegrable_iff_of_hasVelocity hp, curveIntegralFun_add]
  exact hi.add ((curveIntegrable_iff_of_hasVelocity hp).mp h₂)

variable {u v : F}

theorem HasCurveIntegral.add (h₁ : HasCurveIntegral ω₁ γ u) (h₂ : HasCurveIntegral ω₂ γ v) :
    HasCurveIntegral (ω₁ + ω₂) γ (u + v) := by
  let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  obtain ⟨p, hp, hi⟩ := hasCurveIntegral_iff.mp h₁
  rw [hasCurveIntegral_iff_hasIntervalIntegral hp, curveIntegralFun_add]
  exact hi.add ((hasCurveIntegral_iff_hasIntervalIntegral hp).mp h₂)

theorem curveIntegral_add (h₁ : CurveIntegralExists ω₁ γ) (h₂ : CurveIntegralExists ω₂ γ) :
    curveIntegral (ω₁ + ω₂) γ (h₁.choose_spec.add h₂.choose_spec).curveIntegralExists =
      ∫ᶜ x in γ, ω₁ x + ∫ᶜ x in γ, ω₂ x :=
  (h₁.hasCurveIntegral.add h₂.hasCurveIntegral).curveIntegral_eq

theorem curveIntegral_fun_add (h₁ : CurveIntegralExists ω₁ γ) (h₂ : CurveIntegralExists ω₂ γ) :
    curveIntegral (fun x ↦ ω₁ x + ω₂ x) γ (h₁.choose_spec.add h₂.choose_spec).curveIntegralExists =
      ∫ᶜ x in γ, ω₁ x + ∫ᶜ x in γ, ω₂ x :=
  curveIntegral_add h₁ h₂

@[simp]
theorem curveIntegralFun_zero : curveIntegralFun (0 : E → E →L[𝕜] F) γ p = 0 := by
  ext; simp [curveIntegralFun]

@[simp]
theorem curveIntegralFun_fun_zero : curveIntegralFun (fun _ ↦ 0 : E → E →L[𝕜] F) γ p = 0 :=
  curveIntegralFun_zero

@[to_fun]
theorem CurveIntegrable.zero [NormedSpace ℝ E] (hp : γ.HasVelocity p) :
    CurveIntegrable (0 : E → E →L[𝕜] F) γ :=
  (HasCurveIntegral.zero hp).curveIntegrable

@[simp]
theorem curveIntegral_zero (h : CurveIntegralExists (0 : E → E →L[𝕜] F) γ) :
    curveIntegral (0 : E → E →L[𝕜] F) γ h = 0 := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  obtain ⟨_, hp, _⟩ := curveIntegrable_iff.mp h.choose_spec.curveIntegrable
  exact (HasCurveIntegral.zero hp).curveIntegral_eq

@[simp]
theorem curveIntegral_fun_zero (h : CurveIntegralExists (fun _ ↦ 0 : E → E →L[𝕜] F) γ) :
    curveIntegral (fun _ ↦ 0 : E → E →L[𝕜] F) γ h = 0 :=
  curveIntegral_zero h

@[simp]
theorem curveIntegralFun_neg : curveIntegralFun (-ω) γ p = -curveIntegralFun ω γ p := by
  ext; simp [curveIntegralFun]

@[to_fun]
theorem CurveIntegrable.neg (h : CurveIntegrable ω γ) : CurveIntegrable (-ω) γ := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  obtain ⟨p, hp, hi⟩ := curveIntegrable_iff.mp h
  rw [curveIntegrable_iff_of_hasVelocity hp, curveIntegralFun_neg]
  exact hi.neg

@[simp]
theorem curveIntegrable_neg_iff : CurveIntegrable (-ω) γ ↔ CurveIntegrable ω γ :=
  ⟨fun h ↦ by simpa using h.neg, .neg⟩

@[simp]
theorem curveIntegrable_fun_neg_iff : CurveIntegrable (-ω ·) γ ↔ CurveIntegrable ω γ :=
  curveIntegrable_neg_iff

theorem HasCurveIntegral.neg (h : HasCurveIntegral ω γ v) :
    HasCurveIntegral (-ω) γ (-v) := by
  let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  obtain ⟨p, hp, hi⟩ := hasCurveIntegral_iff.mp h
  rw [hasCurveIntegral_iff_hasIntervalIntegral hp, curveIntegralFun_neg]
  exact hi.neg

@[simp]
theorem curveIntegral_neg (h : CurveIntegralExists ω γ) :
    curveIntegral (-ω) γ h.choose_spec.neg.curveIntegralExists = -∫ᶜ x in γ, ω x :=
  h.hasCurveIntegral.neg.curveIntegral_eq

@[simp]
theorem curveIntegral_fun_neg (h : CurveIntegralExists ω γ) :
    curveIntegral (fun x ↦ -ω x) γ h.choose_spec.neg.curveIntegralExists = -∫ᶜ x in γ, ω x :=
  curveIntegral_neg h

@[simp]
theorem curveIntegralFun_sub :
    curveIntegralFun (ω₁ - ω₂) γ p = curveIntegralFun ω₁ γ p - curveIntegralFun ω₂ γ p := by
  simp [sub_eq_add_neg]

protected theorem CurveIntegrable.sub (h₁ : CurveIntegrable ω₁ γ) (h₂ : CurveIntegrable ω₂ γ) :
    CurveIntegrable (ω₁ - ω₂) γ :=
  sub_eq_add_neg ω₁ ω₂ ▸ h₁.add h₂.neg

theorem HasCurveIntegral.sub (h₁ : HasCurveIntegral ω₁ γ u) (h₂ : HasCurveIntegral ω₂ γ v) :
    HasCurveIntegral (ω₁ - ω₂) γ (u - v) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem curveIntegral_sub (h₁ : CurveIntegralExists ω₁ γ) (h₂ : CurveIntegralExists ω₂ γ) :
    curveIntegral (ω₁ - ω₂) γ (h₁.choose_spec.sub h₂.choose_spec).curveIntegralExists =
      ∫ᶜ x in γ, ω₁ x - ∫ᶜ x in γ, ω₂ x :=
  (h₁.hasCurveIntegral.sub h₂.hasCurveIntegral).curveIntegral_eq

theorem curveIntegral_fun_sub (h₁ : CurveIntegralExists ω₁ γ) (h₂ : CurveIntegralExists ω₂ γ) :
    curveIntegral (fun x ↦ ω₁ x - ω₂ x) γ (h₁.choose_spec.sub h₂.choose_spec).curveIntegralExists =
      ∫ᶜ x in γ, ω₁ x - ∫ᶜ x in γ, ω₂ x :=
  curveIntegral_sub h₁ h₂

section RestrictScalars

variable {𝕝 : Type*} [RCLike 𝕝] [NormedSpace 𝕝 F] [NormedSpace 𝕝 E]
  [LinearMap.CompatibleSMul E F 𝕝 𝕜]

@[simp]
theorem curveIntegralFun_restrictScalars :
    curveIntegralFun (fun t ↦ (ω t).restrictScalars 𝕝) γ p = curveIntegralFun ω γ p :=
  rfl

@[simp]
theorem curveIntegrable_restrictScalars_iff :
    CurveIntegrable (fun t ↦ (ω t).restrictScalars 𝕝) γ ↔ CurveIntegrable ω γ := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  rw [curveIntegrable_iff, curveIntegrable_iff]
  rfl

theorem HasCurveIntegral.restrictScalars (h : HasCurveIntegral ω γ v) :
    HasCurveIntegral (fun x ↦ (ω x).restrictScalars 𝕝) γ v := by
  let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  rw [hasCurveIntegral_iff] at h ⊢
  exact h

@[simp]
theorem curveIntegral_restrictScalars (h : CurveIntegralExists ω γ) :
    curveIntegral (fun x ↦ (ω x).restrictScalars 𝕝) γ
      h.choose_spec.restrictScalars.curveIntegralExists = ∫ᶜ x in γ, ω x :=
  h.hasCurveIntegral.restrictScalars.curveIntegral_eq

end RestrictScalars

variable {𝕝 : Type*} [RCLike 𝕝] [NormedSpace 𝕝 F] [SMulCommClass 𝕜 𝕝 F] {c : 𝕝}

@[simp]
theorem curveIntegralFun_smul : curveIntegralFun (c • ω) γ p = c • curveIntegralFun ω γ p := by
  ext
  simp [curveIntegralFun]

theorem CurveIntegrable.smul (h : CurveIntegrable ω γ) :
    CurveIntegrable (c • ω) γ := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  obtain ⟨p, hp, hi⟩ := curveIntegrable_iff.mp h
  rw [curveIntegrable_iff_of_hasVelocity hp, curveIntegralFun_smul]
  exact hi.smul c

@[simp]
theorem curveIntegrable_zero_iff [NormedSpace ℝ E] :
    CurveIntegrable (0 : E → E →L[𝕜] F) γ ↔ ∃ p, γ.HasVelocity p := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hp⟩ ↦ .zero hp⟩
  obtain ⟨p, hp, _⟩ := curveIntegrable_iff.mp h
  exact ⟨p, hp⟩

@[simp]
theorem curveIntegrable_smul_iff [NormedSpace ℝ E] :
    CurveIntegrable (c • ω) γ ↔ (c = 0 ∧ ∃ p, γ.HasVelocity p) ∨ CurveIntegrable ω γ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, curveIntegrable_zero_iff, and_iff_right rfl]
    exact (or_iff_left_of_imp fun h ↦ Path.exists_hasVelocity_iff.mpr
      h.ae_differentiableWithinAt).symm
  · simp only [hc, false_and, false_or]
    refine ⟨fun h ↦ ?_, .smul⟩
    simpa [hc] using h.smul (c := c⁻¹)

theorem HasCurveIntegral.smul (h : HasCurveIntegral ω γ v) :
    HasCurveIntegral (c • ω) γ (c • v) := by
  let : NormedSpace ℝ F := .restrictScalars ℝ 𝕜 F
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  obtain ⟨p, hp, hi⟩ := hasCurveIntegral_iff.mp h
  rw [hasCurveIntegral_iff_hasIntervalIntegral hp, curveIntegralFun_smul]
  simpa only [Pi.smul_def] using hi.smul c

@[simp]
theorem curveIntegral_smul (h : CurveIntegralExists ω γ) :
    curveIntegral (c • ω) γ h.choose_spec.smul.curveIntegralExists = c • curveIntegral ω γ :=
  h.hasCurveIntegral.smul.curveIntegral_eq

@[simp]
theorem curveIntegral_fun_smul (h : CurveIntegralExists ω γ) :
    curveIntegral (fun x ↦ c • ω x) γ h.choose_spec.smul.curveIntegralExists =
      c • curveIntegral ω γ :=
  curveIntegral_smul h

end Algebra

section FDeriv

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {a : E} {f : E → F} {s : Set E} {ω : E → E →L[𝕜] F}

/-!
### Derivative of the curve integral w.r.t. the right endpoint

In this section we prove that the integral of `ω` along `[a -[ℝ] b]`, as a function of `b`,
has derivative `ω a` at `b = a`.
We provide several versions of this theorem, for `HasFDerivWithinAt` and `HasFDerivAt`,
as well as for continuity near a point and for continuity on the whole set or space.

Note that we take the derivative at the left endpoint of the segment.
Similar facts about the derivative at a different point are true
provided that `ω` is a closed 1-form, as shown in `CurveIntegral.Poincare`.
-/

/-- If `f` gives the integrals from `a` to nearby points within a convex set, its derivative
at `a` within this set is the one-form at `a`. -/
theorem HasFDerivWithinAt.curveIntegral_segment_source' (hs : Convex ℝ s)
    (hω : ContinuousWithinAt ω s a) (ha : a ∈ s)
    (hf : ∀ᶠ b in 𝓝[s] a, HasCurveIntegral ω (.segment a b) (f b)) :
    HasFDerivWithinAt f (ω a) s a := by
  have h₀ : f a = 0 := by
    have h := hf.self_of_nhdsWithin ha
    rw [Path.segment_same] at h
    exact h.unique (HasCurveIntegral.refl ω a)
  simp only [hasFDerivWithinAt_iff_isLittleO, h₀, sub_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ₀, hδ⟩ : ∃ δ > 0, ball a δ ∩ s ⊆ {z | dist (ω z) (ω a) ≤ ε} :=
    Metric.mem_nhdsWithin_iff.mp (hω.eventually <| closedBall_mem_nhds _ hε)
  filter_upwards [hf, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds a hδ₀)] with b hb hbs hba
  have hsub : [a -[ℝ] b] ⊆ ball a δ ∩ s :=
    ((convex_ball _ _).inter hs).segment_subset ⟨mem_ball_self hδ₀, ha⟩ ⟨hba, hbs⟩
  have hi := hb.sub (HasCurveIntegral.segment_const (ω a) a b)
  simp only [id_eq]
  rw [← hi.curveIntegral_eq]
  refine norm_curveIntegral_segment_le (fun z hz ↦ ?_) hi.curveIntegralExists
  simpa [dist_eq_norm] using (show dist (ω z) (ω a) ≤ ε from hδ (hsub hz))

/-- The integral of `ω` along `[a -[ℝ] b]`, as a function of `b`, has derivative `ω a` at `b = a`.
This is a `HasFDerivWithinAt` version assuming that `ω` is continuous on `s`. -/
theorem HasFDerivWithinAt.curveIntegral_segment_source (hs : Convex ℝ s) (hω : ContinuousOn ω s)
    (ha : a ∈ s) (hf : ∀ᶠ b in 𝓝[s] a, HasCurveIntegral ω (.segment a b) (f b)) :
    HasFDerivWithinAt f (ω a) s a :=
  .curveIntegral_segment_source' hs (hω a ha) ha hf

/-- The derivative with respect to the endpoint at the base point of a segment integral. -/
theorem HasFDerivAt.curveIntegral_segment_source' (hω : ContinuousAt ω a)
    (hf : ∀ᶠ b in 𝓝 a, HasCurveIntegral ω (.segment a b) (f b)) :
    HasFDerivAt f (ω a) a :=
  (HasFDerivWithinAt.curveIntegral_segment_source' convex_univ hω.continuousWithinAt (mem_univ _)
    (by simpa only [nhdsWithin_univ] using hf)).hasFDerivAt_of_univ

/-- The integral of `ω` along `[a -[ℝ] b]`, as a function of `b`, has derivative `ω a` at `b = a`.
This is a `HasFDerivAt` version assuming that `ω` is continuous on the whole space. -/
theorem HasFDerivAt.curveIntegral_segment_source (hω : Continuous ω)
    (hf : ∀ᶠ b in 𝓝 a, HasCurveIntegral ω (.segment a b) (f b)) :
    HasFDerivAt f (ω a) a :=
  .curveIntegral_segment_source' hω.continuousAt hf

end FDeriv
