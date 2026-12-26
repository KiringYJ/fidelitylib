/-
Copyright (c) 2021 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.EvaluateMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Continuity

/-!
# Integral over a circle in `ℂ`

In this file we define `∮ z in C(c, R), f z` to be the integral $\oint_{|z-c|=|R|} f(z)\,dz$ and
prove its basic properties in a complex normed space. Evaluation requires the integral of
the derivative-weighted angular function to exist in that target. Completeness suffices to
derive this from circle integrability.

## Main definitions

* `CircleIntegrable f c R` means that `f ∘ circleMap c R` is integrable on `[0, 2π]`.
* `HasCircleIntegral f v c R` specifies the path integral in the original target.
  The checked value `circleIntegral f c R` requires `CircleIntegralExists f c R`.
* `circleIntegralOn` uses exactly the angles where the integrand is defined.
* The coefficient of degree $n$ in `cauchyPowerSeries f c R` is
  $\frac{1}{2πi}\oint_{|z-c|=|R|}(z-c)^{-n-1} f(z)\,dz$.
  Its domain requires all these coefficients to belong to the target.

## Main statements

* `circleIntegralOnExists_cauchyIntegralKernel_iff` identifies target-valued existence of
  the Cauchy integral at a point of the disc with summability there, given the coefficients.
* `hasFPowerSeriesOn_cauchy_integral` gives the power series on the disc when all these values
  exist. Circle integrability suffices for both conditions when the target is complete.
* `circleIntegral.not_circleIntegralOnExists_sub_zpow` rules out a pole on a nonzero circle.
  The radius-zero path always integrates to zero.
* `circleIntegral.integral_sub_zpow_of_ne` computes the integral of $(z-w)^n$ as zero when
  $n ≠ -1$ and the integral exists.
* `circleIntegral.integral_sub_inv_of_mem_ball` computes the integral of $(z-w)^{-1}$ as
  $2πi$ for $|w-c| < R$.

## Notation

- `∮ z in C(c, R), f z`: notation for the integral $\oint_{|z-c|=|R|} f(z)\,dz$, defined as
  $\int_{0}^{2π}(c + Re^{θ i})' f(c+Re^{θ i})\,dθ$.

## Tags

integral, circle, Cauchy integral
-/

@[expose] public section

variable {E : Type*} [NormedAddCommGroup E]

noncomputable section

open scoped Real NNReal Interval Pointwise Topology

open Complex MeasureTheory TopologicalSpace Metric Function Set Filter Asymptotics

/-!
### Facts about `circleMap`
-/

/-- The range of `circleMap c R` is the circle with center `c` and radius `|R|`. -/
@[simp]
theorem range_circleMap (c : ℂ) (R : ℝ) : range (circleMap c R) = sphere c |R| :=
  calc
    range (circleMap c R) = c +ᵥ R • range fun θ : ℝ => exp (θ * I) := by
      simp +unfoldPartialApp only [← image_vadd, ← image_smul, ← range_comp,
        vadd_eq_add, circleMap, comp_def, real_smul]
    _ = sphere c |R| := by
      rw [range_exp_mul_I, smul_sphere R 0 zero_le_one]
      simp

/-- The image of `(0, 2π]` under `circleMap c R` is the circle with center `c` and radius `|R|`. -/
@[simp]
theorem image_circleMap_Ioc (c : ℂ) (R : ℝ) : circleMap c R '' Ioc 0 (2 * π) = sphere c |R| := by
  rw [← range_circleMap, ← (periodic_circleMap c R).image_Ioc Real.two_pi_pos 0, zero_add]

theorem hasDerivAt_circleMap (c : ℂ) (R : ℝ) (θ : ℝ) :
    HasDerivAt (circleMap c R) (circleMap 0 R θ * I) θ := by
  simpa only [mul_assoc, one_mul, ofRealCLM_apply, circleMap, ofReal_one, zero_add]
    using! (((ofRealCLM.hasDerivAt (x := θ)).mul_const I).cexp.const_mul (R : ℂ)).const_add c

theorem differentiable_circleMap (c : ℂ) (R : ℝ) : Differentiable ℝ (circleMap c R) := fun θ =>
  (hasDerivAt_circleMap c R θ).differentiableAt

/-- The circleMap is real analytic. -/
@[fun_prop]
theorem analyticOnNhd_circleMap (c : ℂ) (R : ℝ) {u : Set ℝ} :
    AnalyticOnNhd ℝ (circleMap c R) u := by
  intro z hz
  apply analyticAt_const.add
  apply analyticAt_const.mul
  rw [← Function.comp_def]
  apply analyticAt_cexp.restrictScalars.comp ((ofRealCLM.analyticAt z).mul (by fun_prop))

/-- The circleMap is continuously differentiable. -/
theorem contDiff_circleMap (c : ℂ) (R : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (circleMap c R) :=
  (analyticOnNhd_circleMap c R).contDiff

@[continuity, fun_prop]
theorem continuous_circleMap (c : ℂ) (R : ℝ) : Continuous (circleMap c R) :=
  (differentiable_circleMap c R).continuous

@[fun_prop]
theorem measurable_circleMap (c : ℂ) (R : ℝ) : Measurable (circleMap c R) :=
  (continuous_circleMap c R).measurable

@[simp]
theorem deriv_circleMap (c : ℂ) (R : ℝ) (θ : ℝ) : deriv (circleMap c R) θ = circleMap 0 R θ * I :=
  (hasDerivAt_circleMap _ _ _).deriv

theorem deriv_circleMap_eq_zero_iff {c : ℂ} {R : ℝ} {θ : ℝ} :
    deriv (circleMap c R) θ = 0 ↔ R = 0 := by simp [I_ne_zero]

theorem deriv_circleMap_ne_zero {c : ℂ} {R : ℝ} {θ : ℝ} (hR : R ≠ 0) :
    deriv (circleMap c R) θ ≠ 0 :=
  mt deriv_circleMap_eq_zero_iff.1 hR

theorem lipschitzWith_circleMap (c : ℂ) (R : ℝ) : LipschitzWith (Real.nnabs R) (circleMap c R) :=
  lipschitzWith_of_nnnorm_deriv_le (differentiable_circleMap _ _) fun θ =>
    NNReal.coe_le_coe.1 <| by simp

theorem continuous_circleMap_inv {R : ℝ} {z w : ℂ} (hw : w ∈ ball z R) :
    Continuous (fun θ ↦ Checked.inv (circleMap z R θ - w)
      (sub_ne_zero.mpr (circleMap_ne_mem_ball hw θ)).isUnit) :=
  ((continuous_circleMap z R).sub continuous_const).fun_inv₀

theorem circleMap_preimage_codiscrete {c : ℂ} {R : ℝ} (hR : R ≠ 0) :
    map (circleMap c R) (codiscrete ℝ) ≤ codiscreteWithin (sphere c |R|) := by
  intro s hs
  apply (analyticOnNhd_circleMap c R).preimage_mem_codiscreteWithin
  · intro x hx
    by_contra hCon
    obtain ⟨a, ha⟩ := eventuallyConst_iff_exists_eventuallyEq.1 hCon
    exact deriv_circleMap_ne_zero (θ := x) hR (ha.deriv_eq.trans (deriv_const x a))
  · rwa [Set.image_univ, range_circleMap]

theorem circleMap_neg_radius {r x : ℝ} {c : ℂ} :
    circleMap c (-r) x = circleMap c r (x + π) := by
  simp [circleMap, add_mul, Complex.exp_add]

/-!
### Integrability of a function on a circle
-/

/-- We say that a function `f : ℂ → E` is integrable on the circle with center `c` and radius `R` if
the function `f ∘ circleMap c R` is integrable on `[0, 2π]`.

Note that the actual function used in the definition of `circleIntegral` is
`(deriv (circleMap c R) θ) • f (circleMap c R θ)`. Integrability of this function is equivalent
to integrability of `f ∘ circleMap c R` whenever `R ≠ 0`. -/
@[fun_prop]
def CircleIntegrable (f : ℂ → E) (c : ℂ) (R : ℝ) : Prop :=
  IntervalIntegrable (fun θ : ℝ ↦ f (circleMap c R θ)) volume 0 (2 * π)

/-- The angles in one turn of a circle whose images belong to the domain `s`. -/
def circleAngles (s : Set ℂ) (c : ℂ) (R : ℝ) : Set ℝ :=
  Icc 0 (2 * π) ∩ circleMap c R ⁻¹' s

/-- Integrability on the part of a circle in the integrand's domain. The angular
domain itself must be null-measurable for its subtype measure to give the trace. -/
def CircleIntegrableOn {s : Set ℂ} (f : s → E) (c : ℂ) (R : ℝ) : Prop :=
  NullMeasurableSet (circleAngles s c R) volume ∧
    Integrable (fun θ : circleAngles s c R ↦ f ⟨circleMap c R θ.val, θ.2.2⟩)
      (volume.comap Subtype.val)

theorem measurableSet_circleAngles {s : Set ℂ} (hs : MeasurableSet s) (c : ℂ) (R : ℝ) :
    MeasurableSet (circleAngles s c R) :=
  measurableSet_Icc.inter (hs.preimage (measurable_circleMap c R))

theorem measurableSet_circleAngles_zero_radius (s : Set ℂ) (c : ℂ) :
    MeasurableSet (circleAngles s c 0) := by
  by_cases hc : c ∈ s
  · rw [show circleAngles s c 0 = Icc 0 (2 * π) by ext θ; simp [circleAngles, hc] ]
    exact measurableSet_Icc
  · rw [show circleAngles s c 0 = ∅ by ext θ; simp [circleAngles, hc] ]
    exact MeasurableSet.empty

theorem circleIntegrableOn_iff_integrableOn {s : Set ℂ} (f : ℂ → E) (c : ℂ) (R : ℝ) :
    CircleIntegrableOn (fun z : s ↦ f z.val) c R ↔
      NullMeasurableSet (circleAngles s c R) volume ∧
      IntegrableOn (fun θ ↦ f (circleMap c R θ)) (circleAngles s c R) :=
  and_congr_right fun hs ↦
    (integrableOn_iff_comap_subtypeVal₀ (f := fun θ ↦ f (circleMap c R θ)) hs).symm

theorem circleIntegrable_def (f : ℂ → E) (c : ℂ) (R : ℝ) : CircleIntegrable f c R ↔
    IntervalIntegrable (fun θ : ℝ ↦ f (circleMap c R θ)) volume 0 (2 * π) := Iff.rfl

@[simp, fun_prop]
theorem circleIntegrable_const (a : E) (c : ℂ) (R : ℝ) : CircleIntegrable (fun _ => a) c R :=
  intervalIntegrable_const

@[fun_prop]
theorem circleIntegrable_id (c : ℂ) (R : ℝ) : CircleIntegrable (fun z => z) c R :=
  (continuous_circleMap c R).intervalIntegrable 0 (2 * π)

namespace CircleIntegrable

variable {f g : ℂ → E} {c : ℂ} {R : ℝ} {A : Type*} [NormedRing A] {a : A}

/--
Analogue of `IntervalIntegrable.abs`: If a real-valued function `f` is circle integrable, then so is
`|f|`.
-/
@[to_fun (attr := fun_prop)]
theorem abs {f : ℂ → ℝ} (hf : CircleIntegrable f c R) :
    CircleIntegrable |f| c R := IntervalIntegrable.abs hf

@[to_fun (attr := fun_prop)]
theorem add (hf : CircleIntegrable f c R) (hg : CircleIntegrable g c R) :
    CircleIntegrable (f + g) c R :=
  IntervalIntegrable.add hf hg

@[to_fun (attr := fun_prop)]
theorem sub (hf : CircleIntegrable f c R) (hg : CircleIntegrable g c R) :
    CircleIntegrable (f - g) c R :=
  IntervalIntegrable.sub hf hg

/-- Sums of circle integrable functions are circle integrable. -/
@[to_fun (attr := fun_prop)]
protected theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → E}
    (h : ∀ i ∈ s, CircleIntegrable (f i) c R) :
    CircleIntegrable (∑ i ∈ s, f i) c R := by
  rw [CircleIntegrable, (by aesop : (fun θ ↦ (∑ i ∈ s, f i) (circleMap c R θ))
    = ∑ i ∈ s, fun θ ↦ f i (circleMap c R θ))] at *
  exact IntervalIntegrable.sum s h

/-- `finsum`s of circle integrable functions are circle integrable. -/
@[fun_prop]
protected theorem finsum {ι : Type*} {f : ι → ℂ → E} (hf : Function.HasFiniteSupport f)
    (h : ∀ i, CircleIntegrable (f i) c R) :
    CircleIntegrable (∑ᶠ i, f i) c R := by
  rw [finsum_eq_sum f hf]
  exact CircleIntegrable.sum _ fun i _ ↦ h i

@[to_fun (attr := fun_prop)]
nonrec theorem neg (hf : CircleIntegrable f c R) : CircleIntegrable (-f) c R :=
  hf.neg

/-- If `f` is circle integrable, then so are its scalar multiples. -/
@[to_fun (attr := fun_prop) const_fun_smul]
theorem const_smul {f : ℂ → A} (h : CircleIntegrable f c R) : CircleIntegrable (a • f) c R :=
  IntervalIntegrable.const_mul h _

variable
  {𝕜 F : Type*} [NormedRing 𝕜] [NormedAddCommGroup F] [Module 𝕜 F] [NormSMulClass 𝕜 F]

/--
If `g` is continuous on the circle `sphere c |R|` and `f` is circle integrable, then `g • f` is
circle integrable.
-/
@[to_fun (attr := fun_prop)]
theorem continuousOn_smul {f : ℂ → F} {g : ℂ → 𝕜} (hf : CircleIntegrable f c R)
    (hg : ContinuousOn g (sphere c |R|)) :
    CircleIntegrable (g • f) c R :=
  IntervalIntegrable.continuousOn_smul hf
    (hg.comp (by fun_prop) (fun x hx ↦ circleMap_mem_sphere' c R x))

/--
If `f` is circle integrable and `g` is continuous on the circle `sphere c |R|`, then `f • g` is
circle integrable.
-/
@[to_fun (attr := fun_prop)]
theorem smul_continuousOn {f : ℂ → 𝕜} {g : ℂ → F} (hf : CircleIntegrable f c R)
    (hg : ContinuousOn g (sphere c |R|)) :
    CircleIntegrable (f • g) c R :=
  IntervalIntegrable.smul_continuousOn hf
    (hg.comp (by fun_prop) (fun x hx ↦ circleMap_mem_sphere' c R x))

/--
If `g` is continuous on the circle `sphere c |R|` and `f` is circle integrable, then `g * f` is
circle integrable.
-/
@[to_fun (attr := fun_prop)]
theorem continuousOn_mul {f g : ℂ → 𝕜} (hf : CircleIntegrable f c R)
    (hg : ContinuousOn g (sphere c |R|)) :
    CircleIntegrable (g * f) c R :=
  IntervalIntegrable.continuousOn_mul hf
    (hg.comp (by fun_prop) (fun x hx ↦ circleMap_mem_sphere' c R x))

/--
If `f` is circle integrable and `g` is continuous on the circle `sphere c |R|`, then `f * g` is
circle integrable.
-/
@[to_fun (attr := fun_prop)]
theorem mul_continuousOn {f g : ℂ → 𝕜} (hf : CircleIntegrable f c R)
    (hg : ContinuousOn g (sphere c |R|)) :
    CircleIntegrable (f * g) c R :=
  IntervalIntegrable.mul_continuousOn hf
    (hg.comp (by fun_prop) (fun x hx ↦ circleMap_mem_sphere' c R x))

@[deprecated (since := "2026-07-01")] alias smul_of_continuousOn := continuousOn_smul
@[deprecated (since := "2026-07-01")] alias mul_of_continuousOn := continuousOn_mul
@[deprecated (since := "2026-07-01")] alias fun_smul_of_continuousOn := fun_continuousOn_smul
@[deprecated (since := "2026-07-01")] alias fun_mul_of_continuousOn := fun_continuousOn_mul

/-- The function we actually integrate over `[0, 2π]` in the definition of `circleIntegral` is
integrable. -/
theorem out [NormedSpace ℂ E] (hf : CircleIntegrable f c R) :
    IntervalIntegrable (fun θ : ℝ => deriv (circleMap c R) θ • f (circleMap c R θ)) volume 0
      (2 * π) := by
  simp only [CircleIntegrable, deriv_circleMap, intervalIntegrable_iff] at *
  refine (hf.norm.const_mul |R|).mono' ?_ ?_
  · exact ((continuous_circleMap _ _).aestronglyMeasurable.mul_const I).smul hf.aestronglyMeasurable
  · simp [norm_smul]

end CircleIntegrable

@[simp]
theorem circleIntegrable_zero_radius {f : ℂ → E} {c : ℂ} : CircleIntegrable f c 0 := by
  simp [CircleIntegrable]

/--
Circle integrability depends only on the restriction of the function to the sphere.
-/
theorem circleIntegrable_congr {c : ℂ} {R : ℝ} {f₁ f₂ : ℂ → E}
    (hf : Set.EqOn f₁ f₂ (sphere c |R|)) :
    CircleIntegrable f₁ c R ↔ CircleIntegrable f₂ c R :=
  intervalIntegrable_congr fun x _ ↦ hf (circleMap_mem_sphere' c R x)

@[deprecated (since := "2026-04-26")] alias crcleIntegrable_congr := circleIntegrable_congr

/--
Circle integrability is invariant when taking negative radius.
-/
@[simp] theorem circleIntegrable_neg_radius {c : ℂ} {R : ℝ} {f : ℂ → E} :
    CircleIntegrable f c (-R) ↔ CircleIntegrable f c R := by
  unfold CircleIntegrable
  rw [intervalIntegrable_congr (f := fun θ ↦ f (circleMap c (-R) θ))
    (g := fun θ ↦ (f ∘ (circleMap c R)) (θ + π)) (fun _ _ ↦ by simp [circleMap_neg_radius]),
    IntervalIntegrable.comp_add_right_iff (c := π), add_comm (2 * π) π]
  simpa using! ((periodic_circleMap c R).comp f).intervalIntegrable_iff (t₂ := 0)

/-- Circle integrability is invariant when functions change along discrete sets. -/
theorem CircleIntegrable.congr_codiscreteWithin {c : ℂ} {R : ℝ} {f₁ f₂ : ℂ → E}
    (hf : f₁ =ᶠ[codiscreteWithin (sphere c |R|)] f₂) (hf₁ : CircleIntegrable f₁ c R) :
    CircleIntegrable f₂ c R := by
  by_cases hR : R = 0
  · simp [hR]
  apply (intervalIntegrable_congr_codiscreteWithin _).1 hf₁
  rw [eventuallyEq_iff_exists_mem]
  exact ⟨(circleMap c R)⁻¹' {z | f₁ z = f₂ z},
    codiscreteWithin_mono (by simp only [Set.subset_univ]) (circleMap_preimage_codiscrete hR hf),
    by tauto⟩

/-- Circle integrability is invariant when functions change along discrete sets. -/
theorem circleIntegrable_congr_codiscreteWithin {c : ℂ} {R : ℝ} {f₁ f₂ : ℂ → E}
    (hf : f₁ =ᶠ[codiscreteWithin (sphere c |R|)] f₂) :
    CircleIntegrable f₁ c R ↔ CircleIntegrable f₂ c R :=
  ⟨(CircleIntegrable.congr_codiscreteWithin hf ·),
    (CircleIntegrable.congr_codiscreteWithin hf.symm ·)⟩

theorem circleIntegrable_iff [NormedSpace ℂ E] {f : ℂ → E} {c : ℂ} (R : ℝ) :
    CircleIntegrable f c R ↔ IntervalIntegrable (fun θ : ℝ =>
      deriv (circleMap c R) θ • f (circleMap c R θ)) volume 0 (2 * π) := by
  by_cases h₀ : R = 0
  · rw [h₀]
    simp only [deriv_circleMap]
    simp [circleMap]
  refine ⟨fun h => h.out, fun h => ?_⟩
  simp only [CircleIntegrable, intervalIntegrable_iff, deriv_circleMap] at h ⊢
  refine (h.norm.const_mul |R|⁻¹).mono' ?_ ?_
  · have H (θ : ℝ) : IsUnit (circleMap 0 R θ * I) :=
      (show circleMap 0 R θ * I ≠ 0 by simp [h₀, I_ne_zero]).isUnit
    have hc : Continuous (fun θ ↦ Checked.inv (circleMap 0 R θ * I) (H θ)) :=
      ((continuous_circleMap 0 R).mul continuous_const).fun_inv₀
    simpa only [inv_smul_smul₀] using
      hc.aestronglyMeasurable.fun_smul h.aestronglyMeasurable
  · simp [norm_smul]

@[fun_prop]
theorem ContinuousOn.circleIntegrable' {f : ℂ → E} {c : ℂ} {R : ℝ}
    (hf : ContinuousOn f (sphere c |R|)) : CircleIntegrable f c R :=
  (hf.comp_continuous (continuous_circleMap _ _) (circleMap_mem_sphere' _ _)).intervalIntegrable _ _

theorem ContinuousOn.circleIntegrable {f : ℂ → E} {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : ContinuousOn f (sphere c R)) : CircleIntegrable f c R :=
  ContinuousOn.circleIntegrable' <| (abs_of_nonneg hR).symm ▸ hf

/-- The function `fun z ↦ (z - w) ^ n`, `n : ℤ`, is circle integrable on the circle with center `c`
and radius `|R|` if and only if `R = 0` or `0 ≤ n`, or `w` does not belong to this circle. -/
@[simp]
theorem circleIntegrable_sub_zpow_iff {c w : ℂ} {R : ℝ} {n : ℤ} :
    CircleIntegrableOn (fun z : {z : ℂ | n < 0 → z ≠ w} ↦
      Checked.zpow (z.val - w) n (fun hn ↦ (sub_ne_zero.mpr (z.2 hn)).isUnit)) c R ↔
        R = 0 ∨ 0 ≤ n ∨ w ∉ sphere c |R| := by
  let S : Set ℂ := {z | n < 0 → z ≠ w}
  let g : S → ℂ := fun z ↦ Checked.zpow (z.val - w) n
    fun hn ↦ (sub_ne_zero.mpr (z.2 hn)).isUnit
  let G : ℂ → ℂ := Function.extend Subtype.val g 0
  have hG (z : S) : G z.val = g z := Subtype.val_injective.extend_apply _ _ _
  have hg : Continuous g := (continuous_subtype_val.sub continuous_const).zpow₀ n
  have hS : MeasurableSet S := by
    by_cases hn : n < 0
    · have hset : S = {w}ᶜ := by ext z; simp [S, hn]
      rw [hset]
      exact (measurableSet_singleton w).compl
    · simp [S, hn]
  have hparam := measurableSet_circleAngles hS c R
  change CircleIntegrableOn g c R ↔ _
  have hiff : CircleIntegrableOn g c R ↔
      IntegrableOn (G ∘ circleMap c R) (circleAngles S c R) := by
    rw [CircleIntegrableOn, and_iff_right hparam.nullMeasurableSet,
      integrableOn_iff_comap_subtypeVal hparam]
    exact integrable_congr (Eventually.of_forall fun θ ↦
      (hG ⟨circleMap c R θ.val, θ.2.2⟩).symm)
  rw [hiff]
  constructor
  · intro hint
    by_contra! h
    obtain ⟨hR, hn, hw⟩ := h
    have hparams : circleAngles S c R =ᵐ[volume] Icc 0 (2 * π) := by
      have hcount : (circleMap c R ⁻¹' {w}).Countable :=
        (countable_singleton _).preimage_circleMap c hR
      filter_upwards [hcount.ae_notMem volume] with θ hθ
      have hθ' : circleMap c R θ ≠ w := hθ
      simp [circleAngles, S, hθ']
    have hint' : IntervalIntegrable (G ∘ circleMap c R) volume 0 (2 * π) := by
      rwa [intervalIntegrable_iff_integrableOn_Icc_of_le Real.two_pi_pos.le, IntegrableOn,
        ← Measure.restrict_congr_set hparams]
    rw [← image_circleMap_Ioc] at hw
    obtain ⟨θ, hθ, hw⟩ := hw
    replace hθ : θ ∈ [[0, 2 * π]] := Icc_subset_uIcc (Ioc_subset_Icc_self hθ)
    refine not_intervalIntegrable_of_sub_inv_isBigO_punctured ?_ Real.two_pi_pos.ne hθ hint'
    let f : ℝ → ℂ := fun θ' ↦ circleMap c R θ' - w
    have hf : ∀ᶠ θ' in 𝓝[≠] θ, f θ' ∈ ball (0 : ℂ) 1 \ {0} := by
      suffices ∀ᶠ z in 𝓝[≠] circleMap c R θ, z - circleMap c R θ ∈ ball (0 : ℂ) 1 \ {0} from
        by simpa only [f, hw] using
          ((differentiable_circleMap c R θ).hasDerivAt.tendsto_nhdsNE
            (deriv_circleMap_ne_zero hR)).eventually this
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ zero_lt_one)]
      simp_all [dist_eq, sub_eq_zero]
    obtain ⟨C, hC₀, hC⟩ := ((hasDerivAt_circleMap c R θ).isBigO_sub.mono inf_le_left).exists_pos
    have hval : Tendsto (Subtype.val : {t : ℝ // t ≠ θ} → ℝ)
        (comap Subtype.val (𝓝[≠] θ)) (𝓝[≠] θ) := tendsto_comap
    refine IsBigO.of_bound C ?_
    filter_upwards [hval.eventually hf, hval.eventually hC.bound] with t ht hbound
    have ht0 : 0 < ‖f t.val‖ := norm_pos_iff.mpr ht.2
    have ht1 : ‖f t.val‖ < 1 := by simpa [mem_ball, dist_zero_right] using ht.1
    have htw : circleMap c R t.val ≠ w := sub_ne_zero.mp ht.2
    have htθ : IsUnit ‖t.val - θ‖ := (norm_ne_zero_iff.mpr (sub_ne_zero.mpr t.2)).isUnit
    have hrec : Checked.inv ‖t.val - θ‖ htθ ≤ C / ‖f t.val‖ := by
      rw [le_div_iff₀ ht0]
      have hbound' : ‖f t.val‖ ≤ C * ‖t.val - θ‖ := by
        simpa only [f, hw, id_eq] using hbound
      calc
        _ ≤ Checked.inv ‖t.val - θ‖ htθ * (C * ‖t.val - θ‖) :=
          mul_le_mul_of_nonneg_left hbound' (inv_nonneg.mpr (norm_nonneg _))
        _ = C := by rw [mul_left_comm, inv_mul_cancel₀, mul_one]
    have hpow : (‖f t.val‖ ^ (-1 : ℤ)) ≤ ‖f t.val‖ ^ n :=
      (zpow_right_strictAnti₀ ht0 ht1).antitone (by omega)
    simp only [Function.comp_apply, hG ⟨circleMap c R t.val, fun _ ↦ htw⟩, g, norm_inv, norm_zpow]
    exact hrec.trans <| by
      simpa only [div_eq_mul_inv₀, zpow_neg_one₀] using mul_le_mul_of_nonneg_left hpow hC₀.le
  · intro H
    suffices IntervalIntegrable (G ∘ circleMap c R) volume 0 (2 * π) from
      ((intervalIntegrable_iff_integrableOn_Icc_of_le Real.two_pi_pos.le).mp this).mono_set
        inter_subset_left
    rcases H with rfl | H
    · simp [Function.comp_def]
    have hmap (θ : ℝ) : circleMap c R θ ∈ S := fun hn ↦
      ne_of_mem_of_not_mem (circleMap_mem_sphere' c R θ) (H.resolve_left hn.not_ge)
    let j (θ : ℝ) : S := ⟨circleMap c R θ, hmap θ⟩
    have hj : Continuous j := (continuous_circleMap c R).subtype_mk hmap
    simpa only [show (g ∘ j) = G ∘ circleMap c R from
      funext fun θ ↦ (hG (j θ)).symm] using (hg.comp hj).intervalIntegrable 0 (2 * π)

@[simp]
theorem circleIntegrable_sub_inv_iff {c w : ℂ} {R : ℝ} :
    CircleIntegrableOn (fun z : ({w}ᶜ : Set ℂ) ↦
      Checked.inv (z.val - w) (sub_ne_zero.mpr z.2).isUnit) c R ↔
        R = 0 ∨ w ∉ sphere c |R| := by
  let S : Set ℂ := {z | (-1 : ℤ) < 0 → z ≠ w}
  have hset : S = {w}ᶜ := by ext z; simp [S]
  let g (z : ({w}ᶜ : Set ℂ)) := Checked.inv (z.val - w) (sub_ne_zero.mpr z.2).isUnit
  let G : ℂ → ℂ := Function.extend Subtype.val g 0
  have hG (z : ({w}ᶜ : Set ℂ)) : G z.val = g z := Subtype.val_injective.extend_apply _ _ _
  have hpow : (fun z : S ↦
      Checked.zpow (z.val - w) (-1) (fun hn ↦ (sub_ne_zero.mpr (z.2 hn)).isUnit)) =
      fun z : S ↦ G z.val := by
    funext z
    simpa only [g, zpow_neg_one₀] using (hG ⟨z.val, z.2 (by decide)⟩).symm
  have h := circleIntegrable_sub_zpow_iff (c := c) (w := w) (R := R) (n := -1)
  change CircleIntegrableOn (fun z : S ↦
    Checked.zpow (z.val - w) (-1) (fun hn ↦ (sub_ne_zero.mpr (z.2 hn)).isUnit)) c R ↔ _ at h
  rw [hpow, circleIntegrableOn_iff_integrableOn G c R, hset] at h
  change CircleIntegrableOn g c R ↔ _
  rw [← funext hG, circleIntegrableOn_iff_integrableOn G c R]
  simpa only [show ¬ (0 : ℤ) ≤ -1 by decide, false_or] using h

variable [NormedSpace ℂ E]

/-- If `f` is circle integrable and `w` does not lie on the circle, then
`fun z ↦ (z - w) ^ n • f z` is circle integrable for every `n : ℤ`. -/
theorem CircleIntegrable.sub_zpow_smul {f : ℂ → E} {c w : ℂ} {R : ℝ} (n : ℤ)
    (hf : CircleIntegrable f c R) (hw : w ∉ sphere c |R|) :
    CircleIntegrableOn (fun z : {z : ℂ | n < 0 → z ≠ w} ↦
      Checked.zpow (z.val - w) n (fun hn ↦ (sub_ne_zero.mpr (z.2 hn)).isUnit) • f z.val) c R := by
  have hmap (θ : ℝ) : circleMap c R θ ≠ w :=
    ne_of_mem_of_not_mem (circleMap_mem_sphere' _ _ _) hw
  let g (θ : ℝ) := Checked.zpow (circleMap c R θ - w) n
    (fun _ ↦ (sub_ne_zero.mpr (hmap θ)).isUnit) • f (circleMap c R θ)
  have hg : IntervalIntegrable g volume 0 (2 * π) :=
    ((circleIntegrable_def _ _ _).mp hf).continuousOn_smul <|
      ((continuous_circleMap _ _).sub continuous_const).continuousOn.zpow₀ n
  have hset : circleAngles {z : ℂ | n < 0 → z ≠ w} c R = Icc 0 (2 * π) := by
    ext θ
    simp [circleAngles, hmap]
  refine ⟨(hset.symm ▸ measurableSet_Icc : MeasurableSet _).nullMeasurableSet, ?_⟩
  exact (integrableOn_iff_comap_subtypeVal (hset.symm ▸ measurableSet_Icc)).mp
    (hset.symm ▸ (intervalIntegrable_iff_integrableOn_Icc_of_le Real.two_pi_pos.le).mp hg)

namespace MeasureTheory

variable {c : ℂ} {R : ℝ} {v w : E} {f : ℂ → E} {s : Set ℂ} {g : s → E}

/-- The target-valued path integral over one positively oriented turn. -/
def HasCircleIntegral (f : ℂ → E) (v : E) (c : ℂ) (R : ℝ) : Prop :=
  HasIntervalIntegral (fun θ ↦ deriv (circleMap c R) θ • f (circleMap c R θ))
    v volume 0 (2 * π)

/-- The complex path integral exists in the original target. -/
def CircleIntegralExists (f : ℂ → E) (c : ℂ) (R : ℝ) : Prop :=
  ∃ v, HasCircleIntegral f v c R

theorem circleIntegralExists_iff :
    CircleIntegralExists f c R ↔ IntervalIntegralExists
      (fun θ ↦ deriv (circleMap c R) θ • f (circleMap c R θ)) volume 0 (2 * π) :=
  Iff.rfl

theorem HasCircleIntegral.unique (h : HasCircleIntegral f v c R)
    (h' : HasCircleIntegral f w c R) : v = w :=
  HasIntervalIntegral.unique h h'

theorem HasCircleIntegral.circleIntegrable (h : HasCircleIntegral f v c R) :
    CircleIntegrable f c R :=
  (circleIntegrable_iff R).mpr (HasIntervalIntegral.intervalIntegrable h)

theorem HasCircleIntegral.reverse (h : HasCircleIntegral f v c R) :
    HasIntervalIntegral (fun θ ↦ deriv (circleMap c R) θ • f (circleMap c R θ))
      (-v) volume (2 * π) 0 :=
  HasIntervalIntegral.symm h

theorem HasCircleIntegral.zero_radius : HasCircleIntegral f 0 c 0 := by
  rw [HasCircleIntegral, hasIntervalIntegral_iff_of_le Real.two_pi_pos.le]
  have hz (θ : ℝ) : deriv (circleMap c 0) θ = 0 := deriv_circleMap_eq_zero_iff.mpr rfl
  simp_rw [hz, zero_smul]
  exact HasBochnerIntegral.zero

@[simp]
theorem hasCircleIntegral_zero_radius_iff : HasCircleIntegral f v c 0 ↔ v = 0 :=
  ⟨fun h ↦ h.unique .zero_radius, fun h ↦ h.symm ▸ HasCircleIntegral.zero_radius⟩

/-- The path integral on the part of the circle belonging to `s`. Its angular preimage
in one turn must be null-measurable, even for the zero integrand. -/
def HasCircleIntegralOn {s : Set ℂ} (f : s → E) (v : E) (c : ℂ) (R : ℝ) : Prop :=
  NullMeasurableSet (circleAngles s c R) volume ∧
    HasBochnerIntegral (fun θ : circleAngles s c R ↦
      deriv (circleMap c R) θ.val • f ⟨circleMap c R θ.val, θ.2.2⟩) v (volume.comap Subtype.val)

/-- Existence of the path integral restricted to the integrand's domain. -/
def CircleIntegralOnExists {s : Set ℂ} (f : s → E) (c : ℂ) (R : ℝ) : Prop :=
  ∃ v, HasCircleIntegralOn f v c R

theorem circleIntegralOnExists_iff :
    CircleIntegralOnExists g c R ↔ NullMeasurableSet (circleAngles s c R) volume ∧
      BochnerIntegralExists (fun θ : circleAngles s c R ↦
        deriv (circleMap c R) θ.val • g ⟨circleMap c R θ.val, θ.2.2⟩) (volume.comap Subtype.val) :=
  ⟨fun ⟨v, hs, hv⟩ ↦ ⟨hs, v, hv⟩, fun ⟨hs, v, hv⟩ ↦ ⟨v, hs, hv⟩⟩

theorem HasCircleIntegralOn.unique (h : HasCircleIntegralOn g v c R)
    (h' : HasCircleIntegralOn g w c R) : v = w :=
  h.2.unique h'.2

theorem HasCircleIntegralOn.reverse (h : HasCircleIntegralOn g v c R) :
    HasBochnerIntegral (fun θ : circleAngles s c R ↦
      -deriv (circleMap c R) θ.val • g ⟨circleMap c R θ.val, θ.2.2⟩) (-v)
      (volume.comap Subtype.val) := by
  simpa only [neg_smul, Pi.neg_def] using h.2.neg

theorem HasCircleIntegralOn.zero_radius : HasCircleIntegralOn g 0 c 0 := by
  refine ⟨(measurableSet_circleAngles_zero_radius s c).nullMeasurableSet, ?_⟩
  have hz (θ : circleAngles s c 0) : deriv (circleMap c 0) θ.val = 0 := by
    exact deriv_circleMap_eq_zero_iff.mpr rfl
  simp_rw [hz, zero_smul]
  exact HasBochnerIntegral.zero

@[simp]
theorem hasCircleIntegralOn_zero_radius_iff : HasCircleIntegralOn g v c 0 ↔ v = 0 :=
  ⟨fun h ↦ h.unique .zero_radius, fun h ↦ h.symm ▸ HasCircleIntegralOn.zero_radius⟩


theorem HasCircleIntegral.circleIntegralExists (h : HasCircleIntegral f v c R) :
    CircleIntegralExists f c R := ⟨v, h⟩

theorem HasCircleIntegralOn.circleIntegralOnExists (h : HasCircleIntegralOn g v c R) :
    CircleIntegralOnExists g c R := ⟨v, h⟩

theorem _root_.CircleIntegrable.circleIntegralExists [CompleteSpace E]
    (hf : CircleIntegrable f c R) : CircleIntegralExists f c R :=
  circleIntegralExists_iff.mpr hf.out.intervalIntegralExists

theorem _root_.CircleIntegrableOn.circleIntegralOnExists [CompleteSpace E]
    (hg : CircleIntegrableOn g c R) : CircleIntegralOnExists g c R := by
  refine circleIntegralOnExists_iff.mpr ⟨hg.1, Integrable.bochnerIntegralExists ?_⟩
  simp only [deriv_circleMap]
  let u (θ : circleAngles s c R) := circleMap 0 R θ.val * Complex.I
  have hc : Continuous u :=
    ((continuous_circleMap 0 R).comp continuous_subtype_val).mul continuous_const
  exact hg.2.bdd_smul |R| hc.aestronglyMeasurable
    (ae_of_all _ fun θ ↦ by simp)

/-- Infer existence from the actual angular integrand or from circle integrability when the
codomain is complete. Radius zero is a genuine integral of zero. -/
syntax (name := circleIntegralExistsTac) "circle_integral_exists" : tactic

macro_rules
  | `(tactic| circle_integral_exists) => `(tactic| first
    | assumption
    | exact HasCircleIntegral.circleIntegralExists (by assumption)
    | exact HasCircleIntegral.zero_radius.circleIntegralExists
    | exact CircleIntegrable.circleIntegralExists (by assumption)
    | exact CircleIntegrable.circleIntegralExists (ContinuousOn.circleIntegrable' (by assumption))
    | exact circleIntegralExists_iff.mpr (by interval_integral_exists)
    | fail "expected a proof of CircleIntegralExists for this integrand, center and radius")

/-- Infer a restricted path integral using the measure on its actual angle domain. -/
syntax (name := circleIntegralOnExistsTac) "circle_integral_on_exists" : tactic

macro_rules
  | `(tactic| circle_integral_on_exists) => `(tactic| first
    | assumption
    | exact HasCircleIntegralOn.circleIntegralOnExists (by assumption)
    | with_reducible exact HasCircleIntegralOn.zero_radius.circleIntegralOnExists
    | exact CircleIntegrableOn.circleIntegralOnExists (by assumption)
    | refine circleIntegralOnExists_iff.mpr ⟨?_, ?_⟩
      · first
        | assumption
        | exact MeasurableSet.nullMeasurableSet (by assumption)
        | exact (measurableSet_circleAngles (by measurability) _ _).nullMeasurableSet
      · bochner_integral_exists
    | fail "expected a proof of CircleIntegralOnExists on the restricted circle")

end MeasureTheory

/-- The integral with respect to `dz` over one positively oriented turn. -/
def circleIntegral (f : ℂ → E) (c : ℂ) (R : ℝ)
    (h : CircleIntegralExists f c R := by circle_integral_exists) : E :=
  intervalIntegral (fun θ ↦ deriv (circleMap c R) θ • f (circleMap c R θ))
    0 (2 * π) volume (circleIntegralExists_iff.mp h)

/-- The integral along the part of the circle in the integrand's domain. -/
def circleIntegralOn {s : Set ℂ} (f : s → E) (c : ℂ) (R : ℝ)
    (h : CircleIntegralOnExists f c R := by circle_integral_on_exists) : E :=
  integral (volume.comap Subtype.val) (fun θ : circleAngles s c R ↦
    deriv (circleMap c R) θ.val • f ⟨circleMap c R θ.val, θ.2.2⟩)
    (circleIntegralOnExists_iff.mp h).2

/-- `∮ z in C(c, R), f z` is the circle integral $\oint_{|z-c|=|R|} f(z)\,dz$. -/
notation3 (prettyPrint := false) "∮ "(...)" in ""C("c", "R")"", "r:60:(scoped f =>
  circleIntegral f c R) => r

/-- Recover the usual circle binder from a checked integral. -/
@[app_unexpander circleIntegral]
meta def circleIntegralUnexpander : Lean.PrettyPrinter.Unexpander
  | `($_ (fun $z:ident ↦ $body) $c $R $_) => `(∮ $z:ident in C($c, $R), $body)
  | _ => throw ()

namespace MeasureTheory

variable {f : ℂ → E} {c : ℂ} {R : ℝ} {v : E} {s : Set ℂ} {g : s → E}

theorem CircleIntegralExists.hasCircleIntegral (h : CircleIntegralExists f c R) :
    HasCircleIntegral f (circleIntegral f c R h) c R :=
  h.choose_spec

theorem CircleIntegralOnExists.hasCircleIntegralOn (h : CircleIntegralOnExists g c R) :
    HasCircleIntegralOn g (circleIntegralOn g c R h) c R :=
  ⟨h.choose_spec.1, hasBochnerIntegral_integral (circleIntegralOnExists_iff.mp h).2⟩

theorem HasCircleIntegral.circleIntegral_eq (h : HasCircleIntegral f v c R) :
    circleIntegral f c R h.circleIntegralExists = v :=
  h.circleIntegralExists.hasCircleIntegral.unique h

theorem HasCircleIntegralOn.circleIntegralOn_eq (h : HasCircleIntegralOn g v c R) :
    circleIntegralOn g c R h.circleIntegralOnExists = v :=
  h.circleIntegralOnExists.hasCircleIntegralOn.unique h

end MeasureTheory

/-- Change between a restricted circle and its actual angular measure. -/
theorem hasCircleIntegralOn_iff {s : Set ℂ} (f : ℂ → E) (c : ℂ) (R : ℝ) {v : E} :
    HasCircleIntegralOn (fun z : s ↦ f z.val) v c R ↔
      NullMeasurableSet (circleAngles s c R) volume ∧
      HasBochnerIntegral (fun θ ↦ deriv (circleMap c R) θ • f (circleMap c R θ)) v
        (volume.restrict (circleAngles s c R)) :=
  and_congr_right fun hs ↦ hasBochnerIntegral_subtype_comap_iff₀ (v := v)
    (f := fun θ ↦ deriv (circleMap c R) θ id • f (circleMap c R θ)) hs

theorem circleIntegralOn_eq_integral {s : Set ℂ} (f : ℂ → E)
    (c : ℂ) (R : ℝ) (h : CircleIntegralOnExists (fun z : s ↦ f z.val) c R := by
      circle_integral_on_exists) :
    circleIntegralOn (fun z : s ↦ f z.val) c R h =
      integral (volume.restrict (circleAngles s c R))
        (fun θ ↦ deriv (circleMap c R) θ • f (circleMap c R θ))
        ((hasCircleIntegralOn_iff f c R).mp h.choose_spec).2.bochnerIntegralExists :=
  ((hasCircleIntegralOn_iff f c R).mp h.hasCircleIntegralOn).2.integral_eq.symm

theorem hasCircleIntegral_iff_Icc {f : ℂ → E} {c : ℂ} {R : ℝ} {v : E} :
    HasCircleIntegral f v c R ↔ HasBochnerIntegral
      (fun θ ↦ deriv (circleMap c R) θ • f (circleMap c R θ)) v
      (volume.restrict (Icc 0 (2 * π))) := by
  rw [HasCircleIntegral, hasIntervalIntegral_iff_of_le Real.two_pi_pos.le,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

theorem circleIntegral_def_Icc (f : ℂ → E) (c : ℂ) (R : ℝ)
    (h : CircleIntegralExists f c R := by circle_integral_exists) :
    circleIntegral f c R h = integral (volume.restrict (Icc 0 (2 * π)))
      (fun θ ↦ deriv (circleMap c R) θ • f (circleMap c R θ))
      (hasCircleIntegral_iff_Icc.mp h.choose_spec).bochnerIntegralExists :=
  (hasCircleIntegral_iff_Icc.mp h.hasCircleIntegral).integral_eq.symm

theorem MeasureTheory.HasCircleIntegral.restrict {s : Set ℂ}
    {f : ℂ → E} {c : ℂ} {R : ℝ} {v : E}
    (hf : HasCircleIntegral f v c R)
    (h : ∀ᵐ θ ∂volume.restrict (Icc 0 (2 * π)), circleMap c R θ ∈ s) :
    HasCircleIntegralOn (fun z : s ↦ f z.val) v c R := by
  have hset : circleAngles s c R =ᵐ[volume] Icc 0 (2 * π) := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp h] with θ hθ
    exact propext (and_iff_left_of_imp hθ)
  rw [hasCircleIntegralOn_iff]
  refine ⟨measurableSet_Icc.nullMeasurableSet.congr hset.symm, ?_⟩
  rw [Measure.restrict_congr_set hset]
  exact hasCircleIntegral_iff_Icc.mp hf

theorem circleIntegralOn_eq_circleIntegral {s : Set ℂ} (f : ℂ → E)
    (c : ℂ) (R : ℝ) (h : ∀ᵐ θ ∂volume.restrict (Icc 0 (2 * π)), circleMap c R θ ∈ s)
    (hf : CircleIntegralExists f c R := by circle_integral_exists) :
    circleIntegralOn (fun z : s ↦ f z.val) c R
      (hf.choose_spec.restrict h).circleIntegralOnExists = circleIntegral f c R hf :=
  (hf.hasCircleIntegral.restrict h).circleIntegralOn_eq

theorem hasCircleIntegralOn_iff_intervalIntegral {s : Set ℂ} {c : ℂ} {R : ℝ} {v : E}
    (f : s → E) (h : ∀ θ, circleMap c R θ ∈ s) :
    HasCircleIntegralOn f v c R ↔ HasIntervalIntegral
      (fun θ ↦ deriv (circleMap c R) θ • f ⟨circleMap c R θ, h θ⟩) v volume 0 (2 * π) := by
  let g (θ : ℝ) := deriv (circleMap c R) θ • f ⟨circleMap c R θ, h θ⟩
  have hset : circleAngles s c R = Icc 0 (2 * π) := by
    ext θ
    simp [circleAngles, h]
  have hm : MeasurableSet (circleAngles s c R) := hset.symm ▸ measurableSet_Icc
  rw [HasCircleIntegralOn, and_iff_right hm.nullMeasurableSet]
  change HasBochnerIntegral (fun θ : circleAngles s c R ↦ g θ.val) v
      (volume.comap Subtype.val) ↔ HasIntervalIntegral g v volume 0 (2 * π)
  rw [hasBochnerIntegral_subtype_comap_iff (hset.symm ▸ measurableSet_Icc), hset,
    hasIntervalIntegral_iff_of_le Real.two_pi_pos.le, Measure.restrict_congr_set Ioc_ae_eq_Icc]

theorem circleIntegralOn_eq_intervalIntegral {s : Set ℂ} {c : ℂ} {R : ℝ} (f : s → E)
    (h : ∀ θ, circleMap c R θ ∈ s)
    (hf : CircleIntegralOnExists f c R := by circle_integral_on_exists) :
    circleIntegralOn f c R hf =
      intervalIntegral (fun θ ↦ deriv (circleMap c R) θ • f ⟨circleMap c R θ, h θ⟩)
        0 (2 * π) volume
        ((hasCircleIntegralOn_iff_intervalIntegral f h).mp hf.choose_spec).intervalIntegralExists :=
  ((hasCircleIntegralOn_iff_intervalIntegral f h).mp
    hf.hasCircleIntegralOn).intervalIntegral_eq.symm

theorem circleIntegralOn_sphere {c : ℂ} {R : ℝ} (f : sphere c |R| → E)
    (hf : CircleIntegralOnExists f c R := by circle_integral_on_exists) :
    circleIntegralOn f c R hf =
      intervalIntegral (fun θ ↦ deriv (circleMap c R) θ •
        f ⟨circleMap c R θ, circleMap_mem_sphere' c R θ⟩) 0 (2 * π) volume
        ((hasCircleIntegralOn_iff_intervalIntegral f (circleMap_mem_sphere' c R)).mp
          hf.choose_spec).intervalIntegralExists :=
  circleIntegralOn_eq_intervalIntegral f (circleMap_mem_sphere' c R) hf

private theorem circleIntegrableOn_of_weighted {s : Set ℂ} {c : ℂ} {R : ℝ} (hR : R ≠ 0)
    {f : s → E} (hs : NullMeasurableSet (circleAngles s c R) volume)
    (hf : Integrable (fun θ : circleAngles s c R ↦
      deriv (circleMap c R) θ.val • f ⟨circleMap c R θ.val, θ.2.2⟩) (volume.comap Subtype.val)) :
    CircleIntegrableOn f c R := by
  let u (θ : circleAngles s c R) := circleMap 0 R θ.val * I
  have hu (θ : circleAngles s c R) : IsUnit (u θ) := by
    apply (isUnit_iff_ne_zero).mpr
    simp [u, hR, I_ne_zero]
  have hcont : Continuous u :=
    ((continuous_circleMap 0 R).comp continuous_subtype_val).mul continuous_const
  have hInv : Continuous (fun θ ↦ Checked.inv (u θ) (hu θ)) := hcont.fun_inv₀
  refine ⟨hs, ?_⟩
  simp only [deriv_circleMap] at hf
  refine (hf.norm.const_mul |R|⁻¹).mono' ?_ ?_
  · simpa only [u, inv_smul_smul₀] using
      hInv.aestronglyMeasurable.fun_smul hf.aestronglyMeasurable
  · refine Eventually.of_forall fun θ ↦ ?_
    simp [norm_smul, norm_I]

theorem isUnit_sub_center_of_mem_sphere {c : ℂ} {R : ℝ} (hR : IsUnit R) (z : sphere c |R|) :
    IsUnit (z.val - c) := by
  apply (isUnit_iff_ne_zero).mpr
  rw [← norm_ne_zero_iff, mem_sphere_iff_norm.mp z.2, abs_ne_zero]
  exact hR.ne_zero

theorem isUnit_sub_of_mem_sphere_of_mem_ball {c w : ℂ} {R : ℝ} (hw : w ∈ ball c R)
    (z : sphere c |R|) : IsUnit (z.val - w) := by
  have hR : 0 < R := dist_nonneg.trans_lt hw
  refine (sub_ne_zero.mpr fun h ↦ ?_).isUnit
  have hnorm : dist w c = R := by
    rw [← h]
    simpa only [mem_sphere, abs_of_pos hR] using z.2
  exact (show dist w c < R from hw).ne hnorm

namespace MeasureTheory.HasCircleIntegral

variable {f g : ℂ → E} {c : ℂ} {R : ℝ} {v w : E}

theorem congr (h : HasCircleIntegral f v c R) (hfg : EqOn f g (sphere c |R|)) :
    HasCircleIntegral g v c R :=
  HasIntervalIntegral.congr_ae h (.of_forall fun θ ↦
    congrArg (deriv (circleMap c R) θ • ·) (hfg (circleMap_mem_sphere' c R θ)))

theorem congr_codiscreteWithin (h : HasCircleIntegral f v c R)
    (hfg : f =ᶠ[codiscreteWithin (sphere c |R|)] g) (hR : R ≠ 0) :
    HasCircleIntegral g v c R := by
  refine HasIntervalIntegral.congr_ae h ?_
  have he : (fun θ ↦ f (circleMap c R θ)) =ᵐ[volume.restrict (Ι 0 (2 * π))]
      fun θ ↦ g (circleMap c R θ) :=
    ae_restrict_le_codiscreteWithin measurableSet_uIoc
      (codiscreteWithin_mono (by tauto) (circleMap_preimage_codiscrete hR hfg))
  exact he.mono fun θ hθ ↦ congrArg (deriv (circleMap c R) θ • ·) hθ

theorem add (hf : HasCircleIntegral f v c R) (hg : HasCircleIntegral g w c R) :
    HasCircleIntegral (f + g) (v + w) c R := by
  simpa only [HasCircleIntegral, smul_add, Pi.add_def] using HasIntervalIntegral.add hf hg

theorem sub (hf : HasCircleIntegral f v c R) (hg : HasCircleIntegral g w c R) :
    HasCircleIntegral (f - g) (v - w) c R := by
  simpa only [HasCircleIntegral, smul_sub, Pi.sub_def] using HasIntervalIntegral.sub hf hg

theorem smul {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [SMulCommClass 𝕜 ℂ E]
    (hf : HasCircleIntegral f v c R) (a : 𝕜) :
    HasCircleIntegral (fun z ↦ a • f z) (a • v) c R := by
  simpa only [HasCircleIntegral, ← smul_comm a (_ : ℂ) (_ : E)] using
    HasIntervalIntegral.smul hf a

theorem smul_const {f : ℂ → ℂ} {z : ℂ} (hf : HasCircleIntegral f z c R) (a : E) :
    HasCircleIntegral (fun w ↦ f w • a) (z • a) c R := by
  have h := HasIntervalIntegral.continuousLinearMap hf
    ((ContinuousLinearMap.id ℂ ℂ).smulRight a |>.restrictScalars ℝ)
  change HasIntervalIntegral
    (fun θ ↦ (deriv (circleMap c R) θ * f (circleMap c R θ)) • a) (z • a) volume 0 (2 * π) at h
  simpa only [HasCircleIntegral, mul_smul] using h

theorem sum {ι : Type*} {s : Finset ι} {u : ι → ℂ → E} {z : ι → E}
    (h : ∀ i ∈ s, HasCircleIntegral (u i) (z i) c R) :
    HasCircleIntegral (fun x ↦ ∑ i ∈ s, u i x) (∑ i ∈ s, z i) c R := by
  have he := HasIntervalIntegral.sum
    (u := fun i θ ↦ deriv (circleMap c R) θ id • u i (circleMap c R θ)) (z := z) (s := s)
    (μ := volume) (a := 0) (b := 2 * π) h
  unfold HasCircleIntegral
  convert! he using 1
  funext θ
  simp only [Finset.smul_sum, Finset.sum_apply]

theorem sub_inv_smul_sub_smul (h : HasCircleIntegral f v c R) (w : ℂ) :
    HasCircleIntegralOn (fun z : ({w}ᶜ : Set ℂ) ↦
      Checked.inv (z.val - w) (sub_ne_zero.mpr z.2).isUnit • (z.val - w) • f z.val) v c R := by
  simp only [inv_smul_smul₀]
  by_cases hR : R = 0
  · subst R
    rw [hasCircleIntegral_zero_radius_iff.mp h]
    exact .zero_radius
  exact h.restrict (((countable_singleton w).preimage_circleMap c hR).ae_notMem _)

end MeasureTheory.HasCircleIntegral

namespace circleIntegral

@[simp]
theorem integral_radius_zero (f : ℂ → E) (c : ℂ) : (∮ z in C(c, 0), f z) = 0 :=
  HasCircleIntegral.zero_radius.circleIntegral_eq

theorem integral_congr {f g : ℂ → E} {c : ℂ} {R : ℝ} (hR : 0 ≤ R) (h : EqOn f g (sphere c R))
    (hf : CircleIntegralExists f c R := by circle_integral_exists) :
    circleIntegral f c R hf =
      circleIntegral g c R
        (hf.choose_spec.congr (by rwa [abs_of_nonneg hR])).circleIntegralExists :=
  (hf.hasCircleIntegral.congr (by rwa [abs_of_nonneg hR])).circleIntegral_eq.symm

theorem circleIntegral_congr_codiscreteWithin {c : ℂ} {R : ℝ} {f₁ f₂ : ℂ → E}
    (hf : f₁ =ᶠ[codiscreteWithin (sphere c |R|)] f₂) (hR : R ≠ 0)
    (h : CircleIntegralExists f₁ c R := by circle_integral_exists) :
    circleIntegral f₁ c R h = circleIntegral f₂ c R
      (h.choose_spec.congr_codiscreteWithin hf hR).circleIntegralExists :=
  (h.hasCircleIntegral.congr_codiscreteWithin hf hR).circleIntegral_eq.symm

theorem integral_sub_inv_smul_sub_smul (f : ℂ → E) (c w : ℂ) (R : ℝ)
    (h : CircleIntegralExists f c R := by circle_integral_exists) :
    circleIntegralOn (fun z : ({w}ᶜ : Set ℂ) ↦
      Checked.inv (z.val - w) (sub_ne_zero.mpr z.2).isUnit • (z.val - w) • f z.val) c R
      (h.choose_spec.sub_inv_smul_sub_smul w).circleIntegralOnExists = circleIntegral f c R h :=
  (h.hasCircleIntegral.sub_inv_smul_sub_smul w).circleIntegralOn_eq

theorem integral_add {f g : ℂ → E} {c : ℂ} {R : ℝ} (hf : CircleIntegralExists f c R)
    (hg : CircleIntegralExists g c R) :
    circleIntegral (f + g) c R (hf.choose_spec.add hg.choose_spec).circleIntegralExists =
      (∮ z in C(c, R), f z) + (∮ z in C(c, R), g z) :=
  (hf.hasCircleIntegral.add hg.hasCircleIntegral).circleIntegral_eq

theorem integral_sub {f g : ℂ → E} {c : ℂ} {R : ℝ} (hf : CircleIntegralExists f c R)
    (hg : CircleIntegralExists g c R) :
    circleIntegral (f - g) c R (hf.choose_spec.sub hg.choose_spec).circleIntegralExists =
      (∮ z in C(c, R), f z) - ∮ z in C(c, R), g z :=
  (hf.hasCircleIntegral.sub hg.hasCircleIntegral).circleIntegral_eq

theorem hasCircleIntegral_fun_sum {ι : Type*} {s : Finset ι} {f : ι → ℂ → E} {c : ℂ} {R : ℝ}
    (h : ∀ i ∈ s, CircleIntegralExists (f i) c R) :
    HasCircleIntegral (fun z ↦ ∑ i ∈ s, f i z)
      (∑ i ∈ s.attach, circleIntegral (f i.val) c R (h i.val i.property)) c R := by
  have hs := HasCircleIntegral.sum (s := s.attach) (u := fun i : s ↦ f i.val)
    (z := fun i : s ↦ circleIntegral (f i.val) c R (h i.val i.property))
    (fun i _ ↦ (h i.val i.property).hasCircleIntegral)
  have he : (fun z ↦ ∑ i ∈ s.attach, f i.val z) = (fun z ↦ ∑ i ∈ s, f i z) :=
    funext fun z ↦ Finset.sum_attach s (fun i ↦ f i z)
  rw [he] at hs
  exact hs

theorem integral_fun_sum {ι : Type*} {s : Finset ι} {f : ι → ℂ → E} {c : ℂ} {R : ℝ}
    (h : ∀ i ∈ s, CircleIntegralExists (f i) c R) :
    circleIntegral (fun z ↦ ∑ i ∈ s, f i z) c R
      (hasCircleIntegral_fun_sum h).circleIntegralExists =
      ∑ i ∈ s.attach, circleIntegral (f i.val) c R (h i.val i.property) :=
  (hasCircleIntegral_fun_sum h).circleIntegral_eq

@[simp]
theorem integral_smul {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [SMulCommClass 𝕜 ℂ E] (a : 𝕜)
    (f : ℂ → E) (c : ℂ) (R : ℝ) (hf : CircleIntegralExists f c R := by circle_integral_exists) :
    circleIntegral (fun z ↦ a • f z) c R (hf.choose_spec.smul a).circleIntegralExists =
      a • circleIntegral f c R hf :=
  (hf.hasCircleIntegral.smul a).circleIntegral_eq

@[simp]
theorem integral_smul_const (f : ℂ → ℂ) (a : E) (c : ℂ) (R : ℝ)
    (hf : CircleIntegralExists f c R := by circle_integral_exists) :
    circleIntegral (fun z ↦ f z • a) c R (hf.choose_spec.smul_const a).circleIntegralExists =
      circleIntegral f c R hf • a :=
  (hf.hasCircleIntegral.smul_const a).circleIntegral_eq

@[simp]
theorem integral_const_mul (a : ℂ) (f : ℂ → ℂ) (c : ℂ) (R : ℝ)
    (hf : CircleIntegralExists f c R := by circle_integral_exists) :
    circleIntegral (fun z ↦ a * f z) c R (hf.choose_spec.smul a).circleIntegralExists =
      a * circleIntegral f c R hf :=
  integral_smul a f c R hf

theorem norm_integral_le_of_norm_le_const' {f : ℂ → E} {c : ℂ} {R C : ℝ}
    (hf : ∀ z ∈ sphere c |R|, ‖f z‖ ≤ C)
    (h : CircleIntegralExists f c R := by circle_integral_exists) :
    ‖∮ z in C(c, R), f z‖ ≤ 2 * π * |R| * C := by
  rw [circleIntegral]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := |R| * C)
    ?_ (circleIntegralExists_iff.mp h)).trans ?_
  · intro θ _
    simpa only [norm_smul, deriv_circleMap, norm_mul, norm_I, norm_circleMap_zero, mul_one] using
      mul_le_mul_of_nonneg_left (hf _ (circleMap_mem_sphere' c R θ)) (abs_nonneg R)
  · rw [sub_zero, _root_.abs_of_pos Real.two_pi_pos]
    exact le_of_eq (by ac_rfl)

theorem norm_integral_le_of_norm_le_const {f : ℂ → E} {c : ℂ} {R C : ℝ} (hR : 0 ≤ R)
    (hf : ∀ z ∈ sphere c R, ‖f z‖ ≤ C)
    (h : CircleIntegralExists f c R := by circle_integral_exists) :
    ‖∮ z in C(c, R), f z‖ ≤ 2 * π * R * C := by
  simpa only [abs_of_nonneg hR] using
    norm_integral_le_of_norm_le_const' (C := C) (by rwa [abs_of_nonneg hR]) h

theorem norm_two_pi_i_inv_smul_integral_le_of_norm_le_const {f : ℂ → E} {c : ℂ} {R C : ℝ}
    (hR : 0 ≤ R) (hf : ∀ z ∈ sphere c R, ‖f z‖ ≤ C)
    (h : CircleIntegralExists f c R := by circle_integral_exists) :
    ‖(2 * π * I : ℂ)⁻¹ • ∮ z in C(c, R), f z‖ ≤ R * C := by
  have : ‖(2 * π * I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by simp
  rw [norm_smul, this, ← div_eq_inv_mul₀, div_le_iff₀ Real.two_pi_pos,
    mul_comm (R * C), ← mul_assoc]
  exact norm_integral_le_of_norm_le_const hR hf h

/-- If `f` is continuous on the circle `|z - c| = R`, `R > 0`, the `‖f z‖` is less than or equal to
`C : ℝ` on this circle, and this norm is strictly less than `C` at some point `z` of the circle,
then `‖∮ z in C(c, R), f z‖ < 2 * π * R * C`. -/
theorem norm_integral_lt_of_norm_le_const_of_lt {f : ℂ → E} {c : ℂ} {R C : ℝ} (hR : 0 < R)
    (hc : ContinuousOn f (sphere c R)) (hf : ∀ z ∈ sphere c R, ‖f z‖ ≤ C)
    (hlt : ∃ z ∈ sphere c R, ‖f z‖ < C)
    (hi : CircleIntegralExists f c R := by circle_integral_exists) :
    ‖∮ z in C(c, R), f z‖ < 2 * π * R * C := by
  rw [← _root_.abs_of_pos hR, ← image_circleMap_Ioc] at hlt
  rcases hlt with ⟨_, ⟨θ₀, hmem, rfl⟩, hlt⟩
  let g (θ : ℝ) := ‖deriv (circleMap c R) θ id • f (circleMap c R θ)‖
  have hnorm (θ : ℝ) : g θ = R * ‖f (circleMap c R θ)‖ := by simp [g, norm_smul, abs_of_pos hR]
  have hg : ContinuousOn g (Icc 0 (2 * π)) := by
    rw [funext hnorm]
    exact continuousOn_const.mul (hc.comp (continuous_circleMap _ _).continuousOn fun θ _ ↦
      circleMap_mem_sphere _ hR.le _).norm
  have h₁ := intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le
    (circleIntegralExists_iff.mp hi)
  refine lt_of_le_of_lt h₁ ?_
  have h₂ := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    Real.two_pi_pos hg (continuousOn_const (c := R * C))
    (fun θ _ ↦ by rw [hnorm]; exact mul_le_mul_of_nonneg_left (hf _ <|
      circleMap_mem_sphere _ hR.le _) hR.le)
    ⟨θ₀, Ioc_subset_Icc_self hmem, by rw [hnorm]; exact mul_lt_mul_of_pos_left hlt hR⟩
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc] at h₂
  exact h₂

/-- Uniform convergence transfers to any given target-valued circle integrals. -/
theorem _root_.TendstoUniformlyOn.tendsto_circleIntegral
    {ι : Type*} {f : ι → ℂ → E} {g : ℂ → E} {c : ℂ} {R : ℝ} {l : Filter ι}
    {v : ι → E} {w : E} (hR : 0 ≤ R) (hf : ∀ᶠ i in l, HasCircleIntegral (f i) (v i) c R)
    (hg : HasCircleIntegral g w c R) (h : TendstoUniformlyOn f g l (sphere c R)) :
    Tendsto v l (𝓝 w) := by
  rw [Metric.tendsto_nhds]
  rw [Metric.tendstoUniformlyOn_iff] at h
  intro ε hε
  obtain ⟨δ, hδ, hεδ⟩ := exists_pos_mul_lt hε (2 * π * R)
  filter_upwards [h δ hδ, hf] with i hi hvi
  rw [dist_eq_norm, ← (hvi.sub hg).circleIntegral_eq]
  refine (norm_integral_le_of_norm_le_const hR ?_ (hvi.sub hg).circleIntegralExists).trans_lt hεδ
  intro z hz
  simpa only [Pi.sub_apply, ← dist_eq_norm, dist_comm] using (hi z hz).le

theorem hasCircleIntegralOn_sub_center_inv (c : ℂ) {R : ℝ} (hR : R ≠ 0) :
    HasCircleIntegralOn (fun z : sphere c |R| ↦
      Checked.inv (z.val - c) (isUnit_sub_center_of_mem_sphere hR.isUnit z)) (2 * π * I) c R := by
  rw [hasCircleIntegralOn_iff_intervalIntegral _ (circleMap_mem_sphere' c R)]
  have h (θ : ℝ) : deriv (circleMap c R) θ •
      Checked.inv (circleMap c R θ - c)
        (isUnit_sub_center_of_mem_sphere hR.isUnit ⟨circleMap c R θ, circleMap_mem_sphere' c R θ⟩) =
      I := by
    rw [deriv_circleMap, smul_eq_mul, ← circleMap_sub_center c R θ]
    rw [mul_comm _ I, mul_assoc, mul_inv_cancel₀, mul_one]
  simp_rw [h]
  have hi : IntervalIntegralExists (fun _ ↦ I) volume 0 (2 * π) :=
    (hasIntervalIntegral_const I).intervalIntegralExists
  simpa only [intervalIntegral.integral_const, sub_zero, real_smul, ofReal_mul, ofReal_ofNat]
    using hasIntervalIntegral_intervalIntegral hi

@[simp]
theorem integral_sub_center_inv (c : ℂ) {R : ℝ} (hR : R ≠ 0) :
    circleIntegralOn (fun z : sphere c |R| ↦
      Checked.inv (z.val - c) (isUnit_sub_center_of_mem_sphere hR.isUnit z)) c R
      (hasCircleIntegralOn_sub_center_inv c hR).circleIntegralOnExists = 2 * π * I :=
  (hasCircleIntegralOn_sub_center_inv c hR).circleIntegralOn_eq

/-- A pole on a nondegenerate circle makes the weighted integral divergent, even after
removing the point from the parameter domain. -/
theorem not_circleIntegralOnExists_sub_zpow {n : ℤ} {c w : ℂ} {R : ℝ}
    (hn : n < 0) (hR : R ≠ 0) (hw : w ∈ sphere c |R|) :
    ¬CircleIntegralOnExists (fun z : {z : ℂ | n < 0 → z ≠ w} ↦
      Checked.zpow (z.val - w) n (fun h ↦ (sub_ne_zero.mpr (z.2 h)).isUnit)) c R := by
  intro hi
  obtain ⟨hs, hint⟩ := circleIntegralOnExists_iff.mp hi
  have h := circleIntegrable_sub_zpow_iff.mp
    (circleIntegrableOn_of_weighted hR hs hint.integrable)
  exact h.elim hR fun h' ↦ h'.elim hn.not_ge (fun h'' ↦ h'' hw)


/-- A derivative on the circle integrates to zero whenever the derivative-weighted
angular integrand is integrable. The closed path supplies the target value. -/
theorem hasCircleIntegral_zero_of_hasDerivWithinAt {f f' : ℂ → E} {c : ℂ} {R : ℝ}
    (h : ∀ z ∈ sphere c |R|, HasDerivWithinAt f (f' z) (sphere c |R|) z)
    (hi : CircleIntegrable f' c R) : HasCircleIntegral f' 0 c R := by
  unfold HasCircleIntegral
  rw [← sub_eq_zero.2 ((periodic_circleMap c R).comp f).eq]
  refine intervalIntegral.hasIntervalIntegral_of_hasDerivAt (fun θ _ ↦ ?_) hi.out
  exact (h _ (circleMap_mem_sphere' _ _ _)).scomp_hasDerivAt θ
    (differentiable_circleMap _ _ _).hasDerivAt (circleMap_mem_sphere' _ _)

theorem integral_eq_zero_of_hasDerivWithinAt' {f f' : ℂ → E} {c : ℂ} {R : ℝ}
    (h : ∀ z ∈ sphere c |R|, HasDerivWithinAt f (f' z) (sphere c |R|) z)
    (hi : CircleIntegrable f' c R) :
    circleIntegral f' c R
      (hasCircleIntegral_zero_of_hasDerivWithinAt h hi).circleIntegralExists = 0 :=
  (hasCircleIntegral_zero_of_hasDerivWithinAt h hi).circleIntegral_eq

theorem integral_eq_zero_of_hasDerivWithinAt {f f' : ℂ → E} {c : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (h : ∀ z ∈ sphere c R, HasDerivWithinAt f (f' z) (sphere c R) z)
    (hi : CircleIntegrable f' c R) :
    circleIntegral f' c R
      (HasCircleIntegral.circleIntegralExists
        (hasCircleIntegral_zero_of_hasDerivWithinAt ((abs_of_nonneg hR).symm ▸ h) hi)) = 0 :=
  integral_eq_zero_of_hasDerivWithinAt' ((abs_of_nonneg hR).symm ▸ h) hi

/-- An integer power other than `-1` has a primitive along any circle avoiding its poles.
At radius zero the pullback vanishes identically. -/
theorem hasCircleIntegralOn_sub_zpow_of_ne {n : ℤ} (hn : n ≠ -1) (c w : ℂ) (R : ℝ)
    (hdom : R = 0 ∨ 0 ≤ n ∨ w ∉ sphere c |R|) :
    HasCircleIntegralOn (fun z : {z : ℂ | n < 0 → z ≠ w} ↦
      Checked.zpow (z.val - w) n (fun h ↦ (sub_ne_zero.mpr (z.2 h)).isUnit)) 0 c R := by
  rcases hdom with rfl | hdom
  · exact .zero_radius
  have H : ¬ (w ∈ sphere c |R| ∧ n < 0) := fun h ↦ hdom.elim h.2.not_ge (fun nw ↦ nw h.1)
  have hs (θ : ℝ) (h : n < 0) : circleMap c R θ ≠ w :=
    ne_of_mem_of_not_mem (circleMap_mem_sphere' c R θ) fun hw ↦ H ⟨hw, h⟩
  have hu (θ : ℝ) (h : n < 0) : IsUnit (circleMap c R θ - w) :=
    (sub_ne_zero.mpr (hs θ h)).isUnit
  let g (θ : ℝ) := Checked.zpow (circleMap c R θ - w) n (hu θ)
  let x (θ : ℝ) : {x : ℂ // n + 1 < 0 → IsUnit x} :=
    ⟨circleMap c R θ - w, fun h ↦ hu θ (by omega)⟩
  have hnc : IsUnit ((n : ℂ) + 1) := (show (n : ℂ) + 1 ≠ 0 by
    rw [Ne, add_eq_zero_iff_eq_neg, ← Int.cast_one, ← Int.cast_neg, Int.cast_inj]
    exact hn).isUnit
  let F (θ : ℝ) := Checked.div (Checked.zpow (x θ).val (n + 1) (x θ).2) ((n : ℂ) + 1) hnc
  have hd (θ : ℝ) : HasDerivAt F (deriv (circleMap c R) θ • g θ) θ := by
    have hx : HasDerivAt (Subtype.val ∘ x) (circleMap 0 R θ * I) θ :=
      (hasDerivAt_circleMap c R θ).sub_const w
    have hy := (hasDerivAt_zpow (n + 1) (x θ)).scomp (h := x) (coord' := Subtype.val) θ hx
      continuousAt_id Topology.IsEmbedding.subtypeVal
    convert (hy.div_const ((n : ℂ) + 1) (hd := hnc)) using 1
    · rfl
    · rw [dite_eq_right (by omega : n + 1 ≠ 0)]
      simp [g, x, deriv_circleMap, smul_eq_mul, Int.cast_add, mul_assoc, mul_comm]
      field_simp
  have hg : Continuous g := ((continuous_circleMap _ _).sub continuous_const).zpow₀ n
  have hdcont : Continuous (fun θ ↦ deriv (circleMap c R) θ • g θ) := by
    simp_rw [deriv_circleMap]
    exact ((continuous_circleMap _ _).mul continuous_const).smul hg
  rw [hasCircleIntegralOn_iff_intervalIntegral (s := {z : ℂ | n < 0 → z ≠ w}) _ hs]
  have hi := intervalIntegral.hasIntervalIntegral_of_hasDerivAt (fun θ _ ↦ hd θ)
    (hdcont.intervalIntegrable 0 (2 * π))
  have he : F (2 * π) = F 0 := by simp only [F, x, (periodic_circleMap c R).eq]
  rw [he, sub_self] at hi
  exact hi

theorem integral_sub_zpow_of_ne {n : ℤ} (hn : n ≠ -1) (c w : ℂ) (R : ℝ)
    (hdom : R = 0 ∨ 0 ≤ n ∨ w ∉ sphere c |R|) :
    circleIntegralOn (fun z : {z : ℂ | n < 0 → z ≠ w} ↦
      Checked.zpow (z.val - w) n (fun h ↦ (sub_ne_zero.mpr (z.2 h)).isUnit)) c R
      (hasCircleIntegralOn_sub_zpow_of_ne hn c w R hdom).circleIntegralOnExists = 0 :=
  (hasCircleIntegralOn_sub_zpow_of_ne hn c w R hdom).circleIntegralOn_eq

end circleIntegral

/-- The angular kernel for the `n`th coefficient of the Cauchy series. The derivative
factor cancels one power of the centered denominator. -/
def cauchyCoefficientKernel (f : ℂ → E) (c : ℂ) (R : ℝ) (hR : IsUnit R) (n : ℕ) (θ : ℝ) : E :=
  Checked.inv (circleMap c R θ - c)
    (isUnit_sub_center_of_mem_sphere hR ⟨_, circleMap_mem_sphere' c R θ⟩) ^ n •
    f (circleMap c R θ)

/-- Each coefficient must have an integral in the target. The zeroth kernel is the
unweighted angular function, so this also implies circle integrability. -/
def CauchyPowerSeriesExists (f : ℂ → E) (c : ℂ) (R : ℝ) (hR : IsUnit R) : Prop :=
  ∀ n, IntervalIntegralExists (cauchyCoefficientKernel f c R hR n) volume 0 (2 * π)

theorem CauchyPowerSeriesExists.circleIntegrable {f : ℂ → E} {c : ℂ} {R : ℝ} {hR : IsUnit R}
    (h : CauchyPowerSeriesExists f c R hR) : CircleIntegrable f c R := by
  have h₀ : cauchyCoefficientKernel f c R hR 0 = (fun θ ↦ f (circleMap c R θ)) := by
    funext θ
    simp [cauchyCoefficientKernel]
  rw [CircleIntegrable, ← h₀]
  exact (h 0).intervalIntegrable

theorem CircleIntegrable.cauchyPowerSeriesExists [CompleteSpace E] {f : ℂ → E} {c : ℂ} {R : ℝ}
    (hf : CircleIntegrable f c R) (hR : IsUnit R) : CauchyPowerSeriesExists f c R hR := by
  have hθ (θ : ℝ) : IsUnit (circleMap c R θ - c) :=
    isUnit_sub_center_of_mem_sphere hR ⟨circleMap c R θ, circleMap_mem_sphere' c R θ⟩
  intro n
  apply IntervalIntegrable.intervalIntegralExists
  exact (circleIntegrable_def _ _ _).mp hf |>.continuousOn_smul
    (((continuous_circleMap c R).sub continuous_const).fun_inv₀ (h0 := hθ) |>.pow n).continuousOn

/-- Use the entire family of coefficient witnesses or circle integrability in a complete
target. -/
syntax (name := cauchyPowerSeriesExistsTac) "cauchy_power_series_exists" : tactic

macro_rules
  | `(tactic| cauchy_power_series_exists) => `(tactic| first
    | assumption
    | exact CircleIntegrable.cauchyPowerSeriesExists (by assumption) _
    | fail "the Cauchy power series needs all its coefficient integrals in the target")

/-- The formal Cauchy series with coefficients in the specified target space. -/
def cauchyPowerSeries (f : ℂ → E) (c : ℂ) (R : ℝ) {hR : IsUnit R}
    (h : CauchyPowerSeriesExists f c R hR := by cauchy_power_series_exists) :
    FormalMultilinearSeries ℂ ℂ E := fun n ↦
  ContinuousMultilinearMap.mkPiRing ℂ _ <|
    (2 * π)⁻¹ • intervalIntegral (cauchyCoefficientKernel f c R hR n) 0 (2 * π) volume (h n)

theorem hasCircleIntegralOn_cauchyPowerSeries (f : ℂ → E) (c : ℂ) (R : ℝ) (n : ℕ) (w : ℂ)
    {hR : IsUnit R} (h : CauchyPowerSeriesExists f c R hR) :
    HasCircleIntegralOn (fun z : sphere c |R| ↦
      Checked.div w (z.val - c) (isUnit_sub_center_of_mem_sphere hR z) ^ n •
        Checked.inv (z.val - c) (isUnit_sub_center_of_mem_sphere hR z) • f z.val)
      ((2 * π * I : ℂ) • cauchyPowerSeries f c R h n (fun _ ↦ w)) c R := by
  rw [hasCircleIntegralOn_iff_intervalIntegral _ (circleMap_mem_sphere' c R)]
  have hθ (θ : ℝ) : IsUnit (circleMap c R θ - c) :=
    isUnit_sub_center_of_mem_sphere hR ⟨circleMap c R θ, circleMap_mem_sphere' c R θ⟩
  convert! (hasIntervalIntegral_intervalIntegral (h n)).smul (I * w ^ n) using 1
  · funext θ
    simp only [deriv_circleMap, ← circleMap_sub_center c R θ, cauchyCoefficientKernel,
      div_eq_mul_inv₀, mul_pow, smul_smul]
    congr 1
    field_simp [hθ θ]
  · simp only [cauchyPowerSeries, ContinuousMultilinearMap.mkPiRing_apply, Fin.prod_const,
      ← Complex.coe_smul, Complex.ofReal_inv, ofReal_mul,
      ofReal_ofNat, smul_smul]
    congr 1
    field_simp

theorem cauchyPowerSeries_apply (f : ℂ → E) (c : ℂ) (R : ℝ) (n : ℕ) (w : ℂ)
    {hR : IsUnit R} (h : CauchyPowerSeriesExists f c R hR := by cauchy_power_series_exists) :
    (cauchyPowerSeries f c R h n fun _ ↦ w) =
      (2 * π * I : ℂ)⁻¹ • circleIntegralOn (fun z : sphere c |R| ↦
        Checked.div w (z.val - c) (isUnit_sub_center_of_mem_sphere hR z) ^ n •
          Checked.inv (z.val - c) (isUnit_sub_center_of_mem_sphere hR z) • f z.val) c R
        (hasCircleIntegralOn_cauchyPowerSeries f c R n w h).circleIntegralOnExists := by
  rw [(hasCircleIntegralOn_cauchyPowerSeries f c R n w h).circleIntegralOn_eq, inv_smul_smul₀]

theorem norm_cauchyPowerSeries_le (f : ℂ → E) (c : ℂ) (R : ℝ) (n : ℕ) {hR : IsUnit R}
    (h : CauchyPowerSeriesExists f c R hR := by cauchy_power_series_exists) :
    ‖cauchyPowerSeries f c R h n‖ ≤
      ((2 * π)⁻¹ * intervalIntegral (fun θ ↦ ‖f (circleMap c R θ)‖) 0 (2 * π) volume
        (IntervalIntegrable.norm h.circleIntegrable).intervalIntegralExists) *
          Checked.inv |R| (abs_ne_zero.mpr hR.ne_zero).isUnit ^ n := by
  let iR := Checked.inv |R| (abs_ne_zero.mpr hR.ne_zero).isUnit
  have hnorm := (IntervalIntegrable.norm h.circleIntegrable).intervalIntegralExists
  have he := (hasIntervalIntegral_intervalIntegral hnorm).smul (iR ^ n)
  have he' : HasIntervalIntegral (fun θ ↦ ‖cauchyCoefficientKernel f c R hR n θ‖)
      ((iR ^ n) • intervalIntegral (fun θ ↦ ‖f (circleMap c R θ)‖) 0 (2 * π) volume hnorm)
      volume 0 (2 * π) := by
    refine he.congr_ae (.of_forall fun θ ↦ ?_)
    simp [cauchyCoefficientKernel, iR, norm_smul]
  rw [cauchyPowerSeries, ContinuousMultilinearMap.norm_mkPiRing, norm_smul, Real.norm_of_nonneg
    (inv_nonneg.mpr Real.two_pi_pos.le)]
  refine (mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le (h n))
    (inv_nonneg.mpr Real.two_pi_pos.le)).trans ?_
  rw [he'.intervalIntegral_eq, smul_eq_mul]
  exact le_of_eq (by dsimp only [iR]; ring)

theorem le_radius_cauchyPowerSeries (f : ℂ → E) (c : ℂ) (R : ℝ≥0) {hR : IsUnit (R : ℝ)}
    (h : CauchyPowerSeriesExists f c R hR := by cauchy_power_series_exists) :
    ↑R ≤ (cauchyPowerSeries f c R h).radius := by
  refine (cauchyPowerSeries f c R h).le_radius_of_bound
    ((2 * π)⁻¹ * intervalIntegral (fun θ ↦ ‖f (circleMap c R θ)‖) 0 (2 * π) volume
      (IntervalIntegrable.norm h.circleIntegrable).intervalIntegralExists) fun n ↦ ?_
  refine (mul_le_mul_of_nonneg_right (norm_cauchyPowerSeries_le _ _ _ _ h)
    (pow_nonneg R.coe_nonneg _)).trans ?_
  simp only [abs_of_nonneg R.coe_nonneg, inv_pow₀, inv_mul_cancel_right₀, le_refl]

/-- The Cauchy kernel at a point of the open disc, defined on its boundary. -/
def cauchyIntegralKernel (f : ℂ → E) (c : ℂ) (R : ℝ) (w : ball c R) (z : sphere c |R|) : E :=
  Checked.inv (z.val - w.val) (isUnit_sub_of_mem_sphere_of_mem_ball w.property z) • f z.val

/-- The Cauchy integral has the given target value exactly when the Cauchy series sums to
that value after multiplication by the normalization factor. -/
theorem hasCircleIntegralOn_iff_hasSum_cauchyPowerSeries {f : ℂ → E} {c : ℂ} {R : ℝ}
    {w : ℂ} (hw : ‖w‖ < R)
    (h : CauchyPowerSeriesExists f c R (norm_nonneg w |>.trans_lt hw).ne'.isUnit)
    {v : E} :
    HasCircleIntegralOn (cauchyIntegralKernel f c R
      ⟨c + w, mem_ball_iff_norm.mpr (by simpa only [add_sub_cancel_left] using hw)⟩) v c R ↔
      HasSum (fun n : ℕ ↦ (2 * π * I : ℂ) • cauchyPowerSeries f c R h n (fun _ ↦ w)) v := by
  have hR : 0 < R := (norm_nonneg w).trans_lt hw
  let hθ (θ : ℝ) : IsUnit (circleMap c R θ - c) :=
    isUnit_sub_center_of_mem_sphere hR.ne'.isUnit ⟨circleMap c R θ, circleMap_mem_sphere' c R θ⟩
  have hwR : ‖w‖ / R ∈ Ico (0 : ℝ) 1 :=
    ⟨div_nonneg (norm_nonneg w) hR.le, (div_lt_one hR).2 hw⟩
  rw [hasCircleIntegralOn_iff_intervalIntegral _ (circleMap_mem_sphere' c R)]
  obtain ⟨C, hC⟩ := summable_geometric_of_lt_one hwR.1 hwR.2
  have hF (n : ℕ) := (hasCircleIntegralOn_iff_intervalIntegral _
    (circleMap_mem_sphere' c R)).mp (hasCircleIntegralOn_cauchyPowerSeries f c R n w h)
  refine intervalIntegral.hasIntervalIntegral_iff_hasSum_of_dominated_convergence
    (B := fun θ ↦ ‖f (circleMap c R θ)‖ * C)
    (fun n θ ↦ ‖f (circleMap c R θ)‖ * (‖w‖ / R) ^ n) hF ?_ ?_ ?_ ?_
  · intro n
    exact .of_forall fun θ ↦ by
      simp [norm_smul, abs_of_pos hR, mul_left_comm R, mul_comm ‖_‖]
  · exact Eventually.of_forall fun _ ↦ hC.mul_left _
  · exact (IntervalIntegrable.norm h.circleIntegrable).mul_continuousOn continuousOn_const
  · refine Eventually.of_forall fun θ ↦ HasSum.const_smul _ ?_
    simp only [cauchyIntegralKernel, smul_smul]
    refine HasSum.smul_const ?_ _
    have : ‖Checked.div w (circleMap c R θ - c) (hθ θ)‖ < 1 := by
      simpa [abs_of_pos hR] using hwR.2
    convert! (hasSum_geometric_of_norm_lt_one this).mul_right _ using 1
    field [hθ θ]

section CauchySum

variable {f : ℂ → E} {c : ℂ} {R : ℝ} {w : ℂ} {v : E}

theorem hasSum_two_pi_I_cauchyPowerSeries_integral (hw : ‖w‖ < R)
    (h : CauchyPowerSeriesExists f c R (norm_nonneg w |>.trans_lt hw).ne'.isUnit)
    (hI : HasCircleIntegralOn (cauchyIntegralKernel f c R
      ⟨c + w, mem_ball_iff_norm.mpr (by simpa only [add_sub_cancel_left] using hw)⟩) v c R) :
    HasSum (fun n : ℕ ↦ (2 * π * I : ℂ) • cauchyPowerSeries f c R h n (fun _ ↦ w)) v :=
  (hasCircleIntegralOn_iff_hasSum_cauchyPowerSeries hw h).mp hI

/-- On the open disc the Cauchy series sums to the normalized path integral whenever the
specified integral belongs to the original space. -/
theorem hasSum_cauchyPowerSeries_integral (hw : ‖w‖ < R)
    (h : CauchyPowerSeriesExists f c R (norm_nonneg w |>.trans_lt hw).ne'.isUnit)
    (hI : HasCircleIntegralOn (cauchyIntegralKernel f c R
      ⟨c + w, mem_ball_iff_norm.mpr (by simpa only [add_sub_cancel_left] using hw)⟩) v c R) :
    HasSum (fun n : ℕ ↦ cauchyPowerSeries f c R h n (fun _ ↦ w)) ((2 * π * I : ℂ)⁻¹ • v) := by
  refine ((hasSum_two_pi_I_cauchyPowerSeries_integral hw h hI).const_smul
    ((2 * π * I : ℂ)⁻¹)).congr_fun fun n ↦ ?_
  rw [inv_smul_smul₀]

/-- In a complete space the radius estimate supplies convergence throughout the disc. -/
theorem summable_cauchyPowerSeries [CompleteSpace E] (hw : ‖w‖ < R)
    (h : CauchyPowerSeriesExists f c R (norm_nonneg w |>.trans_lt hw).ne'.isUnit) :
    Summable (fun n ↦ cauchyPowerSeries f c R h n fun _ ↦ w) := by
  have hR := (norm_nonneg w).trans_lt hw
  apply FormalMultilinearSeries.summable
  rw [Metric.mem_eball, edist_zero_right, enorm_eq_nnnorm]
  exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (show ‖w‖₊ < (⟨R, hR.le⟩ : ℝ≥0) from hw))
    (le_radius_cauchyPowerSeries f c ⟨R, hR.le⟩ h)

/-- On an open disc, summability in the target and descent of the corresponding Cauchy
integral are equivalent once the coefficients lie in the target. -/
theorem circleIntegralOnExists_cauchyIntegralKernel_iff (w : ball c R)
    (h : CauchyPowerSeriesExists f c R (norm_nonneg _ |>.trans_lt
      (mem_ball_iff_norm.mp w.2)).ne'.isUnit) :
    CircleIntegralOnExists (cauchyIntegralKernel f c R w) c R ↔
      Summable (fun n : ℕ ↦ cauchyPowerSeries f c R h n (fun _ ↦ w.val - c)) := by
  have hw := mem_ball_iff_norm.mp w.2
  have he : (⟨c + (w.val - c), mem_ball_iff_norm.mpr
      (by simpa only [add_sub_cancel_left] using hw)⟩ : ball c R) = w :=
    Subtype.ext (by dsimp only; abel)
  constructor
  · rintro ⟨v, hv⟩
    exact (hasSum_cauchyPowerSeries_integral hw h (v := v) (by rwa [he])).summable
  · rintro ⟨v, hs⟩
    have hi := (hasCircleIntegralOn_iff_hasSum_cauchyPowerSeries hw h).mpr
      (hs.const_smul (2 * π * I : ℂ))
    rw [he] at hi
    exact hi.circleIntegralOnExists

theorem CircleIntegrable.circleIntegralOnExists_cauchyIntegralKernel [CompleteSpace E]
    (hf : CircleIntegrable f c R) (w : ball c R) :
    CircleIntegralOnExists (cauchyIntegralKernel f c R w) c R := by
  have hw := mem_ball_iff_norm.mp w.2
  have h := hf.cauchyPowerSeriesExists (norm_nonneg _ |>.trans_lt hw).ne'.isUnit
  exact (circleIntegralOnExists_cauchyIntegralKernel_iff w h).mpr (summable_cauchyPowerSeries hw h)

theorem sum_cauchyPowerSeries_eq_integral (hw : ‖w‖ < R)
    (h : CauchyPowerSeriesExists f c R (norm_nonneg w |>.trans_lt hw).ne'.isUnit)
    (hI : HasCircleIntegralOn (cauchyIntegralKernel f c R
      ⟨c + w, mem_ball_iff_norm.mpr (by simpa only [add_sub_cancel_left] using hw)⟩) v c R) :
    (cauchyPowerSeries f c R h).sum w (hasSum_cauchyPowerSeries_integral hw h hI).hasUniqueSum =
      (2 * π * I : ℂ)⁻¹ • v :=
  (hasSum_cauchyPowerSeries_integral hw h hI).tsum_eq

/-- The Cauchy integrals have a power series when all the coefficients and the values
on the disc descend to the original target. -/
theorem hasFPowerSeriesOn_cauchy_integral {R : ℝ≥0} (hR : 0 < R)
    (h : CauchyPowerSeriesExists f c R (show 0 < (R : ℝ) from hR).ne'.isUnit)
    {V : ball c (R : ℝ) → E}
    (hv : ∀ z, HasCircleIntegralOn (cauchyIntegralKernel f c R z) (V z) c R) :
    HasFPowerSeriesOnBall (fun z ↦ (2 * π * I : ℂ)⁻¹ • V z) (cauchyPowerSeries f c R h)
      ⟨c, mem_ball_self (show 0 < (R : ℝ) from hR)⟩ R Subtype.val := by
  refine ⟨le_radius_cauchyPowerSeries f c R h, ENNReal.coe_pos.2 hR, ?_⟩
  intro w _
  refine hasSum_cauchyPowerSeries_integral (mem_ball_iff_norm.mp w.2) h ?_
  have hmem := mem_ball_iff_norm.mp w.2
  have he : (⟨c + (w.val - c), mem_ball_iff_norm.mpr
      (by simpa only [add_sub_cancel_left] using hmem)⟩ : ball c (R : ℝ)) = w :=
    Subtype.ext (by dsimp only; abel)
  rw [he]
  exact hv w

end CauchySum

namespace circleIntegral

/-- The centered kernel integrates to `2πi` at any pole strictly inside the circle. -/
theorem hasCircleIntegralOn_sub_inv_of_mem_ball {c w : ℂ} {R : ℝ} (hw : w ∈ ball c R) :
    HasCircleIntegralOn (fun z : sphere c |R| ↦
      Checked.inv (z.val - w) (isUnit_sub_of_mem_sphere_of_mem_ball hw z)) (2 * π * I) c R := by
  have hR : 0 < R := dist_nonneg.trans_lt hw
  have hnorm := mem_ball_iff_norm.mp hw
  have h := (circleIntegrable_const (1 : ℂ) c R).cauchyPowerSeriesExists hR.ne'.isUnit
  let p := cauchyPowerSeries (fun _ ↦ (1 : ℂ)) c R h
  have hcoeff (n : ℕ) := hasCircleIntegralOn_cauchyPowerSeries
    (fun _ ↦ (1 : ℂ)) c R n (w - c) h
  have hz : (2 * π * I : ℂ) • p 0 (fun _ ↦ w - c) = 2 * π * I := by
    have h₀ := hcoeff 0
    simp only [pow_zero, smul_eq_mul, one_mul, mul_one] at h₀
    exact h₀.unique (hasCircleIntegralOn_sub_center_inv c hR.ne')
  have hs : HasSum (fun n ↦ (2 * π * I : ℂ) • p n (fun _ ↦ w - c)) (2 * π * I) := by
    let u (n : ℕ) := (2 * π * I : ℂ) • p n (fun _ ↦ w - c)
    change HasSum u (2 * π * I)
    rw [← hz]
    refine hasSum_single 0 fun n hn ↦ ?_
    refine (hcoeff n).unique ?_
    rw [hasCircleIntegralOn_iff_intervalIntegral _ (circleMap_mem_sphere' c R)]
    have hn' : (-((n + 1 : ℕ) : ℤ)) ≠ -1 := by omega
    have hi := hasCircleIntegralOn_sub_zpow_of_ne hn' c c R
      (.inr (.inr (by rw [mem_sphere, dist_self]; exact (abs_ne_zero.mpr hR.ne').symm)))
    have hmap (θ : ℝ) : circleMap c R θ ∈ {z : ℂ | (-((n + 1 : ℕ) : ℤ)) < 0 → z ≠ c} :=
      fun _ ↦ circleMap_ne_center hR.ne'
    rw [hasCircleIntegralOn_iff_intervalIntegral _ hmap] at hi
    have hi' := hi.smul ((w - c) ^ n)
    rw [smul_zero] at hi'
    refine hi'.congr_ae (.of_forall fun θ ↦ ?_)
    dsimp only
    have hu : IsUnit (circleMap c R θ - c) :=
      (sub_ne_zero.mpr (circleMap_ne_center hR.ne')).isUnit
    simp only [smul_eq_mul, div_eq_mul_inv₀, mul_pow, mul_one]
    change (w - c) ^ n * (deriv (circleMap c R) θ id *
      ((circleMap c R θ - c)⁻¹ ^ (n + 1))) = _
    rw [pow_succ]
    ring
  have hi := (hasCircleIntegralOn_iff_hasSum_cauchyPowerSeries hnorm h).mpr hs
  have he : (⟨c + (w - c), mem_ball_iff_norm.mpr
      (by simpa only [add_sub_cancel_left] using hnorm)⟩ : ball c R) = ⟨w, hw⟩ :=
    Subtype.ext (by dsimp only; abel)
  rw [he] at hi
  simpa +unfoldPartialApp only [cauchyIntegralKernel, smul_eq_mul, mul_one] using hi

/-- Integral of the Cauchy kernel at a point strictly inside the circle. -/
theorem integral_sub_inv_of_mem_ball {c w : ℂ} {R : ℝ} (hw : w ∈ ball c R) :
    circleIntegralOn (fun z : sphere c |R| ↦
      Checked.inv (z.val - w) (isUnit_sub_of_mem_sphere_of_mem_ball hw z)) c R
      (hasCircleIntegralOn_sub_inv_of_mem_ball hw).circleIntegralOnExists = 2 * π * I :=
  (hasCircleIntegralOn_sub_inv_of_mem_ball hw).circleIntegralOn_eq

end circleIntegral
