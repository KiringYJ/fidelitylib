/-
Copyright (c) 2020 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov, Patrick Massot, Sébastien Gouëzel
-/
module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.MeasureTheory.Integral.Bochner.CheckedBasic

/-!
# Integration by parts and by substitution

We derive additional integration techniques from FTC-2:
* `intervalIntegral.integral_mul_deriv_eq_deriv_mul` - integration by parts
* `intervalIntegral.integral_comp_mul_deriv''` - integration by substitution

Versions of the change of variables formula for monotone and antitone functions, but with much
weaker assumptions on the integrands and not restricted to intervals,
can be found in `Mathlib/MeasureTheory/Function/JacobianOneDim.lean`

## Tags

integration by parts, change of variables in integrals
-/

public section

open MeasureTheory Set

open scoped Topology Interval

namespace intervalIntegral

variable {a b : ℝ}

section Parts

/-- Subtracting a known summand recovers the other integral, without requiring
completeness or automatic descent of summands. -/
theorem _root_.MeasureTheory.HasIntervalIntegral.of_add_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : ℝ → E} {v w : E} {μ : Measure ℝ}
    (h : HasIntervalIntegral (fun x ↦ f x + g x) v μ a b)
    (hf : HasIntervalIntegral f w μ a b) : HasIntervalIntegral g (v - w) μ a b := by
  simpa only [Pi.sub_def, add_sub_cancel_left] using h.sub hf

section Mul
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {u v u' v' : ℝ → A}

theorem hasIntervalIntegral_deriv_mul_eq_sub_of_hasDeriv_right (hu : ContinuousOn u [[a, b]])
    (hv : ContinuousOn v [[a, b]])
    (huu' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt u (u' x) (Ioi x) x)
    (hvv' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt v (v' x) (Ioi x) x)
    (hu' : IntervalIntegrable u' volume a b)
    (hv' : IntervalIntegrable v' volume a b) :
    HasIntervalIntegral (fun x ↦ u' x * v x + u x * v' x) (u b * v b - u a * v a) volume a b := by
  apply hasIntervalIntegral_of_hasDeriv_right (hu.mul hv) fun x hx ↦ (huu' x hx).mul (hvv' x hx)
  exact (hu'.mul_continuousOn hv).add (hv'.continuousOn_mul hu)

theorem integral_deriv_mul_eq_sub_of_hasDeriv_right (hu : ContinuousOn u [[a, b]])
    (hv : ContinuousOn v [[a, b]])
    (huu' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt u (u' x) (Ioi x) x)
    (hvv' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt v (v' x) (Ioi x) x)
    (hu' : IntervalIntegrable u' volume a b)
    (hv' : IntervalIntegrable v' volume a b) :
    intervalIntegral (fun x ↦ u' x * v x + u x * v' x) a b volume
      (hasIntervalIntegral_deriv_mul_eq_sub_of_hasDeriv_right
        hu hv huu' hvv' hu' hv').intervalIntegralExists =
      u b * v b - u a * v a :=
  (hasIntervalIntegral_deriv_mul_eq_sub_of_hasDeriv_right
        hu hv huu' hvv' hu' hv').intervalIntegral_eq

theorem hasIntervalIntegral_deriv_mul_eq_sub_of_hasDerivAt (hu : ContinuousOn u [[a, b]])
    (hv : ContinuousOn v [[a, b]]) (huu' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt u (u' x) x)
    (hvv' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt v (v' x) x)
    (hu' : IntervalIntegrable u' volume a b)
    (hv' : IntervalIntegrable v' volume a b) :
    HasIntervalIntegral (fun x ↦ u' x * v x + u x * v' x) (u b * v b - u a * v a) volume a b :=
  hasIntervalIntegral_deriv_mul_eq_sub_of_hasDeriv_right hu hv
    (fun x hx ↦ huu' x hx |>.hasDerivWithinAt) (fun x hx ↦ hvv' x hx |>.hasDerivWithinAt) hu' hv'

theorem integral_deriv_mul_eq_sub_of_hasDerivAt (hu : ContinuousOn u [[a, b]])
    (hv : ContinuousOn v [[a, b]]) (huu' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt u (u' x) x)
    (hvv' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt v (v' x) x)
    (hu' : IntervalIntegrable u' volume a b)
    (hv' : IntervalIntegrable v' volume a b) :
    intervalIntegral (fun x ↦ u' x * v x + u x * v' x) a b volume
      (hasIntervalIntegral_deriv_mul_eq_sub_of_hasDerivAt
        hu hv huu' hvv' hu' hv').intervalIntegralExists =
      u b * v b - u a * v a :=
  (hasIntervalIntegral_deriv_mul_eq_sub_of_hasDerivAt
        hu hv huu' hvv' hu' hv').intervalIntegral_eq

theorem hasIntervalIntegral_deriv_mul_eq_sub_of_hasDerivWithinAt
    (hu : ∀ x ∈ [[a, b]], HasDerivWithinAt u (u' x) [[a, b]] x)
    (hv : ∀ x ∈ [[a, b]], HasDerivWithinAt v (v' x) [[a, b]] x)
    (hu' : IntervalIntegrable u' volume a b)
    (hv' : IntervalIntegrable v' volume a b) :
    HasIntervalIntegral (fun x ↦ u' x * v x + u x * v' x) (u b * v b - u a * v a) volume a b :=
  hasIntervalIntegral_deriv_mul_eq_sub_of_hasDerivAt
    (fun x hx ↦ (hu x hx).continuousWithinAt)
    (fun x hx ↦ (hv x hx).continuousWithinAt)
    (fun x hx ↦ hu x (mem_Icc_of_Ioo hx) |>.hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    (fun x hx ↦ hv x (mem_Icc_of_Ioo hx) |>.hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    hu' hv'

theorem integral_deriv_mul_eq_sub_of_hasDerivWithinAt
    (hu : ∀ x ∈ [[a, b]], HasDerivWithinAt u (u' x) [[a, b]] x)
    (hv : ∀ x ∈ [[a, b]], HasDerivWithinAt v (v' x) [[a, b]] x)
    (hu' : IntervalIntegrable u' volume a b)
    (hv' : IntervalIntegrable v' volume a b) :
    intervalIntegral (fun x ↦ u' x * v x + u x * v' x) a b volume
      (hasIntervalIntegral_deriv_mul_eq_sub_of_hasDerivWithinAt
        hu hv hu' hv').intervalIntegralExists =
      u b * v b - u a * v a :=
  (hasIntervalIntegral_deriv_mul_eq_sub_of_hasDerivWithinAt
        hu hv hu' hv').intervalIntegral_eq

theorem hasIntervalIntegral_deriv_mul_eq_sub
    (hu : ∀ x ∈ [[a, b]], HasDerivAt u (u' x) x) (hv : ∀ x ∈ [[a, b]], HasDerivAt v (v' x) x)
    (hu' : IntervalIntegrable u' volume a b) (hv' : IntervalIntegrable v' volume a b) :
    HasIntervalIntegral (fun x ↦ u' x * v x + u x * v' x) (u b * v b - u a * v a) volume a b :=
  hasIntervalIntegral_deriv_mul_eq_sub_of_hasDerivWithinAt
    (fun x hx ↦ hu x hx |>.hasDerivWithinAt) (fun x hx ↦ hv x hx |>.hasDerivWithinAt) hu' hv'

theorem integral_deriv_mul_eq_sub
    (hu : ∀ x ∈ [[a, b]], HasDerivAt u (u' x) x) (hv : ∀ x ∈ [[a, b]], HasDerivAt v (v' x) x)
    (hu' : IntervalIntegrable u' volume a b) (hv' : IntervalIntegrable v' volume a b) :
    intervalIntegral (fun x ↦ u' x * v x + u x * v' x) a b volume
      (hasIntervalIntegral_deriv_mul_eq_sub
        hu hv hu' hv').intervalIntegralExists =
      u b * v b - u a * v a :=
  (hasIntervalIntegral_deriv_mul_eq_sub
        hu hv hu' hv').intervalIntegral_eq

theorem hasIntervalIntegral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    (hu : ContinuousOn u [[a, b]]) (hv : ContinuousOn v [[a, b]])
    (huu' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt u (u' x) (Ioi x) x)
    (hvv' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt v (v' x) (Ioi x) x)
    (hu' : IntervalIntegrable u' volume a b) (hv' : IntervalIntegrable v' volume a b)
    {w : A} (hw : HasIntervalIntegral (fun x ↦ u' x * v x) w volume a b) :
    HasIntervalIntegral (fun x ↦ u x * v' x) (u b * v b - u a * v a - w) volume a b := by
  exact (hasIntervalIntegral_deriv_mul_eq_sub_of_hasDeriv_right
    hu hv huu' hvv' hu' hv').of_add_left hw

theorem integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    (hu : ContinuousOn u [[a, b]]) (hv : ContinuousOn v [[a, b]])
    (huu' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt u (u' x) (Ioi x) x)
    (hvv' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt v (v' x) (Ioi x) x)
    (hu' : IntervalIntegrable u' volume a b) (hv' : IntervalIntegrable v' volume a b)
    (hw : IntervalIntegralExists (fun x ↦ u' x * v x) volume a b) :
    intervalIntegral (fun x ↦ u x * v' x) a b volume
      (hasIntervalIntegral_mul_deriv_eq_deriv_mul_of_hasDeriv_right hu hv huu' hvv' hu' hv'
        hw.choose_spec).intervalIntegralExists =
      u b * v b - u a * v a - ∫ x in a..b, u' x * v x :=
  (hasIntervalIntegral_mul_deriv_eq_deriv_mul_of_hasDeriv_right hu hv huu' hvv' hu' hv'
    (hasIntervalIntegral_intervalIntegral hw)).intervalIntegral_eq

theorem hasIntervalIntegral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (hu : ContinuousOn u [[a, b]]) (hv : ContinuousOn v [[a, b]])
    (huu' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt u (u' x) x)
    (hvv' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt v (v' x) x)
    (hu' : IntervalIntegrable u' volume a b) (hv' : IntervalIntegrable v' volume a b)
    {w : A} (hw : HasIntervalIntegral (fun x ↦ u' x * v x) w volume a b) :
    HasIntervalIntegral (fun x ↦ u x * v' x) (u b * v b - u a * v a - w) volume a b :=
  hasIntervalIntegral_mul_deriv_eq_deriv_mul_of_hasDeriv_right hu hv
        (fun x hx ↦ (huu' x hx).hasDerivWithinAt)
        (fun x hx ↦ (hvv' x hx).hasDerivWithinAt) hu' hv' hw

theorem integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (hu : ContinuousOn u [[a, b]]) (hv : ContinuousOn v [[a, b]])
    (huu' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt u (u' x) x)
    (hvv' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt v (v' x) x)
    (hu' : IntervalIntegrable u' volume a b) (hv' : IntervalIntegrable v' volume a b)
    (hw : IntervalIntegralExists (fun x ↦ u' x * v x) volume a b) :
    intervalIntegral (fun x ↦ u x * v' x) a b volume
      (hasIntervalIntegral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu hv huu' hvv' hu' hv'
        hw.choose_spec).intervalIntegralExists =
      u b * v b - u a * v a - ∫ x in a..b, u' x * v x :=
  (hasIntervalIntegral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu hv huu' hvv' hu' hv'
    (hasIntervalIntegral_intervalIntegral hw)).intervalIntegral_eq

theorem hasIntervalIntegral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (hu : ∀ x ∈ [[a, b]], HasDerivWithinAt u (u' x) [[a, b]] x)
    (hv : ∀ x ∈ [[a, b]], HasDerivWithinAt v (v' x) [[a, b]] x)
    (hu' : IntervalIntegrable u' volume a b) (hv' : IntervalIntegrable v' volume a b)
    {w : A} (hw : HasIntervalIntegral (fun x ↦ u' x * v x) w volume a b) :
    HasIntervalIntegral (fun x ↦ u x * v' x) (u b * v b - u a * v a - w) volume a b :=
  hasIntervalIntegral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (fun x hx ↦ (hu x hx).continuousWithinAt)
    (fun x hx ↦ (hv x hx).continuousWithinAt)
    (fun x hx ↦ hu x (mem_Icc_of_Ioo hx) |>.hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    (fun x hx ↦ hv x (mem_Icc_of_Ioo hx) |>.hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    hu' hv' hw

theorem integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (hu : ∀ x ∈ [[a, b]], HasDerivWithinAt u (u' x) [[a, b]] x)
    (hv : ∀ x ∈ [[a, b]], HasDerivWithinAt v (v' x) [[a, b]] x)
    (hu' : IntervalIntegrable u' volume a b) (hv' : IntervalIntegrable v' volume a b)
    (hw : IntervalIntegralExists (fun x ↦ u' x * v x) volume a b) :
    intervalIntegral (fun x ↦ u x * v' x) a b volume
      (hasIntervalIntegral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hu hv hu' hv'
        hw.choose_spec).intervalIntegralExists =
      u b * v b - u a * v a - ∫ x in a..b, u' x * v x :=
  (hasIntervalIntegral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hu hv hu' hv'
    (hasIntervalIntegral_intervalIntegral hw)).intervalIntegral_eq

theorem hasIntervalIntegral_mul_deriv_eq_deriv_mul
    (hu : ∀ x ∈ [[a, b]], HasDerivAt u (u' x) x) (hv : ∀ x ∈ [[a, b]], HasDerivAt v (v' x) x)
    (hu' : IntervalIntegrable u' volume a b) (hv' : IntervalIntegrable v' volume a b)
    {w : A} (hw : HasIntervalIntegral (fun x ↦ u' x * v x) w volume a b) :
    HasIntervalIntegral (fun x ↦ u x * v' x) (u b * v b - u a * v a - w) volume a b :=
  hasIntervalIntegral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (fun x hx ↦ (hu x hx).hasDerivWithinAt) (fun x hx ↦ (hv x hx).hasDerivWithinAt) hu' hv' hw

theorem integral_mul_deriv_eq_deriv_mul
    (hu : ∀ x ∈ [[a, b]], HasDerivAt u (u' x) x) (hv : ∀ x ∈ [[a, b]], HasDerivAt v (v' x) x)
    (hu' : IntervalIntegrable u' volume a b) (hv' : IntervalIntegrable v' volume a b)
    (hw : IntervalIntegralExists (fun x ↦ u' x * v x) volume a b) :
    intervalIntegral (fun x ↦ u x * v' x) a b volume
      (hasIntervalIntegral_mul_deriv_eq_deriv_mul hu hv hu' hv'
        hw.choose_spec).intervalIntegralExists =
      u b * v b - u a * v a - ∫ x in a..b, u' x * v x :=
  (hasIntervalIntegral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    (hasIntervalIntegral_intervalIntegral hw)).intervalIntegral_eq

end Mul

section SMul
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
variable [IsScalarTower ℝ 𝕜 E]
variable {u u' : ℝ → 𝕜}
variable {v v' : ℝ → E}

theorem hasIntervalIntegral_deriv_smul_eq_sub_of_hasDeriv_right (hu : ContinuousOn u [[a, b]])
    (hv : ContinuousOn v [[a, b]])
    (huu' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt u (u' x) (Ioi x) x)
    (hvv' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt v (v' x) (Ioi x) x)
    (hu' : IntervalIntegrable u' volume a b)
    (hv' : IntervalIntegrable v' volume a b) :
    HasIntervalIntegral (fun x ↦ u' x • v x + u x • v' x) (u b • v b - u a • v a) volume a b := by
  simp_rw [add_comm]
  apply hasIntervalIntegral_of_hasDeriv_right (hu.smul hv) fun x hx ↦ (huu' x hx).smul (hvv' x hx)
  exact (hv'.continuousOn_smul hu).add (hu'.smul_continuousOn hv)

theorem integral_deriv_smul_eq_sub_of_hasDeriv_right (hu : ContinuousOn u [[a, b]])
    (hv : ContinuousOn v [[a, b]])
    (huu' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt u (u' x) (Ioi x) x)
    (hvv' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt v (v' x) (Ioi x) x)
    (hu' : IntervalIntegrable u' volume a b)
    (hv' : IntervalIntegrable v' volume a b) :
    intervalIntegral (fun x ↦ u' x • v x + u x • v' x) a b volume
      (hasIntervalIntegral_deriv_smul_eq_sub_of_hasDeriv_right
        hu hv huu' hvv' hu' hv').intervalIntegralExists =
      u b • v b - u a • v a :=
  (hasIntervalIntegral_deriv_smul_eq_sub_of_hasDeriv_right
        hu hv huu' hvv' hu' hv').intervalIntegral_eq

theorem hasIntervalIntegral_smul_deriv_eq_deriv_smul_of_hasDeriv_right
    (hu : ContinuousOn u [[a, b]]) (hv : ContinuousOn v [[a, b]])
    (huu' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt u (u' x) (Ioi x) x)
    (hvv' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt v (v' x) (Ioi x) x)
    (hu' : IntervalIntegrable u' volume a b) (hv' : IntervalIntegrable v' volume a b)
    {w : E} (hw : HasIntervalIntegral (fun x ↦ u' x • v x) w volume a b) :
    HasIntervalIntegral (fun x ↦ u x • v' x) (u b • v b - u a • v a - w) volume a b := by
  exact (hasIntervalIntegral_deriv_smul_eq_sub_of_hasDeriv_right
    hu hv huu' hvv' hu' hv').of_add_left hw

theorem integral_smul_deriv_eq_deriv_smul_of_hasDeriv_right
    (hu : ContinuousOn u [[a, b]]) (hv : ContinuousOn v [[a, b]])
    (huu' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt u (u' x) (Ioi x) x)
    (hvv' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt v (v' x) (Ioi x) x)
    (hu' : IntervalIntegrable u' volume a b) (hv' : IntervalIntegrable v' volume a b)
    (hw : IntervalIntegralExists (fun x ↦ u' x • v x) volume a b) :
    intervalIntegral (fun x ↦ u x • v' x) a b volume
      (hasIntervalIntegral_smul_deriv_eq_deriv_smul_of_hasDeriv_right hu hv huu' hvv' hu' hv'
        hw.choose_spec).intervalIntegralExists =
      u b • v b - u a • v a - ∫ x in a..b, u' x • v x :=
  (hasIntervalIntegral_smul_deriv_eq_deriv_smul_of_hasDeriv_right hu hv huu' hvv' hu' hv'
    (hasIntervalIntegral_intervalIntegral hw)).intervalIntegral_eq

theorem hasIntervalIntegral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    (hu : ContinuousOn u [[a, b]]) (hv : ContinuousOn v [[a, b]])
    (huu' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt u (u' x) x)
    (hvv' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt v (v' x) x)
    (hu' : IntervalIntegrable u' volume a b) (hv' : IntervalIntegrable v' volume a b)
    {w : E} (hw : HasIntervalIntegral (fun x ↦ u' x • v x) w volume a b) :
    HasIntervalIntegral (fun x ↦ u x • v' x) (u b • v b - u a • v a - w) volume a b :=
  hasIntervalIntegral_smul_deriv_eq_deriv_smul_of_hasDeriv_right hu hv
        (fun x hx ↦ (huu' x hx).hasDerivWithinAt)
        (fun x hx ↦ (hvv' x hx).hasDerivWithinAt) hu' hv' hw

theorem integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    (hu : ContinuousOn u [[a, b]]) (hv : ContinuousOn v [[a, b]])
    (huu' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt u (u' x) x)
    (hvv' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt v (v' x) x)
    (hu' : IntervalIntegrable u' volume a b) (hv' : IntervalIntegrable v' volume a b)
    (hw : IntervalIntegralExists (fun x ↦ u' x • v x) volume a b) :
    intervalIntegral (fun x ↦ u x • v' x) a b volume
      (hasIntervalIntegral_smul_deriv_eq_deriv_smul_of_hasDerivAt hu hv huu' hvv' hu' hv'
        hw.choose_spec).intervalIntegralExists =
      u b • v b - u a • v a - ∫ x in a..b, u' x • v x :=
  (hasIntervalIntegral_smul_deriv_eq_deriv_smul_of_hasDerivAt hu hv huu' hvv' hu' hv'
    (hasIntervalIntegral_intervalIntegral hw)).intervalIntegral_eq

theorem hasIntervalIntegral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt
    (hu : ∀ x ∈ [[a, b]], HasDerivWithinAt u (u' x) [[a, b]] x)
    (hv : ∀ x ∈ [[a, b]], HasDerivWithinAt v (v' x) [[a, b]] x)
    (hu' : IntervalIntegrable u' volume a b) (hv' : IntervalIntegrable v' volume a b)
    {w : E} (hw : HasIntervalIntegral (fun x ↦ u' x • v x) w volume a b) :
    HasIntervalIntegral (fun x ↦ u x • v' x) (u b • v b - u a • v a - w) volume a b :=
  hasIntervalIntegral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    (fun x hx ↦ (hu x hx).continuousWithinAt)
    (fun x hx ↦ (hv x hx).continuousWithinAt)
    (fun x hx ↦ hu x (mem_Icc_of_Ioo hx) |>.hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    (fun x hx ↦ hv x (mem_Icc_of_Ioo hx) |>.hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    hu' hv' hw

theorem integral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt
    (hu : ∀ x ∈ [[a, b]], HasDerivWithinAt u (u' x) [[a, b]] x)
    (hv : ∀ x ∈ [[a, b]], HasDerivWithinAt v (v' x) [[a, b]] x)
    (hu' : IntervalIntegrable u' volume a b) (hv' : IntervalIntegrable v' volume a b)
    (hw : IntervalIntegralExists (fun x ↦ u' x • v x) volume a b) :
    intervalIntegral (fun x ↦ u x • v' x) a b volume
      (hasIntervalIntegral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt hu hv hu' hv'
        hw.choose_spec).intervalIntegralExists =
      u b • v b - u a • v a - ∫ x in a..b, u' x • v x :=
  (hasIntervalIntegral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt hu hv hu' hv'
    (hasIntervalIntegral_intervalIntegral hw)).intervalIntegral_eq

theorem hasIntervalIntegral_smul_deriv_eq_deriv_smul
    (hu : ∀ x ∈ [[a, b]], HasDerivAt u (u' x) x) (hv : ∀ x ∈ [[a, b]], HasDerivAt v (v' x) x)
    (hu' : IntervalIntegrable u' volume a b) (hv' : IntervalIntegrable v' volume a b)
    {w : E} (hw : HasIntervalIntegral (fun x ↦ u' x • v x) w volume a b) :
    HasIntervalIntegral (fun x ↦ u x • v' x) (u b • v b - u a • v a - w) volume a b :=
  hasIntervalIntegral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt
    (fun x hx ↦ (hu x hx).hasDerivWithinAt) (fun x hx ↦ (hv x hx).hasDerivWithinAt) hu' hv' hw

theorem integral_smul_deriv_eq_deriv_smul
    (hu : ∀ x ∈ [[a, b]], HasDerivAt u (u' x) x) (hv : ∀ x ∈ [[a, b]], HasDerivAt v (v' x) x)
    (hu' : IntervalIntegrable u' volume a b) (hv' : IntervalIntegrable v' volume a b)
    (hw : IntervalIntegralExists (fun x ↦ u' x • v x) volume a b) :
    intervalIntegral (fun x ↦ u x • v' x) a b volume
      (hasIntervalIntegral_smul_deriv_eq_deriv_smul hu hv hu' hv'
        hw.choose_spec).intervalIntegralExists =
      u b • v b - u a • v a - ∫ x in a..b, u' x • v x :=
  (hasIntervalIntegral_smul_deriv_eq_deriv_smul hu hv hu' hv'
    (hasIntervalIntegral_intervalIntegral hw)).intervalIntegral_eq

end SMul

end Parts

section Substitution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : ℝ → ℝ}
  {g g' : ℝ → E} {v : E}

open UniformSpace Filter

theorem _root_.MeasureTheory.HasIntervalIntegral.of_completion
    (hi : IntervalIntegrable g volume a b)
    (h : HasIntervalIntegral (fun x ↦ (g x : Completion E)) (v : Completion E) volume a b) :
    HasIntervalIntegral g v volume a b := by
  let T : E →L[ℝ] Completion E := Completion.toComplL
  have hT := T.integrable_comp (show Integrable g (volume.restrict (Ι a b)) from hi.def')
  refine ⟨hi.def', ?_⟩
  rw [L1.completedIntegral_apply]
  apply hT.hasBochnerIntegral.unique
  unfold HasIntervalIntegral at h
  split_ifs at h ⊢ <;> simpa only [Completion.coe_neg] using! h

/-- Change of variables for a continuously parametrized interval. A primitive of the
transformed integrand in the completion suffices for the intermediate endpoints. -/
theorem hasIntervalIntegral_deriv_smul_comp''' (hf : ContinuousOn f [[a, b]])
    (hff' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt f (f' x) (Ioi x) x)
    (hg_cont : ContinuousOn g (f '' Ioo (min a b) (max a b)))
    (hg1 : IntegrableOn g (f '' [[a, b]]) volume)
    (hg2 : IntegrableOn (fun x ↦ f' x • (g ∘ f) x) [[a, b]] volume)
    (hv : HasIntervalIntegral g v volume (f a) (f b)) :
    HasIntervalIntegral (fun x ↦ f' x • (g ∘ f) x) v volume a b := by
  let T : E →L[ℝ] Completion E := Completion.toComplL
  let K := [[sInf (f '' [[a, b]]), sSup (f '' [[a, b]])]]
  have hK : f '' [[a, b]] = K := hf.image_uIcc
  have hmem : MapsTo f [[a, b]] K := hK ▸ mapsTo_image _ _
  have hi : IntegrableOn (T ∘ g) K volume := by rw [← hK]; exact T.integrable_comp hg1
  obtain ⟨P, hPc, hP⟩ := exists_continuousOn_primitive hi (f a) (hmem left_mem_uIcc)
  have h_cont : ContinuousOn (P ∘ f) [[a, b]] := hPc.comp hf hmem
  have h_der : ∀ x ∈ Ioo (min a b) (max a b),
      HasDerivWithinAt (P ∘ f) (f' x • T (g (f x))) (Ioi x) x := by
    intro x hx
    obtain ⟨c, hc⟩ := nonempty_Ioo.mpr hx.1
    obtain ⟨d, hd⟩ := nonempty_Ioo.mpr hx.2
    have cdsub : [[c, d]] ⊆ Ioo (min a b) (max a b) := by
      rw [uIcc_of_le (hc.2.trans hd.1).le]
      exact Icc_subset_Ioo hc.1 hd.2
    let J := [[sInf (f '' [[c, d]]), sSup (f '' [[c, d]])]]
    have hJ : f '' [[c, d]] = J := (hf.mono (cdsub.trans Ioo_subset_Icc_self)).image_uIcc
    have hsub : J ⊆ K := by
      rw [← hJ, ← hK]
      exact image_mono (cdsub.trans Ioo_subset_Icc_self)
    have hJc : ContinuousOn (T ∘ g) J := by
      rw [← hJ]
      exact T.continuous.comp_continuousOn (hg_cont.mono (image_mono cdsub))
    have h2x : f x ∈ J := by rw [← hJ]; exact mem_image_of_mem _ (mem_uIcc_of_le hc.2.le hd.1.le)
    have : Fact (f x ∈ J) := ⟨h2x⟩
    have hP' : ∀ᶠ t in 𝓝[J] f x, HasIntervalIntegral (T ∘ g) (P t) volume (f a) t :=
      Filter.mem_of_superset self_mem_nhdsWithin (fun t ht ↦ hP t (hsub ht))
    have h := integral_hasDerivWithinAt_right hP' (hJc _ h2x)
    refine (h.scomp x ((hff' x hx).Ioo_of_Ioi hd.1) ?_).Ioi_of_Ioo hd.1
    rw [← hJ]
    exact (mapsTo_image _ _).mono
      (Ioo_subset_Icc_self.trans ((Icc_subset_Icc_left hc.2.le).trans Icc_subset_uIcc)) Subset.rfl
  have hI : IntervalIntegrable (fun x ↦ f' x • T (g (f x))) volume a b := by
    rw [intervalIntegrable_iff']
    simpa only [IntegrableOn, Function.comp_def, map_smul] using! T.integrable_comp hg2
  have h := hasIntervalIntegral_of_hasDeriv_right h_cont h_der hI
  have ha := (hP _ (hmem left_mem_uIcc)).unique HasIntervalIntegral.refl
  have hb := (hP _ (hmem right_mem_uIcc)).unique (hv.continuousLinearMap T)
  apply HasIntervalIntegral.of_completion ((intervalIntegrable_iff' (by simp)).mpr hg2)
  simpa only [Function.comp_apply, ha, hb, sub_zero, T, Completion.coe_smul,
    Completion.coe_toComplL] using h

theorem integral_deriv_smul_comp''' (hf : ContinuousOn f [[a, b]])
    (hff' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt f (f' x) (Ioi x) x)
    (hg_cont : ContinuousOn g (f '' Ioo (min a b) (max a b))) (hg1 : IntegrableOn g (f '' [[a, b]]))
    (hg2 : IntegrableOn (fun x ↦ f' x • (g ∘ f) x) [[a, b]])
    (hv : IntervalIntegralExists g volume (f a) (f b)) :
    intervalIntegral (fun x ↦ f' x • (g ∘ f) x) a b volume
      (hasIntervalIntegral_deriv_smul_comp''' hf hff' hg_cont hg1 hg2
        hv.choose_spec).intervalIntegralExists = ∫ x in f a..f b, g x :=
  (hasIntervalIntegral_deriv_smul_comp''' hf hff' hg_cont hg1 hg2
    (hasIntervalIntegral_intervalIntegral hv)).intervalIntegral_eq

theorem hasIntervalIntegral_deriv_smul_comp'' (hf : ContinuousOn f [[a, b]])
    (hff' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt f (f' x) (Ioi x) x)
    (hf' : ContinuousOn f' [[a, b]]) (hg : ContinuousOn g (f '' [[a, b]]))
    (hv : HasIntervalIntegral g v volume (f a) (f b)) :
    HasIntervalIntegral (fun x ↦ f' x • (g ∘ f) x) v volume a b := by
  refine hasIntervalIntegral_deriv_smul_comp''' hf hff'
    (hg.mono <| image_mono Ioo_subset_Icc_self) ?_
    (hf'.smul (hg.comp hf <| subset_preimage_image f _)).integrableOn_Icc hv
  rw [hf.image_uIcc] at hg ⊢
  exact hg.integrableOn_Icc

theorem integral_deriv_smul_comp'' (hf : ContinuousOn f [[a, b]])
    (hff' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt f (f' x) (Ioi x) x)
    (hf' : ContinuousOn f' [[a, b]]) (hg : ContinuousOn g (f '' [[a, b]]))
    (hv : IntervalIntegralExists g volume (f a) (f b)) :
    intervalIntegral (fun x ↦ f' x • (g ∘ f) x) a b volume
      (hasIntervalIntegral_deriv_smul_comp'' hf hff' hf' hg
        hv.choose_spec).intervalIntegralExists = ∫ x in f a..f b, g x :=
  (hasIntervalIntegral_deriv_smul_comp'' hf hff' hf' hg
    (hasIntervalIntegral_intervalIntegral hv)).intervalIntegral_eq

theorem hasIntervalIntegral_deriv_smul_comp' (h : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)
    (h' : ContinuousOn f' (uIcc a b)) (hg : ContinuousOn g (f '' [[a, b]]))
    (hv : HasIntervalIntegral g v volume (f a) (f b)) :
    HasIntervalIntegral (fun x ↦ f' x • (g ∘ f) x) v volume a b :=
  hasIntervalIntegral_deriv_smul_comp'' (fun x hx ↦ (h x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (h x <| Ioo_subset_Icc_self hx).hasDerivWithinAt) h' hg hv

theorem integral_deriv_smul_comp' (h : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)
    (h' : ContinuousOn f' (uIcc a b)) (hg : ContinuousOn g (f '' [[a, b]]))
    (hv : IntervalIntegralExists g volume (f a) (f b)) :
    intervalIntegral (fun x ↦ f' x • (g ∘ f) x) a b volume
      (hasIntervalIntegral_deriv_smul_comp' h h' hg
        hv.choose_spec).intervalIntegralExists = ∫ x in f a..f b, g x :=
  (hasIntervalIntegral_deriv_smul_comp' h h' hg
    (hasIntervalIntegral_intervalIntegral hv)).intervalIntegral_eq

theorem hasIntervalIntegral_deriv_smul_comp (h : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)
    (h' : ContinuousOn f' (uIcc a b)) (hg : Continuous g)
    (hv : HasIntervalIntegral g v volume (f a) (f b)) :
    HasIntervalIntegral (fun x ↦ f' x • (g ∘ f) x) v volume a b :=
  hasIntervalIntegral_deriv_smul_comp' h h' hg.continuousOn hv

theorem integral_deriv_smul_comp (h : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)
    (h' : ContinuousOn f' (uIcc a b)) (hg : Continuous g)
    (hv : IntervalIntegralExists g volume (f a) (f b)) :
    intervalIntegral (fun x ↦ f' x • (g ∘ f) x) a b volume
      (hasIntervalIntegral_deriv_smul_comp h h' hg
        hv.choose_spec).intervalIntegralExists = ∫ x in f a..f b, g x :=
  (hasIntervalIntegral_deriv_smul_comp h h' hg
    (hasIntervalIntegral_intervalIntegral hv)).intervalIntegral_eq

private theorem hasIntervalIntegral_comp_of_nonneg_of_le (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hff' : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, 0 ≤ f' x) (hv : HasIntervalIntegral g v volume (f a) (f b)) :
    HasIntervalIntegral (fun x ↦ f' x • g (f x)) v volume a b := by
  have M : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) hf
    · rw [interior_Icc]
      exact fun z hz ↦ (hff' z hz).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro z hz
      simpa [(hff' z hz).deriv] using hf' z hz
  have hle := M (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have he : Icc (f a) (f b) =ᵐ[volume] f '' Ioo a b := by
    rw [← hf.image_Icc_of_monotoneOn hab M]
    refine ae_eq_set.mpr ⟨?_, by simp [show f '' Ioo a b \ f '' Icc a b = ∅ by grind]⟩
    have : f '' Icc a b \ f '' Ioo a b ⊆ {f a, f b} := by grind
    exact measure_mono_null this (Finite.measure_zero (by simp) volume)
  have hh : Integrable (fun x ↦ f' x • g (f x)) (volume.restrict (Ioo a b)) :=
    ((integrableOn_Icc_iff_integrableOn_Ioo (by simp) (by simp)).mp <|
      (integrableOn_Icc_deriv_smul_iff_of_deriv_nonneg hf hff' hf' hab).mpr
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hle).mp hv.intervalIntegrable))
  rw [hasIntervalIntegral_iff_of_le hle, restrict_Ioc_eq_restrict_Icc,
    Measure.restrict_congr_set he] at hv
  rw [hasIntervalIntegral_iff_of_le hab, ← restrict_Ioo_eq_restrict_Ioc]
  have hchange (u : ℝ → ℝ) :
      ∫⁻ x in f '' Ioo a b, ENNReal.ofReal (u x) =
        ∫⁻ x in Ioo a b, ENNReal.ofReal (f' x * u (f x)) := by
    rw [lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo
      (fun x hx ↦ (hff' x hx).hasDerivWithinAt) (M.mono Ioo_subset_Icc_self)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [ENNReal.ofReal_mul (hf' x hx)]
  refine ⟨hh, ?_⟩
  rw [L1.completedIntegral_apply]
  let T : E →L[ℝ] Completion E := Completion.toComplL
  have hT := T.integrable_comp hh
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun L ↦ ?_
  have h₁ := hT.hasBochnerIntegral.continuousLinearMap L
  have h₂ := hv.continuousLinearMap (L.comp T)
  refine h₁.integral_eq.symm.trans (Eq.trans ?_ h₂.integral_eq)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part h₁.integrable,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part h₂.integrable]
  simp only [Function.comp_apply]
  rw [hchange (fun x ↦ (L.comp T) (g x)), hchange (fun x ↦ -(L.comp T) (g x))]
  simp only [map_smul, smul_eq_mul, mul_neg,
    ContinuousLinearMap.comp_apply]

theorem hasIntervalIntegral_deriv_smul_comp_of_deriv_nonneg (hf : ContinuousOn f [[a, b]])
    (hff' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo (min a b) (max a b), 0 ≤ f' x)
    (hv : HasIntervalIntegral g v volume (f a) (f b)) :
    HasIntervalIntegral (fun x ↦ f' x • (g ∘ f) x) v volume a b := by
  rcases le_total a b with hab | hba
  · simp only [uIcc_of_le hab, min_eq_left hab, max_eq_right hab] at hf hff' hf'
    exact hasIntervalIntegral_comp_of_nonneg_of_le (f := f) (g := g) hab hf hff' hf' hv
  · simp only [uIcc_of_ge hba, min_eq_right hba, max_eq_left hba] at hf hff' hf'
    simpa only [neg_neg, Function.comp_def] using!
      (hasIntervalIntegral_comp_of_nonneg_of_le (f := f) (g := g)
        hba hf hff' hf' hv.symm).symm

theorem hasIntervalIntegral_deriv_smul_comp_of_deriv_nonpos (hf : ContinuousOn f [[a, b]])
    (hff' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo (min a b) (max a b), f' x ≤ 0)
    (hv : HasIntervalIntegral g v volume (f a) (f b)) :
    HasIntervalIntegral (fun x ↦ f' x • (g ∘ f) x) v volume a b := by
  have ht : HasIntervalIntegral (fun x ↦ g (-x)) (-v) volume (-f a) (-f b) :=
    HasIntervalIntegral.comp_neg (by simpa using hv.symm)
  have hu := hasIntervalIntegral_deriv_smul_comp_of_deriv_nonneg hf.fun_neg
    (fun x hx ↦ (hff' x hx).neg) (fun x hx ↦ neg_nonneg.mpr (hf' x hx)) ht
  simpa only [Pi.neg_def, Function.comp_def, neg_neg, neg_smul] using! hu.neg

theorem integral_deriv_smul_comp_of_deriv_nonneg (hf : ContinuousOn f [[a, b]])
    (hff' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo (min a b) (max a b), 0 ≤ f' x)
    (hv : IntervalIntegralExists g volume (f a) (f b)) :
    intervalIntegral (fun x ↦ f' x • (g ∘ f) x) a b volume
      (hasIntervalIntegral_deriv_smul_comp_of_deriv_nonneg hf hff' hf'
        hv.choose_spec).intervalIntegralExists = ∫ u in f a..f b, g u :=
  (hasIntervalIntegral_deriv_smul_comp_of_deriv_nonneg hf hff' hf'
    (hasIntervalIntegral_intervalIntegral hv)).intervalIntegral_eq

lemma integrable_deriv_smul_comp_iff_of_deriv_nonneg (hf : ContinuousOn f [[a, b]])
    (hff' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo (min a b) (max a b), 0 ≤ f' x) :
    IntervalIntegrable (fun x ↦ f' x • (g ∘ f) x) volume a b ↔
      IntervalIntegrable g volume (f a) (f b) := by
  have M : MonotoneOn f (uIcc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_uIcc a b) hf
    · rw [uIcc, interior_Icc]
      exact fun z hz ↦ (hff' z hz).differentiableAt.differentiableWithinAt
    · rw [uIcc, interior_Icc]
      intro z hz
      simpa [(hff' z hz).deriv] using hf' z hz
  simp only [Function.comp_apply]
  rcases le_or_gt a b with hab | hab
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab,
      integrableOn_Icc_deriv_smul_iff_of_deriv_nonneg,
      intervalIntegrable_iff_integrableOn_Icc_of_le]
    · apply M left_mem_uIcc right_mem_uIcc hab
    · rwa [uIcc_of_le hab] at hf
    · grind
    · grind
    · exact hab
  · rw [IntervalIntegrable.symm_iff, intervalIntegrable_iff_integrableOn_Icc_of_le hab.le,
      integrableOn_Icc_deriv_smul_iff_of_deriv_nonneg,
      IntervalIntegrable.symm_iff, intervalIntegrable_iff_integrableOn_Icc_of_le]
    · apply M right_mem_uIcc left_mem_uIcc hab.le
    · rwa [uIcc_of_ge hab.le] at hf
    · grind
    · grind
    · exact hab.le

theorem integral_deriv_smul_comp_of_deriv_nonpos (hf : ContinuousOn f [[a, b]])
    (hff' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo (min a b) (max a b), f' x ≤ 0)
    (hv : IntervalIntegralExists g volume (f a) (f b)) :
    intervalIntegral (fun x ↦ f' x • (g ∘ f) x) a b volume
      (hasIntervalIntegral_deriv_smul_comp_of_deriv_nonpos hf hff' hf'
        hv.choose_spec).intervalIntegralExists = ∫ u in f a..f b, g u :=
  (hasIntervalIntegral_deriv_smul_comp_of_deriv_nonpos hf hff' hf'
    (hasIntervalIntegral_intervalIntegral hv)).intervalIntegral_eq

lemma integrable_deriv_smul_comp_iff_of_deriv_nonpos (hf : ContinuousOn f [[a, b]])
    (hff' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo (min a b) (max a b), f' x ≤ 0) :
    IntervalIntegrable (fun x ↦ f' x • (g ∘ f) x) volume a b ↔
      IntervalIntegrable g volume (f a) (f b) := by
  have M : AntitoneOn f (uIcc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_uIcc a b) hf
    · rw [uIcc, interior_Icc]
      exact fun z hz ↦ (hff' z hz).differentiableAt.differentiableWithinAt
    · rw [uIcc, interior_Icc]
      intro z hz
      simpa [(hff' z hz).deriv] using hf' z hz
  simp only [Function.comp_apply]
  rcases le_or_gt a b with hab | hab
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab,
      integrableOn_Icc_deriv_smul_iff_of_deriv_nonpos,
      IntervalIntegrable.symm_iff, intervalIntegrable_iff_integrableOn_Icc_of_le]
    · apply M left_mem_uIcc right_mem_uIcc hab
    · rwa [uIcc_of_le hab] at hf
    · grind
    · grind
    · exact hab
  · rw [IntervalIntegrable.symm_iff, intervalIntegrable_iff_integrableOn_Icc_of_le hab.le,
      integrableOn_Icc_deriv_smul_iff_of_deriv_nonpos,
      intervalIntegrable_iff_integrableOn_Icc_of_le]
    · apply M right_mem_uIcc left_mem_uIcc hab.le
    · rwa [uIcc_of_ge hab.le] at hf
    · grind
    · grind
    · exact hab.le

/-- With derivative of fixed sign, substitution preserves the existence condition
in both directions, including for incomplete targets. -/
theorem hasIntervalIntegral_deriv_smul_comp_iff_of_deriv_nonneg
    (hf : ContinuousOn f [[a, b]])
    (hff' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo (min a b) (max a b), 0 ≤ f' x) :
    HasIntervalIntegral (fun x ↦ f' x • (g ∘ f) x) v volume a b ↔
      HasIntervalIntegral g v volume (f a) (f b) := by
  refine ⟨?_, hasIntervalIntegral_deriv_smul_comp_of_deriv_nonneg hf hff' hf'⟩
  intro h
  have hi := (integrable_deriv_smul_comp_iff_of_deriv_nonneg (g := g)
    hf hff' hf').mp h.intervalIntegrable
  let T : E →L[ℝ] Completion E := Completion.toComplL
  have ht : IntervalIntegrable (T ∘ g) volume (f a) (f b) :=
    intervalIntegrable_iff.mpr (T.integrable_comp hi.def')
  have hv := hasIntervalIntegral_deriv_smul_comp_of_deriv_nonneg hf hff' hf'
    ht.hasIntervalIntegral
  have hu : HasIntervalIntegral (fun x ↦ f' x • ((T ∘ g) ∘ f) x) (T v) volume a b := by
    simpa only [Function.comp_def, map_smul] using! h.continuousLinearMap T
  apply HasIntervalIntegral.of_completion hi
  exact (intervalIntegral_eq_iff_hasIntervalIntegral ht.intervalIntegralExists).mp (hv.unique hu)

/-- With derivative of fixed sign, substitution preserves the existence condition
in both directions, including for incomplete targets. -/
theorem hasIntervalIntegral_deriv_smul_comp_iff_of_deriv_nonpos
    (hf : ContinuousOn f [[a, b]])
    (hff' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo (min a b) (max a b), f' x ≤ 0) :
    HasIntervalIntegral (fun x ↦ f' x • (g ∘ f) x) v volume a b ↔
      HasIntervalIntegral g v volume (f a) (f b) := by
  refine ⟨?_, hasIntervalIntegral_deriv_smul_comp_of_deriv_nonpos hf hff' hf'⟩
  intro h
  have hi := (integrable_deriv_smul_comp_iff_of_deriv_nonpos (g := g)
    hf hff' hf').mp h.intervalIntegrable
  let T : E →L[ℝ] Completion E := Completion.toComplL
  have ht : IntervalIntegrable (T ∘ g) volume (f a) (f b) :=
    intervalIntegrable_iff.mpr (T.integrable_comp hi.def')
  have hv := hasIntervalIntegral_deriv_smul_comp_of_deriv_nonpos hf hff' hf'
    ht.hasIntervalIntegral
  have hu : HasIntervalIntegral (fun x ↦ f' x • ((T ∘ g) ∘ f) x) (T v) volume a b := by
    simpa only [Function.comp_def, map_smul] using! h.continuousLinearMap T
  apply HasIntervalIntegral.of_completion hi
  exact (intervalIntegral_eq_iff_hasIntervalIntegral ht.intervalIntegralExists).mp (hv.unique hu)

theorem hasIntervalIntegral_deriv_smul_deriv_comp' (hf : ContinuousOn f [[a, b]])
    (hff' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt f (f' x) (Ioi x) x)
    (hf' : ContinuousOn f' [[a, b]]) (hg : ContinuousOn g [[f a, f b]])
    (hgg' : ∀ x ∈ Ioo (min (f a) (f b)) (max (f a) (f b)), HasDerivWithinAt g (g' x) (Ioi x) x)
    (hg' : ContinuousOn g' (f '' [[a, b]])) :
    HasIntervalIntegral (fun x ↦ f' x • (g' ∘ f) x) ((g ∘ f) b - (g ∘ f) a) volume a b :=
  hasIntervalIntegral_deriv_smul_comp'' hf hff' hf' hg' <|
    hasIntervalIntegral_of_hasDeriv_right hg hgg' (hg'.mono (intermediate_value_uIcc hf)
      ).intervalIntegrable

theorem integral_deriv_smul_deriv_comp' (hf : ContinuousOn f [[a, b]])
    (hff' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt f (f' x) (Ioi x) x)
    (hf' : ContinuousOn f' [[a, b]]) (hg : ContinuousOn g [[f a, f b]])
    (hgg' : ∀ x ∈ Ioo (min (f a) (f b)) (max (f a) (f b)), HasDerivWithinAt g (g' x) (Ioi x) x)
    (hg' : ContinuousOn g' (f '' [[a, b]])) :
    intervalIntegral (fun x ↦ f' x • (g' ∘ f) x) a b volume
      (hasIntervalIntegral_deriv_smul_deriv_comp' hf hff' hf' hg hgg' hg').intervalIntegralExists =
        (g ∘ f) b - (g ∘ f) a :=
  (hasIntervalIntegral_deriv_smul_deriv_comp' hf hff' hf' hg hgg' hg').intervalIntegral_eq

theorem hasIntervalIntegral_deriv_smul_deriv_comp (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ uIcc a b, HasDerivAt g (g' (f x)) (f x)) (hf' : ContinuousOn f' (uIcc a b))
    (hg' : Continuous g') :
    HasIntervalIntegral (fun x ↦ f' x • (g' ∘ f) x) ((g ∘ f) b - (g ∘ f) a) volume a b :=
  hasIntervalIntegral_of_hasDerivAt (fun x hx ↦ (hg x hx).scomp x <| hf x hx)
    (hf'.smul (hg'.comp_continuousOn <| HasDerivAt.continuousOn hf)).intervalIntegrable

theorem integral_deriv_smul_deriv_comp (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ uIcc a b, HasDerivAt g (g' (f x)) (f x)) (hf' : ContinuousOn f' (uIcc a b))
    (hg' : Continuous g') :
    intervalIntegral (fun x ↦ f' x • (g' ∘ f) x) a b volume
      (hasIntervalIntegral_deriv_smul_deriv_comp hf hg hf' hg').intervalIntegralExists =
        (g ∘ f) b - (g ∘ f) a :=
  (hasIntervalIntegral_deriv_smul_deriv_comp hf hg hf' hg').intervalIntegral_eq

end Substitution

section Mul

theorem hasIntervalIntegral_comp_mul_deriv''' {a b : ℝ} {f f' : ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ContinuousOn f [[a, b]])
    (hff' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt f (f' x) (Ioi x) x)
    (hg_cont : ContinuousOn g (f '' Ioo (min a b) (max a b))) (hg1 : IntegrableOn g (f '' [[a, b]]))
    (hg2 : IntegrableOn (fun x ↦ (g ∘ f) x * f' x) [[a, b]])
    {v : ℝ} (hv : HasIntervalIntegral g v volume (f a) (f b)) :
    HasIntervalIntegral (fun x ↦ (g ∘ f) x * f' x) v volume a b := by
  have hg2' : IntegrableOn (fun x ↦ f' x • (g ∘ f) x) [[a, b]] := by simpa [mul_comm] using hg2
  simpa only [smul_eq_mul, mul_comm] using!
    hasIntervalIntegral_deriv_smul_comp''' hf hff' hg_cont hg1 hg2' hv

theorem integral_comp_mul_deriv''' {a b : ℝ} {f f' : ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ContinuousOn f [[a, b]])
    (hff' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt f (f' x) (Ioi x) x)
    (hg_cont : ContinuousOn g (f '' Ioo (min a b) (max a b))) (hg1 : IntegrableOn g (f '' [[a, b]]))
    (hg2 : IntegrableOn (fun x ↦ (g ∘ f) x * f' x) [[a, b]]) :
    intervalIntegral (fun x ↦ (g ∘ f) x * f' x) a b volume
      (hasIntervalIntegral_comp_mul_deriv''' hf hff' hg_cont hg1 hg2
        ((hg1.mono_set (intermediate_value_uIcc hf)).intervalIntegrable
          ).hasIntervalIntegral).intervalIntegralExists =
      intervalIntegral g (f a) (f b) volume
        ((hg1.mono_set (intermediate_value_uIcc hf)).intervalIntegrable).intervalIntegralExists :=
  (hasIntervalIntegral_comp_mul_deriv''' hf hff' hg_cont hg1 hg2
    ((hg1.mono_set (intermediate_value_uIcc hf)).intervalIntegrable
          ).hasIntervalIntegral).intervalIntegral_eq

theorem hasIntervalIntegral_comp_mul_deriv'' {f f' g : ℝ → ℝ} (hf : ContinuousOn f [[a, b]])
    (hff' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt f (f' x) (Ioi x) x)
    (hf' : ContinuousOn f' [[a, b]]) (hg : ContinuousOn g (f '' [[a, b]]))
    {v : ℝ} (hv : HasIntervalIntegral g v volume (f a) (f b)) :
    HasIntervalIntegral (fun x ↦ (g ∘ f) x * f' x) v volume a b := by
  simpa only [smul_eq_mul, mul_comm] using!
    hasIntervalIntegral_deriv_smul_comp'' hf hff' hf' hg hv

theorem integral_comp_mul_deriv'' {f f' g : ℝ → ℝ} (hf : ContinuousOn f [[a, b]])
    (hff' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt f (f' x) (Ioi x) x)
    (hf' : ContinuousOn f' [[a, b]]) (hg : ContinuousOn g (f '' [[a, b]])) :
    intervalIntegral (fun x ↦ (g ∘ f) x * f' x) a b volume
      (hasIntervalIntegral_comp_mul_deriv'' hf hff' hf' hg
        ((hg.mono (intermediate_value_uIcc hf)).intervalIntegrable
          ).hasIntervalIntegral).intervalIntegralExists =
      intervalIntegral g (f a) (f b) volume
        ((hg.mono (intermediate_value_uIcc hf)).intervalIntegrable).intervalIntegralExists :=
  (hasIntervalIntegral_comp_mul_deriv'' hf hff' hf' hg
    ((hg.mono (intermediate_value_uIcc hf)).intervalIntegrable
          ).hasIntervalIntegral).intervalIntegral_eq

theorem hasIntervalIntegral_comp_mul_deriv' {f f' g : ℝ → ℝ}
    (h : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)
    (h' : ContinuousOn f' (uIcc a b)) (hg : ContinuousOn g (f '' [[a, b]]))
    {v : ℝ} (hv : HasIntervalIntegral g v volume (f a) (f b)) :
    HasIntervalIntegral (fun x ↦ (g ∘ f) x * f' x) v volume a b := by
  simpa only [smul_eq_mul, mul_comm] using!
    hasIntervalIntegral_deriv_smul_comp' h h' hg hv

theorem integral_comp_mul_deriv' {f f' g : ℝ → ℝ} (h : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)
    (h' : ContinuousOn f' (uIcc a b)) (hg : ContinuousOn g (f '' [[a, b]])) :
    intervalIntegral (fun x ↦ (g ∘ f) x * f' x) a b volume
      (hasIntervalIntegral_comp_mul_deriv' h h' hg
        ((hg.mono (intermediate_value_uIcc
          (HasDerivAt.continuousOn h))).intervalIntegrable
          ).hasIntervalIntegral).intervalIntegralExists =
      intervalIntegral g (f a) (f b) volume
        ((hg.mono (intermediate_value_uIcc
          (HasDerivAt.continuousOn h))).intervalIntegrable).intervalIntegralExists :=
  (hasIntervalIntegral_comp_mul_deriv' h h' hg
    ((hg.mono (intermediate_value_uIcc
          (HasDerivAt.continuousOn h))).intervalIntegrable).hasIntervalIntegral).intervalIntegral_eq

theorem hasIntervalIntegral_comp_mul_deriv {f f' g : ℝ → ℝ}
    (h : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)
    (h' : ContinuousOn f' (uIcc a b)) (hg : Continuous g)
    {v : ℝ} (hv : HasIntervalIntegral g v volume (f a) (f b)) :
    HasIntervalIntegral (fun x ↦ (g ∘ f) x * f' x) v volume a b := by
  simpa only [smul_eq_mul, mul_comm] using!
    hasIntervalIntegral_deriv_smul_comp h h' hg hv

@[wikidata Q1071270]
theorem integral_comp_mul_deriv {f f' g : ℝ → ℝ} (h : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)
    (h' : ContinuousOn f' (uIcc a b)) (hg : Continuous g) :
    intervalIntegral (fun x ↦ (g ∘ f) x * f' x) a b volume
      (hasIntervalIntegral_comp_mul_deriv h h' hg
        (hg.intervalIntegrable _ _).hasIntervalIntegral).intervalIntegralExists =
      intervalIntegral g (f a) (f b) volume
        (hg.intervalIntegrable _ _).intervalIntegralExists :=
  (hasIntervalIntegral_comp_mul_deriv h h' hg
    (hg.intervalIntegrable _ _).hasIntervalIntegral).intervalIntegral_eq

theorem hasIntervalIntegral_comp_mul_deriv_of_deriv_nonneg {f f' g : ℝ → ℝ}
    (hf : ContinuousOn f [[a, b]])
    (hff' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo (min a b) (max a b), 0 ≤ f' x)
    {v : ℝ} (hv : HasIntervalIntegral g v volume (f a) (f b)) :
    HasIntervalIntegral (fun x ↦ (g ∘ f) x * f' x) v volume a b := by
  simpa only [smul_eq_mul, mul_comm] using!
    hasIntervalIntegral_deriv_smul_comp_of_deriv_nonneg hf hff' hf' hv

theorem integral_comp_mul_deriv_of_deriv_nonneg {f f' g : ℝ → ℝ} (hf : ContinuousOn f [[a, b]])
    (hff' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo (min a b) (max a b), 0 ≤ f' x)
    (hint : IntervalIntegrable g volume (f a) (f b)) :
    intervalIntegral (fun x ↦ (g ∘ f) x * f' x) a b volume
      (hasIntervalIntegral_comp_mul_deriv_of_deriv_nonneg hf hff' hf'
        hint.hasIntervalIntegral).intervalIntegralExists =
      intervalIntegral g (f a) (f b) volume
        hint.intervalIntegralExists :=
  (hasIntervalIntegral_comp_mul_deriv_of_deriv_nonneg hf hff' hf'
    hint.hasIntervalIntegral).intervalIntegral_eq

theorem hasIntervalIntegral_comp_mul_deriv_of_deriv_nonpos {f f' g : ℝ → ℝ}
    (hf : ContinuousOn f [[a, b]])
    (hff' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo (min a b) (max a b), f' x ≤ 0)
    {v : ℝ} (hv : HasIntervalIntegral g v volume (f a) (f b)) :
    HasIntervalIntegral (fun x ↦ (g ∘ f) x * f' x) v volume a b := by
  simpa only [smul_eq_mul, mul_comm] using!
    hasIntervalIntegral_deriv_smul_comp_of_deriv_nonpos hf hff' hf' hv

theorem integral_comp_mul_deriv_of_deriv_nonpos {f f' g : ℝ → ℝ} (hf : ContinuousOn f [[a, b]])
    (hff' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo (min a b) (max a b), f' x ≤ 0)
    (hint : IntervalIntegrable g volume (f a) (f b)) :
    intervalIntegral (fun x ↦ (g ∘ f) x * f' x) a b volume
      (hasIntervalIntegral_comp_mul_deriv_of_deriv_nonpos hf hff' hf'
        hint.hasIntervalIntegral).intervalIntegralExists =
      intervalIntegral g (f a) (f b) volume
        hint.intervalIntegralExists :=
  (hasIntervalIntegral_comp_mul_deriv_of_deriv_nonpos hf hff' hf'
    hint.hasIntervalIntegral).intervalIntegral_eq

lemma integrable_comp_mul_deriv_iff_of_deriv_nonneg {f f' g : ℝ → ℝ} (hf : ContinuousOn f [[a, b]])
    (hff' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo (min a b) (max a b), 0 ≤ f' x) :
    IntervalIntegrable (fun x ↦ (g ∘ f) x * f' x) volume a b ↔
      IntervalIntegrable g volume (f a) (f b) := by
  simpa [mul_comm] using! integrable_deriv_smul_comp_iff_of_deriv_nonneg hf hff' hf'
lemma integrable_comp_mul_deriv_iff_of_deriv_nonpos {f f' g : ℝ → ℝ} (hf : ContinuousOn f [[a, b]])
    (hff' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo (min a b) (max a b), f' x ≤ 0) :
    IntervalIntegrable (fun x ↦ (g ∘ f) x * f' x) volume a b ↔
      IntervalIntegrable g volume (f a) (f b) := by
  simpa [mul_comm] using! integrable_deriv_smul_comp_iff_of_deriv_nonpos hf hff' hf'

theorem hasIntervalIntegral_deriv_comp_mul_deriv' {f f' g g' : ℝ → ℝ} (hf : ContinuousOn f [[a, b]])
    (hff' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt f (f' x) (Ioi x) x)
    (hf' : ContinuousOn f' [[a, b]]) (hg : ContinuousOn g [[f a, f b]])
    (hgg' : ∀ x ∈ Ioo (min (f a) (f b)) (max (f a) (f b)), HasDerivWithinAt g (g' x) (Ioi x) x)
    (hg' : ContinuousOn g' (f '' [[a, b]])) :
    HasIntervalIntegral (fun x ↦ (g' ∘ f) x * f' x) ((g ∘ f) b - (g ∘ f) a) volume a b := by
  simpa only [smul_eq_mul, mul_comm] using!
    hasIntervalIntegral_deriv_smul_deriv_comp' hf hff' hf' hg hgg' hg'

theorem integral_deriv_comp_mul_deriv' {f f' g g' : ℝ → ℝ} (hf : ContinuousOn f [[a, b]])
    (hff' : ∀ x ∈ Ioo (min a b) (max a b), HasDerivWithinAt f (f' x) (Ioi x) x)
    (hf' : ContinuousOn f' [[a, b]]) (hg : ContinuousOn g [[f a, f b]])
    (hgg' : ∀ x ∈ Ioo (min (f a) (f b)) (max (f a) (f b)), HasDerivWithinAt g (g' x) (Ioi x) x)
    (hg' : ContinuousOn g' (f '' [[a, b]])) :
    intervalIntegral (fun x ↦ (g' ∘ f) x * f' x) a b volume
      (hasIntervalIntegral_deriv_comp_mul_deriv' hf hff' hf' hg hgg' hg').intervalIntegralExists =
        (g ∘ f) b - (g ∘ f) a :=
  (hasIntervalIntegral_deriv_comp_mul_deriv' hf hff' hf' hg hgg' hg').intervalIntegral_eq

theorem hasIntervalIntegral_deriv_comp_mul_deriv {f f' g g' : ℝ → ℝ}
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ uIcc a b, HasDerivAt g (g' (f x)) (f x)) (hf' : ContinuousOn f' (uIcc a b))
    (hg' : Continuous g') :
    HasIntervalIntegral (fun x ↦ (g' ∘ f) x * f' x) ((g ∘ f) b - (g ∘ f) a) volume a b := by
  simpa only [smul_eq_mul, mul_comm] using!
    hasIntervalIntegral_deriv_smul_deriv_comp hf hg hf' hg'

theorem integral_deriv_comp_mul_deriv {f f' g g' : ℝ → ℝ}
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ uIcc a b, HasDerivAt g (g' (f x)) (f x)) (hf' : ContinuousOn f' (uIcc a b))
    (hg' : Continuous g') :
    intervalIntegral (fun x ↦ (g' ∘ f) x * f' x) a b volume
      (hasIntervalIntegral_deriv_comp_mul_deriv hf hg hf' hg').intervalIntegralExists =
        (g ∘ f) b - (g ∘ f) a :=
  (hasIntervalIntegral_deriv_comp_mul_deriv hf hg hf' hg').intervalIntegral_eq

end Mul

end intervalIntegral
