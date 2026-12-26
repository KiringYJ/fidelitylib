/-
Copyright (c) 2025 Yoh Tanimioto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoh Tanimoto
-/
module

public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Riesz–Markov–Kakutani representation theorem for `ℝ≥0`

This file proves the Riesz-Markov-Kakutani representation theorem on a locally compact
T2 space `X` for `ℝ≥0`-linear functionals `Λ`.

## Implementation notes

The proof depends on the version of the theorem for `ℝ`-linear functional `Λ` because in a standard
proof one has to prove the inequalities by `le_antisymm`, yet for `C_c(X, ℝ≥0)` there is no `Neg`.
Here we prove the result by writing `ℝ≥0`-linear `Λ` in terms of `ℝ`-linear `toRealLinear Λ` and by
reducing the statement to the `ℝ`-version of the theorem.

## References

* [Walter Rudin, Real and Complex Analysis.][Rud87]

-/

public section

open scoped NNReal

open CompactlySupportedContinuousMap MeasureTheory

open scoped CompactlySupported

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SigmaAlgebra X]
  [BorelSpace X]
variable (Λ : C_c(X, ℝ≥0) →ₗ[ℝ≥0] ℝ≥0)

namespace NNRealRMK
/-- The Riesz measure induced by a linear functional on `C_c(X, ℝ≥0)` is regular. -/
instance rieszMeasure_regular (Λ : C_c(X, ℝ≥0) →ₗ[ℝ≥0] ℝ≥0) : (rieszMeasure Λ).Regular :=
  (rieszContent Λ).regular

/-- The **Riesz-Markov-Kakutani representation theorem**: given a positive linear functional `Λ`,
the (Bochner) integral of `f` (as a `ℝ`-valued function) with respect to the `rieszMeasure`
associated to `Λ` is equal to `Λ f`. -/
@[simp]
theorem integral_rieszMeasure (f : C_c(X, ℝ≥0)) :
    integral (rieszMeasure Λ) f.toReal f.toReal.integrable.bochnerIntegralExists = Λ f := by
  have he : RealRMK.rieszMeasure (toRealPositiveLinear Λ) = rieszMeasure Λ := by
    simp [RealRMK.rieszMeasure, NNRealRMK.rieszMeasure]
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  rw [← he, ← eq_toRealPositiveLinear_toReal Λ f]
  exact (integral_eq_iff_hasBochnerIntegral _).mp
    (RealRMK.integral_rieszMeasure (toRealPositiveLinear Λ) f.toReal)

/-- The **Riesz-Markov-Kakutani representation theorem**: given a positive linear functional `Λ`,
the (lower) Lebesgue integral of `f` with respect to the `rieszMeasure` associated to `Λ` is equal
to `Λ f`. -/
@[simp]
theorem lintegral_rieszMeasure (f : C_c(X, ℝ≥0)) : ∫⁻ (x : X), f x ∂(rieszMeasure Λ) = Λ f := by
  have h : HasBochnerIntegral (fun x ↦ (f x : ℝ)) (Λ f : ℝ) (rieszMeasure Λ) :=
    ((integral_eq_iff_hasBochnerIntegral _).mp (integral_rieszMeasure Λ f)).congr
      (ae_of_all _ (toReal_apply f))
  rw [lintegral_coe_eq_integral _ h.integrable, h.integral_eq, ENNReal.ofReal_coe_nnreal]

section integralLinearMap

/-! We show that `NNRealRMK.rieszMeasure` is a bijection between linear functionals on `C_c(X, ℝ≥0)`
and regular measures with inverse `NNRealRMK.integralLinearMap`. -/

/-- If two regular measures give the same integral for every function in `C_c(X, ℝ≥0)`, then they
are equal. -/
theorem _root_.MeasureTheory.Measure.ext_of_integral_eq_on_compactlySupported_nnreal
    {μ ν : Measure X} [μ.Regular] [ν.Regular]
    (hμν : ∀ f : C_c(X, ℝ≥0), integral μ f.toReal f.toReal.integrable.bochnerIntegralExists =
      integral ν f.toReal f.toReal.integrable.bochnerIntegralExists) : μ = ν := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  change integralPositiveLinearMap μ f = integralPositiveLinearMap ν f
  rw [← nnrealPart_sub_nnrealPart_neg f, map_sub, map_sub]
  exact congrArg₂ (· - ·) (hμν f.nnrealPart) (hμν (-f).nnrealPart)

/-- If two regular measures induce the same linear functional on `C_c(X, ℝ≥0)`, then they are
equal. -/
@[simp]
theorem integralLinearMap_inj {μ ν : Measure X} [μ.Regular] [ν.Regular] :
    integralLinearMap μ = integralLinearMap ν ↔ μ = ν :=
  (toNNRealLinear_inj (integralPositiveLinearMap μ) (integralPositiveLinearMap ν)).trans
    RealRMK.integralPositiveLinearMap_inj

/-- Every regular measure is induced by a positive linear functional on `C_c(X, ℝ≥0)`.
That is, `NNRealRMK.rieszMeasure` is a surjective function onto regular measures. -/
@[simp]
theorem rieszMeasure_integralLinearMap {μ : Measure X} [μ.Regular] :
    rieszMeasure (integralLinearMap μ) = μ :=
  Measure.ext_of_integral_eq_on_compactlySupported_nnreal (by intro f; simp; rfl)

@[simp]
theorem integralLinearMap_rieszMeasure :
    integralLinearMap (rieszMeasure Λ) = Λ := by ext; simp

end integralLinearMap

end NNRealRMK
