/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Analysis.Normed.Algebra.DualNumber
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Evaluation of formal power series and algebra exponentials -/

open NormedSpace FormalMultilinearSeries

noncomputable section

example (x : ℝ) : exp x = expAt x (HasExp.defined x) := rfl

example (x : ℝ) :
    (expSeries ℝ ℝ).sum x (expSeries_summable (𝕂 := ℝ) x).hasUniqueSum = exp x :=
  (expSeries_hasSum_exp (𝕂 := ℝ) x).tsum_eq

example {A : Type*} [NormedRing A] (x : A) (hx : ‖x‖ < 1)
    (hs : Summable fun n : ℕ ↦ x ^ n) :
    ‖∑' n : ℕ, x ^ n‖ ≤ ‖(1 : A)‖ - 1 + (1 - ‖x‖)⁻¹ :=
  tsum_geometric_le_of_norm_lt_one x hx hs

example {A : Type*} [NormedRing A] [HasSummableGeomSeries A] (x : A) (hx : ‖x‖ < 1) :
    (↑(Units.oneSub x hx)⁻¹ : A) = tsum _ _ (summable_geometric_of_norm_lt_one hx).hasUniqueSum :=
  rfl

example : ¬ HasUniqueSum (fun n ↦ ofScalars ℝ (fun _ ↦ (1 : ℝ)) n fun _ ↦ (1 : ℝ)) := by
  intro h
  have hs : Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
    simpa only [ofScalars_apply_eq, one_pow, one_smul] using h.summable
  exact Set.infinite_univ (Set.Finite.of_summable_const zero_lt_one hs)

/--
error: failed to synthesize instance of type class
  HasExp ℤ

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : ℤ := exp (1 : ℤ)

example (x : ℤ) : ¬ ExpDefined x := by
  rintro ⟨alg, _⟩
  have h : (2 : ℤ) * algebraMap ℚ ℤ (1 / 2) = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using
      congrArg (algebraMap ℚ ℤ) (show (2 : ℚ) * (1 / 2) = 1 by norm_num)
  omega

example {K A : Type*} [NontriviallyNormedField K] [CharZero K] [NormedRing A]
    [NormedAlgebra K A] [CompleteSpace A] {x : A}
    (hx : x ∈ Metric.eball (0 : A) (expSeries K A).radius) :
    expAt (-x) (expDefined_neg_of_mem_ball hx) =
      Checked.inv (expAt x (expDefined_of_mem_ball hx)) (isUnit_expAt_of_mem_ball hx) :=
  expAt_neg_of_mem_ball hx

example {K A : Type*} [NontriviallyNormedField K] [CharZero K] [NormedCommRing A]
    [NormedAlgebra K A] [CompleteSpace A] {x : A}
    (hx : x ∈ Metric.eball (0 : A) (expSeries K A).radius) :
    ∃ f : A → A, f x = expAt x (expDefined_of_mem_ball hx) ∧
      HasStrictFDerivAt f (f x • (1 : A →L[K] A)) x := by
  obtain ⟨f, hf⟩ := (expSeries K A).exists_hasFPowerSeriesOnBall hx.pos
  exact ⟨f, hf.eq_expAt hx, hf.hasStrictFDerivAt_expSeries hx⟩

example (m : ℝ) :
    expAt (TrivSqZeroExt.inr m : TrivSqZeroExt ℝ ℝ) (TrivSqZeroExt.expDefined_inr m) =
      1 + TrivSqZeroExt.inr m :=
  TrivSqZeroExt.expAt_inr m

-- The rational base field is incomplete. Square-zero elements still have exponentials.
example (r : ℚ) :
    expAt (r • DualNumber.eps : DualNumber ℚ) (DualNumber.expDefined_smul_eps r) =
      1 + r • DualNumber.eps := by simp

-- Functional calculus transports a series into its target without assuming completeness.
example {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℝ A]
    [ContinuousFunctionalCalculus ℝ A IsSelfAdjoint] {a : A} (ha : IsSelfAdjoint a) :
    cfc Real.exp a = expAt a (CFC.expDefined (𝕜 := ℝ) ha) :=
  CFC.real_exp_eq_normedSpace_expAt ha

end
