/-
Copyright (c) 2021 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Derivatives of interval integrals depending on parameters

In this file we restate theorems about derivatives of integrals depending on parameters for interval
integrals. -/

public section


open TopologicalSpace MeasureTheory Filter Set

open scoped Topology Filter Interval

variable {𝕜 : Type*} [RCLike 𝕜] {μ : Measure ℝ} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace 𝕜 E] {H : Type*} [NormedAddCommGroup H]
  [NormedSpace 𝕜 H] {s : Set H} {a b : ℝ} {bound : ℝ → ℝ}

namespace intervalIntegral

/-- Differentiate an oriented integral using a Lipschitz bound common to a neighborhood.
The inner integrals need to agree with `u` only near the evaluation point. -/
theorem hasFDerivAt_integral_of_dominated_loc_of_lip
    {F : H → ℝ → E} {F' : ℝ → H →L[𝕜] E} {x₀ : H} {u : H → E} {v : H →L[𝕜] E}
    (hs : s ∈ 𝓝 x₀) (hF : ∀ᶠ x in 𝓝 x₀, HasIntervalIntegral (F x) (u x) μ a b)
    (hF' : HasIntervalIntegral F' v μ a b)
    (h_lip : ∀ᵐ t ∂μ, t ∈ Ι a b →
      LipschitzOnWith (Real.nnabs <| bound t) (fun x => F x t) s)
    (bound_integrable : IntervalIntegrable bound μ a b)
    (h_diff : ∀ᵐ t ∂μ, t ∈ Ι a b → HasFDerivAt (fun x => F x t) (F' t) x₀) :
    HasFDerivAt u v x₀ := by
  rw [← ae_restrict_iff' measurableSet_uIoc] at h_lip h_diff
  exact hasFDerivAt_integral_of_dominated_loc_of_lip_interval hs hF hF' h_lip bound_integrable
    h_diff

/-- Differentiate an oriented integral using a uniform bound on the Fréchet derivative. -/
theorem hasFDerivAt_integral_of_dominated_of_fderiv_le
    {F : H → ℝ → E} {F' : H → ℝ → H →L[𝕜] E} {x₀ : H} {u : H → E} {v : H →L[𝕜] E}
    (hs : s ∈ 𝓝 x₀) (hF : ∀ᶠ x in 𝓝 x₀, HasIntervalIntegral (F x) (u x) μ a b)
    (hF' : HasIntervalIntegral (F' x₀) v μ a b)
    (h_bound : ∀ᵐ t ∂μ, t ∈ Ι a b → ∀ x ∈ s, ‖F' x t‖ ≤ bound t)
    (bound_integrable : IntervalIntegrable bound μ a b)
    (h_diff : ∀ᵐ t ∂μ, t ∈ Ι a b → ∀ x ∈ s, HasFDerivAt (fun x => F x t) (F' x t) x) :
    HasFDerivAt u v x₀ := by
  rw [← ae_restrict_iff' measurableSet_uIoc] at h_bound h_diff
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le'' hs hF hF' h_bound bound_integrable h_diff

/-- Scalar differentiation of an oriented integral under a common Lipschitz bound. -/
nonrec theorem hasDerivAt_integral_of_dominated_loc_of_lip {F : 𝕜 → ℝ → E} {F' : ℝ → E} {x₀ : 𝕜}
    {s : Set 𝕜} {u : 𝕜 → E} {v : E} (hs : s ∈ 𝓝 x₀)
    (hF : ∀ᶠ x in 𝓝 x₀, HasIntervalIntegral (F x) (u x) μ a b)
    (hF' : HasIntervalIntegral F' v μ a b)
    (h_lipsch : ∀ᵐ t ∂μ, t ∈ Ι a b →
      LipschitzOnWith (Real.nnabs <| bound t) (fun x => F x t) s)
    (bound_integrable : IntervalIntegrable (bound : ℝ → ℝ) μ a b)
    (h_diff : ∀ᵐ t ∂μ, t ∈ Ι a b → HasDerivAt (fun x => F x t) (F' t) x₀) :
    HasDerivAt u v x₀ := by
  rw [← ae_restrict_iff' measurableSet_uIoc] at h_lipsch h_diff
  by_cases hab : a ≤ b
  · simp only [HasIntervalIntegral, ite_eq_left hab] at hF hF'
    exact hasDerivAt_integral_of_dominated_loc_of_lip hs hF hF' h_lipsch bound_integrable.def'
      h_diff
  · simp only [HasIntervalIntegral, ite_eq_right hab] at hF hF'
    have hd := hasDerivAt_integral_of_dominated_loc_of_lip (u := -u)
      hs hF hF' h_lipsch bound_integrable.def' h_diff
    simpa only [neg_neg] using hd.neg

/-- Differentiate an oriented integral on an open coordinate domain under an integrable bound
for the derivatives on a common neighborhood. -/
nonrec theorem hasDerivAt_integral_of_dominated_loc_of_deriv_le
    {D : Type*} [TopologicalSpace D] {coord : D → 𝕜}
    {F F' : D → ℝ → E} {x₀ : D} {s : Set D}
    {u : D → E} {v : E} (hs : s ∈ 𝓝 x₀)
    (hF : ∀ᶠ x in 𝓝 x₀, HasIntervalIntegral (F x) (u x) μ a b)
    (hF' : HasIntervalIntegral (F' x₀) v μ a b)
    (h_bound : ∀ᵐ t ∂μ, t ∈ Ι a b → ∀ x ∈ s, ‖F' x t‖ ≤ bound t)
    (bound_integrable : IntervalIntegrable bound μ a b)
    (h_diff : ∀ᵐ t ∂μ, t ∈ Ι a b → ∀ x ∈ s, HasDerivAt (fun x => F x t) (F' x t) x coord)
    (hcoord : Topology.IsOpenEmbedding coord := by exact Topology.IsOpenEmbedding.id) :
    HasDerivAt u v x₀ coord := by
  rw [← ae_restrict_iff' measurableSet_uIoc] at h_bound h_diff
  by_cases hab : a ≤ b
  · simp only [HasIntervalIntegral, ite_eq_left hab] at hF hF'
    exact hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF hF' h_bound bound_integrable.def'
      h_diff hcoord
  · simp only [HasIntervalIntegral, ite_eq_right hab] at hF hF'
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (u := -u) hs hF hF' h_bound
      bound_integrable.def' h_diff hcoord
    simpa only [neg_neg, neg_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      hd.hasFDerivAt.neg.hasDerivAt

end intervalIntegral
