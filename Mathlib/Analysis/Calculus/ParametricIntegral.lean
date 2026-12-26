/-
Copyright (c) 2021 Patrick Massot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Massot, Yi-Jing Tseng
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Derivatives of integrals depending on parameters

A derivative is local. A candidate function only needs to represent the parameter integrals
near the point of differentiation. The derivative is specified by a separate integral in the
space of continuous linear maps. An integrable bound provides integrability of the derivative
and the convergence of the normalized remainders. These statements hold for incomplete targets
whenever the specified values exist there.
-/

public section

noncomputable section

open TopologicalSpace MeasureTheory Filter Metric
open scoped Topology Filter

variable {α : Type*} [SigmaAlgebra α] {μ : Measure α} {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] {H : Type*}
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]

variable {F : H → α → E} {x₀ : H} {bound : α → ℝ} {s : Set H}
  {u : H → E} {v : H →L[𝕜] E}

omit [NormedSpace ℝ E] in
/-- An integrable bound on difference quotients gives integrability of the derivative. -/
theorem integrable_fderiv_of_dominated_loc_of_lip {F' : α → H →L[𝕜] E} (hs : s ∈ 𝓝 x₀)
    (hF' : AEStronglyMeasurable F' μ)
    (h_lipsch : ∀ᵐ a ∂μ, ∀ x ∈ s, ‖F x a - F x₀ a‖ ≤ bound a * ‖x - x₀‖)
    (hb : Integrable bound μ) (h_diff : ∀ᵐ a ∂μ, HasFDerivAt (F · a) (F' a) x₀) :
    Integrable F' μ := by
  refine hb.norm.mono' hF' ?_
  filter_upwards [h_lipsch, h_diff] with a ha hd
  refine hd.le_of_lip' (norm_nonneg _) (mem_of_superset hs fun x hx ↦ ?_)
  exact (ha x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))

/-- Differentiate an integral from a common local Lipschitz bound at the base point. -/
theorem hasFDerivAt_integral_of_dominated_loc_of_lip' {F' : α → H →L[𝕜] E} (hs : s ∈ 𝓝 x₀)
    (hF : ∀ᶠ x in 𝓝 x₀, HasBochnerIntegral (F x) (u x) μ)
    (hF' : HasBochnerIntegral F' v μ)
    (h_lipsch : ∀ᵐ a ∂μ, ∀ x ∈ s, ‖F x a - F x₀ a‖ ≤ bound a * ‖x - x₀‖)
    (hb : Integrable bound μ) (h_diff : ∀ᵐ a ∂μ, HasFDerivAt (F · a) (F' a) x₀) :
    HasFDerivAt u v x₀ := by
  let D := {x : H // x - x₀ ≠ 0}
  let L : Filter D := comap Subtype.val (𝓝 x₀)
  let d (x : D) := ‖x.val - x₀‖
  have hdu (x : D) : IsUnit (d x) := (norm_ne_zero_iff.mpr x.2).isUnit
  have hnonneg (x : D) : 0 ≤ Checked.inv (d x) (hdu x) := inv_nonneg.mpr (norm_nonneg _)
  let G (x : D) (a : α) :=
    Checked.inv (d x) (hdu x) • (F x.val a - F x₀ a - F' a (x.val - x₀))
  let V (x : D) :=
    Checked.inv (d x) (hdu x) • (u x.val - u x₀ - v (x.val - x₀))
  have hG : ∀ᶠ x in L, HasBochnerIntegral (G x) (V x) μ := by
    filter_upwards [tendsto_comap.eventually hF] with x hx
    exact ((hx.sub hF.self_of_nhds).sub
      (hF'.continuousSemilinearMap (ContinuousLinearMap.apply 𝕜 E (x.val - x₀)))).smul _
  refine (hasFDerivAt_iff_tendsto (coord := id)
    (Eventually.of_forall fun y hy ↦ congrArg u hy)).mpr ?_
  suffices Tendsto V L (𝓝 0) by
    have ht := tendsto_zero_iff_norm_tendsto_zero.mp this
    simpa only [V, norm_smul_of_nonneg (hnonneg _), div_eq_inv_mul₀, id_eq, d] using ht
  refine tendsto_integral_filter_of_dominated_convergence (fun a ↦ bound a + ‖F' a‖)
    hG ?_ (hb.add hF'.integrable.norm) ?_ HasBochnerIntegral.zero
  · filter_upwards [tendsto_comap.eventually hs] with x hx
    refine h_lipsch.mono fun a ha ↦ ?_
    simp only [G]
    rw [norm_smul_of_nonneg (hnonneg x), ← div_eq_inv_mul₀,
      div_le_iff₀ (norm_pos_iff.mpr x.2), add_mul]
    exact (norm_sub_le _ _).trans <| add_le_add (ha x.val hx) ((F' a).le_opNorm _)
  · refine h_diff.mono fun a ha ↦ ?_
    rw [Pi.zero_apply, tendsto_zero_iff_norm_tendsto_zero]
    have he (x : D) : ‖G x a‖ =
        Checked.div ‖F x.val a - F x₀ a - F' a (x.val - x₀)‖ (d x) (hdu x) := by
      simp only [G, norm_smul_of_nonneg (hnonneg x), div_eq_inv_mul₀]
    simpa only [he, id_eq] using (hasFDerivAt_iff_tendsto (coord := id)
      (Eventually.of_forall fun y hy ↦ congrArg (F · a) hy)).mp ha

/-- Differentiate an integral under a common local Lipschitz bound. -/
theorem hasFDerivAt_integral_of_dominated_loc_of_lip {F' : α → H →L[𝕜] E}
    (hs : s ∈ 𝓝 x₀) (hF : ∀ᶠ x in 𝓝 x₀, HasBochnerIntegral (F x) (u x) μ)
    (hF' : HasBochnerIntegral F' v μ)
    (h_lip : ∀ᵐ a ∂μ, LipschitzOnWith (Real.nnabs <| bound a) (F · a) s)
    (hb : Integrable bound μ) (h_diff : ∀ᵐ a ∂μ, HasFDerivAt (F · a) (F' a) x₀) :
    HasFDerivAt u v x₀ :=
  hasFDerivAt_integral_of_dominated_loc_of_lip' hs hF hF'
    (h_lip.mono fun _ ha _ hx ↦ ha.norm_sub_le hx (mem_of_mem_nhds hs)) hb.norm h_diff

/-- A locally uniform integrable majorant on the derivative permits differentiation
under the integral. Only the values near the point of differentiation are needed. -/
theorem hasFDerivAt_integral_of_dominated_of_fderiv_le {F' : H → α → H →L[𝕜] E} (hs : s ∈ 𝓝 x₀)
    (hF : ∀ᶠ x in 𝓝 x₀, HasBochnerIntegral (F x) (u x) μ)
    (hF' : HasBochnerIntegral (F' x₀) v μ)
    (h_bound : ∀ᵐ a ∂μ, ∀ x ∈ s, ‖F' x a‖ ≤ bound a)
    (bound_integrable : Integrable bound μ)
    (h_diff : ∀ᵐ a ∂μ, ∀ x ∈ s, HasFDerivAt (F · a) (F' x a) x) :
    HasFDerivAt u v x₀ := by
  let : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ 𝕜 H
  rcases Metric.mem_nhds_iff.1 hs with ⟨ε, ε_pos, hε⟩
  have x₀_in : x₀ ∈ ball x₀ ε := mem_ball_self ε_pos
  have diff_x₀ : ∀ᵐ a ∂μ, HasFDerivAt (F · a) (F' x₀ a) x₀ :=
    h_diff.mono fun a ha ↦ ha x₀ (hε x₀_in)
  have : ∀ᵐ a ∂μ, LipschitzOnWith (Real.nnabs (bound a)) (F · a) (ball x₀ ε) := by
    apply (h_diff.and h_bound).mono
    rintro a ⟨ha_deriv, ha_bound⟩
    refine (convex_ball _ _).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (fun x x_in ↦ (ha_deriv x (hε x_in)).hasFDerivWithinAt) fun x x_in ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_nnabs]
    exact (ha_bound x (hε x_in)).trans (le_abs_self _)
  exact hasFDerivAt_integral_of_dominated_loc_of_lip (ball_mem_nhds x₀ ε_pos)
    hF hF' this bound_integrable diff_x₀

open scoped Interval in
/-- Differentiation on a fixed oriented interval with a uniform Lipschitz bound. -/
theorem hasFDerivAt_integral_of_dominated_loc_of_lip_interval {μ : Measure ℝ}
    {F : H → ℝ → E} {F' : ℝ → H →L[𝕜] E} {a b : ℝ} {bound : ℝ → ℝ} (hs : s ∈ 𝓝 x₀)
    (hF : ∀ᶠ x in 𝓝 x₀, HasIntervalIntegral (F x) (u x) μ a b)
    (hF' : HasIntervalIntegral F' v μ a b)
    (h_lip : ∀ᵐ t ∂μ.restrict (Ι a b),
      LipschitzOnWith (Real.nnabs <| bound t) (F · t) s)
    (hb : IntervalIntegrable bound μ a b)
    (h_diff : ∀ᵐ t ∂μ.restrict (Ι a b), HasFDerivAt (F · t) (F' t) x₀) :
    HasFDerivAt u v x₀ := by
  by_cases hab : a ≤ b
  · simp only [HasIntervalIntegral, ite_eq_left hab] at hF hF'
    exact hasFDerivAt_integral_of_dominated_loc_of_lip hs hF hF' h_lip hb.def' h_diff
  · simp only [HasIntervalIntegral, ite_eq_right hab] at hF hF'
    have h := hasFDerivAt_integral_of_dominated_loc_of_lip (u := -u)
      hs hF hF' h_lip hb.def' h_diff
    simpa only [neg_neg] using h.neg

open scoped Interval in
/-- Differentiation on a fixed oriented interval with a uniform derivative bound. -/
theorem hasFDerivAt_integral_of_dominated_of_fderiv_le'' {μ : Measure ℝ}
    {F : H → ℝ → E} {F' : H → ℝ → H →L[𝕜] E} {a b : ℝ} {bound : ℝ → ℝ} (hs : s ∈ 𝓝 x₀)
    (hF : ∀ᶠ x in 𝓝 x₀, HasIntervalIntegral (F x) (u x) μ a b)
    (hF' : HasIntervalIntegral (F' x₀) v μ a b)
    (h_bound : ∀ᵐ t ∂μ.restrict (Ι a b), ∀ x ∈ s, ‖F' x t‖ ≤ bound t)
    (hb : IntervalIntegrable bound μ a b)
    (h_diff : ∀ᵐ t ∂μ.restrict (Ι a b), ∀ x ∈ s, HasFDerivAt (F · t) (F' x t) x) :
    HasFDerivAt u v x₀ := by
  by_cases hab : a ≤ b
  · simp only [HasIntervalIntegral, ite_eq_left hab] at hF hF'
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le hs hF hF' h_bound hb.def' h_diff
  · simp only [HasIntervalIntegral, ite_eq_right hab] at hF hF'
    have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (u := -u)
      hs hF hF' h_bound hb.def' h_diff
    simpa only [neg_neg] using h.neg

section

variable {F : 𝕜 → α → E} {x₀ : 𝕜} {s : Set 𝕜} {u : 𝕜 → E} {v : E}

theorem hasDerivAt_integral_of_dominated_loc_of_lip {F' : α → E} (hs : s ∈ 𝓝 x₀)
    (hF : ∀ᶠ x in 𝓝 x₀, HasBochnerIntegral (F x) (u x) μ)
    (hF' : HasBochnerIntegral F' v μ)
    (h_lipsch : ∀ᵐ a ∂μ, LipschitzOnWith (Real.nnabs <| bound a) (F · a) s)
    (hb : Integrable bound μ) (h_diff : ∀ᵐ a ∂μ, HasDerivAt (F · a) (F' a) x₀) :
    HasDerivAt u v x₀ := by
  let L : E →L[𝕜] 𝕜 →L[𝕜] E := ContinuousLinearMap.smulRightL 𝕜 𝕜 E 1
  exact hasDerivAt_iff_hasFDerivAt.mpr <|
    hasFDerivAt_integral_of_dominated_loc_of_lip hs hF (hF'.continuousSemilinearMap L)
      h_lipsch hb (h_diff.mono fun _ h ↦ h.hasFDerivAt)

private theorem hasDerivAt_integral_of_dominated_loc_of_deriv_le_aux (hs : s ∈ 𝓝 x₀)
    {F' : 𝕜 → α → E} (hF : ∀ᶠ x in 𝓝 x₀, HasBochnerIntegral (F x) (u x) μ)
    (hF' : HasBochnerIntegral (F' x₀) v μ)
    (h_bound : ∀ᵐ a ∂μ, ∀ x ∈ s, ‖F' x a‖ ≤ bound a) (bound_integrable : Integrable bound μ)
    (h_diff : ∀ᵐ a ∂μ, ∀ x ∈ s, HasDerivAt (F · a) (F' x a) x) :
    HasDerivAt u v x₀ := by
  rcases Metric.mem_nhds_iff.1 hs with ⟨ε, ε_pos, hε⟩
  have x₀_in : x₀ ∈ ball x₀ ε := mem_ball_self ε_pos
  have diff_x₀ : ∀ᵐ a ∂μ, HasDerivAt (F · a) (F' x₀ a) x₀ :=
    h_diff.mono fun a ha ↦ ha x₀ (hε x₀_in)
  have : ∀ᵐ a ∂μ, LipschitzOnWith (Real.nnabs (bound a)) (fun x : 𝕜 ↦ F x a) (ball x₀ ε) := by
    apply (h_diff.and h_bound).mono
    rintro a ⟨ha_deriv, ha_bound⟩
    refine (convex_ball _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun x x_in ↦ (ha_deriv x (hε x_in)).hasDerivWithinAt) fun x x_in ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_nnabs]
    exact (ha_bound x (hε x_in)).trans (le_abs_self _)
  exact hasDerivAt_integral_of_dominated_loc_of_lip (ball_mem_nhds x₀ ε_pos) hF hF' this
    bound_integrable diff_x₀

end

/-- Differentiate an integral on an open coordinate domain. The candidate function only
has to give the integral in a neighborhood of the point. -/
theorem hasDerivAt_integral_of_dominated_loc_of_deriv_le {D : Type*} [TopologicalSpace D]
    {coord : D → 𝕜} {F F' : D → α → E} {u : D → E} {v : E} {x₀ : D} {s : Set D} (hs : s ∈ 𝓝 x₀)
    (hF : ∀ᶠ x in 𝓝 x₀, HasBochnerIntegral (F x) (u x) μ)
    (hF' : HasBochnerIntegral (F' x₀) v μ)
    (h_bound : ∀ᵐ a ∂μ, ∀ x ∈ s, ‖F' x a‖ ≤ bound a) (bound_integrable : Integrable bound μ)
    (h_diff : ∀ᵐ a ∂μ, ∀ x ∈ s, HasDerivAt (F · a) (F' x a) x coord)
    (hcoord : Topology.IsOpenEmbedding coord := by exact Topology.IsOpenEmbedding.id) :
    HasDerivAt u v x₀ coord := by
  let G := Function.extend coord F 0
  let G' := Function.extend coord F' 0
  let U := Function.extend coord u 0
  have hG (x : D) : G (coord x) = F x := hcoord.injective.extend_apply _ _ _
  have hG' (x : D) : G' (coord x) = F' x := hcoord.injective.extend_apply _ _ _
  have hU (x : D) : U (coord x) = u x := hcoord.injective.extend_apply _ _ _
  have hmap (x : D) := hcoord.map_nhds_eq x
  have hs' : coord '' s ∈ 𝓝 (coord x₀) := hmap x₀ ▸ image_mem_map hs
  have h' : ∀ᶠ y in 𝓝 (coord x₀), HasBochnerIntegral (G y) (U y) μ := by
    rw [← hmap x₀, eventually_map]
    simpa only [hG, hU] using hF
  have h_bound' : ∀ᵐ a ∂μ, ∀ y ∈ coord '' s, ‖G' y a‖ ≤ bound a := by
    filter_upwards [h_bound] with a ha y hy
    obtain ⟨x, hx, rfl⟩ := hy
    simpa only [hG'] using ha x hx
  have h_diff' : ∀ᵐ a ∂μ, ∀ y ∈ coord '' s, HasDerivAt (G · a) (G' y a) y := by
    filter_upwards [h_diff] with a ha y hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS, ← hmap x,
      Asymptotics.isLittleOTVS_map]
    simpa only [Function.comp_def, id_eq, hG, hG'] using (ha x hx).hasFDerivAt.isLittleOTVS
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le_aux (F' := G') (v := v) hs' h'
    (by simpa only [hG'] using hF') h_bound' bound_integrable h_diff'
  apply hasDerivAt_iff_hasFDerivAt.mpr
  simpa only [HasFDerivAt, Function.comp_def, id_eq, hU] using
    hd.hasFDerivAt.comp_tendsto coord
      ((hcoord.continuous.continuousAt : ContinuousAt coord x₀).tendsto.prodMap
        (Filter.tendsto_pure_pure ..))
