/-
Copyright (c) 2022 Floris van Doorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn, Yi-Jing Tseng
-/
module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Covering.Differentiation
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Convolution with a bump function

In this file we prove lemmas about convolutions `(φ.normed μ ⋆[lsmul ℝ ℝ, μ] g) x₀`,
where `φ : ContDiffBump 0` is a smooth bump function.

We prove that this convolution is equal to `g x₀`
if `g` is a constant on `Metric.ball x₀ φ.rOut`.
We also provide estimates in the case if `g x` is close to `g x₀` on this ball.

## Main results

- `ContDiffBump.convolution_tendsto_right_of_continuous`:
  Let `g` be a continuous function; let `φ i` be a family of `ContDiffBump 0` functions with.
  If `(φ i).rOut` tends to zero along a filter `l`,
  then `((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] g) x₀` tends to `g x₀` along the same filter.
- `ContDiffBump.convolution_tendsto_right`: generalization of the above lemma.
- `ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable`: let `g` be a locally
  integrable function. Then the convolution of `g` with a family of bump functions with
  support tending to `0` converges almost everywhere to `g`.

## Keywords

convolution, smooth function, bump function
-/

public section

universe uG uE'

open ContinuousLinearMap Metric MeasureTheory Filter Function Measure Set
open scoped Convolution Topology

namespace ContDiffBump

variable {G : Type uG} {E' : Type uE'} [NormedAddCommGroup E'] {g : G → E'} [SigmaAlgebra G]
  {μ : MeasureTheory.Measure G} [NormedSpace ℝ E'] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {φ : ContDiffBump (0 : G)} {x₀ : G}

omit [NormedSpace ℝ G] in
/-- A function constant on the translates of the support factors out of the integral. -/
theorem hasConvolutionAt_of_constant {u : G → ℝ} {v R : ℝ} (hu : HasBochnerIntegral u v μ)
    (hs : support u ⊆ ball (0 : G) R) (hg : ∀ x ∈ ball x₀ R, g x = g x₀) :
    HasConvolutionAt u g x₀ (lsmul ℝ ℝ) μ (v • g x₀) := by
  apply (hu.continuousLinearMap (ContinuousLinearMap.toSpanSingleton ℝ (g x₀))).congr
  refine ae_of_all _ fun t ↦ ?_
  change u t • g x₀ = u t • g (x₀ - t)
  by_cases ht : t ∈ support u
  · have hb := hs ht
    rw [mem_ball_zero_iff] at hb
    rw [hg (x₀ - t) (by simpa [mem_ball, dist_eq_norm_sub] using hb)]
  · simp [notMem_support.mp ht]

/-- At a point locally constant on the support ball the convolution equals the mass of the
bump times that constant. No values of the convolution are needed at other points. -/
theorem convolution_eq_right [HasContDiffBump G] {x₀ : G}
    (hg : ∀ x ∈ ball x₀ φ.rOut, g x = g x₀)
    (hφ : Integrable φ μ := by fun_prop) :
    (φ ⋆[lsmul ℝ ℝ, μ] g) x₀
      (hasConvolutionAt_of_constant hφ.hasBochnerIntegral
        φ.support_eq.subset hg).bochnerIntegralExists =
        integral μ φ hφ.bochnerIntegralExists • g x₀ :=
  (hasConvolutionAt_of_constant (hasBochnerIntegral_integral hφ.bochnerIntegralExists)
    φ.support_eq.subset hg).integral_eq

section General

variable [HasContDiffBump G]

theorem hasBochnerIntegral_normed (φ : ContDiffBump (0 : G)) (hφ : φ.HasNormalization μ) :
    HasBochnerIntegral (fun x ↦ φ.normed μ x hφ) 1 μ :=
  (integral_eq_iff_hasBochnerIntegral _).mp (φ.integral_normed (hμ := hφ))

theorem normed_convolution_eq_right (hg : ∀ x ∈ ball x₀ φ.rOut, g x = g x₀)
    (hφ : φ.HasNormalization μ := by bump_normalization) :
    ((fun x ↦ φ.normed μ x hφ) ⋆[lsmul ℝ ℝ, μ] g) x₀
      (hasConvolutionAt_of_constant (φ.hasBochnerIntegral_normed hφ)
        φ.support_normed_eq.subset hg).bochnerIntegralExists = g x₀ := by
  exact (hasConvolutionAt_of_constant (φ.hasBochnerIntegral_normed hφ)
    φ.support_normed_eq.subset hg).integral_eq.trans (one_smul _ _)

theorem dist_normed_convolution_le {ε : ℝ} {u : E'}
    (hg : ∀ x ∈ ball x₀ φ.rOut, dist (g x) (g x₀) ≤ ε) (hφ : φ.HasNormalization μ)
    (hu : HasConvolutionAt (fun x ↦ φ.normed μ x hφ) g x₀ (lsmul ℝ ℝ) μ u) :
    dist u (g x₀) ≤ ε :=
  dist_convolution_le (by simpa using hg x₀ (mem_ball_self φ.rOut_pos))
    φ.support_normed_eq.subset φ.nonneg_normed (φ.hasBochnerIntegral_normed hφ) hg hu

/-- Convolutions of normalized bump functions concentrating at zero converge along any
filter on which the convolutions eventually have the given values. -/
nonrec theorem convolution_tendsto_right {ι} {φ : ι → ContDiffBump (0 : G)} {g : ι → G → E'}
    {k : ι → G} {x₀ : G} {z₀ : E'} {l : Filter ι} {u : ι → E'}
    (hφ : Tendsto (fun i ↦ (φ i).rOut) l (𝓝 0))
    (hcg : Tendsto (uncurry g) (l ×ˢ 𝓝 x₀) (𝓝 z₀)) (hk : Tendsto k l (𝓝 x₀))
    (hμ : ∀ i, (φ i).HasNormalization μ)
    (hu : ∀ᶠ i in l, HasConvolutionAt (fun x ↦ (φ i).normed μ x (hμ i))
      (g i) (k i) (lsmul ℝ ℝ) μ (u i)) :
    Tendsto u l (𝓝 z₀) :=
  convolution_tendsto_right (Eventually.of_forall fun i ↦ (φ i).nonneg_normed)
    (Eventually.of_forall fun i ↦ (φ i).hasBochnerIntegral_normed (hμ i))
    (tendsto_support_normed_smallSets (hφμ := hμ) hφ) hcg hk hu

theorem convolution_tendsto_right_of_continuous {ι} {φ : ι → ContDiffBump (0 : G)}
    {l : Filter ι} {u : ι → E'} (hφ : Tendsto (fun i ↦ (φ i).rOut) l (𝓝 0))
    (hg : Continuous g) (x₀ : G) (hμ : ∀ i, (φ i).HasNormalization μ)
    (hu : ∀ᶠ i in l, HasConvolutionAt (fun x ↦ (φ i).normed μ x (hμ i))
      g x₀ (lsmul ℝ ℝ) μ (u i)) :
    Tendsto u l (𝓝 (g x₀)) :=
  convolution_tendsto_right (g := fun _ ↦ g) (k := fun _ ↦ x₀) hφ
    ((hg.tendsto x₀).comp tendsto_snd) tendsto_const_nhds hμ hu

end General

variable [BorelSpace G] [FiniteDimensional ℝ G] [μ.IsAddHaarMeasure]

/-- At a Lebesgue point of a locally integrable function, normalized bump convolutions
concentrating at zero tend to the function value, provided the radii have bounded ratio. -/
theorem ae_convolution_tendsto_right_of_locallyIntegrable
    {ι : Type*} {φ : ι → ContDiffBump (0 : G)} {l : Filter ι} {K : ℝ}
    (hφ : Tendsto (fun i ↦ (φ i).rOut) l (𝓝 0))
    (h'φ : ∀ᶠ i in l, (φ i).rOut ≤ K * (φ i).rIn) (hg : LocallyIntegrable g μ)
    {u : ι → G → E'}
    (hu : ∀ᵐ x ∂μ, ∀ᶠ i in l, HasConvolutionAt (fun t ↦ (φ i).normed μ t) g x
      (lsmul ℝ ℝ) μ (u i x)) :
    ∀ᵐ x₀ ∂μ, Tendsto (fun i ↦ u i x₀) l (𝓝 (g x₀)) := by
  filter_upwards [(Besicovitch.vitaliFamily μ).ae_tendsto_average_norm_sub hg, hu] with x₀ h₀ hx₀
  obtain ⟨d, hd, hdlim⟩ := h₀
  have hφ' : Tendsto (fun i ↦ (φ i).rOut) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hφ, Eventually.of_forall (fun i ↦ (φ i).rOut_pos)⟩
  have ht := (Besicovitch.tendsto_filterAt μ x₀).comp hφ'
  refine tendsto_integral_smul_of_tendsto_average_norm_sub
    (a := fun i ↦ closedBall x₀ (φ i).rOut) (f := g)
    (g := fun i y ↦ (φ i).normed μ (x₀ - y)) (z := fun _ ↦ 1)
    (K ^ (Module.finrank ℝ G)) (ht.eventually hd) (hdlim.comp ht) ?_ tendsto_const_nhds ?_ ?_ ?_
  · exact Eventually.of_forall fun i ↦ ((φ i).hasBochnerIntegral_normed
      ((φ i).hasNormalization (μ := μ))).comp_measurePreserving (μ.measurePreserving_sub_left x₀)
  · exact hx₀.mono fun i hi ↦ HasConvolutionAt.flip (lsmul ℝ ℝ) hi
  · filter_upwards with i
    change support ((fun t ↦ (φ i).normed μ t) ∘ (fun y ↦ x₀ - y)) ⊆ closedBall x₀ (φ i).rOut
    simp only [support_comp_eq_preimage, support_normed_eq]
    intro x hx
    simp only [mem_preimage, mem_ball, dist_zero_right] at hx
    simpa [dist_eq_norm_sub'] using hx.le
  · filter_upwards [h'φ] with i hi
    have hball : 0 < μ.real (closedBall x₀ (φ i).rOut) :=
      measureReal_closedBall_pos μ (φ i).rOut_pos
    refine ⟨hball, fun x ↦ ?_⟩
    rw [abs_of_nonneg (nonneg_normed _ _), le_div_iff₀ hball, addHaar_real_closedBall_center μ x₀]
    exact (le_div_iff₀ (measureReal_closedBall_pos μ (φ i).rOut_pos)).mp
      ((φ i).normed_le_div_measure_closedBall_rOut μ K hi (x₀ - x))

end ContDiffBump
