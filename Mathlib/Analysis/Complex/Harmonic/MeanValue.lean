/-
Copyright (c) 2025 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus, Yi Yuan
-/
module

public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Harmonic.HarmonicContOnCl

/-!
# The Mean Value Property of Vector-Valued Harmonic Functions

A harmonic function with values in a real normed space has the mean value property.
To see that the angular integral takes its value in the original target, we evaluate the
integral in the completion and test it against all continuous linear functionals. Their
restrictions are real-valued harmonic functions after composition with the original map.
-/

public section

open InnerProductSpace MeasureTheory Metric Real

namespace InnerProductSpace

/-!
## Compatibility of `HarmonicContOnCl` with Linear Maps
-/

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/--
Compositions of continuous ℝ-linear maps with functions that are harmonic on a set and continuous
on its closure are again harmonic on the set and continuous on its closure.
-/
theorem HarmonicContOnCl.comp_CLM {f : E → F} {s : Set E} (h : HarmonicContOnCl f s)
    (l : F →L[ℝ] G) : HarmonicContOnCl (l ∘ f) s :=
  ⟨h.1.comp_CLM l, l.continuous.comp_continuousOn h.2⟩

end

/-!
## The Mean Value Property
-/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {f : ℂ → F} {c : ℂ} {R : ℝ}

private theorem hasCircleAverage_of_forall_dual (hf : CircleIntegrable f c R)
    (h : ∀ g : F →L[ℝ] ℝ, HasCircleAverage (g ∘ f) (g (f c)) c R) :
    HasCircleAverage f (f c) c R := by
  let T : F →L[ℝ] UniformSpace.Completion F := UniformSpace.Completion.toComplL
  let μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * π))
  let p (θ : ℝ) := f (circleMap c R θ)
  have hi : Integrable p μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).mp
      ((circleIntegrable_def _ _ _).mp hf)
  rw [HasCircleAverage, hasIntervalIntegral_iff_of_le two_pi_pos.le]
  refine ⟨hi, ?_⟩
  rw [hi.completedIntegral_eq_integral, SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)]
  intro g
  have hg := (hasBochnerIntegral_integral (T.integrable_comp hi).bochnerIntegralExists
    ).continuousLinearMap g
  have h' := (hasIntervalIntegral_iff_of_le two_pi_pos.le).mp (h (g.comp T))
  change _ = g (T _)
  rw [map_smul, map_smul]
  exact hg.unique h'

/--
The Mean Value Property of harmonic functions: If f : ℂ → F is harmonic in a neighborhood of a
closed disc of radius R and center c, then the circle average circleAverage f c R equals
f c.
-/
theorem HarmonicOnNhd.hasCircleAverage (hf : HarmonicOnNhd f (closedBall c |R|)) :
    HasCircleAverage f (f c) c R := by
  refine hasCircleAverage_of_forall_dual
    ((hf.continuousOn.mono sphere_subset_closedBall).circleIntegrable') fun g ↦ ?_
  obtain ⟨e, h₁e, h₂e⟩ := (isCompact_closedBall c |R|).exists_thickening_subset_open
    (isOpen_setOfPred_harmonicAt (g ∘ f)) (hf.comp_CLM g)
  rw [thickening_closedBall h₁e (abs_nonneg R)] at h₂e
  obtain ⟨F, h₁F, h₂F⟩ := InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq h₂e
  have h₃F : DifferentiableOn ℂ F (closure (ball c |R|)) := by
    intro x hx
    apply (h₁F x _).differentiableWithinAt
    grind [mem_ball, mem_closedBall.1 (closure_ball_subset_closedBall hx)]
  have h₄F : Set.EqOn (Complex.reCLM ∘ F) (⇑g ∘ f) (sphere c |R|) :=
    fun x hx ↦ h₂F (sphere_subset_ball (lt_add_of_pos_left |R| h₁e) hx)
  have he : Complex.reCLM (F c) = g (f c) := by
    apply h₂F
    simp [mem_ball, dist_self, add_pos_of_pos_of_nonneg h₁e (abs_nonneg R)]
  rw [← he]
  exact (h₃F.diffContOnCl.circleAverage.continuousLinearMap Complex.reCLM).congr h₄F

theorem HarmonicOnNhd.circleAverage_eq (hf : HarmonicOnNhd f (closedBall c |R|)) :
    circleAverage f c R hf.hasCircleAverage.circleAverageExists = f c :=
  hf.hasCircleAverage.circleAverage_eq

/--
The Mean Value Property of harmonic functions: If f : ℂ → F is harmonic on a disc of radius
|R| and center c and continuous on its closure, then the circle average circleAverage f c R
equals f c.
-/
theorem HarmonicContOnCl.hasCircleAverage (hf : HarmonicContOnCl f (ball c |R|)) :
    HasCircleAverage f (f c) c R := by
  by_cases hR : R = 0
  · subst R
    exact .zero_radius
  refine hasCircleAverage_of_forall_dual
    ((hf.continuousOn_ball.mono sphere_subset_closedBall).circleIntegrable') fun g ↦ ?_
  have hc : ContinuousOn (g ∘ f) {z : ℂ | ‖z - c‖ ∈ Set.Ioc 0 |R|} :=
    (hf.comp_CLM g).continuousOn_ball.mono fun z hz ↦ mem_closedBall_iff_norm.mpr hz.2
  have hi : ∀ r ∈ Set.Ioc 0 |R|, ∃ v, HasCircleAverage (g ∘ f) v c r := by
    intro r hr
    apply CircleIntegrable.circleAverageExists
    apply ContinuousOn.circleIntegrable hr.1.le
    exact (hf.comp_CLM g).continuousOn_ball.mono
      (sphere_subset_closedBall.trans (closedBall_subset_closedBall hr.2))
  choose! A hA using hi
  have H := hc.circleAverage (fun _ hr ↦ hr.1.le) hA
  have hpos := abs_pos.mpr hR
  have he : A |R| = g (f c) := by
    apply H.eq_of_eqOn_Ioo hpos
    intro r hr
    exact (hA r ⟨hr.1, hr.2.le⟩).unique <| HarmonicOnNhd.hasCircleAverage
      ((hf.comp_CLM g).1.mono (by rw [abs_of_pos hr.1]; exact closedBall_subset_ball hr.2))
  have h := hA |R| ⟨hpos, le_rfl⟩
  rw [he] at h
  rcases le_total 0 R with h₀ | h₀
  · rwa [abs_of_nonneg h₀] at h
  · simpa only [abs_of_nonpos h₀, neg_neg] using h.neg_radius

theorem HarmonicContOnCl.circleAverage_eq (hf : HarmonicContOnCl f (ball c |R|)) :
    circleAverage f c R hf.hasCircleAverage.circleAverageExists = f c :=
  hf.hasCircleAverage.circleAverage_eq

end InnerProductSpace
