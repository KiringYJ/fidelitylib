/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.HasIntegral

/-!
# Target-valued integrals and averages on circles

The complex path integral includes the derivative of the parametrization. The real average
uses the unweighted angular integral, with total angular mass `2 * π`. These integrals can
have different existence conditions in an incomplete space. Reversing the direction of
integration negates an oriented integral, whereas a negative radius shifts the starting angle.

The restricted path integral uses the pullback measure on `circleAngles s c R`. In contrast,
an integrand defined on the sphere itself is averaged over a full turn.
-/

@[expose] public section

open Metric Set
open scoped Real

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] {c : ℂ} {R : ℝ} {v w : E}

section Integral

variable [NormedSpace ℂ E] {f : ℂ → E} {s : Set ℂ} {g : s → E}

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

/-- The path integral on the part of the circle belonging to `s`, using precisely
the angles in the domain of the integrand. -/
def HasCircleIntegralOn {s : Set ℂ} (f : s → E) (v : E) (c : ℂ) (R : ℝ) : Prop :=
  HasBochnerIntegral (fun θ : circleAngles s c R ↦
    deriv (circleMap c R) θ.val • f ⟨circleMap c R θ.val, θ.2.2⟩) v (volume.comap Subtype.val)

/-- Existence of the path integral restricted to the integrand's domain. -/
def CircleIntegralOnExists {s : Set ℂ} (f : s → E) (c : ℂ) (R : ℝ) : Prop :=
  ∃ v, HasCircleIntegralOn f v c R

theorem circleIntegralOnExists_iff :
    CircleIntegralOnExists g c R ↔ BochnerIntegralExists (fun θ : circleAngles s c R ↦
      deriv (circleMap c R) θ.val • g ⟨circleMap c R θ.val, θ.2.2⟩) (volume.comap Subtype.val) :=
  Iff.rfl

theorem HasCircleIntegralOn.unique (h : HasCircleIntegralOn g v c R)
    (h' : HasCircleIntegralOn g w c R) : v = w :=
  HasBochnerIntegral.unique h h'

theorem HasCircleIntegralOn.reverse (h : HasCircleIntegralOn g v c R) :
    HasBochnerIntegral (fun θ : circleAngles s c R ↦
      -deriv (circleMap c R) θ.val • g ⟨circleMap c R θ.val, θ.2.2⟩) (-v)
      (volume.comap Subtype.val) := by
  simpa only [HasCircleIntegralOn, neg_smul, Pi.neg_def] using HasBochnerIntegral.neg h

theorem HasCircleIntegralOn.zero_radius : HasCircleIntegralOn g 0 c 0 := by
  unfold HasCircleIntegralOn
  have hz (θ : circleAngles s c 0) : deriv (circleMap c 0) θ.val = 0 := by
    exact deriv_circleMap_eq_zero_iff.mpr rfl
  simp_rw [hz, zero_smul]
  exact HasBochnerIntegral.zero

@[simp]
theorem hasCircleIntegralOn_zero_radius_iff : HasCircleIntegralOn g v c 0 ↔ v = 0 :=
  ⟨fun h ↦ h.unique .zero_radius, fun h ↦ h.symm ▸ HasCircleIntegralOn.zero_radius⟩

variable [CompleteSpace E]

theorem _root_.CircleIntegrable.hasCircleIntegral (hf : CircleIntegrable f c R) :
    HasCircleIntegral f (circleIntegral f c R) c R :=
  hf.out.hasIntervalIntegral

theorem HasCircleIntegral.circleIntegral_eq (h : HasCircleIntegral f v c R) :
    circleIntegral f c R = v :=
  h.circleIntegrable.hasCircleIntegral.unique h

theorem circleIntegralExists_iff_circleIntegrable :
    CircleIntegralExists f c R ↔ CircleIntegrable f c R :=
  ⟨fun h ↦ h.choose_spec.circleIntegrable, fun h ↦ ⟨_, h.hasCircleIntegral⟩⟩

theorem HasCircleIntegralOn.circleIntegralOn_eq (h : HasCircleIntegralOn g v c R) :
    circleIntegralOn g c R = v := by
  unfold HasCircleIntegralOn at h
  rw [circleIntegralOn, MeasureTheory.integral_eq _ h.integrable]
  exact h.integrable.hasBochnerIntegral.unique h

theorem circleIntegralOnExists_iff_integrable :
    CircleIntegralOnExists g c R ↔ Integrable (fun θ : circleAngles s c R ↦
      deriv (circleMap c R) θ.val • g ⟨circleMap c R θ.val, θ.2.2⟩) (volume.comap Subtype.val) := by
  rw [circleIntegralOnExists_iff]
  exact ⟨BochnerIntegralExists.integrable, Integrable.bochnerIntegralExists⟩

theorem _root_.CircleIntegrableOn.hasCircleIntegralOn (hg : CircleIntegrableOn g c R) :
    HasCircleIntegralOn g (circleIntegralOn g c R) c R := by
  suffices he : CircleIntegralOnExists g c R by
    obtain ⟨v, hv⟩ := he
    rw [hv.circleIntegralOn_eq]
    exact hv
  rw [circleIntegralOnExists_iff_integrable]
  unfold CircleIntegrableOn at hg
  simp only [deriv_circleMap]
  let u (θ : circleAngles s c R) := circleMap 0 R θ.val * Complex.I
  have hc : Continuous u :=
    ((continuous_circleMap 0 R).comp continuous_subtype_val).mul continuous_const
  exact hg.bdd_smul |R| hc.aestronglyMeasurable
    (ae_of_all _ fun θ ↦ by simp)

end Integral

section Average

variable [NormedSpace ℝ E] {f : ℂ → E} {g : sphere c |R| → E}

/-- The angular integral of `f` over a full turn is `2 * π` times its average. -/
def HasCircleAverage (f : ℂ → E) (v : E) (c : ℂ) (R : ℝ) : Prop :=
  HasIntervalIntegral (fun θ ↦ f (circleMap c R θ)) ((2 * π) • v) volume 0 (2 * π)

/-- Existence of the average in the original target. -/
def CircleAverageExists (f : ℂ → E) (c : ℂ) (R : ℝ) : Prop :=
  ∃ v, HasCircleAverage f v c R

/-- The average of a function defined on the sphere, using its full angular parametrization. -/
def HasCircleAverageOn {c : ℂ} {R : ℝ} (f : sphere c |R| → E) (v : E) : Prop :=
  HasIntervalIntegral (fun θ ↦ f ⟨circleMap c |R| θ, circleMap_mem_sphere c (abs_nonneg R) θ⟩)
    ((2 * π) • v) volume 0 (2 * π)

/-- Existence in the target of an average on the sphere itself. -/
def CircleAverageOnExists {c : ℂ} {R : ℝ} (f : sphere c |R| → E) : Prop :=
  ∃ v, HasCircleAverageOn f v

private theorem exists_normalized_iff {u : ℝ → E} :
    (∃ v, HasIntervalIntegral u ((2 * π) • v) volume 0 (2 * π)) ↔
      IntervalIntegralExists u volume 0 (2 * π) := by
  constructor
  · rintro ⟨v, hv⟩
    exact hv.intervalIntegralExists
  · rintro ⟨v, hv⟩
    exact ⟨(2 * π)⁻¹ • v, by rwa [smul_inv_smul₀]⟩

theorem circleAverageExists_iff :
    CircleAverageExists f c R ↔
      IntervalIntegralExists (fun θ ↦ f (circleMap c R θ)) volume 0 (2 * π) :=
  exists_normalized_iff

theorem circleAverageOnExists_iff :
    CircleAverageOnExists g ↔ IntervalIntegralExists
      (fun θ ↦ g ⟨circleMap c |R| θ, circleMap_mem_sphere c (abs_nonneg R) θ⟩) volume 0 (2 * π) :=
  exists_normalized_iff

theorem HasCircleAverage.unique (h : HasCircleAverage f v c R)
    (h' : HasCircleAverage f w c R) : v = w :=
  smul_right_injective E Real.two_pi_pos.ne' (HasIntervalIntegral.unique h h')

theorem HasCircleAverageOn.unique (h : HasCircleAverageOn g v)
    (h' : HasCircleAverageOn g w) : v = w :=
  smul_right_injective E Real.two_pi_pos.ne' (HasIntervalIntegral.unique h h')

theorem HasCircleAverage.circleIntegrable (h : HasCircleAverage f v c R) :
    CircleIntegrable f c R :=
  HasIntervalIntegral.intervalIntegrable h

theorem HasCircleAverage.reverse (h : HasCircleAverage f v c R) :
    HasIntervalIntegral (fun θ ↦ f (circleMap c R θ)) (-(2 * π) • v) volume (2 * π) 0 := by
  rw [neg_smul]
  exact HasIntervalIntegral.symm h

theorem HasCircleAverageOn.reverse (h : HasCircleAverageOn g v) :
    HasIntervalIntegral
      (fun θ ↦ g ⟨circleMap c |R| θ, circleMap_mem_sphere c (abs_nonneg R) θ⟩)
      (-(2 * π) • v) volume (2 * π) 0 := by
  rw [neg_smul]
  exact HasIntervalIntegral.symm h

private theorem hasIntervalIntegral_const_turn (v : E) :
    HasIntervalIntegral (fun _ ↦ v) ((2 * π) • v) volume 0 (2 * π) := by
  rw [hasIntervalIntegral_iff_of_le Real.two_pi_pos.le]
  let μ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  have hi : Integrable (fun _ : ℝ ↦ v) μ := integrable_const v
  have he : hi.toL1 (fun _ ↦ v) =
      indicatorConstLp 1 MeasurableSet.univ (measure_ne_top μ _) v := by
    apply Lp.ext
    refine hi.coeFn_toL1.trans (Filter.EventuallyEq.trans ?_ indicatorConstLp_coeFn.symm)
    simp
  refine ⟨hi, ?_⟩
  rw [he, L1.completedIntegral_indicatorConstLp]
  simp only [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le Real.two_pi_pos.le,
    sub_zero]

theorem HasCircleAverage.zero_radius : HasCircleAverage f (f c) c 0 := by
  simp only [HasCircleAverage, circleMap_zero_radius, Function.const_apply]
  exact hasIntervalIntegral_const_turn _

@[simp]
theorem hasCircleAverage_zero_radius_iff : HasCircleAverage f v c 0 ↔ v = f c :=
  ⟨fun h ↦ h.unique .zero_radius, fun h ↦ h.symm ▸ HasCircleAverage.zero_radius⟩

theorem HasCircleAverageOn.zero_radius (f : sphere c |(0 : ℝ)| → E) :
    HasCircleAverageOn f (f ⟨c, by simp⟩) := by
  unfold HasCircleAverageOn
  have he (θ : ℝ) :
      (⟨circleMap c |(0 : ℝ)| θ, circleMap_mem_sphere c (abs_nonneg 0) θ⟩ :
        sphere c |(0 : ℝ)|) = ⟨c, by simp⟩ :=
    Subtype.ext (by simp)
  simp_rw [he]
  exact hasIntervalIntegral_const_turn _

@[simp]
theorem hasCircleAverageOn_zero_radius_iff (f : sphere c |(0 : ℝ)| → E) :
    HasCircleAverageOn f v ↔ v = f ⟨c, by simp⟩ :=
  ⟨fun h ↦ h.unique (.zero_radius f), fun h ↦ h.symm ▸ HasCircleAverageOn.zero_radius f⟩

variable [CompleteSpace E]

theorem _root_.CircleIntegrable.hasCircleAverage (hf : CircleIntegrable f c R) :
    HasCircleAverage f (Real.circleAverage f c R) c R := by
  rw [HasCircleAverage, Real.circleAverage, smul_inv_smul₀]
  exact IntervalIntegrable.hasIntervalIntegral hf

theorem HasCircleAverage.circleAverage_eq (h : HasCircleAverage f v c R) :
    Real.circleAverage f c R = v :=
  h.circleIntegrable.hasCircleAverage.unique h

theorem circleAverageExists_iff_circleIntegrable :
    CircleAverageExists f c R ↔ CircleIntegrable f c R :=
  ⟨fun h ↦ h.choose_spec.circleIntegrable, fun h ↦ ⟨_, h.hasCircleAverage⟩⟩

theorem HasCircleAverageOn.circleAverageOn_eq (h : HasCircleAverageOn g v) :
    Real.circleAverageOn g = v := by
  rw [Real.circleAverageOn, HasIntervalIntegral.intervalIntegral_eq h, inv_smul_smul₀]

theorem circleAverageOnExists_iff_intervalIntegrable :
    CircleAverageOnExists g ↔ IntervalIntegrable
      (fun θ ↦ g ⟨circleMap c |R| θ, circleMap_mem_sphere c (abs_nonneg R) θ⟩)
      volume 0 (2 * π) := by
  rw [circleAverageOnExists_iff]
  exact ⟨IntervalIntegralExists.intervalIntegrable, IntervalIntegrable.intervalIntegralExists⟩

end Average

end MeasureTheory
