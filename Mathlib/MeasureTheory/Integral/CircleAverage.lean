/-
Copyright (c) 2025 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalAverage
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Circle averages

The average is defined exactly when the unweighted angular integral takes values in the
specified target. In contrast, the path integral includes the complex derivative factor.
In a complete space, circle integrability suffices for either. The sign of the radius only
changes the origin of the angular parametrization.
-/

@[expose] public section

open Complex Filter Metric Real Set MeasureTheory
open scoped Topology Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f f₁ f₂ : ℂ → E} {c : ℂ} {R : ℝ}

namespace MeasureTheory

variable {v w : E} {g : sphere c |R| → E}

/-- The angular integral of `f` over a full turn is `2 * π` times its average. -/
def HasCircleAverage (f : ℂ → E) (v : E) (c : ℂ) (R : ℝ) : Prop :=
  HasIntervalIntegral (fun θ ↦ f (circleMap c R θ)) ((2 * π) • v) volume 0 (2 * π)

/-- Existence of the average in the original target. -/
def CircleAverageExists (f : ℂ → E) (c : ℂ) (R : ℝ) : Prop :=
  ∃ v, HasCircleAverage f v c R

/-- The average on the entire sphere, parametrized on a full turn. The angular domain
is always the interval from `0` to `2π`, including for a sphere of radius zero. -/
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

/-- The sphere parametrization uses the full angular measure. -/
theorem hasCircleAverageOn_iff_hasBochnerIntegral :
    HasCircleAverageOn g v ↔
      HasBochnerIntegral (fun θ ↦ g ⟨circleMap c |R| θ, circleMap_mem_sphere c (abs_nonneg R) θ⟩)
        ((2 * π) • v) (volume.restrict (Icc 0 (2 * π))) := by
  rw [HasCircleAverageOn, hasIntervalIntegral_iff_of_le Real.two_pi_pos.le,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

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

theorem HasCircleAverage.circleAverageExists (h : HasCircleAverage f v c R) :
    CircleAverageExists f c R := ⟨v, h⟩

theorem HasCircleAverageOn.circleAverageOnExists (h : HasCircleAverageOn g v) :
    CircleAverageOnExists g := ⟨v, h⟩

theorem _root_.CircleIntegrable.circleAverageExists [CompleteSpace E]
    (hf : CircleIntegrable f c R) :
    CircleAverageExists f c R :=
  circleAverageExists_iff.mpr (IntervalIntegrable.intervalIntegralExists hf)

theorem HasCircleAverage.const (v : E) (c : ℂ) (R : ℝ) :
    HasCircleAverage (fun _ ↦ v) v c R :=
  hasIntervalIntegral_const_turn v

/-- Use the exact domain, a constant or degenerate circle, or the complete-target theorem. -/
syntax (name := circleAverageExistsTac) "circle_average_exists" : tactic

macro_rules
  | `(tactic| circle_average_exists) => `(tactic| first
    | assumption
    | exact HasCircleAverage.circleAverageExists (by assumption)
    | exact HasCircleAverage.zero_radius.circleAverageExists
    | exact (HasCircleAverage.const _ _ _).circleAverageExists
    | exact CircleIntegrable.circleAverageExists (by assumption)
    | exact circleAverageExists_iff.mpr (by interval_integral_exists)
    | fail "expected a proof of CircleAverageExists for this function, center and radius")

/-- Check existence on the full parametrized sphere. -/
syntax (name := circleAverageOnExistsTac) "circle_average_on_exists" : tactic

macro_rules
  | `(tactic| circle_average_on_exists) => `(tactic| first
    | assumption
    | exact HasCircleAverageOn.circleAverageOnExists (by assumption)
    | exact (HasCircleAverageOn.zero_radius _).circleAverageOnExists
    | exact circleAverageOnExists_iff.mpr (by interval_integral_exists)
    | fail "expected a proof of CircleAverageOnExists for this function on the sphere")

end MeasureTheory

namespace Real

/-- The real angular average over a full turn. -/
noncomputable def circleAverage (f : ℂ → E) (c : ℂ) (R : ℝ)
    (h : CircleAverageExists f c R := by circle_average_exists) : E :=
  h.choose

/-- The average of a function defined on the sphere itself. -/
noncomputable def circleAverageOn {c : ℂ} {R : ℝ} (f : sphere c |R| → E)
    (h : CircleAverageOnExists f := by circle_average_on_exists) : E :=
  h.choose

end Real

namespace MeasureTheory

variable {v : E} {g : sphere c |R| → E}

theorem CircleAverageExists.hasCircleAverage (h : CircleAverageExists f c R) :
    HasCircleAverage f (Real.circleAverage f c R h) c R := h.choose_spec

theorem CircleAverageOnExists.hasCircleAverageOn (h : CircleAverageOnExists g) :
    HasCircleAverageOn g (Real.circleAverageOn g h) := h.choose_spec

theorem HasCircleAverage.circleAverage_eq (h : HasCircleAverage f v c R) :
    Real.circleAverage f c R h.circleAverageExists = v :=
  h.circleAverageExists.hasCircleAverage.unique h

theorem HasCircleAverageOn.circleAverageOn_eq (h : HasCircleAverageOn g v) :
    Real.circleAverageOn g h.circleAverageOnExists = v :=
  h.circleAverageOnExists.hasCircleAverageOn.unique h

theorem HasCircleAverage.shift (h : HasCircleAverage f v c R) (η : ℝ) :
    HasIntervalIntegral (fun θ ↦ f (circleMap c R (θ + η))) ((2 * π) • v) volume 0 (2 * π) := by
  let u θ := f (circleMap c R θ)
  have hp : Function.Periodic u (2 * π) := (periodic_circleMap c R).comp f
  have h₀ : HasIntervalIntegral u ((2 * π) • v) volume 0 (0 + 2 * π) := by
    rw [zero_add]
    exact h
  apply HasIntervalIntegral.comp_add_right (f := u)
  rw [zero_add, add_comm (2 * π)]
  exact hp.hasIntervalIntegral_add h₀ η

theorem HasCircleAverage.neg_radius (h : HasCircleAverage f v c R) :
    HasCircleAverage f v c (-R) := by
  simpa only [HasCircleAverage, circleMap_neg_radius] using h.shift π

theorem HasCircleAverage.abs_radius (h : HasCircleAverage f v c R) :
    HasCircleAverage f v c |R| := by
  rcases le_or_gt 0 R with hR | hR
  · rwa [abs_of_nonneg hR]
  · rw [abs_of_neg hR]
    exact h.neg_radius

theorem HasCircleAverage.restrict (h : HasCircleAverage f v c R) :
    HasCircleAverageOn (fun z : sphere c |R| ↦ f z.val) v := h.abs_radius

theorem HasCircleAverage.congr (h : HasCircleAverage f v c R) (hfg : EqOn f f₂ (sphere c |R|)) :
    HasCircleAverage f₂ v c R :=
  HasIntervalIntegral.congr_ae h (.of_forall fun θ ↦ hfg (circleMap_mem_sphere' c R θ))

theorem HasCircleAverage.congr_codiscreteWithin (h : HasCircleAverage f v c R)
    (hfg : f =ᶠ[codiscreteWithin (sphere c |R|)] f₂) (hR : R ≠ 0) :
    HasCircleAverage f₂ v c R :=
  HasIntervalIntegral.congr_ae h (ae_restrict_le_codiscreteWithin measurableSet_uIoc
    (codiscreteWithin_mono (by tauto) (circleMap_preimage_codiscrete hR hfg)))

theorem HasCircleAverage.add {w : E} (h : HasCircleAverage f v c R)
    (h₂ : HasCircleAverage f₂ w c R) : HasCircleAverage (f + f₂) (v + w) c R := by
  unfold HasCircleAverage
  rw [smul_add]
  exact HasIntervalIntegral.add h h₂

theorem HasCircleAverage.sub {w : E} (h : HasCircleAverage f v c R)
    (h₂ : HasCircleAverage f₂ w c R) : HasCircleAverage (f - f₂) (v - w) c R := by
  unfold HasCircleAverage
  rw [smul_sub]
  exact HasIntervalIntegral.sub h h₂

theorem HasCircleAverage.continuousLinearMap {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (h : HasCircleAverage f v c R) (L : E →L[ℝ] F) :
    HasCircleAverage (L ∘ f) (L v) c R := by
  simpa only [HasCircleAverage, map_smul, Function.comp_def] using
    HasIntervalIntegral.continuousLinearMap h L

theorem HasCircleAverage.smul {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (h : HasCircleAverage f v c R) (a : 𝕜) :
    HasCircleAverage (a • f) (a • v) c R :=
  h.continuousLinearMap (a • ContinuousLinearMap.id ℝ E)

theorem HasCircleAverage.sum {ι : Type*} {s : Finset ι} {u : ι → ℂ → E} {z : ι → E}
    (h : ∀ i ∈ s, HasCircleAverage (u i) (z i) c R) :
    HasCircleAverage (∑ i ∈ s, u i) (∑ i ∈ s, z i) c R := by
  have he := HasIntervalIntegral.sum (s := s) (u := fun i θ ↦ u i (circleMap c R θ))
    (z := fun i ↦ (2 * π) • z i) (μ := volume) (a := 0) (b := 2 * π) h
  rw [HasCircleAverage, Finset.smul_sum]
  convert! he using 1
  funext θ
  simp only [Finset.sum_apply]

theorem HasCircleAverage.map_add_const (h : HasCircleAverage f v c R) :
    HasCircleAverage (fun z ↦ f (z + c)) v 0 R := by
  simpa only [HasCircleAverage, circleMap, zero_add, add_comm _ c] using h

theorem HasCircleAverage.zero_one (h : HasCircleAverage f v c R) :
    HasCircleAverage (fun z ↦ f (R * z + c)) v 0 1 := by
  simpa only [HasCircleAverage, circleMap, zero_add, ofReal_one, one_mul, add_comm _ c] using h

theorem HasCircleAverage.zero_one_inv (h : HasCircleAverage f v 0 1) :
    HasCircleAverageOn (fun z : sphere (0 : ℂ) |(1 : ℝ)| ↦ f (Checked.inv z.val (by
      simpa only [sub_zero] using
        isUnit_sub_center_of_mem_sphere (c := 0) (R := 1) isUnit_one z))) v := by
  let u θ := f (circleMap 0 1 θ)
  have hp : Function.Periodic u (2 * π) := (periodic_circleMap 0 1).comp f
  have h₀ : HasIntervalIntegral u ((2 * π) • v) volume 0 (0 + 2 * π) := by
    rw [zero_add]
    exact h
  have hi : HasIntervalIntegral u ((2 * π) • v) volume (-(2 * π)) (-0) := by
    simpa only [neg_add_cancel, neg_zero] using hp.hasIntervalIntegral_add h₀ (-(2 * π))
  simp only [HasCircleAverageOn, abs_one]
  simpa [u, circleMap_zero_inv (hR := isUnit_one)] using
    (HasIntervalIntegral.comp_neg (a := 0) (b := 2 * π) hi)

end MeasureTheory

namespace Real

lemma circleAverage_def (h : CircleAverageExists f c R := by circle_average_exists) :
    circleAverage f c R h = (2 * π)⁻¹ • intervalIntegral (fun θ ↦ f (circleMap c R θ))
      0 (2 * π) volume (circleAverageExists_iff.mp h) := by
  rw [HasIntervalIntegral.intervalIntegral_eq h.hasCircleAverage, inv_smul_smul₀]

@[simp] theorem circleAverage_zero : circleAverage f c 0 = f c :=
  HasCircleAverage.zero_radius.circleAverage_eq

theorem circleAverage_map_add_const (h : CircleAverageExists f c R := by circle_average_exists) :
    circleAverage (fun z ↦ f (z + c)) 0 R h.choose_spec.map_add_const.circleAverageExists =
      circleAverage f c R h :=
  h.hasCircleAverage.map_add_const.circleAverage_eq

theorem circleAverage_eq_integral_add (η : ℝ)
    (h : CircleAverageExists f c R := by circle_average_exists) :
    circleAverage f c R h = (2 * π)⁻¹ • intervalIntegral (fun θ ↦ f (circleMap c R (θ + η)))
      0 (2 * π) volume (h.choose_spec.shift η).intervalIntegralExists := by
  rw [(h.hasCircleAverage.shift η).intervalIntegral_eq, inv_smul_smul₀]

@[simp] theorem circleAverage_neg_radius (h : CircleAverageExists f c R) :
    circleAverage f c (-R) h.choose_spec.neg_radius.circleAverageExists = circleAverage f c R h :=
  h.hasCircleAverage.neg_radius.circleAverage_eq

@[simp] theorem circleAverage_abs_radius (h : CircleAverageExists f c R) :
    circleAverage f c |R| h.choose_spec.abs_radius.circleAverageExists = circleAverage f c R h :=
  h.hasCircleAverage.abs_radius.circleAverage_eq

@[simp] theorem circleAverageOn_restrict (h : CircleAverageExists f c R) :
    circleAverageOn (fun z : sphere c |R| ↦ f z.val)
      h.choose_spec.restrict.circleAverageOnExists = circleAverage f c R h :=
  h.hasCircleAverage.restrict.circleAverageOn_eq


theorem circleAverage_congr_codiscreteWithin
    (hf : f₁ =ᶠ[codiscreteWithin (sphere c |R|)] f₂) (hR : R ≠ 0)
    (h : CircleAverageExists f₁ c R := by circle_average_exists) :
    circleAverage f₁ c R h =
      circleAverage f₂ c R (h.choose_spec.congr_codiscreteWithin hf hR).circleAverageExists :=
  (h.hasCircleAverage.congr_codiscreteWithin hf hR).circleAverage_eq.symm

theorem circleAverage_congr_sphere (hf : EqOn f₁ f₂ (sphere c |R|))
    (h : CircleAverageExists f₁ c R := by circle_average_exists) :
    circleAverage f₁ c R h = circleAverage f₂ c R (h.choose_spec.congr hf).circleAverageExists :=
  (h.hasCircleAverage.congr hf).circleAverage_eq.symm

theorem circleAverage_eq_circleAverage_zero_one
    (h : CircleAverageExists f c R := by circle_average_exists) :
    circleAverage f c R h =
      circleAverage (fun z ↦ f (R * z + c)) 0 1 h.choose_spec.zero_one.circleAverageExists :=
  h.hasCircleAverage.zero_one.circleAverage_eq.symm

@[simp] theorem circleAverage_zero_one_congr_inv (h : CircleAverageExists f 0 1) :
    circleAverageOn (fun z : sphere (0 : ℂ) |(1 : ℝ)| ↦ f (Checked.inv z.val (by
      simpa only [sub_zero] using isUnit_sub_center_of_mem_sphere (c := 0) (R := 1) isUnit_one z)))
      h.choose_spec.zero_one_inv.circleAverageOnExists = circleAverage f 0 1 h :=
  h.hasCircleAverage.zero_one_inv.circleAverageOn_eq

theorem circleAverage_const (a : E) (c : ℂ) (R : ℝ) :
    circleAverage (fun _ ↦ a) c R = a :=
  (HasCircleAverage.const a c R).circleAverage_eq

theorem circleAverage_const_on_circle {a : E} (hf : ∀ x ∈ sphere c |R|, f x = a) :
    circleAverage f c R ((HasCircleAverage.const a c R).congr
      (fun _ hx ↦ (hf _ hx).symm)).circleAverageExists = a :=
  ((HasCircleAverage.const a c R).congr (fun _ hx ↦ (hf _ hx).symm)).circleAverage_eq

@[gcongr]
theorem circleAverage_mono {c : ℂ} {R : ℝ} {f₁ f₂ : ℂ → ℝ} (hf₁ : CircleIntegrable f₁ c R)
    (hf₂ : CircleIntegrable f₂ c R) (h : ∀ x ∈ sphere c |R|, f₁ x ≤ f₂ x) :
    circleAverage f₁ c R ≤ circleAverage f₂ c R := by
  rw [circleAverage_def hf₁.circleAverageExists, circleAverage_def hf₂.circleAverageExists,
    smul_eq_mul, smul_eq_mul, mul_le_mul_iff_of_pos_left (inv_pos.2 two_pi_pos)]
  exact intervalIntegral.integral_mono_on_of_le_Ioo two_pi_pos.le hf₁ hf₂
    (fun x _ ↦ h _ (circleMap_mem_sphere' c R x))

theorem circleAverage_mono_on_of_le_circle {f : ℂ → ℝ} {a : ℝ} (hf : CircleIntegrable f c R)
    (h₂f : ∀ x ∈ sphere c |R|, f x ≤ a) :
    circleAverage f c R ≤ a :=
  (circleAverage_mono hf (circleIntegrable_const a c R) h₂f).trans_eq (circleAverage_const a c R)

theorem abs_circleAverage_le_circleAverage_abs {f : ℂ → ℝ} (hf : CircleIntegrable f c R) :
    |circleAverage f c R| ≤ circleAverage |f| c R hf.abs.circleAverageExists := by
  rw [circleAverage_def hf.circleAverageExists, circleAverage_def hf.abs.circleAverageExists,
    smul_eq_mul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 two_pi_pos),
    mul_le_mul_iff_of_pos_left (inv_pos.2 two_pi_pos)]
  exact intervalIntegral.abs_integral_le_integral_abs two_pi_pos.le hf

theorem circleAverage_nonneg_of_nonneg {c : ℂ} {R : ℝ} {f : ℂ → ℝ}
    (h₂f : ∀ x ∈ sphere c |R|, 0 ≤ f x) (hf : CircleIntegrable f c R) :
    0 ≤ circleAverage f c R :=
  (circleAverage_const 0 c R).symm.trans_le
    (circleAverage_mono (circleIntegrable_const 0 c R) hf h₂f)

theorem _root_.ContinuousLinearMap.circleAverage_comp_comm {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℂ → E}
    (h : CircleAverageExists f c R) :
    circleAverage (L ∘ f) c R (h.choose_spec.continuousLinearMap L).circleAverageExists =
      L (circleAverage f c R h) :=
  (h.hasCircleAverage.continuousLinearMap L).circleAverage_eq

variable {𝕜 : Type*} [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  [SMulCommClass ℝ 𝕜 E] {a : 𝕜}

theorem circleAverage_smul (h : CircleAverageExists f c R) :
    circleAverage (a • f) c R (h.choose_spec.smul a).circleAverageExists =
      a • circleAverage f c R h :=
  (h.hasCircleAverage.smul a).circleAverage_eq

theorem circleAverage_fun_smul (h : CircleAverageExists f c R) :
    circleAverage (fun z ↦ a • f z) c R (h.choose_spec.smul a).circleAverageExists =
      a • circleAverage f c R h :=
  circleAverage_smul h

theorem circleAverage_add (h₁ : CircleAverageExists f₁ c R) (h₂ : CircleAverageExists f₂ c R) :
    circleAverage (f₁ + f₂) c R (h₁.choose_spec.add h₂.choose_spec).circleAverageExists =
      circleAverage f₁ c R + circleAverage f₂ c R :=
  (h₁.hasCircleAverage.add h₂.hasCircleAverage).circleAverage_eq

theorem circleAverage_fun_add (h₁ : CircleAverageExists f₁ c R)
    (h₂ : CircleAverageExists f₂ c R) :
    circleAverage (fun z ↦ f₁ z + f₂ z) c R
      (h₁.choose_spec.add h₂.choose_spec).circleAverageExists =
      circleAverage f₁ c R + circleAverage f₂ c R :=
  circleAverage_add h₁ h₂

theorem circleAverage_sub (h₁ : CircleAverageExists f₁ c R) (h₂ : CircleAverageExists f₂ c R) :
    circleAverage (f₁ - f₂) c R (h₁.choose_spec.sub h₂.choose_spec).circleAverageExists =
      circleAverage f₁ c R - circleAverage f₂ c R :=
  (h₁.hasCircleAverage.sub h₂.hasCircleAverage).circleAverage_eq

theorem circleAverage_fun_sub (h₁ : CircleAverageExists f₁ c R)
    (h₂ : CircleAverageExists f₂ c R) :
    circleAverage (fun z ↦ f₁ z - f₂ z) c R
      (h₁.choose_spec.sub h₂.choose_spec).circleAverageExists =
      circleAverage f₁ c R - circleAverage f₂ c R :=
  circleAverage_sub h₁ h₂

theorem hasCircleAverage_sum {ι : Type*} {s : Finset ι} {f : ι → ℂ → E}
    (h : ∀ i ∈ s, CircleAverageExists (f i) c R) :
    HasCircleAverage (∑ i ∈ s, f i)
      (∑ i ∈ s.attach, circleAverage (f i.val) c R (h i.val i.property)) c R := by
  have hs := HasCircleAverage.sum (s := s.attach) (u := fun i : s ↦ f i.val)
    (z := fun i : s ↦ circleAverage (f i.val) c R (h i.val i.property))
    (fun i _ ↦ (h i.val i.property).hasCircleAverage)
  rw [Finset.sum_attach] at hs
  exact hs

theorem circleAverage_sum {ι : Type*} {s : Finset ι} {f : ι → ℂ → E}
    (h : ∀ i ∈ s, CircleAverageExists (f i) c R) :
    circleAverage (∑ i ∈ s, f i) c R (hasCircleAverage_sum h).circleAverageExists =
      ∑ i ∈ s.attach, circleAverage (f i.val) c R (h i.val i.property) :=
  (hasCircleAverage_sum h).circleAverage_eq

theorem circleAverage_fun_sum {ι : Type*} {s : Finset ι} {f : ι → ℂ → E}
    (h : ∀ i ∈ s, CircleAverageExists (f i) c R) :
    circleAverage (fun z ↦ ∑ i ∈ s, f i z) c R (by
      simpa only [← Finset.sum_apply] using (hasCircleAverage_sum h).circleAverageExists) =
      ∑ i ∈ s.attach, circleAverage (f i.val) c R (h i.val i.property) := by
  apply HasCircleAverage.circleAverage_eq
  simpa only [← Finset.sum_apply] using hasCircleAverage_sum h

/--
The circleMap for a fixed center is continuous as a function on `ℝ × ℝ`.
-/
@[fun_prop] lemma circleMap.continuous {c : ℂ} :
    Continuous (fun (x : ℝ × ℝ) ↦ circleMap c x.1 x.2) := by
  fun_prop [circleMap]

/--
Companion lemma to `ContinuousOn.circleAverage`: a function continuous on `Ioc r
R` and constant on `Ioo r R` is constant.
-/
lemma ContinuousOn.eq_of_eqOn_Ioo {f : ℝ → ℝ} {c r R : ℝ}
    (h₁f : ContinuousOn f (Ioc r R)) (hR : r < R)
    (h₂f : EqOn f (fun _ ↦ c) (Ioo r R)) :
    f R = c := by
  have : Filter.Tendsto f (𝓝[Iio R] R) (𝓝 (f R)) := by
    apply (h₁f R (right_mem_Ioc.mpr hR)).mono_left
    rw [nhdsWithin_le_iff, mem_nhdsLT_iff_exists_Ioo_subset]
    use r
    simp_all [Ioo_subset_Ioc_self]
  refine tendsto_nhds_unique_of_eventuallyEq this tendsto_const_nhds ?_
  exact Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT hR) h₂f


theorem _root_.MeasureTheory.HasCircleAverageOn.hasCircleIntegralOn {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : sphere c |R| → F} {v : F}
    (hf : HasCircleAverageOn f v) (h : R ≠ 0) :
    HasCircleIntegralOn (fun z : sphere c (abs |R|) ↦ Checked.inv (z.val - c)
      (isUnit_sub_center_of_mem_sphere (abs_ne_zero.mpr h).isUnit z) •
        f ⟨z.val, by simpa only [abs_abs] using z.2⟩) ((2 * π * I : ℂ) • v) c |R| := by
  rw [hasCircleIntegralOn_iff_intervalIntegral _ (circleMap_mem_sphere' _ _)]
  have hm := HasIntervalIntegral.smul hf I
  rw [← Complex.coe_smul, ofReal_mul, ofReal_ofNat, smul_smul, mul_comm I] at hm
  refine hm.congr_ae (.of_forall fun θ ↦ ?_)
  dsimp only
  rw [deriv_circleMap, ← circleMap_sub_center c |R| θ, smul_smul, mul_comm _ I, mul_assoc,
    mul_inv_cancel₀, mul_one]

/-- Recover the real angular average from its centered Cauchy integral. -/
theorem circleAverageOn_eq_circleIntegralOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : sphere c |R| → F} (h : R ≠ 0)
    (hf : CircleAverageOnExists f := by circle_average_on_exists) :
    circleAverageOn f hf = (2 * π * I)⁻¹ • circleIntegralOn
      (fun z : sphere c (abs |R|) ↦ Checked.inv (z.val - c)
        (isUnit_sub_center_of_mem_sphere (abs_ne_zero.mpr h).isUnit z) •
          f ⟨z.val, by simpa only [abs_abs] using z.2⟩) c |R|
      (hf.choose_spec.hasCircleIntegralOn h).circleIntegralOnExists := by
  rw [(hf.hasCircleAverageOn.hasCircleIntegralOn h).circleIntegralOn_eq, inv_smul_smul₀]

theorem circleAverage_eq_circleIntegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℂ → F} (h : R ≠ 0) (hf : CircleAverageExists f c R := by circle_average_exists) :
    circleAverage f c R hf = (2 * π * I)⁻¹ • circleIntegralOn
      (fun z : sphere c (abs |R|) ↦ Checked.inv (z.val - c)
        (isUnit_sub_center_of_mem_sphere (abs_ne_zero.mpr h).isUnit z) • f z.val) c |R|
      (hf.choose_spec.restrict.hasCircleIntegralOn h).circleIntegralOnExists := by
  rw [(hf.hasCircleAverage.restrict.hasCircleIntegralOn h).circleIntegralOn_eq, inv_smul_smul₀]

/-- The average over one turn agrees with the normalized interval integral. -/
lemma circleAverage_eq_intervalAverage (h : CircleAverageExists f c R) :
    circleAverage f c R h = average (volume.restrict (Ι 0 (2 * π)))
      (fun θ ↦ f (circleMap c R θ))
      ((circleAverageExists_iff.mp h).averageExists Real.two_pi_pos.ne) := by
  simp only [interval_average_eq _ _ _ Real.two_pi_pos.ne (circleAverageExists_iff.mp h), sub_zero]
  exact circleAverage_def h

/-- Continuity for any target-valued family of averages over the specified radii. -/
theorem ContinuousOn.circleAverage {s : Set ℝ} {A : ℝ → E}
    (hf : ContinuousOn f {z : ℂ | ‖z - c‖ ∈ s}) (hs : ∀ r ∈ s, 0 ≤ r)
    (hA : ∀ r ∈ s, HasCircleAverage f (A r) c r) :
    ContinuousOn A s := by
  rw [continuousOn_iff_continuous_domRestrict] at hf ⊢
  have hmem (x : s × ℝ) : circleMap c x.1 x.2 ∈ {z | ‖z - c‖ ∈ s} := by
    simp [abs_of_nonneg (hs x.1 x.1.2)]
  have h : Continuous (fun r : s ↦ (2 * π) • A r) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun r : s ↦ fun θ ↦ f (circleMap c r θ)) (μ := volume)
      (a₀ := 0) (b₀ := 2 * π) _ (fun r ↦ hA r r.property)
    apply hf.comp (f := fun t ↦ ⟨circleMap c t.1 t.2, hmem t⟩)
    fun_prop
  convert! h.const_smul ((2 * π)⁻¹) using 1
  funext r
  rw [Pi.smul_apply, inv_smul_smul₀]
  rfl

theorem Continuous.circleAverage (hf : Continuous f) {A : ℝ → E}
    (hA : ∀ r, HasCircleAverage f (A r) c r) : Continuous A := by
  have h : Continuous (fun r ↦ (2 * π) • A r) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun r θ ↦ f (circleMap c r θ)) (μ := volume)
      (a₀ := 0) (b₀ := 2 * π) (by fun_prop) hA
  convert! h.const_smul ((2 * π)⁻¹) using 1
  funext r
  rw [Pi.smul_apply, inv_smul_smul₀]

end Real
