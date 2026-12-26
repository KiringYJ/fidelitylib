/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Etienne Marion
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Notation

/-!
# Covariance

Covariance requires the two means and the integral of the product of the centered functions.
Square integrability of both variables is sufficient on a finite measure space. The domain
also includes other cases, for instance the covariance of zero and an integrable function.
-/

@[expose] public section

open MeasureTheory Filter

noncomputable section

namespace ProbabilityTheory

variable {Ω : Type*} {mΩ : SigmaAlgebra Ω} {X Y Z T : Ω → ℝ} {μ : Measure Ω}

/-- Subtract the integral of a real-valued function. This is the usual centering operation
on a probability space. -/
def centered (X : Ω → ℝ) (μ : Measure Ω) (h : Integrable X μ) : Ω → ℝ :=
  fun ω ↦ X ω - integral μ X h.bochnerIntegralExists

lemma centered_add (hx : Integrable X μ) (hy : Integrable Y μ) :
    centered (X + Y) μ (hx.add hy) = centered X μ hx + centered Y μ hy := by
  funext ω
  simp only [centered, Pi.add_apply, integral_add hx.bochnerIntegralExists hy.bochnerIntegralExists]
  ring

lemma centered_const_mul (c : ℝ) (hx : Integrable X μ) :
    centered (fun ω ↦ c * X ω) μ (hx.const_mul c) = c • centered X μ hx := by
  funext ω
  simp only [centered, integral_const_mul c X hx.bochnerIntegralExists, Pi.smul_apply, smul_eq_mul]
  ring

lemma centered_add_const [IsProbabilityMeasure μ] (c : ℝ) (hx : Integrable X μ) :
    centered (fun ω ↦ X ω + c) μ (hx.add (integrable_const _)) = centered X μ hx := by
  change centered (X + fun _ ↦ c) μ _ = _
  rw [centered_add hx (integrable_const c)]
  ext ω
  simp [centered]

lemma centered_congr (h : X =ᵐ[μ] Y) (hx : Integrable X μ) :
    centered X μ hx =ᵐ[μ] centered Y μ (hx.congr h) := by
  filter_upwards [h] with ω hω
  simp only [centered, hω, integral_congr_ae h hx.bochnerIntegralExists]

theorem _root_.MeasureTheory.MemLp.centered [IsFiniteMeasure μ] (hX : MemLp X 2 μ) :
    MemLp (centered X μ (hX.integrable one_le_two)) 2 μ :=
  hX.sub (memLp_const _)

/-- Both integrals used as centers exist, and the product of deviations is integrable. -/
structure CovarianceExists (X Y : Ω → ℝ) (μ : Measure Ω) : Prop where
  integrable_left : Integrable X μ
  integrable_right : Integrable Y μ
  integrable_mul : Integrable (centered X μ integrable_left * centered Y μ integrable_right) μ

namespace CovarianceExists

theorem of_memLp [IsFiniteMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    CovarianceExists X Y μ :=
  ⟨hX.integrable one_le_two, hY.integrable one_le_two, hX.centered.integrable_mul hY.centered⟩

theorem zero_measure : CovarianceExists X Y (0 : Measure Ω) :=
  ⟨integrable_zero_measure, integrable_zero_measure, integrable_zero_measure⟩

theorem zero_left (hy : Integrable Y μ) : CovarianceExists 0 Y μ := by
  refine ⟨integrable_zero _ _ _, hy, ?_⟩
  have he : centered (0 : Ω → ℝ) μ (integrable_zero _ _ _) = 0 := by
    ext
    simp [centered, integral_zero']
  rw [he, zero_mul]
  exact integrable_zero _ _ _

theorem symm (h : CovarianceExists X Y μ) : CovarianceExists Y X μ :=
  ⟨h.integrable_right, h.integrable_left, by rw [mul_comm]; exact h.integrable_mul⟩

theorem add_left (hx : CovarianceExists X Z μ) (hy : CovarianceExists Y Z μ) :
    CovarianceExists (X + Y) Z μ := by
  refine ⟨hx.integrable_left.add hy.integrable_left, hx.integrable_right, ?_⟩
  rw [centered_add hx.integrable_left hy.integrable_left, add_mul]
  exact hx.integrable_mul.add hy.integrable_mul

theorem add_const_left [IsProbabilityMeasure μ] (h : CovarianceExists X Y μ) (c : ℝ) :
    CovarianceExists (fun ω ↦ X ω + c) Y μ := by
  refine ⟨h.integrable_left.add (integrable_const _), h.integrable_right, ?_⟩
  rw [centered_add_const c h.integrable_left]
  exact h.integrable_mul

theorem const_mul_left (h : CovarianceExists X Y μ) (c : ℝ) :
    CovarianceExists (fun ω ↦ c * X ω) Y μ := by
  refine ⟨h.integrable_left.const_mul c, h.integrable_right, ?_⟩
  rw [centered_const_mul c h.integrable_left, smul_mul_assoc]
  exact h.integrable_mul.smul c

theorem neg_left (h : CovarianceExists X Y μ) : CovarianceExists (-X) Y μ := by
  simpa [Pi.neg_def] using h.const_mul_left (-1)

end CovarianceExists

/-- Discharge covariance domain obligations from local evidence or square integrability. -/
syntax (name := covarianceExistsTac) "covariance_exists" : tactic

macro_rules
  | `(tactic| covariance_exists) => `(tactic| first
    | assumption
    | exact ProbabilityTheory.CovarianceExists.zero_measure
    | exact ProbabilityTheory.CovarianceExists.of_memLp (by assumption) (by assumption)
    | exact ProbabilityTheory.CovarianceExists.of_memLp (by fun_prop) (by fun_prop)
    | fail "expected both means and an integrable centered product")

/-- The integral of the centered product. -/
def covariance (X Y : Ω → ℝ) (μ : Measure Ω)
    (h : CovarianceExists X Y μ := by covariance_exists) : ℝ :=
  integral μ _ h.integrable_mul.bochnerIntegralExists

@[inherit_doc] scoped notation "cov[" X ", " Y "; " μ "]" => ProbabilityTheory.covariance X Y μ

/-- Covariance under the default measure. -/
scoped notation "cov[" X ", " Y "]" => cov[X, Y; MeasureTheory.MeasureSpace.volume]

lemma covariance_eq_sub [IsProbabilityMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    cov[X, Y; μ] = integral μ (X * Y) (hX.integrable_mul hY).bochnerIntegralExists -
      integral μ X (hX.integrable one_le_two).bochnerIntegralExists *
        integral μ Y (hY.integrable one_le_two).bochnerIntegralExists := by
  let x := integral μ X (hX.integrable one_le_two).bochnerIntegralExists
  let y := integral μ Y (hY.integrable one_le_two).bochnerIntegralExists
  have hx := hasBochnerIntegral_integral (hX.integrable one_le_two).bochnerIntegralExists
  have hy := hasBochnerIntegral_integral (hY.integrable one_le_two).bochnerIntegralExists
  have hxy := hasBochnerIntegral_integral (hX.integrable_mul hY).bochnerIntegralExists
  have he := ((hxy.sub (hx.smul y)).sub (hy.smul x)).add
    (hasBochnerIntegral_const (μ := μ) (x * y))
  rw [probReal_univ, one_smul] at he
  have hp : HasBochnerIntegral (centered X μ hx.integrable * centered Y μ hy.integrable)
      (integral μ (X * Y) (hX.integrable_mul hY).bochnerIntegralExists -
        y * x - x * y + x * y) μ := by
    refine he.congr (.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, centered, x, y]
    ring
  refine hp.integral_eq.trans ?_
  change _ - y * x - x * y + x * y = _ - x * y
  ring

lemma covariance_comm (X Y : Ω → ℝ) (h : CovarianceExists X Y μ := by covariance_exists) :
    covariance X Y μ h = covariance Y X μ h.symm := by
  unfold covariance
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)
    h.integrable_mul.bochnerIntegralExists

lemma covariance_add_left_of_exists (hx : CovarianceExists X Z μ) (hy : CovarianceExists Y Z μ) :
    covariance (X + Y) Z μ (hx.add_left hy) = cov[X, Z; μ] + cov[Y, Z; μ] := by
  unfold covariance
  refine Eq.trans ?_ (integral_add hx.integrable_mul.bochnerIntegralExists
    hy.integrable_mul.bochnerIntegralExists)
  refine integral_congr_ae ?_ (hx.add_left hy).integrable_mul.bochnerIntegralExists
  rw [centered_add hx.integrable_left hy.integrable_left, add_mul]

lemma covariance_add_left [IsFiniteMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hZ : MemLp Z 2 μ) :
    covariance (X + Y) Z μ (.of_memLp (hX.add hY) hZ) = cov[X, Z; μ] + cov[Y, Z; μ] :=
  covariance_add_left_of_exists (.of_memLp hX hZ) (.of_memLp hY hZ)

lemma covariance_add_right [IsFiniteMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hZ : MemLp Z 2 μ) :
    covariance X (Y + Z) μ (.of_memLp hX (hY.add hZ)) = cov[X, Y; μ] + cov[X, Z; μ] := by
  rw [covariance_comm X _ (.of_memLp hX (hY.add hZ)), covariance_add_left hY hZ hX,
    covariance_comm Y X, covariance_comm Z X]

@[simp]
lemma covariance_zero_left (hY : Integrable Y μ) : covariance 0 Y μ (.zero_left hY) = 0 := by
  unfold covariance
  apply integral_eq_zero_of_ae
  exact Eventually.of_forall fun ω ↦ by simp [centered, integral_zero']

@[simp]
lemma covariance_zero_right (hX : Integrable X μ) :
    covariance X 0 μ (CovarianceExists.zero_left hX).symm = 0 :=
  (covariance_comm _ _ (CovarianceExists.zero_left hX).symm).trans (covariance_zero_left hX)

@[simp]
lemma covariance_zero_measure : cov[X, Y; (0 : Measure Ω)] = 0 :=
  integral_zero_measure _

@[simp]
lemma covariance_add_const_left [IsProbabilityMeasure μ] (h : CovarianceExists X Y μ) (c : ℝ) :
    covariance (fun ω ↦ X ω + c) Y μ (h.add_const_left c) = cov[X, Y; μ] := by
  unfold covariance
  refine integral_congr_ae ?_ (h.add_const_left c).integrable_mul.bochnerIntegralExists
  rw [centered_add_const c h.integrable_left]

@[simp]
lemma covariance_add_const_right [IsProbabilityMeasure μ] (h : CovarianceExists X Y μ) (c : ℝ) :
    covariance X (fun ω ↦ Y ω + c) μ (h.symm.add_const_left c).symm = cov[X, Y; μ] :=
  (covariance_comm _ _ (h.symm.add_const_left c).symm).trans
    ((covariance_add_const_left h.symm c).trans (covariance_comm _ _ h.symm))

lemma covariance_const_mul_left (c : ℝ) (h : CovarianceExists X Y μ := by covariance_exists) :
    covariance (fun ω ↦ c * X ω) Y μ (h.const_mul_left c) = c * cov[X, Y; μ] := by
  unfold covariance
  refine Eq.trans ?_ (integral_smul c _ h.integrable_mul.bochnerIntegralExists)
  refine integral_congr_ae ?_ (h.const_mul_left c).integrable_mul.bochnerIntegralExists
  rw [centered_const_mul c h.integrable_left, smul_mul_assoc]
  exact EventuallyEq.rfl

lemma covariance_const_mul_right (c : ℝ) (h : CovarianceExists X Y μ := by covariance_exists) :
    covariance X (fun ω ↦ c * Y ω) μ (h.symm.const_mul_left c).symm = c * cov[X, Y; μ] := by
  rw [covariance_comm X _ (h.symm.const_mul_left c).symm, covariance_const_mul_left c h.symm,
    covariance_comm _ _ h.symm]

lemma covariance_smul_left (c : ℝ) (h : CovarianceExists X Y μ := by covariance_exists) :
    covariance (c • X) Y μ (h.const_mul_left c) = c * cov[X, Y; μ] :=
  covariance_const_mul_left c h

lemma covariance_smul_right (c : ℝ) (h : CovarianceExists X Y μ := by covariance_exists) :
    covariance X (c • Y) μ (h.symm.const_mul_left c).symm = c * cov[X, Y; μ] :=
  covariance_const_mul_right c h

@[simp]
lemma covariance_neg_left (h : CovarianceExists X Y μ := by covariance_exists) :
    covariance (-X) Y μ h.neg_left = -cov[X, Y; μ] := by
  have he := covariance_smul_left (-1) h
  simpa using he

@[simp]
lemma covariance_neg_right (h : CovarianceExists X Y μ := by covariance_exists) :
    covariance X (-Y) μ h.symm.neg_left.symm = -cov[X, Y; μ] := by
  rw [covariance_comm X _ h.symm.neg_left.symm, covariance_neg_left h.symm,
    covariance_comm _ _ h.symm]

lemma covariance_sub_left [IsFiniteMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hZ : MemLp Z 2 μ) :
    covariance (X - Y) Z μ (.of_memLp (hX.sub hY) hZ) = cov[X, Z; μ] - cov[Y, Z; μ] := by
  simpa only [sub_eq_add_neg, covariance_neg_left (CovarianceExists.of_memLp hY hZ)] using
    covariance_add_left hX hY.neg hZ

lemma covariance_sub_right [IsFiniteMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hZ : MemLp Z 2 μ) :
    covariance X (Y - Z) μ (.of_memLp hX (hY.sub hZ)) = cov[X, Y; μ] - cov[X, Z; μ] := by
  simpa only [sub_eq_add_neg, covariance_neg_right (CovarianceExists.of_memLp hX hZ)] using
    covariance_add_right hX hY hZ.neg

theorem CovarianceExists.const_left [IsProbabilityMeasure μ] (c : ℝ) (hY : Integrable Y μ) :
    CovarianceExists (fun _ ↦ c) Y μ := by
  refine ⟨integrable_const c, hY, ?_⟩
  have hc : centered (fun _ ↦ c) μ (integrable_const _) = 0 := by ext; simp [centered]
  rw [hc, zero_mul]
  exact integrable_zero _ _ _

@[simp]
lemma covariance_const_left [IsProbabilityMeasure μ] (c : ℝ) (hY : Integrable Y μ) :
    covariance (fun _ ↦ c) Y μ (.const_left c hY) = 0 := by
  unfold covariance
  apply integral_eq_zero_of_ae
  exact Eventually.of_forall fun ω ↦ by simp [centered]

@[simp]
lemma covariance_const_right [IsProbabilityMeasure μ] (c : ℝ) (hX : Integrable X μ) :
    covariance X (fun _ ↦ c) μ (CovarianceExists.const_left c hX).symm = 0 :=
  (covariance_comm _ _ (CovarianceExists.const_left c hX).symm).trans
    (covariance_const_left c hX)

@[simp]
lemma covariance_const_add_left [IsProbabilityMeasure μ] (h : CovarianceExists X Y μ) (c : ℝ) :
    covariance (fun ω ↦ c + X ω) Y μ (by simpa only [add_comm c] using h.add_const_left c) =
      cov[X, Y; μ] := by
  simpa only [add_comm c] using covariance_add_const_left h c

@[simp]
lemma covariance_const_add_right [IsProbabilityMeasure μ] (h : CovarianceExists X Y μ) (c : ℝ) :
    covariance X (fun ω ↦ c + Y ω) μ
      (by simpa only [add_comm c] using (h.symm.add_const_left c).symm) = cov[X, Y; μ] := by
  simpa only [add_comm c] using covariance_add_const_right h c

lemma covariance_mul_const_left (c : ℝ) (h : CovarianceExists X Y μ := by covariance_exists) :
    covariance (fun ω ↦ X ω * c) Y μ (by simpa only [mul_comm c] using h.const_mul_left c) =
      cov[X, Y; μ] * c := by
  simpa only [mul_comm c] using covariance_const_mul_left c h

lemma covariance_mul_const_right (c : ℝ) (h : CovarianceExists X Y μ := by covariance_exists) :
    covariance X (fun ω ↦ Y ω * c) μ
      (by simpa only [mul_comm c] using (h.symm.const_mul_left c).symm) = cov[X, Y; μ] * c := by
  simpa only [mul_comm c] using covariance_const_mul_right c h

lemma covariance_fun_div_left (c : ℝ) {hc : IsUnit c}
    (h : CovarianceExists X Y μ := by covariance_exists) :
    covariance (fun ω ↦ X ω / c) Y μ (by
      simpa only [div_eq_inv_mul₀] using h.const_mul_left (Checked.inv c hc)) =
      cov[X, Y; μ] / c := by
  simpa only [div_eq_inv_mul₀] using covariance_const_mul_left (Checked.inv c hc) h

lemma covariance_fun_div_right (c : ℝ) {hc : IsUnit c}
    (h : CovarianceExists X Y μ := by covariance_exists) :
    covariance X (fun ω ↦ Y ω / c) μ (by
      simpa only [div_eq_inv_mul₀] using (h.symm.const_mul_left (Checked.inv c hc)).symm) =
      cov[X, Y; μ] / c := by
  simpa only [div_eq_inv_mul₀] using covariance_const_mul_right (Checked.inv c hc) h

@[simp]
lemma covariance_fun_neg_left (h : CovarianceExists X Y μ := by covariance_exists) :
    covariance (fun ω ↦ -X ω) Y μ h.neg_left = -cov[X, Y; μ] :=
  covariance_neg_left h

@[simp]
lemma covariance_fun_neg_right (h : CovarianceExists X Y μ := by covariance_exists) :
    covariance X (fun ω ↦ -Y ω) μ h.symm.neg_left.symm = -cov[X, Y; μ] :=
  covariance_neg_right h

lemma covariance_sub_sub [IsFiniteMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hZ : MemLp Z 2 μ) (hT : MemLp T 2 μ) :
    covariance (X - Y) (Z - T) μ (.of_memLp (hX.sub hY) (hZ.sub hT)) =
      cov[X, Z; μ] - cov[X, T; μ] - cov[Y, Z; μ] + cov[Y, T; μ] := by
  rw [covariance_sub_left hX hY (hZ.sub hT), covariance_sub_right hX hZ hT,
    covariance_sub_right hY hZ hT]
  abel

lemma covariance_fun_sub_left [IsFiniteMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hZ : MemLp Z 2 μ) :
    covariance (fun ω ↦ X ω - Y ω) Z μ (.of_memLp (hX.sub hY) hZ) = cov[X, Z; μ] - cov[Y, Z; μ] :=
  covariance_sub_left hX hY hZ

lemma covariance_fun_sub_right [IsFiniteMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hZ : MemLp Z 2 μ) :
    covariance X (fun ω ↦ Y ω - Z ω) μ (.of_memLp hX (hY.sub hZ)) = cov[X, Y; μ] - cov[X, Z; μ] :=
  covariance_sub_right hX hY hZ

lemma covariance_fun_sub_fun_sub [IsFiniteMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (hZ : MemLp Z 2 μ) (hT : MemLp T 2 μ) :
    covariance (fun ω ↦ X ω - Y ω) (fun ω ↦ Z ω - T ω) μ (.of_memLp (hX.sub hY) (hZ.sub hT)) =
      cov[X, Z; μ] - cov[X, T; μ] - cov[Y, Z; μ] + cov[Y, T; μ] :=
  covariance_sub_sub hX hY hZ hT

section Map

variable {Ω' : Type*} {mΩ' : SigmaAlgebra Ω'} {ν : Measure Ω'} {Z : Ω' → Ω}

lemma centered_comp (hZ : AEMeasurable Z ν) (hX : Integrable X (ν.map Z hZ)) :
    centered (X ∘ Z) ν (hX.comp_aemeasurable hZ) = centered X (ν.map Z hZ) hX ∘ Z := by
  funext ω
  simp only [centered, Function.comp_apply,
    integral_map hZ hX.aestronglyMeasurable (hX.comp_aemeasurable hZ).bochnerIntegralExists]

theorem CovarianceExists.comp (hZ : AEMeasurable Z ν) (h : CovarianceExists X Y (ν.map Z hZ)) :
    CovarianceExists (X ∘ Z) (Y ∘ Z) ν := by
  refine ⟨h.integrable_left.comp_aemeasurable hZ, h.integrable_right.comp_aemeasurable hZ, ?_⟩
  rw [centered_comp hZ h.integrable_left, centered_comp hZ h.integrable_right]
  have h' := h.integrable_mul.comp_aemeasurable hZ
  exact h'

lemma covariance_map (hZ : AEMeasurable Z ν) (h : CovarianceExists X Y (ν.map Z hZ)) :
    covariance X Y (ν.map Z hZ) h = covariance (X ∘ Z) (Y ∘ Z) ν (h.comp hZ) := by
  unfold covariance
  rw [integral_map hZ h.integrable_mul.aestronglyMeasurable
    (h.integrable_mul.comp_aemeasurable hZ).bochnerIntegralExists]
  refine integral_congr_ae ?_ (h.integrable_mul.comp_aemeasurable hZ).bochnerIntegralExists
  rw [centered_comp hZ h.integrable_left, centered_comp hZ h.integrable_right]
  exact EventuallyEq.rfl

lemma covariance_map_equiv (X Y : Ω → ℝ) (Z : Ω' ≃ᵐ Ω)
    (h : CovarianceExists X Y (ν.map Z)) :
    covariance X Y (ν.map Z) h = covariance (X ∘ Z) (Y ∘ Z) ν (h.comp Z.measurable.aemeasurable) :=
  covariance_map Z.measurable.aemeasurable h

lemma covariance_map_fun (hZ : AEMeasurable Z ν) (h : CovarianceExists X Y (ν.map Z hZ)) :
    covariance X Y (ν.map Z hZ) h = covariance (fun ω ↦ X (Z ω)) (fun ω ↦ Y (Z ω)) ν (h.comp hZ) :=
  covariance_map hZ h

end Map

lemma IndepFun.covariance_eq_zero (h : X ⟂ᵢ[μ] Y)
    (hc : CovarianceExists X Y μ := by covariance_exists) : covariance X Y μ hc = 0 := by
  by_cases h0 : X =ᵐ[μ] 0
  · unfold covariance
    apply integral_eq_zero_of_ae
    filter_upwards [h0] with ω hω
    simp [centered, hω, integral_eq_zero_of_ae h0]
  have := hc.integrable_left.isProbabilityMeasure_of_indepFun X Y h0 h
  have hcen {Z : Ω → ℝ} (hZ : Integrable Z μ) :
      HasBochnerIntegral (centered Z μ hZ) 0 μ := by
    have he := (hasBochnerIntegral_integral hZ.bochnerIntegralExists).sub
      (hasBochnerIntegral_const (μ := μ) (integral μ Z hZ.bochnerIntegralExists))
    rw [probReal_univ, one_smul, sub_self] at he
    exact he
  have hi : centered X μ hc.integrable_left ⟂ᵢ[μ] centered Y μ hc.integrable_right :=
    h.comp (φ := fun x ↦ x - integral μ X hc.integrable_left.bochnerIntegralExists)
      (ψ := fun y ↦ y - integral μ Y hc.integrable_right.bochnerIntegralExists)
      (by fun_prop) (by fun_prop)
  have he := hi.hasBochnerIntegral_mul (hcen hc.integrable_left) (hcen hc.integrable_right)
  exact he.integral_eq.trans (zero_mul _)

theorem CovarianceExists.congr (h : CovarianceExists X Y μ) (hx : X =ᵐ[μ] Z)
    (hy : Y =ᵐ[μ] T) : CovarianceExists Z T μ :=
  ⟨h.integrable_left.congr hx, h.integrable_right.congr hy,
    h.integrable_mul.congr ((centered_congr hx h.integrable_left).mul
      (centered_congr hy h.integrable_right))⟩

lemma covariance_congr (hx : X =ᵐ[μ] Z) (hy : Y =ᵐ[μ] T)
    (h : CovarianceExists X Y μ := by covariance_exists) :
    covariance X Y μ h = covariance Z T μ (h.congr hx hy) :=
  integral_congr_ae ((centered_congr hx h.integrable_left).mul
    (centered_congr hy h.integrable_right)) h.integrable_mul.bochnerIntegralExists

@[simp]
lemma covariance_sub_const_left [IsProbabilityMeasure μ] (h : CovarianceExists X Y μ) (c : ℝ) :
    covariance (fun ω ↦ X ω - c) Y μ (by
      simpa only [sub_eq_add_neg] using h.add_const_left (-c)) = cov[X, Y; μ] := by
  simpa only [sub_eq_add_neg] using covariance_add_const_left h (-c)

@[simp]
lemma covariance_sub_const_right [IsProbabilityMeasure μ] (h : CovarianceExists X Y μ) (c : ℝ) :
    covariance X (fun ω ↦ Y ω - c) μ (by
      simpa only [sub_eq_add_neg] using (h.symm.add_const_left (-c)).symm) = cov[X, Y; μ] := by
  simpa only [sub_eq_add_neg] using covariance_add_const_right h (-c)

@[simp]
lemma covariance_const_sub_left [IsProbabilityMeasure μ] (h : CovarianceExists X Y μ) (c : ℝ) :
    covariance (fun ω ↦ c - X ω) Y μ (by
      simpa only [Pi.neg_apply, sub_eq_add_neg, add_comm c] using h.neg_left.add_const_left c) =
      -cov[X, Y; μ] := by
  simpa only [Pi.neg_apply, sub_eq_add_neg] using
    (covariance_const_add_left h.neg_left c).trans (covariance_neg_left h)

@[simp]
lemma covariance_const_sub_right [IsProbabilityMeasure μ] (h : CovarianceExists X Y μ) (c : ℝ) :
    covariance X (fun ω ↦ c - Y ω) μ (by
      simpa only [Pi.neg_apply, sub_eq_add_neg, add_comm c] using
        (h.symm.neg_left.add_const_left c).symm) = -cov[X, Y; μ] := by
  simpa only [Pi.neg_apply, sub_eq_add_neg] using
    (covariance_const_add_right h.symm.neg_left.symm c).trans (covariance_neg_right h)

section Sum

variable {ι : Type*} {X : ι → Ω → ℝ} {s : Finset ι} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem centered_sum (hX : ∀ i ∈ s, Integrable (X i) μ) :
    centered (∑ i ∈ s, X i) μ (integrable_finsetSum' s hX) =
      ∑ i ∈ s.attach, centered (X i) μ (hX _ i.property) := by
  ext ω
  simp only [centered, integral_finsetSum s (fun i hi ↦ (hX i hi).bochnerIntegralExists),
    Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_attach s (fun i ↦ X i ω)]

lemma covariance_sum_left' (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hY : MemLp Y 2 μ) :
    covariance (∑ i ∈ s, X i) Y μ (.of_memLp (memLp_finsetSum' s hX) hY) =
      ∑ i ∈ s.attach, covariance (X i) Y μ (.of_memLp (hX _ i.property) hY) := by
  let h (i : s) := CovarianceExists.of_memLp (hX _ i.property) hY
  have he := HasBochnerIntegral.sum (s := s.attach)
    (u := fun i ↦ centered (X i) μ (h i).integrable_left * centered Y μ (h i).integrable_right)
    (z := fun i ↦ covariance (X i) Y μ (h i))
    (fun i _ ↦ hasBochnerIntegral_integral (h i).integrable_mul.bochnerIntegralExists)
  unfold covariance
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  refine he.congr ?_
  rw [centered_sum (fun i hi ↦ (hX i hi).integrable one_le_two), Finset.sum_mul]

lemma covariance_sum_left [Fintype ι] (hX : ∀ i, MemLp (X i) 2 μ) (hY : MemLp Y 2 μ) :
    covariance (∑ i, X i) Y μ (.of_memLp (memLp_finsetSum' _ (fun _ _ ↦ hX _)) hY) =
      ∑ i, covariance (X i) Y μ (.of_memLp (hX i) hY) :=
  (covariance_sum_left' (s := Finset.univ) (fun _ _ ↦ hX _) hY).trans
    (Finset.sum_attach _ (fun i ↦ covariance (X i) Y μ (.of_memLp (hX i) hY)))

lemma covariance_sum_right' (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hY : MemLp Y 2 μ) :
    covariance Y (∑ i ∈ s, X i) μ (.of_memLp hY (memLp_finsetSum' s hX)) =
      ∑ i ∈ s.attach, covariance Y (X i) μ (.of_memLp hY (hX _ i.property)) := by
  refine (covariance_comm _ _ (.of_memLp hY (memLp_finsetSum' s hX))).trans
    ((covariance_sum_left' hX hY).trans ?_)
  exact Finset.sum_congr rfl fun i _ ↦ covariance_comm _ _ (.of_memLp (hX _ i.property) hY)

lemma covariance_sum_right [Fintype ι] (hX : ∀ i, MemLp (X i) 2 μ) (hY : MemLp Y 2 μ) :
    covariance Y (∑ i, X i) μ (.of_memLp hY (memLp_finsetSum' _ (fun _ _ ↦ hX _))) =
      ∑ i, covariance Y (X i) μ (.of_memLp hY (hX i)) :=
  (covariance_sum_right' (s := Finset.univ) (fun _ _ ↦ hX _) hY).trans
    (Finset.sum_attach _ (fun i ↦ covariance Y (X i) μ (.of_memLp hY (hX i))))

lemma covariance_sum_sum' {ι' : Type*} {Y : ι' → Ω → ℝ} {t : Finset ι'}
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hY : ∀ i ∈ t, MemLp (Y i) 2 μ) :
    covariance (∑ i ∈ s, X i) (∑ j ∈ t, Y j) μ
      (.of_memLp (memLp_finsetSum' s hX) (memLp_finsetSum' t hY)) =
        ∑ i ∈ s.attach, ∑ j ∈ t.attach,
          covariance (X i) (Y j) μ (.of_memLp (hX _ i.property) (hY _ j.property)) := by
  refine (covariance_sum_left' hX (memLp_finsetSum' t hY)).trans ?_
  exact Finset.sum_congr rfl fun i _ ↦ covariance_sum_right' hY (hX _ i.property)

lemma covariance_sum_sum [Fintype ι] {ι' : Type*} [Fintype ι'] {Y : ι' → Ω → ℝ}
    (hX : ∀ i, MemLp (X i) 2 μ) (hY : ∀ i, MemLp (Y i) 2 μ) :
    covariance (∑ i, X i) (∑ j, Y j) μ
      (.of_memLp (memLp_finsetSum' _ (fun _ _ ↦ hX _)) (memLp_finsetSum' _ (fun _ _ ↦ hY _))) =
        ∑ i, ∑ j, covariance (X i) (Y j) μ (.of_memLp (hX i) (hY j)) := by
  refine (covariance_sum_left hX (memLp_finsetSum' _ (fun _ _ ↦ hY _))).trans ?_
  exact Finset.sum_congr rfl fun i _ ↦ covariance_sum_right hY (hX i)

lemma covariance_fun_sum_left' (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hY : MemLp Y 2 μ) :
    covariance (fun ω ↦ ∑ i ∈ s, X i ω) Y μ (.of_memLp (memLp_finsetSum s hX) hY) =
      ∑ i ∈ s.attach, covariance (X i) Y μ (.of_memLp (hX _ i.property) hY) := by
  refine Eq.trans ?_ (covariance_sum_left' hX hY)
  exact covariance_congr (.of_forall fun ω ↦ (Finset.sum_apply ω _ _).symm)
    EventuallyEq.rfl _

lemma covariance_fun_sum_left [Fintype ι] (hX : ∀ i, MemLp (X i) 2 μ) (hY : MemLp Y 2 μ) :
    covariance (fun ω ↦ ∑ i, X i ω) Y μ (.of_memLp (memLp_finsetSum _ (fun _ _ ↦ hX _)) hY) =
      ∑ i, covariance (X i) Y μ (.of_memLp (hX i) hY) := by
  refine Eq.trans ?_ (covariance_sum_left hX hY)
  exact covariance_congr (.of_forall fun ω ↦ (Finset.sum_apply ω _ _).symm)
    EventuallyEq.rfl _

lemma covariance_fun_sum_right' (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hY : MemLp Y 2 μ) :
    covariance Y (fun ω ↦ ∑ i ∈ s, X i ω) μ (.of_memLp hY (memLp_finsetSum s hX)) =
      ∑ i ∈ s.attach, covariance Y (X i) μ (.of_memLp hY (hX _ i.property)) := by
  refine Eq.trans ?_ (covariance_sum_right' hX hY)
  exact covariance_congr EventuallyEq.rfl
    (.of_forall fun ω ↦ (Finset.sum_apply ω _ _).symm) _

lemma covariance_fun_sum_right [Fintype ι] (hX : ∀ i, MemLp (X i) 2 μ) (hY : MemLp Y 2 μ) :
    covariance Y (fun ω ↦ ∑ i, X i ω) μ (.of_memLp hY (memLp_finsetSum _ (fun _ _ ↦ hX _))) =
      ∑ i, covariance Y (X i) μ (.of_memLp hY (hX i)) := by
  refine Eq.trans ?_ (covariance_sum_right hX hY)
  exact covariance_congr EventuallyEq.rfl
    (.of_forall fun ω ↦ (Finset.sum_apply ω _ _).symm) _

lemma covariance_fun_sum_fun_sum' {ι' : Type*} {Y : ι' → Ω → ℝ} {t : Finset ι'}
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ) (hY : ∀ i ∈ t, MemLp (Y i) 2 μ) :
    covariance (fun ω ↦ ∑ i ∈ s, X i ω) (fun ω ↦ ∑ j ∈ t, Y j ω) μ
      (.of_memLp (memLp_finsetSum s hX) (memLp_finsetSum t hY)) =
        ∑ i ∈ s.attach, ∑ j ∈ t.attach,
          covariance (X i) (Y j) μ (.of_memLp (hX _ i.property) (hY _ j.property)) := by
  refine Eq.trans ?_ (covariance_sum_sum' hX hY)
  exact covariance_congr (.of_forall fun ω ↦ (Finset.sum_apply ω _ _).symm)
    (.of_forall fun ω ↦ (Finset.sum_apply ω _ _).symm) _

lemma covariance_fun_sum_fun_sum [Fintype ι] {ι' : Type*} [Fintype ι'] {Y : ι' → Ω → ℝ}
    (hX : ∀ i, MemLp (X i) 2 μ) (hY : ∀ i, MemLp (Y i) 2 μ) :
    covariance (fun ω ↦ ∑ i, X i ω) (fun ω ↦ ∑ j, Y j ω) μ
      (.of_memLp (memLp_finsetSum _ (fun _ _ ↦ hX _)) (memLp_finsetSum _ (fun _ _ ↦ hY _))) =
        ∑ i, ∑ j, covariance (X i) (Y j) μ (.of_memLp (hX i) (hY j)) := by
  refine Eq.trans ?_ (covariance_sum_sum hX hY)
  exact covariance_congr (.of_forall fun ω ↦ (Finset.sum_apply ω _ _).symm)
    (.of_forall fun ω ↦ (Finset.sum_apply ω _ _).symm) _

end Sum

lemma covariance_fst_snd_prod {Ω' : Type*} {mΩ' : SigmaAlgebra Ω'} {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {Y : Ω' → ℝ}
    (hf : MemLp X 2 μ) (hg : MemLp Y 2 ν) :
    covariance (fun p ↦ X p.1) (fun p ↦ Y p.2) (μ.prod ν)
      (.of_memLp (by simpa only [Measure.prod_eq_productBySections μ ν] using hf.comp_fst ν)
        (by simpa only [Measure.prod_eq_productBySections μ ν] using hg.comp_snd μ)) = 0 :=
  (indepFun_prod₀ hf.aemeasurable hg.aemeasurable).covariance_eq_zero _

end ProbabilityTheory
