/-
Copyright (c) 2023 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Exponentially tilted measures

The exponential tilting of a measure `μ` on `α` by a function `f : α → ℝ` is the measure with
density `x ↦ exp (f x) / ∫ y, exp (f y) ∂μ` with respect to `μ`. This is sometimes also called
the Esscher transform.

The definition is mostly used for `f` linear, in which case the exponentially tilted measure belongs
to the natural exponential family of the base measure. Exponentially tilted measures for general `f`
can be used for example to establish variational expressions for the Kullback-Leibler divergence.

## Main definitions

* `Measure.tilted μ f`: exponential tilting of `μ` by `f` when the exponential has a finite,
  positive integral, with density `x ↦ exp (f x) / ∫ y, exp (f y) ∂μ`.

-/

@[expose] public section

open Real

open scoped ENNReal NNReal

namespace MeasureTheory

variable {α : Type*} {mα : SigmaAlgebra α} {μ : Measure α} {f : α → ℝ}

/-- The exponential has a finite, nonzero normalizer. -/
structure ExponentialTiltExists (f : α → ℝ) (μ : Measure α) : Prop where
  integrable : Integrable (fun x ↦ exp (f x)) μ
  isUnit : IsUnit (integral μ (fun x ↦ exp (f x)) integrable.bochnerIntegralExists)

namespace ExponentialTiltExists

theorem pos (h : ExponentialTiltExists f μ) :
    0 < integral μ (fun x ↦ exp (f x)) h.integrable.bochnerIntegralExists :=
  lt_of_le_of_ne (integral_nonneg (fun _ ↦ (exp_pos _).le)
    h.integrable.bochnerIntegralExists) h.isUnit.ne_zero.symm

theorem ne_zero (h : ExponentialTiltExists f μ) : μ ≠ 0 := by
  rintro rfl
  exact h.isUnit.ne_zero (integral_zero_measure _)

theorem of_integrable (hμ : μ ≠ 0) (hf : Integrable (fun x ↦ exp (f x)) μ) :
    ExponentialTiltExists f μ := by
  have : NeZero μ := ⟨hμ⟩
  exact ⟨hf, (integral_exp_pos hf).ne'.isUnit⟩

theorem const (μ : Measure α) [IsFiniteMeasure μ] [NeZero μ] (c : ℝ) :
    ExponentialTiltExists (fun _ ↦ c) μ := of_integrable (NeZero.ne _) (integrable_const _)

end ExponentialTiltExists

theorem exponentialTiltExists_iff :
    ExponentialTiltExists f μ ↔ μ ≠ 0 ∧ Integrable (fun x ↦ exp (f x)) μ :=
  ⟨fun h ↦ ⟨h.ne_zero, h.integrable⟩, fun h ↦ .of_integrable h.1 h.2⟩

/-- Exponential tilting by a function with a finite, positive normalizer. -/
noncomputable def Measure.tilted (μ : Measure α) (f : α → ℝ)
    (h : ExponentialTiltExists f μ := by assumption) : Measure α :=
  μ.withDensity fun x ↦ ENNReal.ofReal (Checked.div (exp (f x))
    (integral μ (fun y ↦ exp (f y)) h.integrable.bochnerIntegralExists) h.isUnit)

/-- An exponential tilt only depends on the a.e. class of the exponent. -/
lemma tilted_congr {g : α → ℝ} (hfg : f =ᵐ[μ] g)
    {hf : ExponentialTiltExists f μ} {hg : ExponentialTiltExists g μ} :
    μ.tilted f hf = μ.tilted g hg := by
  have he := integral_congr_ae (hfg.fun_comp exp) hf.integrable.bochnerIntegralExists
  simp only [Function.comp_def] at he
  apply withDensity_congr_ae
  filter_upwards [hfg] with x hx
  apply congrArg ENNReal.ofReal
  apply eq_div_iff_mul_eq.mpr
  rw [← he, div_mul_cancel₀, hx]

@[simp]
lemma tilted_const' (μ : Measure α) (c : ℝ) {h : ExponentialTiltExists (fun _ ↦ c) μ} :
    μ.tilted (fun _ ↦ c) h = (μ Set.univ)⁻¹ • μ := by
  have : IsFiniteMeasure μ := (integrable_const_iff_isFiniteMeasure (exp_pos c).ne').mp h.integrable
  have hu := h.isUnit
  have hm : μ.real Set.univ ≠ 0 := by
    intro hz
    apply hu.ne_zero
    simp [integral_const, hz]
  have hμ : μ Set.univ ≠ 0 := fun hz ↦ hm (by simp [Measure.real, hz])
  have hExp : exp c ≠ 0 := (exp_pos c).ne'
  have hdiv : exp c / (∫ _x, exp c ∂μ) = (μ.real Set.univ)⁻¹ := by
    symm
    apply inv_eq_of_mul_eq_one_right₀
    simp only [integral_const, smul_eq_mul]
    field_simp
  rw [Measure.tilted, withDensity_const, hdiv]
  change ENNReal.ofReal (((μ Set.univ).toReal)⁻¹) • μ = (μ Set.univ)⁻¹ • μ
  rw [← ENNReal.toReal_inv (ha := hm.isUnit), ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hμ)]

lemma tilted_const (μ : Measure α) [IsProbabilityMeasure μ] (c : ℝ) :
    μ.tilted (fun _ ↦ c) (.const μ c) = μ := by simp

@[simp]
lemma tilted_zero' (μ : Measure α) {h : ExponentialTiltExists (0 : α → ℝ) μ} :
    μ.tilted 0 h = (μ Set.univ)⁻¹ • μ := tilted_const' μ 0

lemma tilted_zero (μ : Measure α) [IsProbabilityMeasure μ] :
    μ.tilted 0 (.const μ 0) = μ := tilted_const μ 0

/-- The positive density of the exponential tilt. -/
noncomputable def tiltedDensity (h : ExponentialTiltExists f μ) (x : α) : ℝ :=
  Checked.div (exp (f x)) (integral μ _ h.integrable.bochnerIntegralExists) h.isUnit

theorem tiltedDensity_pos (h : ExponentialTiltExists f μ) (x : α) : 0 < tiltedDensity h x :=
  div_pos (exp_pos _) h.pos

theorem integrable_tiltedDensity (h : ExponentialTiltExists f μ) :
    Integrable (tiltedDensity h) μ :=
  h.integrable.div_const _ (hc := h.isUnit)

lemma tilted_eq_withDensity_nnreal (μ : Measure α) (f : α → ℝ)
    {h : ExponentialTiltExists f μ} :
    μ.tilted f h = μ.withDensity (fun x ↦ ((↑) : ℝ≥0 → ℝ≥0∞)
      ⟨tiltedDensity h x, (tiltedDensity_pos h x).le⟩) := by
  apply withDensity_congr_ae
  exact ae_of_all _ fun x ↦ ENNReal.ofReal_eq_coe_nnreal (tiltedDensity_pos h x).le

lemma tilted_apply' (μ : Measure α) (f : α → ℝ) {s : Set α} (hs : MeasurableSet s)
    {h : ExponentialTiltExists f μ} :
    μ.tilted f h s = ∫⁻ a in s, ENNReal.ofReal (tiltedDensity h a) ∂μ :=
  withDensity_apply _ hs

lemma tilted_apply (μ : Measure α) [SFinite μ] (f : α → ℝ) (s : Set α)
    {h : ExponentialTiltExists f μ} :
    μ.tilted f h s = ∫⁻ a in s, ENNReal.ofReal (tiltedDensity h a) ∂μ :=
  withDensity_apply' _ s

lemma tilted_apply_eq_ofReal_integral' {s : Set α} (f : α → ℝ) (hs : MeasurableSet s)
    {h : ExponentialTiltExists f μ} :
    μ.tilted f h s = ENNReal.ofReal (integral (μ.restrict s) (tiltedDensity h)
      (integrable_tiltedDensity h).integrableOn.bochnerIntegralExists) := by
  rw [tilted_apply' _ _ hs]
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_tiltedDensity h).integrableOn
    (ae_of_all _ fun x ↦ (tiltedDensity_pos h x).le)).symm

lemma tilted_apply_eq_ofReal_integral [SFinite μ] (f : α → ℝ) (s : Set α)
    {h : ExponentialTiltExists f μ} :
    μ.tilted f h s = ENNReal.ofReal (integral (μ.restrict s) (tiltedDensity h)
      (integrable_tiltedDensity h).integrableOn.bochnerIntegralExists) := by
  rw [tilted_apply _ _ s]
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_tiltedDensity h).integrableOn
    (ae_of_all _ fun x ↦ (tiltedDensity_pos h x).le)).symm

instance isProbabilityMeasure_tilted {h : ExponentialTiltExists f μ} :
    IsProbabilityMeasure (μ.tilted f h) where
  measure_univ := by
    have he := integral_div _ (fun x ↦ exp (f x)) (hr := h.isUnit)
      h.integrable.bochnerIntegralExists
    rw [div_self] at he
    rw [tilted_apply' _ _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_tiltedDensity h)
        (ae_of_all _ fun x ↦ (tiltedDensity_pos h x).le), ← ENNReal.ofReal_one]
    exact congrArg ENNReal.ofReal he

section lintegral

lemma setLIntegral_tilted' (f : α → ℝ) (g : α → ℝ≥0∞) {s : Set α} (hs : MeasurableSet s)
    {h : ExponentialTiltExists f μ} :
    ∫⁻ x in s, g x ∂(μ.tilted f h)
      = ∫⁻ x in s, ENNReal.ofReal (tiltedDensity h x) * g x ∂μ := by
  change ∫⁻ x in s, g x ∂(μ.withDensity fun x ↦ ENNReal.ofReal (tiltedDensity h x)) = _
  rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀]
  · simp only [Pi.mul_apply]
  · exact ((integrable_tiltedDensity h).aemeasurable).ennreal_ofReal.restrict
  · exact hs
  · exact ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top

lemma setLIntegral_tilted [SFinite μ] (f : α → ℝ) (g : α → ℝ≥0∞) (s : Set α)
    {h : ExponentialTiltExists f μ} :
    ∫⁻ x in s, g x ∂(μ.tilted f h)
      = ∫⁻ x in s, ENNReal.ofReal (tiltedDensity h x) * g x ∂μ := by
  change ∫⁻ x in s, g x ∂(μ.withDensity fun x ↦ ENNReal.ofReal (tiltedDensity h x)) = _
  rw [setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀']
  · simp only [Pi.mul_apply]
  · exact ((integrable_tiltedDensity h).aemeasurable).ennreal_ofReal.restrict
  · exact ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top

lemma lintegral_tilted (f : α → ℝ) (g : α → ℝ≥0∞) {h : ExponentialTiltExists f μ} :
    ∫⁻ x, g x ∂(μ.tilted f h)
      = ∫⁻ x, ENNReal.ofReal (tiltedDensity h x) * g x ∂μ := by
  rw [← setLIntegral_univ, setLIntegral_tilted' f g MeasurableSet.univ, setLIntegral_univ]

end lintegral

section integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasBochnerIntegral_tilted_iff {g : α → E} {v : E} (h : ExponentialTiltExists f μ) :
    HasBochnerIntegral g v (μ.tilted f h) ↔
      HasBochnerIntegral (fun x ↦ tiltedDensity h x • g x) v μ := by
  rw [tilted_eq_withDensity_nnreal]
  exact hasBochnerIntegral_withDensity_iff
    (f := fun x ↦ ⟨tiltedDensity h x, (tiltedDensity_pos h x).le⟩) (by
    apply aemeasurable_coe_nnreal_real_iff.mp
    exact (integrable_tiltedDensity h).aemeasurable)

theorem hasBochnerIntegral_restrict_tilted_iff {g : α → E} {v : E} (h : ExponentialTiltExists f μ)
    {s : Set α} (hs : MeasurableSet s ∨ SFinite μ) :
    HasBochnerIntegral g v ((μ.tilted f h).restrict s) ↔
      HasBochnerIntegral (fun x ↦ tiltedDensity h x • g x) v (μ.restrict s) := by
  have he (w : α → ℝ≥0∞) :
      (μ.withDensity w).restrict s = (μ.restrict s).withDensity w := by
    rcases hs with hs | hs
    · exact restrict_withDensity hs w
    · exact restrict_withDensity' s w
  rw [tilted_eq_withDensity_nnreal, he]
  exact hasBochnerIntegral_withDensity_iff
    (f := fun x ↦ ⟨tiltedDensity h x, (tiltedDensity_pos h x).le⟩) (by
    apply aemeasurable_coe_nnreal_real_iff.mp
    exact (integrable_tiltedDensity h).aemeasurable.restrict)

lemma setIntegral_tilted' (f : α → ℝ) (g : α → E) {s : Set α} (hs : MeasurableSet s)
    {h : ExponentialTiltExists f μ}
    (hg : BochnerIntegralExists g ((μ.tilted f h).restrict s) := by bochner_integral_exists) :
    (∫ x in s, g x ∂(μ.tilted f h)) = integral (μ.restrict s) (fun x ↦ tiltedDensity h x • g x)
      ((hasBochnerIntegral_restrict_tilted_iff h (.inl hs)).mp
        (hasBochnerIntegral_integral hg)).bochnerIntegralExists :=
  ((hasBochnerIntegral_restrict_tilted_iff h (.inl hs)).mp
    (hasBochnerIntegral_integral hg)).integral_eq.symm

lemma setIntegral_tilted [SFinite μ] (f : α → ℝ) (g : α → E) (s : Set α)
    {h : ExponentialTiltExists f μ}
    (hg : BochnerIntegralExists g ((μ.tilted f h).restrict s) := by bochner_integral_exists) :
    (∫ x in s, g x ∂(μ.tilted f h)) = integral (μ.restrict s) (fun x ↦ tiltedDensity h x • g x)
      ((hasBochnerIntegral_restrict_tilted_iff h (.inr inferInstance)).mp
        (hasBochnerIntegral_integral hg)).bochnerIntegralExists :=
  ((hasBochnerIntegral_restrict_tilted_iff h (.inr inferInstance)).mp
    (hasBochnerIntegral_integral hg)).integral_eq.symm

lemma integral_tilted (f : α → ℝ) (g : α → E) {h : ExponentialTiltExists f μ}
    (hg : BochnerIntegralExists g (μ.tilted f h) := by bochner_integral_exists) :
    (∫ x, g x ∂(μ.tilted f h)) = integral μ (fun x ↦ tiltedDensity h x • g x)
      ((hasBochnerIntegral_tilted_iff h).mp
        (hasBochnerIntegral_integral hg)).bochnerIntegralExists :=
  ((hasBochnerIntegral_tilted_iff h).mp (hasBochnerIntegral_integral hg)).integral_eq.symm

lemma integrable_tilted_iff (g : α → E) {h : ExponentialTiltExists f μ} :
    Integrable g (μ.tilted f h) ↔ Integrable (fun x ↦ exp (f x) • g x) μ := by
  change Integrable g (μ.withDensity fun x ↦ ENNReal.ofReal (tiltedDensity h x)) ↔ _
  rw [integrable_withDensity_iff_integrable_smul₀'
    (integrable_tiltedDensity h).aemeasurable.ennreal_ofReal (by simp)]
  simp_rw [ENNReal.toReal_ofReal (tiltedDensity_pos h _).le, tiltedDensity, div_eq_inv_mul₀,
    mul_smul]
  exact integrable_fun_smul_iff (inv_ne_zero (ha := h.isUnit)) (fun x ↦ exp (f x) • g x)

/-- A specified integral of the unnormalized weighted function descends to the tilted
measure when its value is the desired vector scaled by the normalizer. -/
theorem HasBochnerIntegral.tilted {g : α → E} {v : E} (h : ExponentialTiltExists f μ)
    (hg : HasBochnerIntegral (fun x ↦ exp (f x) • g x)
      (integral μ _ h.integrable.bochnerIntegralExists • v) μ) :
    HasBochnerIntegral g v (μ.tilted f h) := by
  rw [hasBochnerIntegral_tilted_iff]
  have he := hg.smul (Checked.inv _ h.isUnit)
  rw [← mul_smul, inv_mul_cancel₀, one_smul] at he
  refine he.congr (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.smul_apply, tiltedDensity, div_eq_inv_mul₀, mul_smul]

end integral

lemma exponentialTiltExists_tilted_iff (g : α → ℝ) {h : ExponentialTiltExists f μ} :
    ExponentialTiltExists g (μ.tilted f h) ↔ ExponentialTiltExists (f + g) μ := by
  rw [exponentialTiltExists_iff, exponentialTiltExists_iff, and_iff_right h.ne_zero,
    and_iff_right (IsProbabilityMeasure.ne_zero _), integrable_tilted_iff]
  simp only [Pi.add_apply, exp_add, smul_eq_mul]

lemma integral_exp_tilted (f g : α → ℝ) {h : ExponentialTiltExists f μ}
    (hfg : Integrable (fun x ↦ exp ((f + g) x)) μ) :
    integral (μ.tilted f h) (fun x ↦ exp (g x)) (by
      apply Integrable.bochnerIntegralExists
      rw [integrable_tilted_iff]
      simpa only [Pi.add_apply, exp_add, smul_eq_mul] using hfg) =
        Checked.div (integral μ _ hfg.bochnerIntegralExists)
          (integral μ _ h.integrable.bochnerIntegralExists) h.isUnit := by
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  rw [hasBochnerIntegral_tilted_iff, div_eq_inv_mul₀]
  refine ((hasBochnerIntegral_integral hfg.bochnerIntegralExists).smul
    (Checked.inv _ h.isUnit)).congr (.of_forall fun x ↦ ?_)
  simp only [tiltedDensity, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul₀, Pi.add_apply,
    exp_add, mul_assoc]

lemma tilted_tilted (g : α → ℝ) {hf : ExponentialTiltExists f μ}
    {hfg : ExponentialTiltExists (f + g) μ} :
    (μ.tilted f hf).tilted g ((exponentialTiltExists_tilted_iff g).mpr hfg) =
      μ.tilted (f + g) hfg := by
  have hg := (exponentialTiltExists_tilted_iff (h := hf) g).mpr hfg
  have hnorm := (eq_div_iff_mul_eq.mp
    (integral_exp_tilted f g (h := hf) hfg.integrable)).symm
  ext1 s hs
  rw [tilted_apply' _ _ hs, tilted_apply' _ _ hs, setLIntegral_tilted' f _ hs]
  congr with x
  rw [← ENNReal.ofReal_mul (tiltedDensity_pos hf x).le]
  apply congrArg ENNReal.ofReal
  unfold tiltedDensity
  apply eq_div_iff_mul_eq.mpr
  rw [hnorm, Pi.add_apply, exp_add]
  field_simp

lemma tilted_comm {g : α → ℝ} {hf : ExponentialTiltExists f μ}
    {hg : ExponentialTiltExists g μ} {hfg : ExponentialTiltExists (f + g) μ} :
    (μ.tilted f hf).tilted g ((exponentialTiltExists_tilted_iff g).mpr hfg) =
      (μ.tilted g hg).tilted f ((exponentialTiltExists_tilted_iff f).mpr (by
        simpa only [add_comm g f] using hfg)) := by
  have hgf : ExponentialTiltExists (g + f) μ := by simpa only [add_comm g f] using hfg
  rw [tilted_tilted g (hfg := hfg), tilted_tilted f (hfg := hgf)]
  exact tilted_congr (ae_of_all _ fun x ↦ congrFun (add_comm f g) x)

lemma tilted_neg_same' {hf : ExponentialTiltExists f μ}
    {hzero : ExponentialTiltExists (0 : α → ℝ) μ} :
    (μ.tilted f hf).tilted (-f) ((exponentialTiltExists_tilted_iff (-f)).mpr (by
      simpa only [add_neg_cancel] using hzero)) = (μ Set.univ)⁻¹ • μ := by
  have hsum : ExponentialTiltExists (f + -f) μ := by simpa only [add_neg_cancel] using hzero
  rw [tilted_tilted (-f) (hfg := hsum)]
  refine (tilted_congr (g := 0) (hg := hzero) (ae_of_all _ ?_)).trans (tilted_zero' μ)
  exact fun x ↦ congrFun (add_neg_cancel f) x

@[simp]
lemma tilted_tilted_neg {hf : ExponentialTiltExists f μ}
    {hneg : ExponentialTiltExists (-f) (μ.tilted f hf)} :
    (μ.tilted f hf).tilted (-f) hneg = (μ Set.univ)⁻¹ • μ := by
  have hsum := (exponentialTiltExists_tilted_iff (-f)).mp hneg
  have hzero : ExponentialTiltExists (0 : α → ℝ) μ := by
    simpa only [add_neg_cancel] using hsum
  exact tilted_neg_same' (hzero := hzero)

lemma tilted_neg_same [IsProbabilityMeasure μ] {hf : ExponentialTiltExists f μ} :
    (μ.tilted f hf).tilted (-f) ((exponentialTiltExists_tilted_iff (-f)).mpr (by
      simpa only [add_neg_cancel] using
        (show ExponentialTiltExists (0 : α → ℝ) μ from .const μ 0))) = μ := by
  simpa only [measure_univ, ENNReal.inv_one, one_smul] using
    (tilted_neg_same' (f := f) (hf := hf) (hzero := .const μ 0))

lemma tilted_absolutelyContinuous (μ : Measure α) (f : α → ℝ)
    {h : ExponentialTiltExists f μ} : μ.tilted f h ≪ μ :=
  withDensity_absolutelyContinuous _ _

lemma absolutelyContinuous_tilted {h : ExponentialTiltExists f μ} : μ ≪ μ.tilted f h :=
  withDensity_absolutelyContinuous' (integrable_tiltedDensity h).aemeasurable.ennreal_ofReal
    (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (tiltedDensity_pos h x)).ne')

variable {ν : Measure α} {d d' : α → ℝ≥0∞}

lemma rnDeriv_tilted_right [Semifinite ν] {h : ExponentialTiltExists f ν}
    (hd : μ.IsRNDeriv ν d) (hd' : μ.IsRNDeriv (ν.tilted f h) d') :
    d' =ᵐ[ν] fun x ↦ ENNReal.ofReal
      (exp (-f x) * integral ν _ h.integrable.bochnerIntegralExists) * d x := by
  refine (hd.ae_eq_withDensity_right (w := fun x ↦ ENNReal.ofReal (tiltedDensity h x)) hd'
    (integrable_tiltedDensity h).aemeasurable.ennreal_ofReal ?_ ?_).trans ?_
  · exact ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (tiltedDensity_pos h x)).ne'
  · exact ae_of_all _ (by simp)
  · filter_upwards with x
    simp only [Pi.mul_apply, Pi.inv_apply]
    congr 1
    rw [← ENNReal.ofReal_inv_of_pos (tiltedDensity_pos h x), exp_neg]
    congr 1
    apply inv_eq_of_mul_eq_one_right₀
    unfold tiltedDensity
    field_simp

lemma toReal_rnDeriv_tilted_right [Semifinite ν] {h : ExponentialTiltExists f ν}
    (hd : μ.IsRNDeriv ν d) (hd' : μ.IsRNDeriv (ν.tilted f h) d') :
    (fun x ↦ (d' x).toReal) =ᵐ[ν] fun x ↦ exp (-f x) *
      integral ν _ h.integrable.bochnerIntegralExists * (d x).toReal := by
  filter_upwards [rnDeriv_tilted_right hd hd'] with x hx
  rw [hx, ENNReal.toReal_mul, ENNReal.toReal_ofReal]
  exact mul_nonneg (exp_pos _).le h.pos.le

lemma rnDeriv_tilted_left [Semifinite ν] (hfν : AEMeasurable f ν)
    {h : ExponentialTiltExists f μ} (hd : μ.IsRNDeriv ν d)
    (hd' : (μ.tilted f h).IsRNDeriv ν d') :
    d' =ᵐ[ν] fun x ↦ ENNReal.ofReal (tiltedDensity h x) * d x := by
  refine hd.ae_eq_withDensity_left (w := fun x ↦ ENNReal.ofReal (tiltedDensity h x)) hd' ?_
  apply AEMeasurable.ennreal_ofReal
  change AEMeasurable (fun x ↦ tiltedDensity h x) ν
  simpa only [tiltedDensity, div_eq_mul_inv₀, Function.comp_apply] using
    (measurable_exp.comp_aemeasurable hfν).mul_const (Checked.inv _ h.isUnit)

lemma toReal_rnDeriv_tilted_left [Semifinite ν] (hfν : AEMeasurable f ν)
    {h : ExponentialTiltExists f μ} (hd : μ.IsRNDeriv ν d)
    (hd' : (μ.tilted f h).IsRNDeriv ν d') :
    (fun x ↦ (d' x).toReal) =ᵐ[ν] fun x ↦ tiltedDensity h x * (d x).toReal := by
  filter_upwards [rnDeriv_tilted_left hfν hd hd'] with x hx
  rw [hx, ENNReal.toReal_mul, ENNReal.toReal_ofReal (tiltedDensity_pos h x).le]

lemma rnDeriv_tilted_left_self [Semifinite μ] (hf : AEMeasurable f μ)
    {h : ExponentialTiltExists f μ} (hd : (μ.tilted f h).IsRNDeriv μ d) :
    d =ᵐ[μ] fun x ↦ ENNReal.ofReal (tiltedDensity h x) := by
  simpa using rnDeriv_tilted_left hf (Measure.IsRNDeriv.self μ) hd

lemma log_rnDeriv_tilted_left_self [Semifinite μ] {h : ExponentialTiltExists f μ}
    (hd : (μ.tilted f h).IsRNDeriv μ d) :
    (fun x ↦ log (d x).toReal) =ᵐ[μ] fun x ↦
      f x - log (integral μ _ h.integrable.bochnerIntegralExists) := by
  have hf := aemeasurable_of_aemeasurable_exp h.integrable.aemeasurable
  filter_upwards [rnDeriv_tilted_left_self hf hd] with x hx
  rw [hx, ENNReal.toReal_ofReal (tiltedDensity_pos h x).le, tiltedDensity,
    log_div (exp_pos _).ne', log_exp]

end MeasureTheory
