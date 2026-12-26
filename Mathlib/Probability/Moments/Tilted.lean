/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Results relating `Measure.tilted` to `mgf` and `cgf`

For a random variable `X : Ω → ℝ` and a measure `μ`, the tilt `μ.tilted (t * X ·) h` uses
the moment-generating function (`mgf`) of `X` as its normalizer. The proof `h` certifies
that this normalizer is a unit. A nonzero measure and an interior parameter of the
exponential integrability set give such a proof.

## Main statements

* `integral_tilted_mul_self`: the integral of `X` against the tilted measure `μ.tilted (t * X ·) h`
  is the first derivative of the cumulant-generating function of `X` at `t`.
  The derivative depends only on the CGF in a neighborhood of the parameter.
* `variance_tilted_mul`: the variance of `X` under the tilted measure `μ.tilted (t * X ·) h`
  is the second derivative of the cumulant-generating function of `X` at `t`.

-/

public section


open MeasureTheory Real Set

open scoped NNReal ENNReal ProbabilityTheory

variable {Ω : Type*} {mΩ : SigmaAlgebra Ω} {μ : Measure Ω} {X : Ω → ℝ} {t : ℝ}

namespace ProbabilityTheory

variable {ht : Integrable (fun ω ↦ exp (t * X ω)) μ}

/-- The MGF is the normalizer of the exponential tilt. -/
lemma exponentialTiltExists_of_mgf (h : IsUnit (mgf X μ t ht)) :
    ExponentialTiltExists (t * X ·) μ :=
  ⟨ht, h⟩

lemma mgf_pos_of_isUnit (h : IsUnit (mgf X μ t ht)) : 0 < mgf X μ t ht :=
  lt_of_le_of_ne (mgf_nonneg ht) h.ne_zero.symm

variable {h : IsUnit (mgf X μ t ht)}

lemma tiltedDensity_eq_mgf :
    tiltedDensity (exponentialTiltExists_of_mgf h) = fun x ↦ exp (t * X x) / mgf X μ t ht :=
  rfl

lemma tiltedDensity_eq_cgf :
    tiltedDensity (exponentialTiltExists_of_mgf h) =
      fun x ↦ exp (t * X x - cgf X μ t ht (mgf_pos_of_isUnit h)) := by
  funext x
  rw [exp_sub, eq_div_iff, exp_cgf, tiltedDensity_eq_mgf (h := h)]
  exact div_mul_cancel₀ _

section Apply

/-! ### Apply lemmas for `tilted` expressed with `mgf` or `cgf`. -/

lemma tilted_mul_apply_mgf' {s : Set Ω} (hs : MeasurableSet s) :
    μ.tilted (t * X ·) (exponentialTiltExists_of_mgf h) s =
      ∫⁻ a in s, ENNReal.ofReal (exp (t * X a) / mgf X μ t ht) ∂μ := by
  exact tilted_apply' μ (t * X ·) hs (h := exponentialTiltExists_of_mgf h)

lemma tilted_mul_apply_mgf [SFinite μ] (s : Set Ω) :
    μ.tilted (t * X ·) (exponentialTiltExists_of_mgf h) s =
      ∫⁻ a in s, ENNReal.ofReal (exp (t * X a) / mgf X μ t ht) ∂μ := by
  exact tilted_apply μ (t * X ·) s (h := exponentialTiltExists_of_mgf h)

lemma tilted_mul_apply_cgf' {s : Set Ω} (hs : MeasurableSet s) :
    μ.tilted (t * X ·) (exponentialTiltExists_of_mgf h) s =
      ∫⁻ a in s, ENNReal.ofReal (exp (t * X a - cgf X μ t ht (mgf_pos_of_isUnit h))) ∂μ := by
  simp_rw [tilted_mul_apply_mgf' (h := h) hs, exp_sub, exp_cgf]

lemma tilted_mul_apply_cgf [SFinite μ] (s : Set Ω) :
    μ.tilted (t * X ·) (exponentialTiltExists_of_mgf h) s =
      ∫⁻ a in s, ENNReal.ofReal (exp (t * X a - cgf X μ t ht (mgf_pos_of_isUnit h))) ∂μ := by
  simp_rw [tilted_mul_apply_mgf (h := h) s, exp_sub, exp_cgf]

lemma tilted_mul_apply_eq_ofReal_integral_mgf' {s : Set Ω} (hs : MeasurableSet s) :
    μ.tilted (t * X ·) (exponentialTiltExists_of_mgf h) s =
      ENNReal.ofReal (integral (μ.restrict s) (fun a ↦ exp (t * X a) / mgf X μ t ht)
        (by
          simpa only [tiltedDensity_eq_mgf (h := h)] using
            ((integrable_tiltedDensity (exponentialTiltExists_of_mgf h)).integrableOn
              (s := s)).bochnerIntegralExists)) := by
  simpa only [tiltedDensity_eq_mgf (h := h)] using
    tilted_apply_eq_ofReal_integral' (t * X ·) hs (h := exponentialTiltExists_of_mgf h)

lemma tilted_mul_apply_eq_ofReal_integral_mgf [SFinite μ] (s : Set Ω) :
    μ.tilted (t * X ·) (exponentialTiltExists_of_mgf h) s =
      ENNReal.ofReal (integral (μ.restrict s) (fun a ↦ exp (t * X a) / mgf X μ t ht)
        (by
          simpa only [tiltedDensity_eq_mgf (h := h)] using
            ((integrable_tiltedDensity (exponentialTiltExists_of_mgf h)).integrableOn
              (s := s)).bochnerIntegralExists)) := by
  simpa only [tiltedDensity_eq_mgf (h := h)] using
    tilted_apply_eq_ofReal_integral (t * X ·) s (h := exponentialTiltExists_of_mgf h)

lemma tilted_mul_apply_eq_ofReal_integral_cgf' {s : Set Ω} (hs : MeasurableSet s) :
    μ.tilted (t * X ·) (exponentialTiltExists_of_mgf h) s =
      ENNReal.ofReal (integral (μ.restrict s)
        (fun a ↦ exp (t * X a - cgf X μ t ht (mgf_pos_of_isUnit h)))
        (by
          simpa only [tiltedDensity_eq_cgf (h := h)] using
            ((integrable_tiltedDensity (exponentialTiltExists_of_mgf h)).integrableOn
              (s := s)).bochnerIntegralExists)) := by
  simpa only [tiltedDensity_eq_cgf (h := h)] using
    tilted_apply_eq_ofReal_integral' (t * X ·) hs (h := exponentialTiltExists_of_mgf h)

lemma tilted_mul_apply_eq_ofReal_integral_cgf [SFinite μ] (s : Set Ω) :
    μ.tilted (t * X ·) (exponentialTiltExists_of_mgf h) s =
      ENNReal.ofReal (integral (μ.restrict s)
        (fun a ↦ exp (t * X a - cgf X μ t ht (mgf_pos_of_isUnit h)))
        (by
          simpa only [tiltedDensity_eq_cgf (h := h)] using
            ((integrable_tiltedDensity (exponentialTiltExists_of_mgf h)).integrableOn
              (s := s)).bochnerIntegralExists)) := by
  simpa only [tiltedDensity_eq_cgf (h := h)] using
    tilted_apply_eq_ofReal_integral (t * X ·) s (h := exponentialTiltExists_of_mgf h)

end Apply

section Integral

/-! ### Integral of `tilted` expressed with `mgf` or `cgf`. -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma setIntegral_tilted_mul_eq_mgf' (g : Ω → E) {s : Set Ω} (hs : MeasurableSet s)
    (hg : BochnerIntegralExists g
      ((μ.tilted (t * X ·) (exponentialTiltExists_of_mgf h)).restrict s) := by
        bochner_integral_exists) :
    (∫ x in s, g x ∂(μ.tilted (t * X ·) (exponentialTiltExists_of_mgf h))) =
      integral (μ.restrict s) (fun x ↦ (exp (t * X x) / mgf X μ t ht) • g x)
        (by
          have hw := (hasBochnerIntegral_restrict_tilted_iff
            (exponentialTiltExists_of_mgf h) (.inl hs)).mp
            (hasBochnerIntegral_integral hg)
          simpa only [tiltedDensity_eq_mgf (h := h)] using hw.bochnerIntegralExists) := by
  simpa only [tiltedDensity_eq_mgf (h := h)] using
    setIntegral_tilted' (t * X ·) g hs (h := exponentialTiltExists_of_mgf h) hg

lemma setIntegral_tilted_mul_eq_cgf' (g : Ω → E) {s : Set Ω} (hs : MeasurableSet s)
    (hg : BochnerIntegralExists g
      ((μ.tilted (t * X ·) (exponentialTiltExists_of_mgf h)).restrict s) := by
        bochner_integral_exists) :
    (∫ x in s, g x ∂(μ.tilted (t * X ·) (exponentialTiltExists_of_mgf h))) =
      integral (μ.restrict s) (fun x ↦ exp (t * X x - cgf X μ t ht (mgf_pos_of_isUnit h)) • g x)
        (by
          have hw := (hasBochnerIntegral_restrict_tilted_iff
            (exponentialTiltExists_of_mgf h) (.inl hs)).mp
            (hasBochnerIntegral_integral hg)
          simpa only [tiltedDensity_eq_cgf (h := h)] using hw.bochnerIntegralExists) := by
  simpa only [tiltedDensity_eq_cgf (h := h)] using
    setIntegral_tilted' (t * X ·) g hs (h := exponentialTiltExists_of_mgf h) hg

lemma setIntegral_tilted_mul_eq_mgf [SFinite μ] (g : Ω → E) (s : Set Ω)
    (hg : BochnerIntegralExists g
      ((μ.tilted (t * X ·) (exponentialTiltExists_of_mgf h)).restrict s) := by
        bochner_integral_exists) :
    (∫ x in s, g x ∂(μ.tilted (t * X ·) (exponentialTiltExists_of_mgf h))) =
      integral (μ.restrict s) (fun x ↦ (exp (t * X x) / mgf X μ t ht) • g x)
        (by
          have hw := (hasBochnerIntegral_restrict_tilted_iff
            (exponentialTiltExists_of_mgf h) (.inr inferInstance)).mp
            (hasBochnerIntegral_integral hg)
          simpa only [tiltedDensity_eq_mgf (h := h)] using hw.bochnerIntegralExists) := by
  simpa only [tiltedDensity_eq_mgf (h := h)] using
    setIntegral_tilted (t * X ·) g s (h := exponentialTiltExists_of_mgf h) hg

lemma setIntegral_tilted_mul_eq_cgf [SFinite μ] (g : Ω → E) (s : Set Ω)
    (hg : BochnerIntegralExists g
      ((μ.tilted (t * X ·) (exponentialTiltExists_of_mgf h)).restrict s) := by
        bochner_integral_exists) :
    (∫ x in s, g x ∂(μ.tilted (t * X ·) (exponentialTiltExists_of_mgf h))) =
      integral (μ.restrict s) (fun x ↦ exp (t * X x - cgf X μ t ht (mgf_pos_of_isUnit h)) • g x)
        (by
          have hw := (hasBochnerIntegral_restrict_tilted_iff
            (exponentialTiltExists_of_mgf h) (.inr inferInstance)).mp
            (hasBochnerIntegral_integral hg)
          simpa only [tiltedDensity_eq_cgf (h := h)] using hw.bochnerIntegralExists) := by
  simpa only [tiltedDensity_eq_cgf (h := h)] using
    setIntegral_tilted (t * X ·) g s (h := exponentialTiltExists_of_mgf h) hg

lemma integral_tilted_mul_eq_mgf (g : Ω → E)
    (hg : BochnerIntegralExists g
      (μ.tilted (t * X ·) (exponentialTiltExists_of_mgf h)) := by bochner_integral_exists) :
    (∫ x, g x ∂(μ.tilted (t * X ·) (exponentialTiltExists_of_mgf h))) =
      integral μ (fun x ↦ (exp (t * X x) / mgf X μ t ht) • g x)
        (by
          have hw := (hasBochnerIntegral_tilted_iff (exponentialTiltExists_of_mgf h)).mp
            (hasBochnerIntegral_integral hg)
          simpa only [tiltedDensity_eq_mgf (h := h)] using hw.bochnerIntegralExists) := by
  simpa only [tiltedDensity_eq_mgf (h := h)] using
    integral_tilted (t * X ·) g (h := exponentialTiltExists_of_mgf h) hg

lemma integral_tilted_mul_eq_cgf (g : Ω → E)
    (hg : BochnerIntegralExists g
      (μ.tilted (t * X ·) (exponentialTiltExists_of_mgf h)) := by bochner_integral_exists) :
    (∫ x, g x ∂(μ.tilted (t * X ·) (exponentialTiltExists_of_mgf h))) =
      integral μ (fun x ↦ exp (t * X x - cgf X μ t ht (mgf_pos_of_isUnit h)) • g x)
        (by
          have hw := (hasBochnerIntegral_tilted_iff (exponentialTiltExists_of_mgf h)).mp
            (hasBochnerIntegral_integral hg)
          simpa only [tiltedDensity_eq_cgf (h := h)] using hw.bochnerIntegralExists) := by
  simpa only [tiltedDensity_eq_cgf (h := h)] using
    integral_tilted (t * X ·) g (h := exponentialTiltExists_of_mgf h) hg

end Integral

lemma memLp_tilted_mul [NeZero μ] (ht : t ∈ interior (integrableExpSet X μ)) (p : ℝ≥0) :
    MemLp X p
      (μ.tilted (t * X ·) (exponentialTiltExists_of_mgf (isUnit_mgf_of_mem_interior ht))) := by
  have h := isUnit_mgf_of_mem_interior ht
  have hX : AEMeasurable X μ := aemeasurable_of_mem_interior_integrableExpSet ht
  have hAC := tilted_absolutelyContinuous μ (t * X ·) (h := exponentialTiltExists_of_mgf h)
  by_cases hp : p = 0
  · simpa [hp] using hX.aestronglyMeasurable.mono_ac hAC
  refine ⟨hX.aestronglyMeasurable.mono_ac hAC, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top]
  rotate_left
  · simp [hp]
  · simp
  simp_rw [ENNReal.coe_toReal, ← ofReal_norm, norm_eq_abs,
    ENNReal.ofReal_rpow_of_nonneg (x := |X _|) (p := p) (abs_nonneg (X _)) p.2]
  refine Integrable.lintegral_lt_top ?_
  simp_rw [integrable_tilted_iff (h := exponentialTiltExists_of_mgf h), smul_eq_mul, mul_comm]
  exact integrable_rpow_abs_mul_exp_of_mem_interior_integrableExpSet ht p.2

/-- Under the tilt, the mean equals the first derivative of the CGF. -/
lemma hasBochnerIntegral_tilted_mul_self [NeZero μ] {K : ℝ → ℝ} (hK : IsCGFOnInterior X μ K)
    (ht : t ∈ interior (integrableExpSet X μ)) :
    HasBochnerIntegral X (deriv K t)
      (μ.tilted (t * X ·) (exponentialTiltExists_of_mgf (isUnit_mgf_of_mem_interior ht))) := by
  apply HasBochnerIntegral.tilted
  have he := eq_div_iff.mp (deriv_cgf hK ht)
  rw [smul_eq_mul, mul_comm]
  change HasBochnerIntegral _ (deriv K t * mgf X μ t
    (integrable_exp_mul_of_mem_interior_integrableExpSet ht)) μ
  rw [he]
  refine (hasBochnerIntegral_integral
    (integrable_mul_exp_of_mem_interior_integrableExpSet ht).bochnerIntegralExists).congr ?_
  exact ae_of_all _ fun _ ↦ mul_comm _ _

lemma integral_tilted_mul_self [NeZero μ] {K : ℝ → ℝ} (hK : IsCGFOnInterior X μ K)
    (ht : t ∈ interior (integrableExpSet X μ)) :
    integral (μ.tilted (t * X ·) (exponentialTiltExists_of_mgf (isUnit_mgf_of_mem_interior ht)))
      X (hasBochnerIntegral_tilted_mul_self hK ht).bochnerIntegralExists = deriv K t :=
  (hasBochnerIntegral_tilted_mul_self hK ht).integral_eq

lemma varianceExists_tilted_mul [NeZero μ] (ht : t ∈ interior (integrableExpSet X μ)) :
    VarianceExists X
      (μ.tilted (t * X ·) (exponentialTiltExists_of_mgf (isUnit_mgf_of_mem_interior ht))) :=
  .of_memLp (by simpa using memLp_tilted_mul ht 2)

/-- Under the tilt, the variance equals the second derivative of the CGF. -/
lemma variance_tilted_mul [NeZero μ] {K : ℝ → ℝ} (hK : IsCGFOnInterior X μ K)
    (ht : t ∈ interior (integrableExpSet X μ)) :
    variance X (μ.tilted (t * X ·) (exponentialTiltExists_of_mgf (isUnit_mgf_of_mem_interior ht)))
      (varianceExists_tilted_mul ht) = iteratedDeriv 2 K t := by
  rw [variance_eq_integral]
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  rw [integral_tilted_mul_self hK ht]
  apply HasBochnerIntegral.tilted
  rw [smul_eq_mul, mul_comm]
  refine (hasBochnerIntegral_centered_sq_deriv_mul_exp hK ht).congr ?_
  exact ae_of_all _ fun _ ↦ mul_comm _ _

end ProbabilityTheory
