/-
Copyright (c) 2020 Floris van Doorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn, Sébastien Gouëzel
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Basic properties of Haar measures on real vector spaces

-/

public section

noncomputable section

open Function Filter Inv MeasureTheory.Measure Module Set TopologicalSpace
open scoped NNReal ENNReal Pointwise Topology

namespace MeasureTheory

namespace Measure

/-- The instance `MeasureTheory.Measure.IsAddHaarMeasure.nullSingletonClass` applies in particular
to show that an additive Haar measure on a nontrivial finite-dimensional real vector space has no
atom. -/
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] [FiniteDimensional ℝ E]
    [SigmaAlgebra E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ] :
    NullSingletonClass μ := by
  infer_instance

section LinearEquiv

variable {𝕜 G H : Type*} [SigmaAlgebra G] [SigmaAlgebra H] [NontriviallyNormedField 𝕜]
  [TopologicalSpace G] [TopologicalSpace H] [AddCommGroup G] [AddCommGroup H]
  [IsTopologicalAddGroup G] [IsTopologicalAddGroup H] [Module 𝕜 G] [Module 𝕜 H] (μ : Measure G)
  [IsAddHaarMeasure μ] [BorelSpace G] [BorelSpace H]
  [CompleteSpace 𝕜] [T2Space G] [FiniteDimensional 𝕜 G] [ContinuousSMul 𝕜 G]
  [ContinuousSMul 𝕜 H] [T2Space H]

instance MapLinearEquiv.isAddHaarMeasure (e : G ≃ₗ[𝕜] H) :
    IsAddHaarMeasure (μ.map e e.toContinuousLinearEquiv.continuous.measurable.aemeasurable) :=
  e.toContinuousLinearEquiv.isAddHaarMeasure_map _

end LinearEquiv

section SeminormedGroup
variable {G H : Type*} [SigmaAlgebra G] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [BorelSpace G] [LocallyCompactSpace G]
  [SigmaAlgebra H] [SeminormedGroup H] [OpensSigmaAlgebra H]

-- TODO: This could be streamlined by proving that inner regular measures always exist
open Metric Bornology in
@[to_additive]
lemma _root_.MonoidHom.exists_nhds_isBounded (f : G →* H) (hf : Measurable f) (x : G) :
    ∃ s ∈ 𝓝 x, IsBounded (f '' s) := by
  let K : PositiveCompacts G := Classical.arbitrary _
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 0 < haar (interior K ∩ f ⁻¹' ball 1 n) := by
    by_contra!
    simp_rw [nonpos_iff_eq_zero, ← measure_iUnion_null_iff, ← inter_iUnion, ← preimage_iUnion,
      iUnion_ball_nat, preimage_univ, inter_univ] at this
    exact this.not_gt <| isOpen_interior.measure_pos _ K.interior_nonempty
  rw [← mul_one x, ← smul_eq_mul]
  refine ⟨_, smul_mem_nhds_smul _ <| div_mem_nhds_one_of_haar_pos_ne_top haar _
    (isOpen_interior.measurableSet.inter <| hf measurableSet_ball) hn <|
      mt (measure_mono_top <| inter_subset_left.trans interior_subset) K.isCompact.measure_ne_top,
    ?_⟩
  have : Bornology.IsBounded (f '' (interior K ∩ f ⁻¹' ball 1 n)) :=
    isBounded_ball.subset <| (image_mono inter_subset_right).trans <| image_preimage_subset _ _
  rw [image_smul_distrib, image_mul, image_inv]
  exact (this.mul this.inv).smul _

end SeminormedGroup

/-- A Borel-measurable group hom from a locally compact normed group to a real normed space is
continuous. -/
lemma AddMonoidHom.continuous_of_measurable {G H : Type*}
    [SeminormedAddCommGroup G] [SigmaAlgebra G] [BorelSpace G] [LocallyCompactSpace G]
    [SeminormedAddCommGroup H] [SigmaAlgebra H] [OpensSigmaAlgebra H] [NormedSpace ℝ H]
    (f : G →+ H) (hf : Measurable f) : Continuous f :=
  let ⟨_s, hs, hbdd⟩ := f.exists_nhds_isBounded hf 0; f.continuous_of_isBounded_nhds_zero hs hbdd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SigmaAlgebra E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [IsAddHaarMeasure μ] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Dilation transports the integral when its determinant is invertible, including
the zero scalar acting on a zero-dimensional space. -/
theorem hasBochnerIntegral_comp_smul {f : E → F} {v : F} (R : ℝ)
    {hR : IsUnit (R ^ finrank ℝ E)} (hf : HasBochnerIntegral f v μ) :
    HasBochnerIntegral (fun x ↦ f (R • x)) (|(R ^ finrank ℝ E)⁻¹| • v) μ := by
  rcases eq_or_ne R 0 with (rfl | hR₀)
  · have hE : finrank ℝ E = 0 := by
      by_contra h
      exact hR.ne_zero (zero_pow h)
    have : Subsingleton E := finrank_zero_iff.1 hE
    have he : (fun x : E ↦ f ((0 : ℝ) • x)) = f := by
      funext x
      exact congrArg f (Subsingleton.elim _ _)
    have hinv : ((0 : ℝ) ^ finrank ℝ E)⁻¹ = 1 := by
      apply inv_eq_of_mul_eq_one_right₀
      simp only [hE, pow_zero, mul_one]
    rwa [he, hinv, abs_one, one_smul]
  · apply HasBochnerIntegral.comp_aemeasurable (g := f) (φ := (R • ·))
      (measurable_const_smul R).aemeasurable
    rw [map_addHaar_smul μ hR₀]
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using
      hf.smul_measure (c := ENNReal.ofReal |(R ^ finrank ℝ E)⁻¹|) ENNReal.ofReal_ne_top

/-- The integral of `f (R • x)` with respect to an additive Haar measure is a multiple of the
integral of `f` whenever the scaling determinant is invertible. This includes every scalar
in dimension zero. -/
theorem integral_comp_smul (f : E → F) (R : ℝ) {hR : IsUnit (R ^ finrank ℝ E)}
    (hf : BochnerIntegralExists f μ := by bochner_integral_exists) :
    integral μ (fun x ↦ f (R • x))
        (hasBochnerIntegral_comp_smul μ R (hR := hR) hf.choose_spec).bochnerIntegralExists =
      |(R ^ finrank ℝ E)⁻¹| • integral μ f hf :=
  (hasBochnerIntegral_comp_smul μ R (hR := hR) (hasBochnerIntegral_integral hf)).integral_eq

/-- Scaling by a nonnegative real with invertible determinant multiplies a Haar integral
by the reciprocal determinant. -/
theorem integral_comp_smul_of_nonneg (f : E → F) (R : ℝ)
    {hR : IsUnit (R ^ finrank ℝ E)} {hR₀ : 0 ≤ R}
    (hf : BochnerIntegralExists f μ := by bochner_integral_exists) :
    integral μ (fun x ↦ f (R • x))
        (hasBochnerIntegral_comp_smul μ R (hR := hR) hf.choose_spec).bochnerIntegralExists =
      (R ^ finrank ℝ E)⁻¹ • integral μ f hf := by
  rw [integral_comp_smul μ f R (hR := hR) hf, abs_of_nonneg (inv_nonneg.2 (pow_nonneg hR₀ _))]

/-- The integral of `f (R⁻¹ • x)` with respect to an additive Haar measure is a multiple of the
integral of `f` for an invertible scalar `R`. -/
theorem integral_comp_inv_smul (f : E → F) (R : ℝ) {hR : IsUnit R}
    (hf : BochnerIntegralExists f μ := by bochner_integral_exists) :
    integral μ (fun x ↦ f (R⁻¹ • x))
        (hasBochnerIntegral_comp_smul μ R⁻¹ (hR := hR.inv₀.pow _)
          hf.choose_spec).bochnerIntegralExists =
      |R ^ finrank ℝ E| • integral μ f hf := by
  have he : (R⁻¹ ^ finrank ℝ E)⁻¹ = R ^ finrank ℝ E := by
    apply inv_eq_of_mul_eq_one_right₀
    rw [inv_pow₀, inv_mul_cancel₀]
  rw [integral_comp_smul μ f R⁻¹ (hR := hR.inv₀.pow _) hf, he]

/-- Scaling by the reciprocal of a nonnegative unit multiplies a Haar integral by the
determinant of the original scaling. -/
theorem integral_comp_inv_smul_of_nonneg (f : E → F) {R : ℝ}
    {hR : IsUnit R} (hR₀ : 0 ≤ R) (hf : BochnerIntegralExists f μ := by bochner_integral_exists) :
    integral μ (fun x ↦ f (R⁻¹ • x))
        (hasBochnerIntegral_comp_smul μ R⁻¹ (hR := hR.inv₀.pow _)
          hf.choose_spec).bochnerIntegralExists =
      R ^ finrank ℝ E • integral μ f hf := by
  rw [integral_comp_inv_smul μ f R (hR := hR) hf, abs_of_nonneg (pow_nonneg hR₀ _)]

theorem hasBochnerIntegral_restrict_comp_smul {f : E → F} {v : F} {R : ℝ} (s : Set E)
    (hR : R ≠ 0) (hf : HasBochnerIntegral f v (μ.restrict (R • s))) :
    HasBochnerIntegral (fun x ↦ f (R • x)) (|(R ^ finrank ℝ E)⁻¹| • v) (μ.restrict s) := by
  let e : E ≃ᵐ E := (Homeomorph.smul (Units.mk0 R hR)).toMeasurableEquiv
  have he : e ⁻¹' (R • s) = s := e.injective.preimage_image s
  rw [← he]
  apply (e.measurableEmbedding.hasBochnerIntegral_restrict_map_iff (g := f) (s := R • s)).mp
  change HasBochnerIntegral f _ ((μ.map (R • ·) (measurable_const_smul R).aemeasurable).restrict _)
  rw [map_addHaar_smul μ hR, Measure.restrict_smul]
  simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using
    hf.smul_measure (c := ENNReal.ofReal |(R ^ finrank ℝ E)⁻¹|) ENNReal.ofReal_ne_top

theorem setIntegral_comp_smul (f : E → F) {R : ℝ} (s : Set E) (hR : R ≠ 0)
    (hf : BochnerIntegralExists f (μ.restrict (R • s)) := by bochner_integral_exists) :
    integral (μ.restrict s) (fun x ↦ f (R • x))
        (hasBochnerIntegral_restrict_comp_smul μ s hR hf.choose_spec).bochnerIntegralExists =
      |(R ^ finrank ℝ E)⁻¹| • integral _ f hf :=
  (hasBochnerIntegral_restrict_comp_smul μ s hR (hasBochnerIntegral_integral hf)).integral_eq

theorem setIntegral_comp_smul_of_pos (f : E → F) {R : ℝ} (s : Set E) (hR : 0 < R)
    (hf : BochnerIntegralExists f (μ.restrict (R • s)) := by bochner_integral_exists) :
    integral (μ.restrict s) (fun x ↦ f (R • x))
        (hasBochnerIntegral_restrict_comp_smul μ s hR.ne' hf.choose_spec).bochnerIntegralExists =
      (R ^ finrank ℝ E)⁻¹ • integral _ f hf := by
  rw [setIntegral_comp_smul μ f s hR.ne' hf, abs_of_nonneg (inv_nonneg.2 (pow_nonneg hR.le _))]

theorem hasBochnerIntegral_comp_mul_left {g : ℝ → F} {v : F} (a : ℝ) {ha : IsUnit a}
    (hg : HasBochnerIntegral g v volume) :
    HasBochnerIntegral (fun x ↦ g (a * x)) (|a⁻¹| • v) volume := by
  simpa only [smul_eq_mul, finrank_self, pow_one] using
    hasBochnerIntegral_comp_smul volume a (hR := ha.pow _) hg

theorem hasBochnerIntegral_comp_inv_mul_left {g : ℝ → F} {v : F} (a : ℝ) {ha : IsUnit a}
    (hg : HasBochnerIntegral g v volume) :
    HasBochnerIntegral (fun x ↦ g (a⁻¹ * x)) (|a| • v) volume := by
  have he : (a⁻¹)⁻¹ = a := by
    apply inv_eq_of_mul_eq_one_right₀
    rw [inv_mul_cancel₀]
  have h := hasBochnerIntegral_comp_mul_left a⁻¹ (ha := ha.inv₀) hg
  rwa [he] at h

theorem hasBochnerIntegral_comp_mul_right {g : ℝ → F} {v : F} (a : ℝ) {ha : IsUnit a}
    (hg : HasBochnerIntegral g v volume) :
    HasBochnerIntegral (fun x ↦ g (x * a)) (|a⁻¹| • v) volume := by
  simpa only [mul_comm] using hasBochnerIntegral_comp_mul_left a (ha := ha) hg

theorem hasBochnerIntegral_comp_inv_mul_right {g : ℝ → F} {v : F} (a : ℝ) {ha : IsUnit a}
    (hg : HasBochnerIntegral g v volume) :
    HasBochnerIntegral (fun x ↦ g (x * a⁻¹)) (|a| • v) volume := by
  simpa only [mul_comm] using hasBochnerIntegral_comp_inv_mul_left a (ha := ha) hg

theorem hasBochnerIntegral_comp_div {g : ℝ → F} {v : F} (a : ℝ) {ha : IsUnit a}
    (hg : HasBochnerIntegral g v volume) :
    HasBochnerIntegral (fun x ↦ g (x / a)) (|a| • v) volume := by
  simpa only [div_eq_mul_inv₀] using hasBochnerIntegral_comp_inv_mul_right a (ha := ha) hg

theorem integral_comp_mul_left (g : ℝ → F) (a : ℝ) {ha : IsUnit a}
    (hg : BochnerIntegralExists g volume := by bochner_integral_exists) :
    integral volume (fun x ↦ g (a * x))
        (hasBochnerIntegral_comp_mul_left a (ha := ha) hg.choose_spec).bochnerIntegralExists =
      |a⁻¹| • integral volume g hg :=
  (hasBochnerIntegral_comp_mul_left a (ha := ha) (hasBochnerIntegral_integral hg)).integral_eq

theorem integral_comp_inv_mul_left (g : ℝ → F) (a : ℝ) {ha : IsUnit a}
    (hg : BochnerIntegralExists g volume := by bochner_integral_exists) :
    integral volume (fun x ↦ g (a⁻¹ * x))
        (hasBochnerIntegral_comp_inv_mul_left a (ha := ha) hg.choose_spec).bochnerIntegralExists =
      |a| • integral volume g hg :=
  (hasBochnerIntegral_comp_inv_mul_left a (ha := ha) (hasBochnerIntegral_integral hg)).integral_eq

theorem integral_comp_mul_right (g : ℝ → F) (a : ℝ) {ha : IsUnit a}
    (hg : BochnerIntegralExists g volume := by bochner_integral_exists) :
    integral volume (fun x ↦ g (x * a))
        (hasBochnerIntegral_comp_mul_right a (ha := ha) hg.choose_spec).bochnerIntegralExists =
      |a⁻¹| • integral volume g hg :=
  (hasBochnerIntegral_comp_mul_right a (ha := ha) (hasBochnerIntegral_integral hg)).integral_eq

theorem integral_comp_inv_mul_right (g : ℝ → F) (a : ℝ) {ha : IsUnit a}
    (hg : BochnerIntegralExists g volume := by bochner_integral_exists) :
    integral volume (fun x ↦ g (x * a⁻¹))
        (hasBochnerIntegral_comp_inv_mul_right a (ha := ha) hg.choose_spec).bochnerIntegralExists =
      |a| • integral volume g hg :=
  (hasBochnerIntegral_comp_inv_mul_right a (ha := ha) (hasBochnerIntegral_integral hg)).integral_eq

theorem integral_comp_div (g : ℝ → F) (a : ℝ) {ha : IsUnit a}
    (hg : BochnerIntegralExists g volume := by bochner_integral_exists) :
    integral volume (fun x ↦ g (x / a))
        (hasBochnerIntegral_comp_div a (ha := ha) hg.choose_spec).bochnerIntegralExists =
      |a| • integral volume g hg :=
  (hasBochnerIntegral_comp_div a (ha := ha) (hasBochnerIntegral_integral hg)).integral_eq

end Measure

variable {F : Type*} [NormedAddCommGroup F]

theorem integrable_comp_smul_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SigmaAlgebra E] [BorelSpace E] [FiniteDimensional ℝ E] (μ : Measure E) [IsAddHaarMeasure μ]
    (f : E → F) {R : ℝ} (hR : R ≠ 0) : Integrable (fun x => f (R • x)) μ ↔ Integrable f μ := by
  -- reduce to one-way implication
  suffices
    ∀ {g : E → F} (_ : Integrable g μ) {S : ℝ} (_ : S ≠ 0), Integrable (fun x => g (S • x)) μ by
    refine ⟨fun hf => ?_, fun hf => this hf hR⟩
    convert! this hf (inv_ne_zero (ha := hR.isUnit))
    rw [← mul_smul, mul_inv_cancel₀, one_smul]
  -- now prove
  intro g hg S hS
  let t := ((Homeomorph.smul (isUnit_iff_ne_zero.2 hS).unit).toMeasurableEquiv : E ≃ᵐ E)
  refine (integrable_map_equiv t g).mp (?_ : Integrable g (map (S • ·) μ))
  rwa [map_addHaar_smul μ hS, integrable_smul_measure _ ENNReal.ofReal_ne_top]
  simpa only [Ne, ENNReal.ofReal_eq_zero, not_le, abs_pos] using
    (inv_ne_zero (ha := hS.isUnit.pow (finrank ℝ E)))

theorem Integrable.comp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SigmaAlgebra E] [BorelSpace E] [FiniteDimensional ℝ E] {μ : Measure E} [IsAddHaarMeasure μ]
    {f : E → F} (hf : Integrable f μ) {R : ℝ} (hR : R ≠ 0) : Integrable (fun x => f (R • x)) μ :=
  (integrable_comp_smul_iff μ f hR).2 hf

theorem integrable_comp_mul_left_iff (g : ℝ → F) {R : ℝ} (hR : R ≠ 0) :
    (Integrable fun x => g (R * x)) ↔ Integrable g := by
  simpa only [smul_eq_mul] using integrable_comp_smul_iff volume g hR

theorem Integrable.comp_mul_left' {g : ℝ → F} (hg : Integrable g) {R : ℝ} (hR : R ≠ 0) :
    Integrable fun x => g (R * x) :=
  (integrable_comp_mul_left_iff g hR).2 hg

theorem integrable_comp_mul_right_iff (g : ℝ → F) {R : ℝ} (hR : R ≠ 0) :
    (Integrable fun x => g (x * R)) ↔ Integrable g := by
  simpa only [mul_comm] using integrable_comp_mul_left_iff g hR

theorem Integrable.comp_mul_right' {g : ℝ → F} (hg : Integrable g) {R : ℝ} (hR : R ≠ 0) :
    Integrable fun x => g (x * R) :=
  (integrable_comp_mul_right_iff g hR).2 hg

theorem integrable_comp_div_iff (g : ℝ → F) {R : ℝ} {hR : IsUnit R} :
    (Integrable fun x => g (x / R)) ↔ Integrable g := by
  simpa only [div_eq_mul_inv₀] using
    integrable_comp_mul_right_iff g (inv_ne_zero (ha := hR))

theorem Integrable.comp_div {g : ℝ → F} (hg : Integrable g) {R : ℝ} {hR : IsUnit R} :
    Integrable fun x => g (x / R) :=
  (integrable_comp_div_iff g (hR := hR)).2 hg

section InnerProductSpace

variable {E' F' A : Type*}
variable [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [SigmaAlgebra E'] [BorelSpace E']
variable [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F']
  [SigmaAlgebra F'] [BorelSpace F']

variable (f : E' ≃ₗᵢ[ℝ] F')
variable [NormedAddCommGroup A]

theorem integrable_comp (g : F' → A) : Integrable (g ∘ f) ↔ Integrable g :=
  f.measurePreserving.integrable_comp_emb f.toMeasurableEquiv.measurableEmbedding

theorem integral_comp [NormedSpace ℝ A] (g : F' → A)
    (hg : BochnerIntegralExists g volume := by bochner_integral_exists) :
    integral volume (g ∘ f)
        (hg.choose_spec.comp_measurePreserving f.measurePreserving).bochnerIntegralExists =
      integral volume g hg :=
  f.measurePreserving.integral_comp g hg

end InnerProductSpace

end MeasureTheory
