/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian distributions in Banach spaces

We introduce a predicate `IsGaussian` for measures on a Banach space `E` such that the map by
any continuous linear form is a Gaussian measure on `ℝ`.

For Gaussian distributions in `ℝ`, see the file
`Mathlib/Probability/Distributions/Gaussian/Real.lean`.

## Main definitions

* `IsGaussian`: a measure `μ` is Gaussian if its map by every continuous linear form
  `L : Dual ℝ E` is a real Gaussian measure.
  That is, `μ.map L = gaussianReal (∫ x, L x ∂μ) (Var[L; μ]).toNNReal`.

## Main statements

* `isGaussian_iff_charFunDual_eq`: a finite measure `μ` is Gaussian if and only if
  its characteristic function has value `exp ((∫ x, L x ∂μ) * I - Var[L; μ] / 2)` for every
  continuous linear form `L : Dual ℝ E`.

## References

* [Martin Hairer, *An introduction to stochastic PDEs*][hairer2009introduction]

-/

public section

open MeasureTheory Complex
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- A measure is Gaussian if its map by every continuous linear form is a real Gaussian measure. -/
class IsGaussian {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {mE : SigmaAlgebra E} (μ : Measure E) : Prop where
  protected aemeasurable (L : StrongDual ℝ E) : AEMeasurable L μ := by fun_prop
  exists_map_eq_gaussianReal (L : StrongDual ℝ E) :
    ∃ (m : ℝ) (v : ℝ≥0), μ.map L (aemeasurable L) = gaussianReal m v

attribute [fun_prop] IsGaussian.aemeasurable

/-- A Gaussian measure is a probability measure. -/
instance IsGaussian.toIsProbabilityMeasure {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] {mE : SigmaAlgebra E} (μ : Measure E) [IsGaussian μ] :
    IsProbabilityMeasure μ where
  measure_univ := by
    obtain ⟨m, v, h⟩ := IsGaussian.exists_map_eq_gaussianReal (μ := μ) 0
    have hl : HasLaw (0 : StrongDual ℝ E) (gaussianReal m v) μ :=
      ⟨IsGaussian.aemeasurable _, h⟩
    exact hl.isProbabilityMeasure.measure_univ

section Dual

variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    {mE : SigmaAlgebra E} {μ : Measure E} [IsGaussian μ]

theorem IsGaussian.varianceExists_dual (μ : Measure E) [IsGaussian μ]
    (L : StrongDual ℝ E) : VarianceExists L μ := by
  obtain ⟨m, v, h⟩ := IsGaussian.exists_map_eq_gaussianReal (μ := μ) L
  have hL : HasLaw L (gaussianReal m v) μ := ⟨IsGaussian.aemeasurable L, h⟩
  exact hL.varianceExists varianceExists_id_gaussianReal

@[fun_prop]
lemma IsGaussian.integrable_dual (μ : Measure E) [IsGaussian μ] (L : StrongDual ℝ E) :
    Integrable L μ :=
  (IsGaussian.varianceExists_dual μ L).integrable

lemma IsGaussian.map_eq_gaussianReal (L : StrongDual ℝ E) :
    μ.map L (IsGaussian.aemeasurable L) =
      gaussianReal (integral μ L (IsGaussian.integrable_dual μ L).bochnerIntegralExists)
        (variance L μ (IsGaussian.varianceExists_dual μ L)).toNNReal := by
  obtain ⟨m, v, h⟩ := IsGaussian.exists_map_eq_gaussianReal (μ := μ) L
  have hL : HasLaw L (gaussianReal m v) μ := ⟨IsGaussian.aemeasurable L, h⟩
  rw [h, hL.integral_eq integrable_id_gaussianReal.bochnerIntegralExists,
    hL.variance_eq varianceExists_id_gaussianReal, variance_id_gaussianReal,
    integral_id_gaussianReal, Real.toNNReal_coe]

end Dual

/-- A real Gaussian measure is Gaussian. -/
instance isGaussian_gaussianReal (m : ℝ) (v : ℝ≥0) : IsGaussian (gaussianReal m v) where
  exists_map_eq_gaussianReal L := ⟨_, _, gaussianReal_map_continuousLinearMap L⟩

/-- A Gaussian measure over `ℝ` is some `gaussianReal`. -/
lemma IsGaussian.eq_gaussianReal (μ : Measure ℝ) (h : IsGaussian μ) :
    μ = gaussianReal (integral μ id (IsGaussian.integrable_dual μ (.id ℝ ℝ)).bochnerIntegralExists)
      (variance id μ (IsGaussian.varianceExists_dual μ (.id ℝ ℝ))).toNNReal := by
  exact Measure.map_id.symm.trans
    (IsGaussian.map_eq_gaussianReal (μ := μ) (ContinuousLinearMap.id ℝ ℝ))

lemma isGaussian_of_isGaussian_map {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] {mE : SigmaAlgebra E} [OpensSigmaAlgebra E] {μ : Measure E}
    (h : ∀ L : E →L[ℝ] ℝ, IsGaussian (μ.map L)) : IsGaussian μ := by
  exact { exists_map_eq_gaussianReal := fun L ↦ ⟨_, _, (h L).eq_gaussianReal⟩ }

lemma isGaussian_of_map_eq_gaussianReal {E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] {mE : SigmaAlgebra E} [OpensSigmaAlgebra E] {μ : Measure E}
    (h : ∀ L : E →L[ℝ] ℝ, ∃ (m : ℝ) (v : ℝ≥0), μ.map L = gaussianReal m v) :
    IsGaussian μ := by
  exact { exists_map_eq_gaussianReal := h }

/-- Mapping a Gaussian measure by a measurable and continuous linear map yields a Gaussian
measure. See also `isGaussian_map`, which does not assume measurability but has stronger hypotheses
on `E`. In particular, it requires `E` to be a Borel space, which requires some second countability
hypotheses if `E` is a product space. This version does not, which can be useful for instance
if `L := Prod.fst`, which is always measurable. -/
lemma isGaussian_map_of_measurable {E F : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [Module ℝ E] {mE : SigmaAlgebra E} [TopologicalSpace F] [AddCommMonoid F]
    [Module ℝ F] {mF : SigmaAlgebra F} [OpensSigmaAlgebra F] {μ : Measure E}
    {L : E →L[ℝ] F} [IsGaussian μ] (hL : Measurable L) : IsGaussian (μ.map L) := by
  refine isGaussian_of_map_eq_gaussianReal fun L' ↦ ?_
  obtain ⟨m, v, h⟩ := IsGaussian.exists_map_eq_gaussianReal (μ := μ) (L' ∘L L)
  exact ⟨m, v, (Measure.map_map hL.aemeasurable L'.continuous.aemeasurable).trans h⟩

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SigmaAlgebra E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [SigmaAlgebra F] [BorelSpace F]
  {μ : Measure E} [IsGaussian μ]

/-- Dirac measures are Gaussian. -/
instance {x : E} : IsGaussian (Measure.dirac x) where
  exists_map_eq_gaussianReal L := ⟨L x, 0, by simp⟩

omit [IsGaussian μ] in
lemma IsGaussian.of_subsingleton [Subsingleton E] [IsProbabilityMeasure μ] :
    IsGaussian μ := by
  convert! instIsGaussianDirac (x := (0 : E))
  ext s -
  apply Subsingleton.set_cases (p := fun s ↦ μ s = _)
  all_goals simp

omit [BorelSpace E] in
lemma IsGaussian.memLp_dual (μ : Measure E) [IsGaussian μ] (L : StrongDual ℝ E)
    (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp L p μ := by
  suffices MemLp (id ∘ L) p μ from this
  rw [← memLp_map_measure_iff (by fun_prop) (by fun_prop), IsGaussian.map_eq_gaussianReal L]
  convert! memLp_id_gaussianReal p.toNNReal
  simp [hp]

/-- The map of a Gaussian measure by a continuous linear map is Gaussian. -/
instance isGaussian_map (L : E →L[ℝ] F) : IsGaussian (μ.map L) :=
  isGaussian_map_of_measurable (by fun_prop)

instance isGaussian_map_equiv (L : E ≃L[ℝ] F) : IsGaussian (μ.map L) :=
  isGaussian_map (L : E →L[ℝ] F)

lemma isGaussian_map_equiv_iff {μ : Measure E} (L : E ≃L[ℝ] F) :
    IsGaussian (μ.map L) ↔ IsGaussian μ := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  suffices μ = (μ.map L).map L.symm by rw [this]; infer_instance
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simp

section charFunDual

/-- The characteristic function of a Gaussian measure `μ` has value
`exp ((∫ x, L x ∂μ) * I - Var[L; μ] / 2)` at `L : Dual ℝ E`. -/
lemma IsGaussian.charFunDual_eq (L : StrongDual ℝ E) :
    charFunDual μ L = exp ((integral μ L (IsGaussian.integrable_dual μ L).bochnerIntegralExists) *
      I - variance L μ (IsGaussian.varianceExists_dual μ L) / 2) := by
  rw [charFunDual_eq_charFun_map_one]
  simp only [IsGaussian.map_eq_gaussianReal, charFun_gaussianReal]
  simp [Real.coe_toNNReal _ (variance_nonneg _ _ (IsGaussian.varianceExists_dual μ L))]

/-- The Gaussian characteristic function formula includes existence of the scalar moments. -/
theorem isGaussian_iff_charFunDual_eq {μ : Measure E} [IsFiniteMeasure μ] :
    IsGaussian μ ↔ ∀ L : StrongDual ℝ E, ∃ h : VarianceExists L μ,
      charFunDual μ L = exp ((integral μ L h.integrable.bochnerIntegralExists) *
        I - variance L μ h / 2) := by
  refine ⟨fun _ L ↦ ⟨IsGaussian.varianceExists_dual μ L, IsGaussian.charFunDual_eq L⟩, fun h ↦
    isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
  obtain ⟨hL, _⟩ := h L
  refine ⟨integral μ L hL.integrable.bochnerIntegralExists, (variance L μ hL).toNNReal,
    Measure.ext_of_charFun ?_⟩
  funext u
  obtain ⟨hu, hφ⟩ := h (u • L)
  rw [charFun_map_eq_charFunDual_smul L u, hφ, charFun_gaussianReal,
    Real.coe_toNNReal _ (variance_nonneg _ _ hL)]
  change exp ((integral μ (fun x ↦ u * L x) _) * I -
    variance (fun x ↦ u * L x) μ _ / 2) = _
  rw [integral_const_mul _ _ hL.integrable.bochnerIntegralExists,
    variance_const_mul u L μ hL]
  push_cast
  congr 1
  ring

alias ⟨_, isGaussian_of_charFunDual_eq⟩ := isGaussian_iff_charFunDual_eq

end charFunDual

section charFun

open InnerProductSpace
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [SigmaAlgebra E]
    [BorelSpace E] {μ : Measure E}

omit [BorelSpace E] in
lemma IsGaussian.varianceExists_inner [IsGaussian μ] (t : E) :
    VarianceExists (fun x ↦ ⟪t, x⟫) μ :=
  IsGaussian.varianceExists_dual μ (toDualMap ℝ E t)

lemma IsGaussian.charFun_eq [IsGaussian μ] (t : E) :
    charFun μ t = exp ((integral μ (fun x ↦ ⟪t, x⟫)
      (IsGaussian.varianceExists_inner t).integrable.bochnerIntegralExists) * I -
        variance (fun x ↦ ⟪t, x⟫) μ (IsGaussian.varianceExists_inner t) / 2) := by
  rw [charFun_eq_charFunDual_toDualMap]
  exact IsGaussian.charFunDual_eq _

lemma isGaussian_iff_charFun_eq [CompleteSpace E] [IsFiniteMeasure μ] :
    IsGaussian μ ↔ ∀ t : E, ∃ h : VarianceExists (fun x ↦ ⟪t, x⟫) μ,
      charFun μ t = exp ((integral μ (fun x ↦ ⟪t, x⟫) h.integrable.bochnerIntegralExists) *
        I - variance (fun x ↦ ⟪t, x⟫) μ h / 2) := by
  rw [isGaussian_iff_charFunDual_eq, (toDual ℝ E).surjective.forall]
  simp_rw [charFun_eq_charFunDual_toDualMap]
  rfl

end charFun

instance isGaussian_conv [SecondCountableTopology E]
    {μ ν : Measure E} [IsGaussian μ] [IsGaussian ν] :
    IsGaussian (μ ∗ ν) := by
  refine isGaussian_of_map_eq_gaussianReal fun L ↦ ?_
  rw [Measure.map_conv_continuousLinearMap L]
  simp only [IsGaussian.map_eq_gaussianReal, gaussianReal_conv_gaussianReal]
  exact ⟨_, _, rfl⟩

instance (c : E) : IsGaussian (μ.map (fun x ↦ x + c)) := by
  refine isGaussian_of_map_eq_gaussianReal fun L ↦ ?_
  have hm : (μ.map (fun x ↦ x + c)).map L = (μ.map L).map (fun x ↦ x + L c) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_congr (.of_forall fun x ↦ map_add L x c) (by fun_prop)
  rw [hm, IsGaussian.map_eq_gaussianReal L, gaussianReal_map_add_const]
  exact ⟨_, _, rfl⟩

instance (c : E) : IsGaussian (μ.map (fun x ↦ c + x)) := by simp_rw [add_comm c]; infer_instance

instance (c : E) : IsGaussian (μ.map (fun x ↦ x - c)) := by simp_rw [sub_eq_add_neg]; infer_instance

instance : IsGaussian (μ.map (fun x ↦ -x)) := by
  change IsGaussian (μ.map (ContinuousLinearEquiv.neg ℝ))
  infer_instance

instance (c : E) : IsGaussian (μ.map (fun x ↦ c - x)) := by
  have hcomp : IsGaussian ((μ.map (fun x ↦ -x)).map (fun x ↦ c + x)) := inferInstance
  have hfun : (fun x : E ↦ c - x) = (fun x ↦ c + x) ∘ fun x ↦ -x := by
    ext
    simp [sub_eq_add_neg]
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at hcomp
  have hmap : μ.map (fun x ↦ c - x) = μ.map ((fun x ↦ c + x) ∘ fun x ↦ -x) :=
    Measure.map_congr (ae_of_all _ fun x ↦ congrFun hfun x) (by fun_prop)
  rw [hmap]
  exact hcomp

/-- A product of Gaussian distributions is Gaussian. -/
instance [SecondCountableTopologyEither E F] {ν : Measure F} [IsGaussian ν] :
    IsGaussian (μ.prod ν) := by
  rw [Measure.prod_eq_productBySections μ ν]
  refine isGaussian_of_map_eq_gaussianReal fun L ↦ ?_
  let L₁ := L.comp (.inl ℝ E F)
  let L₂ := L.comp (.inr ℝ E F)
  obtain ⟨m, v, h₁⟩ := IsGaussian.exists_map_eq_gaussianReal (μ := μ) L₁
  obtain ⟨n, w, h₂⟩ := IsGaussian.exists_map_eq_gaussianReal (μ := ν) L₂
  refine ⟨m + n, v + w, Measure.ext_of_charFun ?_⟩
  funext t
  rw [charFun_map_eq_charFunDual_smul, charFunDual_prod]
  change charFunDual μ (t • L₁) * charFunDual ν (t • L₂) = _
  rw [← charFun_map_eq_charFunDual_smul, ← charFun_map_eq_charFunDual_smul]
  simp only [h₁, h₂, ← gaussianReal_conv_gaussianReal, charFun_conv]

end ProbabilityTheory
