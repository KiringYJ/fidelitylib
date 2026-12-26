/-
Copyright (c) 2025 Noam Atar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noam Atar
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Modular character of a locally compact group

On a locally compact group, there is a natural homomorphism `G → ℝ≥0*`, which for `g : G` gives the
value `μ (· * g⁻¹) / μ`, where `μ` is an (inner regular) Haar measure. This file defines this
homomorphism, called the modular character, and shows that it is independent of the chosen Haar
measure.

TODO: Show that the character is continuous.

## Main Declarations

* `modularCharacterFun`: Define the modular character function. If `μ` is a left Haar measure on `G`
  and `g : G`, the measure `A ↦ μ (A g⁻¹)` is also a left Haar measure, so by uniqueness is of the
  form `Δ(g) μ`, for `Δ(g) ∈ ℝ≥0`. This `Δ` is the modular character. The result that this does not
  depend on the measure chosen is `modularCharacterFun_eq_haarScalarFactor`.
* `modularCharacter`: The homomorphism G →* ℝ≥0 whose toFun is `modularCharacterFun`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace MeasureTheory

namespace Measure

variable {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- The modular character as a map is `g ↦ μ (· * g⁻¹) / μ`, where `μ` is a left Haar measure.

  See also `modularCharacter` that defines the map as a homomorphism. -/
@[to_additive /-- The additive modular character as a map is `g ↦ μ (· - g) / μ`, where `μ` is an
  left additive Haar measure. -/]
noncomputable def modularCharacterFun (g : G) : ℝ≥0 :=
  letI : SigmaAlgebra G := borel G
  haveI : BorelSpace G := ⟨rfl⟩
  haarScalarFactor
    (map (· * g) MeasureTheory.Measure.haar (measurable_mul_const g).aemeasurable)
    MeasureTheory.Measure.haar

/-- Independence of modularCharacterFun from the chosen Haar measure. -/
@[to_additive /-- Independence of addModularCharacterFun from the chosen Haar measure -/]
lemma modularCharacterFun_eq_haarScalarFactor [SigmaAlgebra G] [BorelSpace G] (μ : Measure G)
    [IsHaarMeasure μ] (g : G) : modularCharacterFun g =
      haarScalarFactor (map (· * g) μ (measurable_mul_const g).aemeasurable) μ := by
  let ν := MeasureTheory.Measure.haar (G := G)
  obtain ⟨⟨f, f_cont⟩, f_comp, f_nonneg, f_one⟩ :
    ∃ f : C(G, ℝ), HasCompactSupport f ∧ 0 ≤ f ∧ f 1 ≠ 0 := exists_continuous_nonneg_pos 1
  let F := fun x ↦ f (x * g)
  have hF : Continuous F := f_cont.comp (continuous_mul_const g)
  have hFc : HasCompactSupport F := f_comp.comp_homeomorph (Homeomorph.mulRight g)
  have H (σ : Measure G) [IsHaarMeasure σ] :
      (haarScalarFactor (map (· * g) σ (measurable_mul_const g).aemeasurable) σ : ℝ) *
          integral σ f (f_cont.integrable_of_hasCompactSupport f_comp).bochnerIntegralExists =
        integral σ F (hF.integrable_of_hasCompactSupport hFc).bochnerIntegralExists := by
    rw [haarScalarFactor_mul_integral _ _ f_cont f_comp]
    exact integral_map (measurable_mul_const g).aemeasurable f_cont.aestronglyMeasurable _
  have he : modularCharacterFun g =
      haarScalarFactor (map (· * g) ν (measurable_mul_const g).aemeasurable) ν := by
    borelize G
    rfl
  rw [he]
  apply NNReal.coe_injective
  have hp := f_cont.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (μ := ν) f_comp f_nonneg f_one
  apply mul_right_cancel₀ hp.ne'
  rw [H ν, ← haarScalarFactor_mul_integral ν μ hF hFc, ← H μ,
    mul_left_comm, haarScalarFactor_mul_integral ν μ f_cont f_comp]

@[to_additive]
lemma map_right_mul_eq_modularCharacterFun_smul [SigmaAlgebra G] [BorelSpace G] (μ : Measure G)
    [IsHaarMeasure μ] [InnerRegular μ] (g : G) :
    map (· * g) μ (measurable_mul_const g).aemeasurable = modularCharacterFun g • μ := by
  rw [modularCharacterFun_eq_haarScalarFactor μ _]
  exact isMulLeftInvariant_eq_smul_of_innerRegular _ μ

@[to_additive]
lemma modularCharacterFun_pos (g : G) : 0 < modularCharacterFun g := by
  borelize G
  rw [modularCharacterFun_eq_haarScalarFactor MeasureTheory.Measure.haar g]
  exact haarScalarFactor_pos_of_isHaarMeasure _ _

@[to_additive]
lemma modularCharacterFun_map_one : modularCharacterFun (1 : G) = 1 := by
  simp [modularCharacterFun, haarScalarFactor_self]

@[to_additive]
lemma modularCharacterFun_map_mul (g h : G) : modularCharacterFun (g * h) =
    modularCharacterFun g * modularCharacterFun h := by
  borelize G
  have mul_g_meas : Measurable (· * g) := Measurable.mul_const (fun ⦃_⦄ a ↦ a) g
  have mul_h_meas : Measurable (· * h) := Measurable.mul_const (fun ⦃_⦄ a ↦ a) h
  let ν := MeasureTheory.Measure.haar (G := G)
  symm
  calc
    modularCharacterFun g * modularCharacterFun h =
      modularCharacterFun h * modularCharacterFun g := mul_comm _ _
    _ = haarScalarFactor
      (map (· * h) (map (· * g) ν mul_g_meas.aemeasurable) mul_h_meas.aemeasurable)
      (map (· * g) ν mul_g_meas.aemeasurable) *
      modularCharacterFun g := by
      rw [modularCharacterFun_eq_haarScalarFactor
        (map (· * g) ν mul_g_meas.aemeasurable) _]
    _ = haarScalarFactor
        (map (· * h) (map (· * g) ν mul_g_meas.aemeasurable) mul_h_meas.aemeasurable)
        (map (· * g) ν mul_g_meas.aemeasurable) *
      haarScalarFactor (map (· * g) ν mul_g_meas.aemeasurable) ν := rfl
    _ = haarScalarFactor (map (· * (g * h)) ν (measurable_mul_const _).aemeasurable) ν := by
      simp only [map_map mul_g_meas.aemeasurable mul_h_meas.aemeasurable,
        comp_mul_right, ← haarScalarFactor_eq_mul]

/-- The modular character homomorphism. The underlying function is `modularCharacterFun`, which is
`g ↦ μ (· * g⁻¹) / μ`, where `μ` is a left Haar measure.
-/
noncomputable def modularCharacter : G →* ℝ≥0 where
  toFun := modularCharacterFun
  map_one' := modularCharacterFun_map_one
  map_mul' := modularCharacterFun_map_mul

end Measure

end MeasureTheory
