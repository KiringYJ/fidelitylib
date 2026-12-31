/-
Copyright (c) 2027 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Kernel.Disintegration.Basic

/-!
# Rectangles do not determine a conditional law on an infinite strip

With base measure `∞ • ν`, where `ν` is uniform on `[0, 1]`, adding a diagonal
component of any strictly intermediate weight changes the joint measure without
changing either marginal or the mass of any measurable rectangle.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace InfiniteDiagonal

private abbrev ν : Measure ℝ := volume.restrict (Icc 0 1)

local instance : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Icc]⟩

private abbrev μ := (∞ : ℝ≥0∞) • ν

private abbrev independent := Kernel.const ℝ ν

private def mix (u v : ℝ≥0∞) (_ : u + v = 1) : Kernel ℝ ℝ where
  toFun x := u • ν + v • Measure.dirac x
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    fun_prop

local instance (u v : ℝ≥0∞) (h : u + v = 1) : IsMarkovKernel (mix u v h) where
  isProbabilityMeasure x := ⟨by
    change (u • ν + v • Measure.dirac x) univ = 1
    simp [h]⟩

private lemma scale (c : ℝ≥0∞) (hc : c ≠ 0) (x : ℝ≥0∞) :
    c * (∞ * x) = ∞ * x := by rw [← mul_assoc, ENNReal.mul_top hc]

private lemma joint (u v : ℝ≥0∞) (h : u + v = 1) (hu : u ≠ 0) (hv : v ≠ 0) :
    μ ⊗ₘ mix u v h = μ ⊗ₘ independent + μ ⊗ₘ Kernel.id := by
  ext s hs
  have h₁ := Kernel.measurable_kernel_prodMk_left (κ := independent) hs
  have h₂ := Kernel.measurable_kernel_prodMk_left (κ := (Kernel.id : Kernel ℝ ℝ)) hs
  rw [Measure.add_apply, Measure.compProd_apply hs, Measure.compProd_apply hs,
    Measure.compProd_apply hs]
  have he (x : ℝ) : mix u v h x (Prod.mk x ⁻¹' s) =
      u * independent x (Prod.mk x ⁻¹' s) +
        v * (Kernel.id : Kernel ℝ ℝ) x (Prod.mk x ⁻¹' s) := by
    change (u • ν + v • Measure.dirac x) _ = _
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, Kernel.id_apply]
    rfl
  simp_rw [he]
  rw [lintegral_add_left (h₁.const_mul u), lintegral_const_mul _ h₁,
    lintegral_const_mul _ h₂]
  simp only [μ, lintegral_smul_measure, smul_eq_mul, scale u hu, scale v hv]

private lemma rectangles (u v : ℝ≥0∞) (h : u + v = 1) (hu : u ≠ 0) (hv : v ≠ 0)
    {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (μ ⊗ₘ mix u v h) (s ×ˢ t) = (μ ⊗ₘ independent) (s ×ˢ t) := by
  rw [joint u v h hu hv, Measure.add_apply, Measure.compProd_id,
    Measure.map_apply (hs.prod ht) measurable_diag.aemeasurable,
    diag_preimage_prod, Measure.compProd_apply_prod hs ht]
  simp only [independent, Kernel.const_apply, setLIntegral_const, μ, Measure.smul_apply,
    smul_eq_mul]
  by_cases hs₀ : ν s = 0
  · rw [measure_mono_null inter_subset_left hs₀, mul_zero, add_zero]
  by_cases ht₀ : ν t = 0
  · rw [measure_mono_null inter_subset_right ht₀, mul_zero, add_zero]
  rw [ENNReal.top_mul hs₀, ENNReal.mul_top ht₀, top_add]

private abbrev half := mix _ _ ENNReal.inv_two_add_inv_two

private abbrev third := mix _ _ ENNReal.inv_three_add_inv_three

private lemma half_joint : μ ⊗ₘ half = μ ⊗ₘ independent + μ ⊗ₘ Kernel.id :=
  joint _ _ _ (by simp) (by simp)

private lemma half_rectangles {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (μ ⊗ₘ half) (s ×ˢ t) = (μ ⊗ₘ independent) (s ×ˢ t) :=
  rectangles _ _ _ (by simp) (by simp) hs ht

example : (μ ⊗ₘ half).fst = (μ ⊗ₘ independent).fst ∧
    (μ ⊗ₘ half).snd = (μ ⊗ₘ independent).snd := by
  refine ⟨by rw [Measure.fst_compProd, Measure.fst_compProd], ?_⟩
  ext t ht
  rw [Measure.snd_apply ht, Measure.snd_apply ht, ← univ_prod]
  exact half_rectangles .univ ht

example : (μ ⊗ₘ independent) (diagonal ℝ) = 0 ∧ (μ ⊗ₘ half) (diagonal ℝ) = ∞ := by
  have hz : (μ ⊗ₘ independent) (diagonal ℝ) = 0 := by
    rw [Measure.compProd_apply measurableSet_diagonal]
    have h (x : ℝ) : independent x (Prod.mk x ⁻¹' diagonal ℝ) = 0 := by
      rw [independent, Kernel.const_apply, show Prod.mk x ⁻¹' diagonal ℝ = {x} from
        Set.ext fun _ ↦ eq_comm, measure_singleton]
    simp_rw [h, lintegral_zero]
  refine ⟨hz, ?_⟩
  rw [half_joint, Measure.add_apply, hz, zero_add, Measure.compProd_id,
    Measure.map_apply measurableSet_diagonal measurable_diag.aemeasurable,
    show Function.diag ⁻¹' diagonal ℝ = univ from eq_univ_of_forall fun _ ↦ rfl]
  simp [μ]

-- The two different positive weights reconstruct the same joint on all measurable sets.
example (x : ℝ) : half x ≠ third x := by
  intro he
  have h := congrArg (fun ρ : Measure ℝ ↦ ρ {x}) he
  have ha (u v : ℝ≥0∞) (huv : u + v = 1) : mix u v huv x {x} = v := by
    change (u • ν + v • Measure.dirac x) {x} = v
    simp
  have heq : (2 : ℝ≥0∞)⁻¹ = 3⁻¹ := by simpa only [half, third, ha] using h
  norm_num at heq

example : (μ ⊗ₘ half).IsCondKernel half ∧ (μ ⊗ₘ half).IsCondKernel third := by
  refine ⟨.of_compProd_eq (Measure.fst_compProd μ half) rfl,
    .of_compProd_eq (Measure.fst_compProd μ half) ?_⟩
  rw [half_joint]
  exact joint _ _ _ (by simp) (by simp)

end InfiniteDiagonal
