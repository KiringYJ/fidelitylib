/-
Copyright (c) 2027 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# A dominated kernel whose joint density cannot identify its rows

At each point `a` of the unit interval, condition a fair coin process on heads at `a`.
Each fixed measurable event sees this change at only countably many points, so the joint law
is the product. Yet every row changes, and every joint density misses almost every row.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory unitInterval

noncomputable section

namespace CylinderDensity

private abbrev Y := I → Bool

private def coin : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac true + Measure.dirac false)

private instance : IsProbabilityMeasure coin where
  measure_univ := by
    simp [coin]
    rw [← two_mul, ENNReal.mul_inv_cancel (by simp) (by simp)]

private abbrev law := Measure.infinitePi (fun _ : I ↦ coin)

private def heads (a : I) : Set Y := (fun y : Y ↦ y a) ⁻¹' {true}

private lemma measurable_heads (a : I) : MeasurableSet (heads a) :=
  (measurable_pi_apply a) (measurableSet_singleton _)

private lemma half (a : I) : law (heads a) = (2 : ℝ≥0∞)⁻¹ := by
  unfold heads law
  rw [← Measure.map_apply (measurableSet_singleton true) (measurable_pi_apply a).aemeasurable,
    Measure.infinitePi_map_eval]
  simp [coin]

private abbrev coord (a : I) : SigmaAlgebra Y :=
  (inferInstance : SigmaAlgebra Bool).comap (fun y : Y ↦ y a)

/-- Each measurable event uses only countably many coordinates. -/
private lemma support {B : Set Y} (hB : MeasurableSet B) :
    ∃ D : Set I, D.Countable ∧ B ∈ (⨆ i ∈ D, coord i) := by
  let m : SigmaAlgebra Y :=
    { carrier := {s | ∃ D : Set I, D.Countable ∧ s ∈ (⨆ i ∈ D, coord i)}
      isSigmaAlgebra := by
        constructor
        · exact ⟨∅, countable_empty, SigmaAlgebra.empty_mem _⟩
        · rintro s ⟨D, hD, hs⟩
          exact ⟨D, hD, SigmaAlgebra.compl_mem _ hs⟩
        · intro f hf
          change ∀ n, ∃ D : Set I, D.Countable ∧ f n ∈ (⨆ i ∈ D, coord i) at hf
          choose D hD hd using hf
          refine ⟨⋃ n, D n, countable_iUnion hD, SigmaAlgebra.iUnion_mem _ fun n ↦ ?_⟩
          have h : (⨆ i ∈ D n, coord i) ≤ ⨆ i ∈ ⋃ k, D k, coord i :=
            iSup₂_le fun i hi ↦ le_iSup₂_of_le i (mem_iUnion_of_mem n hi) le_rfl
          exact h (hd n) }
  have h : (⨆ i, coord i) ≤ m := by
    refine iSup_le fun i s hs ↦ ⟨{i}, countable_singleton i, ?_⟩
    exact (le_iSup₂_of_le i (mem_singleton i) (le_refl (coord i)) :
      coord i ≤ ⨆ j ∈ ({i} : Set I), coord j) hs
  exact h hB

private def row (a : I) := (2 : ℝ≥0∞) • law.restrict (heads a)

private lemma exceptional {B : Set Y} (hB : MeasurableSet B) :
    Set.Countable {a | law B ≠ row a B} := by
  obtain ⟨D, hD, hd⟩ := support hB
  have hi : iIndep coord law :=
    (iIndepFun_infinitePi (P := fun _ : I ↦ coin) (X := fun _ ↦ id)
      (fun _ ↦ measurable_id)).iIndep
  have hl : ∀ i, coord i ≤ (inferInstance : SigmaAlgebra Y) :=
    fun i ↦ le_iSup coord i
  refine hD.mono fun a ha ↦ by_contra fun h ↦ ha ?_
  have hind := indep_iSup_of_disjoint hl hi (show Disjoint D {a} by simp [h])
  have hh : heads a ∈ (⨆ i ∈ ({a} : Set I), coord i) := by
    simp only [iSup_singleton]
    exact ⟨{true}, measurableSet_singleton _, rfl⟩
  rw [row, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hB,
    (Indep_iff _ _ _).mp hind B (heads a) hd hh, half, mul_left_comm,
    ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]

private def κ : Kernel I Y :=
  ⟨row, Measure.measurable_of_measurable_coe _ fun _ hB ↦
    measurable_const.measurable_of_countable_ne (exceptional hB)⟩

private instance : IsMarkovKernel κ where
  isProbabilityMeasure a := by
    constructor
    change row a univ = 1
    rw [row, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, half,
      ENNReal.mul_inv_cancel (by simp) (by simp)]

example (a : I) : κ a ≪ law :=
  Measure.absolutelyContinuous_restrict.smul_left (2 : ℝ≥0∞)

example (a : I) : κ a = law.withDensity ((heads a).indicator fun _ ↦ 2) := by
  rw [withDensity_indicator (measurable_heads a), withDensity_const]
  rfl

private lemma differs (a : I) : κ a ≠ law := by
  intro h
  have e : row a (heads a) = law (heads a) := congrArg (fun μ : Measure Y ↦ μ (heads a)) h
  rw [row, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (measurable_heads a),
    inter_self, half, ENNReal.mul_inv_cancel (by simp) (by simp)] at e
  exact (ENNReal.inv_lt_one.mpr (by simp : (1 : ℝ≥0∞) < 2)).ne e.symm

private lemma joint : (volume : Measure I) ⊗ₘ κ = volume.prod law := by
  apply Measure.ext_prod
  intro s t hs ht
  have h : (fun a ↦ law t) =ᵐ[(volume : Measure I)] fun a ↦ κ a t :=
    ae_iff.mpr ((exceptional ht).measure_zero _)
  rw [Measure.compProd_apply_prod hs ht, Measure.prod_prod s t hs ht,
    ← lintegral_congr_ae (ae_restrict_of_ae h), setLIntegral_const, mul_comm]

example : κ ∘ₘ (volume : Measure I) = law := by
  rw [← Measure.snd_compProd, joint, Measure.snd_prod, measure_univ, one_smul]

example (r : I × Y → ℝ≥0∞) (hr : Measurable r)
    (hd : ((volume : Measure I).prod law).withDensity r = volume ⊗ₘ κ) :
    ∀ᵐ a ∂(volume : Measure I), κ a ≠ law.withDensity (fun y ↦ r (a, y)) := by
  have he : r =ᵐ[(volume : Measure I).prod law] fun _ ↦ 1 :=
    (withDensity_eq_iff_of_sigmaFinite hr.aemeasurable measurable_const.aemeasurable).mp
      (by rw [hd, joint, withDensity_const, one_smul])
  rw [Measure.prod_eq_productBySections (volume : Measure I) law] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he] with a ha
  rw [withDensity_congr_ae ha, withDensity_const, one_smul]
  exact differs a

end CylinderDensity
