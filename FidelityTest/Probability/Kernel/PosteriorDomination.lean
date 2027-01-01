/-
Copyright (c) 2027 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Counterexamples.CondCDF
import Mathlib.Probability.Kernel.Posterior

/-!
# Posterior domination beyond s-finite data laws

The prior counts vertical fibers and puts the same probability law on each fiber.
Resampling the second coordinate preserves the law and gives a symmetric joint.
The uniform example has null singletons and no Dirac rows.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PosteriorDomination

variable (m : Measure ℝ) [IsProbabilityMeasure m]

def M := (Measure.count : Measure ℝ) ⊗ₘ Kernel.const ℝ m

def K : Kernel (ℝ × ℝ) (ℝ × ℝ) :=
  (Kernel.id ×ₖ Kernel.const ℝ m).prodMkRight ℝ

instance : IsMarkovKernel (K m) := by unfold K; infer_instance

lemma K_apply (p : ℝ × ℝ) : K m p = m.map (Prod.mk p.1) measurable_prodMk_left.aemeasurable := by
  rw [K, Kernel.prodMkRight_apply, Kernel.prod_apply, Kernel.id_apply,
    Measure.dirac_productBySections, Kernel.const_apply]

omit [IsProbabilityMeasure m] in
lemma M_apply {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    M m s = ∑' i, m (Prod.mk i ⁻¹' s) := by
  simp only [M, Measure.count_compProd_apply hs, Kernel.const_apply]

omit [IsProbabilityMeasure m] in
lemma M_inter {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) (i : ℝ) :
    M m (s ∩ (Prod.fst ⁻¹' {i})) = m (Prod.mk i ⁻¹' s) := by
  rw [M_apply m (hs.inter (measurable_fst (measurableSet_singleton i))), tsum_eq_single i]
  · simp [Set.preimage_preimage]
  · intro j hj
    simp [Set.preimage_preimage, hj]

instance : Semifinite (M m) where
  exists_subset_measure_lt_top s hs hp := by
    have h : ∃ i, m (Prod.mk i ⁻¹' s) ≠ 0 := by
      by_contra! he
      simp [M_apply m hs, he] at hp
    obtain ⟨i, hi⟩ := h
    refine ⟨_, inter_subset_left, hs.inter (measurable_fst (measurableSet_singleton i)), ?_⟩
    rw [M_inter m hs]
    exact ⟨pos_of_ne_zero hi, measure_lt_top _ _⟩

lemma M_not_sFinite : ¬ SFinite (M m) := by
  intro h
  apply Counterexample.CondCDF.not_sFinite_count
  rw [← show (M m).fst = Measure.count from Measure.fst_compProd _ _]
  infer_instance

lemma K_ac (p : ℝ × ℝ) : K m p ≪ M m := by
  apply Measure.absolutelyContinuous_of_le
  refine Measure.le_iff.2 fun s hs ↦ ?_
  rw [K_apply, Measure.map_apply hs measurable_prodMk_left.aemeasurable, ← M_inter m hs]
  exact measure_mono inter_subset_left

lemma joint_integral {f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂(M m ⊗ₘ K m) =
      ∫⁻ i, ∫⁻ u, ∫⁻ v, f ((i, u), (i, v)) ∂m ∂m ∂Measure.count := by
  rw [Measure.lintegral_compProd hf, M, Measure.lintegral_compProd hf.lintegral_kernel_prod_right']
  refine lintegral_congr fun i ↦ ?_
  rw [Kernel.const_apply]
  refine lintegral_congr fun u ↦ ?_
  rw [K_apply]
  exact lintegral_map (f := fun b ↦ f ((i, u), b)) (hf.comp measurable_prodMk_left)
    measurable_prodMk_left

lemma swap : (M m ⊗ₘ K m).map Prod.swap measurable_swap.aemeasurable = M m ⊗ₘ K m := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf measurable_swap, joint_integral m (f := fun a ↦ f a.swap)
    (hf.comp measurable_swap),
    joint_integral m hf]
  refine lintegral_congr fun i ↦ ?_
  exact lintegral_lintegral_swap (f := fun u v ↦ f ((i, v), (i, u)))
    (hf.comp ((measurable_const.prodMk measurable_snd).prodMk
      (measurable_const.prodMk measurable_fst))).aemeasurable

lemma stationary : K m ∘ₘ M m = M m := by
  rw [← fst_map_swap_compProd, swap, Measure.fst_compProd]

instance : ((M m ⊗ₘ K m).map Prod.swap measurable_swap.aemeasurable).HasUniqueCondKernel := by
  rw [swap]
  have hfst : (M m ⊗ₘ K m).fst = M m := Measure.fst_compProd _ _
  have : Semifinite (M m ⊗ₘ K m).fst := by rw [hfst]; infer_instance
  exact ⟨⟨K m, inferInstance, .of_compProd_eq hfst rfl⟩,
    fun η ξ _ _ _ _ ↦ Measure.IsCondKernel.ae_eq η ξ⟩

lemma mem : K m ∈ (K m)†(M m) := by
  apply mem_posterior_of_compProd_eq_of_isMarkovKernel
  rw [swap, Measure.compProd_congr_measure (stationary m)]

theorem acceptance :
    ¬ SFinite (K m ∘ₘ M m) ∧ K m ∈ (K m)†(M m) ∧
    (∀ᵐ b ∂(K m ∘ₘ M m), K m b ≪ M m) ∧ (∀ᵐ a ∂M m, K m a ≪ K m ∘ₘ M m) := by
  refine ⟨?_, mem m, ae_of_all _ (K_ac m), ?_⟩
  · rw [stationary]
    exact M_not_sFinite m
  · exact absolutelyContinuous_of_posterior (mem m) (ae_of_all _ (K_ac m))

lemma K_singleton [NullSingletonClass m] (p q : ℝ × ℝ) : K m p {q} = 0 := by
  rw [K_apply, Measure.map_apply (measurableSet_singleton q) measurable_prodMk_left.aemeasurable]
  exact (Set.subsingleton_singleton.preimage (Prod.mk_right_injective p.1)).measure_zero m

lemma K_ne_dirac [NullSingletonClass m] (p q : ℝ × ℝ) : K m p ≠ Measure.dirac q := by
  intro h
  have hq := K_singleton m p q
  simp [h] at hq

omit [IsProbabilityMeasure m] in
lemma M_singleton [NullSingletonClass m] (q : ℝ × ℝ) : M m {q} = 0 := by
  rw [M_apply m (measurableSet_singleton q)]
  exact ENNReal.tsum_eq_zero.2 fun i ↦
    (Set.subsingleton_singleton.preimage (Prod.mk_right_injective i)).measure_zero m

def uniform : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure uniform := ⟨by
  rw [uniform, Measure.restrict_apply_univ, Real.volume_Icc]
  simp⟩

instance : NullSingletonClass uniform := by unfold uniform; infer_instance

example : ¬ SFinite (K uniform ∘ₘ M uniform) ∧ K uniform ∈ (K uniform)†(M uniform) ∧
    (∀ᵐ b ∂(K uniform ∘ₘ M uniform), K uniform b ≪ M uniform) ∧
    (∀ᵐ a ∂M uniform, K uniform a ≪ K uniform ∘ₘ M uniform) := acceptance uniform

example : ∀ᵐ b ∂(K uniform ∘ₘ M uniform), K uniform b ≪ M uniform :=
  (absolutelyContinuous_posterior_iff (mem uniform)).2 (by
    rw [stationary]
    exact ae_of_all _ (K_ac uniform))

-- A representative may have arbitrary exceptional rows.
example {η : Kernel (ℝ × ℝ) (ℝ × ℝ)} (hη : η ∈ (K uniform)†(M uniform)) :
    ∀ᵐ b ∂(K uniform ∘ₘ M uniform), η b ≪ M uniform := by
  apply absolutelyContinuous_posterior_of_ac_comp hη
  rw [stationary]
  exact ae_of_all _ (K_ac uniform)

-- With zero forward rows the data law is zero, even for an infinite prior.
example (μ : Measure ℝ) {η : Kernel ℝ ℝ}
    [((μ ⊗ₘ (0 : Kernel ℝ ℝ)).map Prod.swap measurable_swap.aemeasurable).HasUniqueCondKernel]
    (hη : η ∈ (0 : Kernel ℝ ℝ)†μ) :
    ∀ᵐ b ∂((0 : Kernel ℝ ℝ) ∘ₘ μ), η b ≪ μ :=
  absolutelyContinuous_posterior_of_ac_comp hη (ae_of_all _ fun _ ↦
    Measure.AbsolutelyContinuous.zero _)

-- Each implication has its own countability assumption.
variable {Ω X : Type*} [SigmaAlgebra Ω] [SigmaAlgebra X] {μ : Measure Ω}
  {κ : Kernel Ω X} [IsFiniteKernel κ] {η : Kernel X Ω}
  [((μ ⊗ₘ κ).map Prod.swap measurable_swap.aemeasurable).HasUniqueCondKernel]

example [SigmaAlgebra.CountableOrCountablyGenerated Ω X] (hη : η ∈ κ†μ)
    (h : ∀ᵐ b ∂(κ ∘ₘ μ), η b ≪ μ) : ∀ᵐ a ∂μ, κ a ≪ κ ∘ₘ μ :=
  absolutelyContinuous_of_posterior hη h

example [SigmaAlgebra.CountableOrCountablyGenerated X Ω] (hη : η ∈ κ†μ)
    (h : ∀ᵐ a ∂μ, κ a ≪ κ ∘ₘ μ) : ∀ᵐ b ∂(κ ∘ₘ μ), η b ≪ μ :=
  absolutelyContinuous_posterior_of_ac_comp hη h

end PosteriorDomination
