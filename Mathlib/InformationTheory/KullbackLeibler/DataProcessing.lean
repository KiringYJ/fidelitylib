/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Lorenzo Luccioli
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp

import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.Convex.Deriv
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.RadonNikodym

/-!
# Data processing inequality for the Kullback-Leibler divergence

The data processing inequality is a way to express the intuition that applying a (possibly random)
transformation to random variables cannot increase the information they contain.

## Main statements

We prove three versions of the data processing inequality for the Kullback-Leibler divergence, for
measurable maps, restrictions to sub-sigma-algebras, and composition with Markov kernels.
Let `μ, ν` be finite measures on `𝓧`, with sigma-algebra `m𝓧`. Write `d` for any measurable
version of the derivative of `μ` with respect to `ν`.

* `klDiv_map_le`: `klDiv (μ.map g) (ν.map g) ≤ klDiv μ ν` for a measurable function `g`.
* `klDiv_trim_le`: `klDiv (μ.trim hm) (ν.trim hm) ≤ klDiv μ ν` for a sub-sigma-algebra `m` of `m𝓧`
  (with `hm : m ≤ m𝓧`).
* `klDiv_comp_right_le`: `klDiv (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ klDiv μ ν` for a Markov kernel `κ`.

-/

public section

open Real MeasureTheory Set ProbabilityTheory
open scoped ENNReal

namespace ConvexOn

variable {𝓧 𝓨 : Type*} {m m𝓧 : SigmaAlgebra 𝓧} {m𝓨 : SigmaAlgebra 𝓨}
  {μ ν : Measure 𝓧} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : ℝ → ℝ} {g : 𝓧 → 𝓨}
  {d r : 𝓧 → ℝ≥0∞} {e : 𝓨 → ℝ≥0∞}

omit [IsFiniteMeasure ν] in
/-- **Conditional Jensen inequality** for the Radon-Nikodym derivative: for a function `f` convex on
`[0, ∞)` and continuous at `0`, `f` of a conditional expectation of `fun x ↦ (d x).toReal` given `m`
is almost everywhere at most a conditional expectation of `fun x ↦ f (d x).toReal`. -/
lemma map_isCondExp_rnDeriv_le (hm : m ≤ m𝓧) (hf_cvx : ConvexOn ℝ (Ici 0) f)
    (hd : μ.IsRNDeriv ν d) (hf_cont_at : ContinuousWithinAt f (Ici 0) 0)
    (h_int : Integrable (fun x ↦ f (d x).toReal) ν) {G k : 𝓧 → ℝ}
    (hG : IsCondExp m ν (fun x ↦ (d x).toReal) G)
    (hk : IsCondExp m ν (fun x ↦ f (d x).toReal) k) :
    (fun x ↦ f (G x)) ≤ᵐ[ν] k :=
  hf_cvx.map_condExp_le hm (hf_cvx.continuousOn_Ici hf_cont_at).lowerSemicontinuousOn
    (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) isClosed_Ici
    (Measure.integrable_toReal_rnDeriv hd) h_int hG hk

omit [IsFiniteMeasure ν] in
/-- For a function `f` convex on `[0, ∞)` and continuous at `0`, `f` of the Radon-Nikodym derivative
of the pushforward measures by `g`, evaluated at `g x`, is almost everywhere at most a conditional
expectation of `fun x ↦ f (d x).toReal` given `g`. -/
lemma comp_rnDeriv_map_le (hμν : μ ≪ ν) (hg : Measurable g)
    (hd : μ.IsRNDeriv ν d) (he : (μ.map g).IsRNDeriv (ν.map g) e)
    (hf_cvx : ConvexOn ℝ (Ici 0) f)
    (hf_cont_at : ContinuousWithinAt f (Ici 0) 0)
    (h_int : Integrable (fun x ↦ f (d x).toReal) ν) {k : 𝓧 → ℝ}
    (hk : IsCondExp (m𝓨.comap g) ν (fun x ↦ f (d x).toReal) k) :
    (fun x ↦ f (e (g x)).toReal) ≤ᵐ[ν] k :=
  hf_cvx.map_isCondExp_rnDeriv_le hg.comap_le hd hf_cont_at h_int
    (isCondExp_toReal_rnDeriv_map hμν hg hd he) hk

lemma integrable_comp_rnDeriv_map (hμν : μ ≪ ν) (hg : Measurable g)
    (hd : μ.IsRNDeriv ν d) (he : (μ.map g).IsRNDeriv (ν.map g) e) (hf : StronglyMeasurable f)
    (hf_cvx : ConvexOn ℝ (Ici 0) f) (hf_cont_at : ContinuousWithinAt f (Ici 0) 0)
    (h_int : Integrable (fun x ↦ f (d x).toReal) ν) :
    Integrable (fun x ↦ f (e x).toReal) (ν.map g) := by
  have hme := he.measurable
  have hf_cont : ContinuousOn f (Ici 0) := hf_cvx.continuousOn_Ici hf_cont_at
  obtain ⟨c, c', h⟩ : ∃ c c', ∀ x, 0 ≤ x → c * x + c' ≤ f x :=
    hf_cvx.exists_affine_le_real isClosed_Ici hf_cont.lowerSemicontinuousOn
  obtain ⟨k, -, hk⟩ := exists_stronglyMeasurable_isCondExp hg.comap_le h_int
  rw [integrable_map_measure hg.aemeasurable
    (StronglyMeasurable.aestronglyMeasurable (by fun_prop))]
  refine integrable_of_le_of_le (f := fun x ↦ f (e (g x)).toReal)
    (g₁ := fun x ↦ c * (e (g x)).toReal + c') (g₂ := k)
    ?_ ?_ ?_ ?_ (hk.integrable h_int)
  · exact StronglyMeasurable.aestronglyMeasurable (by fun_prop)
  · exact ae_of_all _ (fun x ↦ h _ ENNReal.toReal_nonneg)
  · exact hf_cvx.comp_rnDeriv_map_le hμν hg hd he hf_cont_at h_int hk
  · exact (Integrable.const_mul ((isCondExp_toReal_rnDeriv_map hμν hg hd he).integrable
      (Measure.integrable_toReal_rnDeriv hd)) _).add (integrable_const _)

omit [IsFiniteMeasure ν] in
/-- For a function `f` convex on `[0, ∞)` and continuous at `0`, `f` of the Radon-Nikodym derivative
of the trimmed measures is almost everywhere at most a conditional expectation of
`fun x ↦ f (d x).toReal` given `m`. -/
lemma comp_rnDeriv_trim_le (hm : m ≤ m𝓧) (hμν : μ ≪ ν)
    (hd : μ.IsRNDeriv ν d) (hr : (μ.trim hm).IsRNDeriv (ν.trim hm) r)
    (hf_cvx : ConvexOn ℝ (Ici 0) f)
    (hf_cont_at : ContinuousWithinAt f (Ici 0) 0)
    (h_int : Integrable (fun x ↦ f (d x).toReal) ν) {k : 𝓧 → ℝ}
    (hk : IsCondExp m ν (fun x ↦ f (d x).toReal) k) :
    (fun x ↦ f (r x).toReal) ≤ᵐ[ν] k :=
  hf_cvx.map_isCondExp_rnDeriv_le hm hd hf_cont_at h_int
    (isCondExp_toReal_rnDeriv_trim hm hμν hd hr) hk

lemma integrable_comp_rnDeriv_trim (hm : m ≤ m𝓧) (hμν : μ ≪ ν)
    (hd : μ.IsRNDeriv ν d) (hr : (μ.trim hm).IsRNDeriv (ν.trim hm) r) (hf : StronglyMeasurable f)
    (hf_cvx : ConvexOn ℝ (Ici 0) f) (hf_cont_at : ContinuousWithinAt f (Ici 0) 0)
    (h_int : Integrable (fun x ↦ f (d x).toReal) ν) :
    Integrable (fun x ↦ f (r x).toReal) (ν.trim hm) := by
  simp only [trim_eq_map hm] at hr ⊢
  exact hf_cvx.integrable_comp_rnDeriv_map hμν (measurable_id'' hm) hd hr hf hf_cont_at h_int

/-- For a function `f` convex on `[0, ∞)` and continuous at `0`, `f` of a conditional expectation of
`fun x ↦ (d x).toReal` given `m` is integrable. -/
lemma integrable_comp_isCondExp_rnDeriv (hm : m ≤ m𝓧) (hμν : μ ≪ ν)
    (hd : μ.IsRNDeriv ν d) (hf : StronglyMeasurable f)
    (hf_cvx : ConvexOn ℝ (Ici 0) f) (hf_cont_at : ContinuousWithinAt f (Ici 0) 0)
    (h_int : Integrable (fun x ↦ f (d x).toReal) ν) {G : 𝓧 → ℝ}
    (hG : IsCondExp m ν (fun x ↦ (d x).toReal) G) :
    Integrable (fun x ↦ f (G x)) ν := by
  obtain ⟨r, hr⟩ := Measure.exists_isRNDeriv (μ.trim hm) (ν.trim hm)
  have h := integrable_of_integrable_trim hm
    (integrable_comp_rnDeriv_trim hm hμν hd hr hf hf_cvx hf_cont_at h_int)
  refine (integrable_congr ?_).mp h
  filter_upwards [(isCondExp_toReal_rnDeriv_trim hm hμν hd hr).ae_eq hm
    (Measure.integrable_toReal_rnDeriv hd) hG] with a ha
  rw [ha]

end ConvexOn

namespace InformationTheory

variable {𝓧 𝓨 : Type*} {m m𝓧 : SigmaAlgebra 𝓧} {m𝓨 : SigmaAlgebra 𝓨} {μ ν : Measure 𝓧}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] {g : 𝓧 → 𝓨}
  {d r : 𝓧 → ℝ≥0∞} {e : 𝓨 → ℝ≥0∞}

lemma integrable_llr_map (hd : μ.IsRNDeriv ν d) (hμν : μ ≪ ν) (hg : Measurable g)
    (he : (μ.map g).IsRNDeriv (ν.map g) e)
    (h_int : Integrable (fun x ↦ log (d x).toReal) μ) :
    Integrable (fun x ↦ log (e x).toReal) (μ.map g) := by
  rw [← integrable_klFun_rnDeriv_iff he (hμν.map hg)]
  refine convexOn_klFun.integrable_comp_rnDeriv_map hμν hg hd he (by fun_prop) (by fun_prop) ?_
  rwa [integrable_klFun_rnDeriv_iff hd hμν]

lemma integrable_klFun_rnDeriv_map (hg : Measurable g)
    (he : (μ.map g).IsRNDeriv (ν.map g) e)
    (hi : klDiv (μ.map g) (ν.map g) ≠ ∞) :
    Integrable (fun x ↦ klFun (e (g x)).toReal) ν := by
  obtain ⟨h, hi⟩ := (klDiv_ne_top_iff he).mp hi
  exact ((integrable_klFun_rnDeriv_iff he h).mpr hi).comp_measurable hg

lemma toReal_klDiv_map_of_ac (hμν : μ ≪ ν) (hg : Measurable g)
    (he : (μ.map g).IsRNDeriv (ν.map g) e)
    (hi : Integrable (fun x ↦ log (e x).toReal) (μ.map g)) :
    (klDiv (μ.map g) (ν.map g)).toReal =
      integral ν (fun x ↦ klFun (e (g x)).toReal)
        (((integrable_klFun_rnDeriv_iff he (hμν.map hg)).mpr hi).comp_measurable
          hg).bochnerIntegralExists := by
  have hf := (integrable_klFun_rnDeriv_iff he (hμν.map hg)).mpr hi
  rw [toReal_klDiv_eq_integral_klFun he (hμν.map hg) hi]
  exact integral_map hg.aemeasurable hf.aestronglyMeasurable
    (hf.comp_measurable hg).bochnerIntegralExists

lemma klDiv_map_of_ac (hμν : μ ≪ ν) (hg : Measurable g)
    (he : (μ.map g).IsRNDeriv (ν.map g) e)
    (hi : Integrable (fun x ↦ log (e x).toReal) (μ.map g)) :
    klDiv (μ.map g) (ν.map g) =
      ENNReal.ofReal (integral ν (fun x ↦ klFun (e (g x)).toReal)
        (((integrable_klFun_rnDeriv_iff he (hμν.map hg)).mpr hi).comp_measurable
          hg).bochnerIntegralExists) := by
  rw [← toReal_klDiv_map_of_ac hμν hg he hi,
    ENNReal.ofReal_toReal (klDiv_ne_top he (hμν.map hg) hi)]

lemma toReal_klDiv_trim_of_ac (hm : m ≤ m𝓧) (hμν : μ ≪ ν)
    (hr : (μ.trim hm).IsRNDeriv (ν.trim hm) r)
    (hi : klDiv (μ.trim hm) (ν.trim hm) ≠ ∞) :
    (klDiv (μ.trim hm) (ν.trim hm)).toReal =
      integral ν (fun x ↦ klFun (r x).toReal) (by
        simp only [trim_eq_map] at hr hi ⊢
        exact (integrable_klFun_rnDeriv_map (m𝓨 := m)
          (measurable_id'' hm) hr hi).bochnerIntegralExists) := by
  simp only [trim_eq_map] at hi hr ⊢
  rw [klDiv_ne_top_iff hr] at hi
  exact toReal_klDiv_map_of_ac (m𝓨 := m) hμν (measurable_id'' hm) hr hi.2

variable (μ ν) in
/-- **Data processing inequality** for the Kullback-Leibler divergence and measurable functions. -/
theorem klDiv_map_le (hg : Measurable g) : klDiv (μ.map g) (ν.map g) ≤ klDiv μ ν := by
  by_cases hμν : μ ≪ ν
  swap; · simp [hμν]
  obtain ⟨d, hd⟩ := Measure.exists_isRNDeriv μ ν
  obtain ⟨e, he⟩ := Measure.exists_isRNDeriv (μ.map g) (ν.map g)
  by_cases h_int : Integrable (fun x ↦ log (d x).toReal) μ
  swap; · simp [klDiv_of_not_integrable hd h_int]
  rw [klDiv_map_of_ac hμν hg he (integrable_llr_map hd hμν hg he h_int),
    klDiv_eq_integral_klFun hd,
    dite_eq_left ⟨hμν, h_int⟩]
  have hf : StronglyMeasurable klFun := by fun_prop
  have hf_cont : ContinuousWithinAt klFun (Ici 0) 0 := by fun_prop
  have h_int' : Integrable (fun x ↦ klFun (d x).toReal) ν := by
    rwa [integrable_klFun_rnDeriv_iff hd hμν]
  -- a conditional expectation of `fun x ↦ klFun (d x).toReal` given `g` has its integral
  obtain ⟨k, -, hk⟩ := exists_stronglyMeasurable_isCondExp hg.comap_le h_int'
  conv_rhs => rw [← hk.integral_eq h_int']
  gcongr 1
  exact integral_mono_ae
    ((convexOn_klFun.integrable_comp_rnDeriv_map hμν hg hd he hf hf_cont h_int').comp_measurable
      hg).bochnerIntegralExists (hk.integrable h_int').bochnerIntegralExists
    (convexOn_klFun.comp_rnDeriv_map_le hμν hg hd he hf_cont h_int' hk)

variable (μ ν) in
/-- **Data processing inequality** for the Kullback-Leibler divergence and sub-sigma-algebras. -/
theorem klDiv_trim_le (hm : m ≤ m𝓧) : klDiv (μ.trim hm) (ν.trim hm) ≤ klDiv μ ν := by
  simp_rw [trim_eq_map]
  exact klDiv_map_le μ ν (measurable_id'' hm)

variable (μ ν) in
/-- The **Data Processing Inequality** for the Kullback-Leibler divergence and a Markov kernel. -/
theorem klDiv_comp_right_le (κ : Kernel 𝓧 𝓨) [IsMarkovKernel κ] :
    klDiv (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ klDiv μ ν :=
  calc klDiv (κ ∘ₘ μ) (κ ∘ₘ ν)
  _ ≤ klDiv (μ ⊗ₘ κ) (ν ⊗ₘ κ) := by
    simp only [← Measure.snd_compProd]
    exact klDiv_map_le _ _ measurable_snd
  _ = klDiv μ ν := klDiv_compProd_left μ ν κ

end InformationTheory
