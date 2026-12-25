/-
Copyright (c) 2026 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel
-/
module

public import Mathlib.Analysis.BoundedVariation
public import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
public import Mathlib.MeasureTheory.VectorMeasure.Prod
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-!
# Integration by parts for vector measures associated to bounded variation functions

Consider two bounded variation functions `f` and `g`. We give several versions of the
integration by parts formula `∫_a^b f dg = f b * g b - f a * g a - ∫_a^b g df`.
Note that the formula as written is wrong in case of discontinuities : one should use left limits
and right limits, and pay attention as to whether `a` and `b` are included in the integrals.
Therefore, we give 4 versions, on `Icc` and `Ioc` and `Ico` and `Ioo`. They all follow
from a formula on a general set `s`, where the boundary contribution is the integral on `s`
of the vector measure associated to the bounded variation function `fg`.

## Main results

We denote by `f⁻ x` the left limit of `f` at `x`, and by `f⁺ x` its right limit.

* `vectorMeasure_bilinear_comp_eq` states that `d(fg) = g⁺ df + f⁻ dg`, for a general pairing
  function
* `setIntegral_Icc_leftLim_vectorMeasure_eq_sub` gives the equality
  `∫_[a, b] f⁻ dg = f⁺ b * g⁺ b - f⁻ a * g⁻ a - ∫_[a, b] g⁺ df`, for a general pairing function.
* There are also versions for `Ioc` and `Ico` and `Ioo`.
* There are also versions where the pairing is scalar multiplication. For instance, the `Icc`
  version is `setIntegral_Icc_leftLim_smul_vectorMeasure_eq_sub`.
* There are versions of all the previous statements using `f⁺` and `g⁻` instead. The names
  are the same, modulo the replacement of `leftLim` with `rightLim`.

-/


public section

open Filter Set MeasureTheory VectorMeasure
open scoped Topology ENNReal

namespace BoundedVariationOn

variable {α E F G M : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α]
  [SecondCountableTopology α] [SigmaAlgebra α] [BorelSpace α]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
  [PseudoEMetricSpace M]
  {μ : Measure α} {f : α → E}

/-- Two vector measures which agree on closed intervals are equal. -/
theorem _root_.MeasureTheory.VectorMeasure.ext_of_Icc
    (μ ν : VectorMeasure α E) (hμ : ∀ ⦃a b⦄, a ≤ b → μ (Icc a b) = ν (Icc a b)) : μ = ν := by
  rcases isEmpty_or_nonempty α with hα | hα
  · ext s hs
    have : s = ∅ := Subsingleton.elim _ _
    simp [this]
  apply VectorMeasure.ext_of_generateFrom _ _
    (BorelSpace.sigmaAlgebra_eq.trans (borel_eq_generateFrom_Icc α)) (isPiSystem_Icc id id); swap
  · rintro s ⟨l, u, hlu, rfl⟩
    exact hμ hlu
  obtain ⟨u, u_mono, hu⟩ : ∃ u : ℕ → α, Monotone u ∧ Tendsto u atTop atTop :=
    Filter.exists_seq_monotone_tendsto_atTop_atTop _
  obtain ⟨v, v_mono, hv⟩ : ∃ v : ℕ → α, Antitone v ∧ Tendsto v atTop atBot :=
    Filter.exists_seq_antitone_tendsto_atTop_atBot _
  have : ⋃ n, Icc (v n) (u n) = univ := by
    apply eq_univ_iff_forall.2 (fun x ↦ ?_)
    simp only [mem_iUnion, mem_Icc]
    exact ((tendsto_atBot.1 hv x).and (tendsto_atTop.1 hu x)).exists
  rw [← this]
  have M : Monotone (fun n ↦ Icc (v n) (u n)) := by
    intro m n hmn x hx
    grind [Monotone, Antitone]
  apply tendsto_nhds_unique (VectorMeasure.tendsto_vectorMeasure_iUnion_atTop_nat M (v := μ)
    (fun n ↦ measurableSet_Icc))
  have A a b : μ (Icc a b) = ν (Icc a b) := by
    rcases lt_or_ge b a with hab | hab
    · simp [hab]
    · exact hμ hab
  simp only [A]
  exact VectorMeasure.tendsto_vectorMeasure_iUnion_atTop_nat M (fun n ↦ measurableSet_Icc)

variable [NormedSpace ℝ E] [CompleteSpace E] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedSpace ℝ G]

@[simp] lemma rightLim_bilinear_comp
    {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α] {f : α → E} {g : α → F}
    (hf : BoundedVariationOn f univ) (hg : BoundedVariationOn g univ)
    (B : E →L[ℝ] F →L[ℝ] G) :
    (fun x ↦ B (f x) (g x)).rightLim = fun x ↦ B (f.rightLim x) (g.rightLim x) := by
  ext x
  rcases eq_or_neBot (𝓝[>] x) with hx | hx
  · simp [rightLim_eq_of_eq_bot _ hx]
  apply rightLim_eq_of_tendsto
  suffices H : Tendsto (fun x ↦ (f x, g x)) (𝓝[>] x) (𝓝 (f.rightLim x, g.rightLim x)) from
    (B.continuous₂.continuousAt (x := (f.rightLim x, g.rightLim x))).tendsto.comp H
  rw [nhds_prod_eq]
  exact Tendsto.prodMk (hf.tendsto_rightLim _) (hg.tendsto_rightLim _)

@[simp] lemma leftLim_bilinear_comp
    {α : Type*} [LinearOrder α] [TopologicalSpace α] [OrderTopology α] {f : α → E} {g : α → F}
    (hf : BoundedVariationOn f univ) (hg : BoundedVariationOn g univ)
    (B : E →L[ℝ] F →L[ℝ] G) :
    (fun x ↦ B (f x) (g x)).leftLim = fun x ↦ B (f.leftLim x) (g.leftLim x) := by
  ext x
  rcases eq_or_neBot (𝓝[<] x) with hx | hx
  · simp [leftLim_eq_of_eq_bot _ hx]
  apply leftLim_eq_of_tendsto
  suffices H : Tendsto (fun x ↦ (f x, g x)) (𝓝[<] x) (𝓝 (f.leftLim x, g.leftLim x)) from
    (B.continuous₂.continuousAt (x := (f.leftLim x, g.leftLim x))).tendsto.comp H
  rw [nhds_prod_eq]
  exact Tendsto.prodMk (hf.tendsto_leftLim _) (hg.tendsto_leftLim _)

variable [DenselyOrdered α] [CompactIccSpace α]
  {f : α → E} {g : α → F} {B : E →L[ℝ] F →L[ℝ] G} {s : Set α} {a b : α}

/-- The two boundary-corrected integrals agree, including existence in the original
target, by applying Fubini to the indicator of the triangle. -/
lemma hasIntegral_Icc_rightLim_sub_leftLim_iff
    (hf : BoundedVariationOn f univ) (hg : BoundedVariationOn g univ) {v : G} :
    (hf.vectorMeasure.restrict (Icc a b)).HasIntegral
        (fun x ↦ g.rightLim x - g.leftLim a) B.flip v ↔
      (hg.vectorMeasure.restrict (Icc a b)).HasIntegral
        (fun y ↦ f.rightLim b - f.leftLim y) B v := by
  refine hasIntegral_integral_smul_swap
    (f := fun x y ↦ (Icc a x).indicator (1 : α → ℝ) y) ?_ ?_ ?_
  · apply Integrable.of_bound _ 1
    · filter_upwards with ⟨x, y⟩
      simp [indicator]
      grind
    · apply Measurable.aestronglyMeasurable
      simp only [indicator, mem_Icc, Pi.one_apply]
      apply Measurable.piecewise ?_ (by fun_prop) (by fun_prop)
      apply MeasurableSet.inter <;> exact measurableSet_le (by fun_prop) (by fun_prop)
  · rw [variation_restrict measurableSet_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [hasIntegral_restrict_indicator_iff measurableSet_Icc measurableSet_Icc,
      show Icc a b ∩ Icc a x = Icc a x by grind]
    simpa [hx.1] using! HasIntegral.const_restrict (μ := hg.vectorMeasure)
      (B := ContinuousLinearMap.lsmul ℝ ℝ) (s := Icc a x) measurableSet_Icc (1 : ℝ)
  · rw [variation_restrict measurableSet_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have H : (hf.vectorMeasure.restrict (Icc a b)).HasIntegral
        ((Icc y b).indicator (1 : α → ℝ)) (ContinuousLinearMap.lsmul ℝ ℝ)
        (f.rightLim b - f.leftLim y) := by
      rw [hasIntegral_restrict_indicator_iff measurableSet_Icc measurableSet_Icc,
        show Icc a b ∩ Icc y b = Icc y b by grind]
      simpa [hy.2] using! HasIntegral.const_restrict (μ := hf.vectorMeasure)
        (B := ContinuousLinearMap.lsmul ℝ ℝ) (s := Icc y b) measurableSet_Icc (1 : ℝ)
    refine H.congrOn measurableSet_Icc fun x hx ↦ ?_
    simp [indicator]
    grind

variable [CompleteSpace G]

/-- Given bounded variation functions, the measure associated to their product is given by
`d (f * g) = f⁻ dg + g⁺ df`. Version for a general pairing instead of multiplication.
This is the most general version of the integration by parts formula for vector measures. -/
theorem vectorMeasure_bilinear_comp_eq
    (hf : BoundedVariationOn f univ) (hg : BoundedVariationOn g univ) :
    (hf.bilinear_comp hg B).vectorMeasure =
      hf.vectorMeasure.withDensity g.rightLim B.flip
        (HasDensity.of_integrable hg.rightLim.integrable) +
        hg.vectorMeasure.withDensity f.leftLim B
        (HasDensity.of_integrable hf.leftLim.integrable) := by
  apply VectorMeasure.ext_of_Icc _ _ (fun a b hab ↦ ?_)
  have hl := hasIntegral_withDensity (μ := hf.vectorMeasure) (B := B.flip)
    (HasDensity.of_integrable hg.rightLim.integrable) (s := Icc a b) measurableSet_Icc
  have hr := hasIntegral_withDensity (μ := hg.vectorMeasure) (B := B)
    (HasDensity.of_integrable hf.leftLim.integrable) (s := Icc a b) measurableSet_Icc
  have h₁ := hl.sub (HasIntegral.const_restrict measurableSet_Icc (g.leftLim a))
  have h₂ := (HasIntegral.const_restrict (μ := hg.vectorMeasure) (B := B)
    (s := Icc a b) measurableSet_Icc (f.rightLim b)).sub hr
  have he := ((hf.hasIntegral_Icc_rightLim_sub_leftLim_iff hg).mp h₁).unique h₂
  rw [sub_eq_iff_eq_add] at he
  rw [add_apply, he]
  simp [hab, hf, hg]
  abel

/-- Given bounded variation functions, the measure associated to their product is given by
`d (f * g) = f⁺ dg + g⁻ df`. Version for a general pairing instead of multiplication.
This is the most general version of the integration by parts formula for vector measures. -/
theorem vectorMeasure_bilinear_comp_eq'
    (hf : BoundedVariationOn f univ) (hg : BoundedVariationOn g univ) :
    (hf.bilinear_comp hg B).vectorMeasure =
      hf.vectorMeasure.withDensity g.leftLim B.flip
        (HasDensity.of_integrable hg.leftLim.integrable) +
        hg.vectorMeasure.withDensity f.rightLim B
        (HasDensity.of_integrable hf.rightLim.integrable) := by
  have : (hf.bilinear_comp hg B).vectorMeasure = (hg.bilinear_comp hf B.flip).vectorMeasure :=
    ext_of_Icc _ _ (fun a b hab ↦ by simp [hab])
  rw [this, hg.vectorMeasure_bilinear_comp_eq hf, add_comm, B.flip_flip]

-- The left and right limits of functions of bounded variation are integrable against
-- every finite measure. Use this fact only in the formulas below.
local macro_rules
  | `(tactic| vector_integral_exists) => `(tactic| (
      refine MeasureTheory.VectorMeasure.Integrable.integralExists _ ?_
      unfold MeasureTheory.VectorMeasure.Integrable
      apply BoundedVariationOn.integrable
      first | apply BoundedVariationOn.leftLim; assumption
            | apply BoundedVariationOn.rightLim; assumption))

/-- *Integration by parts* for Stieltjes vector measure, between `f.leftLim dg` and `g.rightLim df`.
Version with a general pairing function `B`, and over a general integration set `s`. -/
theorem setIntegral_leftLim_vectorMeasure_eq_sub
    (hf : BoundedVariationOn f univ) (hg : BoundedVariationOn g univ) (hs : MeasurableSet s) :
    ∫ᵛ x in s, f.leftLim x ∂[B; hg.vectorMeasure] = (hf.bilinear_comp hg B).vectorMeasure s
      - ∫ᵛ x in s, g.rightLim x ∂[B.flip; hf.vectorMeasure] := by
  rw [hf.vectorMeasure_bilinear_comp_eq hg]
  simp [VectorMeasure.withDensity_apply _ hs]

/-- *Integration by parts* for Stieltjes vector measure, between `f.rightLim dg` and `g.leftLim df`.
Version with a general pairing function `B`, and over a general integration set `s`. -/
theorem setIntegral_rightLim_vectorMeasure_eq_sub
    (hf : BoundedVariationOn f univ) (hg : BoundedVariationOn g univ) (hs : MeasurableSet s) :
    ∫ᵛ x in s, f.rightLim x ∂[B; hg.vectorMeasure] = (hf.bilinear_comp hg B).vectorMeasure s
      - ∫ᵛ x in s, g.leftLim x ∂[B.flip; hf.vectorMeasure] := by
  rw [hf.vectorMeasure_bilinear_comp_eq' hg]
  simp [VectorMeasure.withDensity_apply _ hs]

/-- *Integration by parts* for Stieltjes vector measure, between `f.leftLim dg` and `g.rightLim df`.
Version with a general pairing function `B`, over an interval `[a, b]`. -/
theorem setIntegral_Icc_leftLim_vectorMeasure_eq_sub
    (hf : BoundedVariationOn f univ) (hg : BoundedVariationOn g univ) (hab : a ≤ b) :
    ∫ᵛ x in Icc a b, f.leftLim x ∂[B; hg.vectorMeasure] =
      B (f.rightLim b) (g.rightLim b) - B (f.leftLim a) (g.leftLim a)
      - ∫ᵛ x in Icc a b, g.rightLim x ∂[B.flip; hf.vectorMeasure] := by
  rw [hf.setIntegral_leftLim_vectorMeasure_eq_sub hg measurableSet_Icc]
  simp [hab, hf, hg]

/-- *Integration by parts* for Stieltjes vector measure, between `f.rightLim dg` and `g.leftLim df`.
Version with a general pairing function `B`, over an interval `[a, b]`. -/
theorem setIntegral_Icc_rightLim_vectorMeasure_eq_sub
    (hf : BoundedVariationOn f univ) (hg : BoundedVariationOn g univ) (hab : a ≤ b) :
    ∫ᵛ x in Icc a b, f.rightLim x ∂[B; hg.vectorMeasure] =
      B (f.rightLim b) (g.rightLim b) - B (f.leftLim a) (g.leftLim a)
      - ∫ᵛ x in Icc a b, g.leftLim x ∂[B.flip; hf.vectorMeasure] := by
  rw [hf.setIntegral_rightLim_vectorMeasure_eq_sub hg measurableSet_Icc]
  simp [hab, hf, hg]

/-- *Integration by parts* for Stieltjes vector measure, between `f.leftLim dg` and `g.rightLim df`.
Version with a general pairing function `B`, over an interval `(a, b]`. -/
theorem setIntegral_Ioc_leftLim_vectorMeasure_eq_sub
    (hf : BoundedVariationOn f univ) (hg : BoundedVariationOn g univ) (hab : a ≤ b) :
    ∫ᵛ x in Ioc a b, f.leftLim x ∂[B; hg.vectorMeasure] =
      B (f.rightLim b) (g.rightLim b) - B (f.rightLim a) (g.rightLim a)
      - ∫ᵛ x in Ioc a b, g.rightLim x ∂[B.flip; hf.vectorMeasure] := by
  rw [hf.setIntegral_leftLim_vectorMeasure_eq_sub hg measurableSet_Ioc]
  simp [hab, hf, hg]

/-- *Integration by parts* for Stieltjes vector measure, between `f.rightLim dg` and `g.leftLim df`.
Version with a general pairing function `B`, over an interval `(a, b]`. -/
theorem setIntegral_Ioc_rightLim_vectorMeasure_eq_sub
    (hf : BoundedVariationOn f univ) (hg : BoundedVariationOn g univ) (hab : a ≤ b) :
    ∫ᵛ x in Ioc a b, f.rightLim x ∂[B; hg.vectorMeasure] =
      B (f.rightLim b) (g.rightLim b) - B (f.rightLim a) (g.rightLim a)
      - ∫ᵛ x in Ioc a b, g.leftLim x ∂[B.flip; hf.vectorMeasure] := by
  rw [hf.setIntegral_rightLim_vectorMeasure_eq_sub hg measurableSet_Ioc]
  simp [hab, hf, hg]

/-- *Integration by parts* for Stieltjes vector measure, between `f.leftLim dg` and `g.rightLim df`.
Version with a general pairing function `B`, over an interval `[a, b)`. -/
theorem setIntegral_Ico_leftLim_vectorMeasure_eq_sub
    (hf : BoundedVariationOn f univ) (hg : BoundedVariationOn g univ) (hab : a ≤ b) :
    ∫ᵛ x in Ico a b, f.leftLim x ∂[B; hg.vectorMeasure] =
      B (f.leftLim b) (g.leftLim b) - B (f.leftLim a) (g.leftLim a)
      - ∫ᵛ x in Ico a b, g.rightLim x ∂[B.flip; hf.vectorMeasure] := by
  rw [hf.setIntegral_leftLim_vectorMeasure_eq_sub hg measurableSet_Ico]
  simp [hab, hf, hg]

/-- *Integration by parts* for Stieltjes vector measure, between `f.rightLim dg` and `g.leftLim df`.
Version with a general pairing function `B`, over an interval `[a, b)`. -/
theorem setIntegral_Ico_rightLim_vectorMeasure_eq_sub
    (hf : BoundedVariationOn f univ) (hg : BoundedVariationOn g univ) (hab : a ≤ b) :
    ∫ᵛ x in Ico a b, f.rightLim x ∂[B; hg.vectorMeasure] =
      B (f.leftLim b) (g.leftLim b) - B (f.leftLim a) (g.leftLim a)
      - ∫ᵛ x in Ico a b, g.leftLim x ∂[B.flip; hf.vectorMeasure] := by
  rw [hf.setIntegral_rightLim_vectorMeasure_eq_sub hg measurableSet_Ico]
  simp [hab, hf, hg]

/-- *Integration by parts* for Stieltjes vector measure, between `f.leftLim dg` and `g.rightLim df`.
Version with a general pairing function `B`, over an interval `(a, b)`. -/
theorem setIntegral_Ioo_leftLim_vectorMeasure_eq_sub
    (hf : BoundedVariationOn f univ) (hg : BoundedVariationOn g univ) (hab : a < b) :
    ∫ᵛ x in Ioo a b, f.leftLim x ∂[B; hg.vectorMeasure] =
      B (f.leftLim b) (g.leftLim b) - B (f.rightLim a) (g.rightLim a)
      - ∫ᵛ x in Ioo a b, g.rightLim x ∂[B.flip; hf.vectorMeasure] := by
  rw [hf.setIntegral_leftLim_vectorMeasure_eq_sub hg measurableSet_Ioo]
  simp [hab, hf, hg]

/-- *Integration by parts* for Stieltjes vector measure, between `f.rightLim dg` and `g.leftLim df`.
Version with a general pairing function `B`, over an interval `(a, b)`. -/
theorem setIntegral_Ioo_rightLim_vectorMeasure_eq_sub
    (hf : BoundedVariationOn f univ) (hg : BoundedVariationOn g univ) (hab : a < b) :
    ∫ᵛ x in Ioo a b, f.rightLim x ∂[B; hg.vectorMeasure] =
      B (f.leftLim b) (g.leftLim b) - B (f.rightLim a) (g.rightLim a)
      - ∫ᵛ x in Ioo a b, g.leftLim x ∂[B.flip; hf.vectorMeasure] := by
  rw [hf.setIntegral_rightLim_vectorMeasure_eq_sub hg measurableSet_Ioo]
  simp [hab, hf, hg]

/-- *Integration by parts* for Stieltjes vector measure, between `f.leftLim dg` and `g.rightLim df`.
Version for scalar multiplication, over an interval `[a, b]`. -/
theorem setIntegral_Icc_leftLim_smul_vectorMeasure_eq_sub {f : α → ℝ}
    (hf : BoundedVariationOn f univ) (hg : BoundedVariationOn g univ) (hab : a ≤ b) :
    ∫ᵛ x in Icc a b, f.leftLim x ∂•hg.vectorMeasure =
      f.rightLim b • g.rightLim b - f.leftLim a • g.leftLim a
      - ∫ᵛ x in Icc a b, g.rightLim x ∂<• hf.vectorMeasure :=
  setIntegral_Icc_leftLim_vectorMeasure_eq_sub hf hg hab

/-- *Integration by parts* for Stieltjes vector measure, between `f.rightLim dg` and `g.leftLim df`.
Version for scalar multiplication, over an interval `[a, b]`. -/
theorem setIntegral_Icc_rightLim_smul_vectorMeasure_eq_sub {f : α → ℝ}
    (hf : BoundedVariationOn f univ) (hg : BoundedVariationOn g univ) (hab : a ≤ b) :
    ∫ᵛ x in Icc a b, f.rightLim x ∂•hg.vectorMeasure =
      f.rightLim b • g.rightLim b - f.leftLim a • g.leftLim a
      - ∫ᵛ x in Icc a b, g.leftLim x ∂<• hf.vectorMeasure :=
  setIntegral_Icc_rightLim_vectorMeasure_eq_sub hf hg hab

/-- *Integration by parts* for Stieltjes vector measure, between `f.leftLim dg` and `g.rightLim df`.
Version for scalar multiplication, over an interval `(a, b]`. -/
theorem setIntegral_Ioc_leftLim_smul_vectorMeasure_eq_sub {f : α → ℝ}
    (hf : BoundedVariationOn f univ) (hg : BoundedVariationOn g univ) (hab : a ≤ b) :
    ∫ᵛ x in Ioc a b, f.leftLim x ∂• hg.vectorMeasure =
      f.rightLim b • g.rightLim b - f.rightLim a • g.rightLim a
      - ∫ᵛ x in Ioc a b, g.rightLim x ∂<• hf.vectorMeasure :=
  setIntegral_Ioc_leftLim_vectorMeasure_eq_sub hf hg hab

/-- *Integration by parts* for Stieltjes vector measure, between `f.rightLim dg` and `g.leftLim df`.
Version for scalar multiplication, over an interval `(a, b]`. -/
theorem setIntegral_Ioc_rightLim_smul_vectorMeasure_eq_sub {f : α → ℝ}
    (hf : BoundedVariationOn f univ) (hg : BoundedVariationOn g univ) (hab : a ≤ b) :
    ∫ᵛ x in Ioc a b, f.rightLim x ∂• hg.vectorMeasure =
      f.rightLim b • g.rightLim b - f.rightLim a • g.rightLim a
      - ∫ᵛ x in Ioc a b, g.leftLim x ∂<• hf.vectorMeasure :=
  setIntegral_Ioc_rightLim_vectorMeasure_eq_sub hf hg hab

/-- *Integration by parts* for Stieltjes vector measure, between `f.leftLim dg` and `g.rightLim df`.
Version for scalar multiplication, over an interval `[a, b)`. -/
theorem setIntegral_Ico_leftLim_smul_vectorMeasure_eq_sub {f : α → ℝ}
    (hf : BoundedVariationOn f univ) (hg : BoundedVariationOn g univ) (hab : a ≤ b) :
    ∫ᵛ x in Ico a b, f.leftLim x ∂• hg.vectorMeasure =
      f.leftLim b • g.leftLim b - f.leftLim a • g.leftLim a
      - ∫ᵛ x in Ico a b, g.rightLim x ∂<• hf.vectorMeasure :=
  setIntegral_Ico_leftLim_vectorMeasure_eq_sub hf hg hab

/-- *Integration by parts* for Stieltjes vector measure, between `f.rightLim dg` and `g.leftLim df`.
Version for scalar multiplication, over an interval `[a, b)`. -/
theorem setIntegral_Ico_rightLim_smul_vectorMeasure_eq_sub {f : α → ℝ}
    (hf : BoundedVariationOn f univ) (hg : BoundedVariationOn g univ) (hab : a ≤ b) :
    ∫ᵛ x in Ico a b, f.rightLim x ∂• hg.vectorMeasure =
      f.leftLim b • g.leftLim b - f.leftLim a • g.leftLim a
      - ∫ᵛ x in Ico a b, g.leftLim x ∂<• hf.vectorMeasure :=
  setIntegral_Ico_rightLim_vectorMeasure_eq_sub hf hg hab

/-- *Integration by parts* for Stieltjes vector measure, between `f.leftLim dg` and `g.rightLim df`.
Version for scalar multiplication, over an interval `(a, b)`. -/
theorem setIntegral_Ioo_leftLim_smul_vectorMeasure_eq_sub {f : α → ℝ}
    (hf : BoundedVariationOn f univ) (hg : BoundedVariationOn g univ) (hab : a < b) :
    ∫ᵛ x in Ioo a b, f.leftLim x ∂• hg.vectorMeasure =
      f.leftLim b • g.leftLim b - f.rightLim a • g.rightLim a
      - ∫ᵛ x in Ioo a b, g.rightLim x ∂<• hf.vectorMeasure :=
  setIntegral_Ioo_leftLim_vectorMeasure_eq_sub hf hg hab

/-- *Integration by parts* for Stieltjes vector measure, between `f.rightLim dg` and `g.leftLim df`.
Version for scalar multiplication, over an interval `(a, b)`. -/
theorem setIntegral_Ioo_rightLim_smul_vectorMeasure_eq_sub {f : α → ℝ}
    (hf : BoundedVariationOn f univ) (hg : BoundedVariationOn g univ) (hab : a < b) :
    ∫ᵛ x in Ioo a b, f.rightLim x ∂• hg.vectorMeasure =
      f.leftLim b • g.leftLim b - f.rightLim a • g.rightLim a
      - ∫ᵛ x in Ioo a b, g.leftLim x ∂<• hf.vectorMeasure :=
  setIntegral_Ioo_rightLim_vectorMeasure_eq_sub hf hg hab

end BoundedVariationOn
