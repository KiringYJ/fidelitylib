/-
Copyright (c) 2021 Anatole Dedecker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anatole Dedecker, Bhavik Mehta
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Exhaustion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Improper integrals and limits of antiderivatives

The almost everywhere cover and tail theorems in
`Mathlib.MeasureTheory.Integral.Exhaustion` relate integrals on rays to limits on bounded
intervals. Here a limit of the antiderivative determines the value of the integral of
its derivative. Substitution and integration by parts also record their target domains.
-/

public section

open MeasureTheory Filter Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace MeasureTheory

open Real

open scoped Interval

section IoiFTC

variable {E : Type*} {f f' : ℝ → E} {g g' : ℝ → ℝ} {a l : ℝ} {m : E} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- If the derivative of a function defined on the real line is integrable close to `+∞`, then
the function has a limit at `+∞`. -/
theorem tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi [CompleteSpace E]
    (hderiv : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x) (f'int : IntegrableOn f' (Ioi a)) :
    Tendsto f atTop (𝓝 (limUnder atTop f)) := by
  obtain ⟨b, hb⟩ := exists_gt a
  have hi := (f'int.mono_set (Ioi_subset_Ioi hb.le)).integrable
  have ht : Tendsto (fun x ↦ f x - f b) atTop (𝓝 (L1.integral (hi.toL1 f'))) := by
    refine intervalIntegral_tendsto_integral_Ioi b hi.hasBochnerIntegral tendsto_id ?_
    filter_upwards [Ici_mem_atTop b] with x hx
    have hle : b ≤ x := hx
    refine intervalIntegral.hasIntervalIntegral_of_hasDerivAt ?_ ?_
    · rw [uIcc_of_le hle]
      exact fun y hy ↦ hderiv y (hb.trans_le hy.1)
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
      exact f'int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hb.le))
  exact tendsto_nhds_limUnder ⟨_, by simpa using ht.add_const (f b)⟩

open UniformSpace in
/-- If a function and its derivative are integrable on `(a, +∞)`, then the function tends to zero
at `+∞`. -/
theorem tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (hderiv : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x)
    (f'int : IntegrableOn f' (Ioi a)) (fint : IntegrableOn f (Ioi a)) :
    Tendsto f atTop (𝓝 0) := by
  let F : E →L[ℝ] Completion E := Completion.toComplL
  have Fderiv : ∀ x ∈ Ioi a, HasDerivAt (F ∘ f) (F (f' x)) x :=
    fun x hx ↦ F.hasFDerivAt.comp_hasDerivAt _ (hderiv x hx)
  have Fint : IntegrableOn (F ∘ f) (Ioi a) := by apply F.integrable_comp fint
  have F'int : IntegrableOn (F ∘ f') (Ioi a) := by apply F.integrable_comp f'int
  have A : Tendsto (F ∘ f) atTop (𝓝 (limUnder atTop (F ∘ f))) := by
    apply tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi Fderiv F'int
  have B : limUnder atTop (F ∘ f) = F 0 := by
    have : IntegrableAtFilter (F ∘ f) atTop := by exact ⟨Ioi a, Ioi_mem_atTop _, Fint⟩
    apply IntegrableAtFilter.eq_zero_of_tendsto this ?_ A
    intro s hs
    rcases mem_atTop_sets.1 hs with ⟨b, hb⟩
    rw [← top_le_iff, ← volume_Ici (a := b)]
    exact measure_mono hb
  rwa [B, ← IsEmbedding.tendsto_nhds_iff] at A
  exact (Completion.isUniformEmbedding_coe E).isEmbedding

/-- The integral of the derivative on a ray is the difference of the endpoint
values. The limit at infinity supplies a target-valued witness even without completeness. -/
theorem hasBochnerIntegral_Ioi_of_hasDerivAt_of_tendsto
    (hcont : ContinuousWithinAt f (Ici a) a)
    (hderiv : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x) (f'int : IntegrableOn f' (Ioi a))
    (hf : Tendsto f atTop (𝓝 m)) :
    HasBochnerIntegral f' (m - f a) (volume.restrict (Ioi a)) := by
  have hc : ContinuousOn f (Ici a) := by
    intro x hx
    rcases hx.out.eq_or_lt with rfl | hx
    · exact hcont
    · exact (hderiv x hx).continuousAt.continuousWithinAt
  refine (aecover_Iic tendsto_id).hasBochnerIntegral_of_tendsto f'int ?_
    (hf.sub_const (f a))
  filter_upwards [Ici_mem_atTop a] with x hx
  have hle : a ≤ x := hx
  rw [Measure.restrict_restrict measurableSet_Iic, inter_comm]
  apply (hasIntervalIntegral_iff_of_le hle).mp
  refine intervalIntegral.hasIntervalIntegral_of_hasDerivAt_of_le hle
    (hc.mono Icc_subset_Ici_self) (fun y hy ↦ hderiv y hy.1) ?_
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
  exact f'int.mono_set (fun y hy ↦ hy.1)

theorem integral_Ioi_of_hasDerivAt_of_tendsto
    (hcont : ContinuousWithinAt f (Ici a) a)
    (hderiv : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x) (f'int : IntegrableOn f' (Ioi a))
    (hf : Tendsto f atTop (𝓝 m)) :
    integral (volume.restrict (Ioi a)) f'
      (hasBochnerIntegral_Ioi_of_hasDerivAt_of_tendsto
         hcont hderiv f'int hf).bochnerIntegralExists =
        m - f a :=
  (hasBochnerIntegral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv f'int hf).integral_eq

theorem hasBochnerIntegral_Ioi_of_hasDerivAt_of_tendsto'
    (hderiv : ∀ x ∈ Ici a, HasDerivAt f (f' x) x)
    (f'int : IntegrableOn f' (Ioi a)) (hf : Tendsto f atTop (𝓝 m)) :
    HasBochnerIntegral f' (m - f a) (volume.restrict (Ioi a)) :=
  hasBochnerIntegral_Ioi_of_hasDerivAt_of_tendsto
    (hderiv a self_mem_Ici).continuousAt.continuousWithinAt
    (fun x hx ↦ hderiv x hx.out.le) f'int hf

theorem integral_Ioi_of_hasDerivAt_of_tendsto'
    (hderiv : ∀ x ∈ Ici a, HasDerivAt f (f' x) x)
    (f'int : IntegrableOn f' (Ioi a)) (hf : Tendsto f atTop (𝓝 m)) :
    integral (volume.restrict (Ioi a)) f'
      (hasBochnerIntegral_Ioi_of_hasDerivAt_of_tendsto'
         hderiv f'int hf).bochnerIntegralExists = m - f a :=
  (hasBochnerIntegral_Ioi_of_hasDerivAt_of_tendsto' hderiv f'int hf).integral_eq

theorem _root_.HasCompactSupport.hasBochnerIntegral_Ioi_deriv (hf : ContDiff ℝ 1 f)
    (h2f : HasCompactSupport f) (b : ℝ) :
    HasBochnerIntegral (deriv f) (-f b) (volume.restrict (Ioi b)) := by
  have hi : Integrable (deriv f) volume :=
    (hf.continuous_deriv le_rfl).integrable_of_hasCompactSupport h2f.deriv
  have ht : Tendsto f atTop (𝓝 0) := by
    rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at h2f
    exact (h2f.filter_mono _root_.atTop_le_cocompact).tendsto
  simpa using hasBochnerIntegral_Ioi_of_hasDerivAt_of_tendsto' (a := b)
    (fun x _ ↦ (hf.differentiable one_ne_zero x).hasDerivAt) hi.integrableOn ht

theorem _root_.HasCompactSupport.integral_Ioi_deriv_eq (hf : ContDiff ℝ 1 f)
    (h2f : HasCompactSupport f) (b : ℝ) :
    integral (volume.restrict (Ioi b)) (deriv f)
      (h2f.hasBochnerIntegral_Ioi_deriv hf b).bochnerIntegralExists = -f b :=
  (h2f.hasBochnerIntegral_Ioi_deriv hf b).integral_eq

theorem integrableOn_Ioi_deriv_of_nonneg (hcont : ContinuousWithinAt g (Ici a) a)
    (hderiv : ∀ x ∈ Ioi a, HasDerivAt g (g' x) x) (g'pos : ∀ x ∈ Ioi a, 0 ≤ g' x)
    (hg : Tendsto g atTop (𝓝 l)) : IntegrableOn g' (Ioi a) := by
  have hcont : ContinuousOn g (Ici a) := by
    intro x hx
    rcases hx.out.eq_or_lt with rfl | hx
    · exact hcont
    · exact (hderiv x hx).continuousAt.continuousWithinAt
  have hi (x : ℝ) : IntegrableOn g' (Ioc a x) := by
    exact intervalIntegral.integrableOn_deriv_of_nonneg (hcont.mono Icc_subset_Ici_self)
      (fun y hy ↦ hderiv y hy.1) fun y hy ↦ g'pos y hy.1
  refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto (l - g a) a hi tendsto_id
    ?_ (hg.sub_const (g a))
  filter_upwards [Ioi_mem_atTop a] with x hx
  have hax : a ≤ x := le_of_lt hx
  have hv := intervalIntegral.hasIntervalIntegral_of_hasDerivAt_of_le hax
    (hcont.mono Icc_subset_Ici_self) (fun y hy ↦ hderiv y hy.1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hax).mpr (hi x))
  refine hv.congr_ae ?_
  rw [Set.uIoc_of_le hax]
  exact (ae_restrict_mem measurableSet_Ioc).mono fun y hy ↦
    (Real.norm_of_nonneg (g'pos y hy.1)).symm

theorem integrableOn_Ioi_deriv_of_nonneg' (hderiv : ∀ x ∈ Ici a, HasDerivAt g (g' x) x)
    (g'pos : ∀ x ∈ Ioi a, 0 ≤ g' x) (hg : Tendsto g atTop (𝓝 l)) : IntegrableOn g' (Ioi a) := by
  refine integrableOn_Ioi_deriv_of_nonneg ?_ (fun x hx => hderiv x hx.out.le) g'pos hg
  exact (hderiv a self_mem_Ici).continuousAt.continuousWithinAt
theorem integral_Ioi_of_hasDerivAt_of_nonneg (hcont : ContinuousWithinAt g (Ici a) a)
    (hderiv : ∀ x ∈ Ioi a, HasDerivAt g (g' x) x) (g'pos : ∀ x ∈ Ioi a, 0 ≤ g' x)
    (hg : Tendsto g atTop (𝓝 l)) :
    integral (volume.restrict (Ioi a)) g' (Integrable.bochnerIntegralExists
      (integrableOn_Ioi_deriv_of_nonneg hcont hderiv g'pos hg)) = l - g a :=
  integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    (integrableOn_Ioi_deriv_of_nonneg hcont hderiv g'pos hg) hg
theorem integral_Ioi_of_hasDerivAt_of_nonneg' (hderiv : ∀ x ∈ Ici a, HasDerivAt g (g' x) x)
    (g'pos : ∀ x ∈ Ioi a, 0 ≤ g' x) (hg : Tendsto g atTop (𝓝 l)) :
    integral (volume.restrict (Ioi a)) g' (Integrable.bochnerIntegralExists
      (integrableOn_Ioi_deriv_of_nonneg' hderiv g'pos hg)) = l - g a :=
  integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_Ioi_deriv_of_nonneg' hderiv g'pos hg)
    hg
theorem integrableOn_Ioi_deriv_of_nonpos (hcont : ContinuousWithinAt g (Ici a) a)
    (hderiv : ∀ x ∈ Ioi a, HasDerivAt g (g' x) x) (g'neg : ∀ x ∈ Ioi a, g' x ≤ 0)
    (hg : Tendsto g atTop (𝓝 l)) : IntegrableOn g' (Ioi a) := by
  apply integrable_neg_iff.1
  exact integrableOn_Ioi_deriv_of_nonneg hcont.neg (fun x hx => (hderiv x hx).neg)
    (fun x hx => neg_nonneg_of_nonpos (g'neg x hx)) hg.neg
theorem integrableOn_Ioi_deriv_of_nonpos' (hderiv : ∀ x ∈ Ici a, HasDerivAt g (g' x) x)
    (g'neg : ∀ x ∈ Ioi a, g' x ≤ 0) (hg : Tendsto g atTop (𝓝 l)) : IntegrableOn g' (Ioi a) := by
  refine integrableOn_Ioi_deriv_of_nonpos ?_ (fun x hx ↦ hderiv x hx.out.le) g'neg hg
  exact (hderiv a self_mem_Ici).continuousAt.continuousWithinAt
theorem integral_Ioi_of_hasDerivAt_of_nonpos (hcont : ContinuousWithinAt g (Ici a) a)
    (hderiv : ∀ x ∈ Ioi a, HasDerivAt g (g' x) x) (g'neg : ∀ x ∈ Ioi a, g' x ≤ 0)
    (hg : Tendsto g atTop (𝓝 l)) :
    integral (volume.restrict (Ioi a)) g' (Integrable.bochnerIntegralExists
      (integrableOn_Ioi_deriv_of_nonpos hcont hderiv g'neg hg)) = l - g a :=
  integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    (integrableOn_Ioi_deriv_of_nonpos hcont hderiv g'neg hg) hg
theorem integral_Ioi_of_hasDerivAt_of_nonpos' (hderiv : ∀ x ∈ Ici a, HasDerivAt g (g' x) x)
    (g'neg : ∀ x ∈ Ioi a, g' x ≤ 0) (hg : Tendsto g atTop (𝓝 l)) :
    integral (volume.restrict (Ioi a)) g' (Integrable.bochnerIntegralExists
      (integrableOn_Ioi_deriv_of_nonpos' hderiv g'neg hg)) = l - g a :=
  integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_Ioi_deriv_of_nonpos' hderiv g'neg hg)
    hg

end IoiFTC

section IicFTC

variable {E : Type*} {f f' : ℝ → E} {a : ℝ} {m : E} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- If the derivative of a function defined on the real line is integrable close to `-∞`, then
the function has a limit at `-∞`. -/
theorem tendsto_limUnder_of_hasDerivAt_of_integrableOn_Iic [CompleteSpace E]
    (hderiv : ∀ x ∈ Iic a, HasDerivAt f (f' x) x) (f'int : IntegrableOn f' (Iic a)) :
    Tendsto f atBot (𝓝 (limUnder atBot f)) := by
  suffices ∃ a, Tendsto f atBot (𝓝 a) from tendsto_nhds_limUnder this
  let g := f ∘ (fun x ↦ -x)
  have hdg : ∀ x ∈ Ioi (-a), HasDerivAt g (-f' (-x)) x := by
    intro x hx
    have : -x ∈ Iic a := by grind
    simpa using HasDerivAt.scomp x (hderiv (-x) this) (hasDerivAt_neg' x)
  have L : Tendsto g atTop (𝓝 (limUnder atTop g)) := by
    apply tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi hdg
    exact ((MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg _)
      (Homeomorph.neg ℝ).measurableEmbedding).2 f'int.neg).mono_set (by simp)
  refine ⟨limUnder atTop g, ?_⟩
  have : Tendsto (fun x ↦ g (-x)) atBot (𝓝 (limUnder atTop g)) := L.comp tendsto_neg_atBot_atTop
  simpa [g] using this

open UniformSpace in
/-- If a function and its derivative are integrable on `(-∞, a]`, then the function tends to zero
at `-∞`. -/
theorem tendsto_zero_of_hasDerivAt_of_integrableOn_Iic
    (hderiv : ∀ x ∈ Iic a, HasDerivAt f (f' x) x)
    (f'int : IntegrableOn f' (Iic a)) (fint : IntegrableOn f (Iic a)) :
    Tendsto f atBot (𝓝 0) := by
  let F : E →L[ℝ] Completion E := Completion.toComplL
  have Fderiv : ∀ x ∈ Iic a, HasDerivAt (F ∘ f) (F (f' x)) x :=
    fun x hx ↦ F.hasFDerivAt.comp_hasDerivAt _ (hderiv x hx)
  have Fint : IntegrableOn (F ∘ f) (Iic a) := by apply F.integrable_comp fint
  have F'int : IntegrableOn (F ∘ f') (Iic a) := by apply F.integrable_comp f'int
  have A : Tendsto (F ∘ f) atBot (𝓝 (limUnder atBot (F ∘ f))) := by
    apply tendsto_limUnder_of_hasDerivAt_of_integrableOn_Iic Fderiv F'int
  have B : limUnder atBot (F ∘ f) = F 0 := by
    have : IntegrableAtFilter (F ∘ f) atBot := by exact ⟨Iic a, Iic_mem_atBot _, Fint⟩
    apply IntegrableAtFilter.eq_zero_of_tendsto this ?_ A
    intro s hs
    rcases mem_atBot_sets.1 hs with ⟨b, hb⟩
    apply le_antisymm (le_top)
    rw [← volume_Iic (a := b)]
    exact measure_mono hb
  rwa [B, ← IsEmbedding.tendsto_nhds_iff] at A
  exact (Completion.isUniformEmbedding_coe E).isEmbedding

/-- The integral of the derivative on a ray is the difference of the endpoint
values. The limit at infinity supplies a target-valued witness even without completeness. -/
theorem hasBochnerIntegral_Iic_of_hasDerivAt_of_tendsto
    (hcont : ContinuousWithinAt f (Iic a) a)
    (hderiv : ∀ x ∈ Iio a, HasDerivAt f (f' x) x) (f'int : IntegrableOn f' (Iic a))
    (hf : Tendsto f atBot (𝓝 m)) :
    HasBochnerIntegral f' (f a - m) (volume.restrict (Iic a)) := by
  have hc : ContinuousOn f (Iic a) := by
    intro x hx
    rcases hx.out.eq_or_lt with rfl | hx
    · exact hcont
    · exact (hderiv x hx).continuousAt.continuousWithinAt
  refine (aecover_Ioi tendsto_id).hasBochnerIntegral_of_tendsto f'int ?_
    (hf.const_sub (f a))
  filter_upwards [Iic_mem_atBot a] with x hx
  have hle : x ≤ a := hx
  rw [Measure.restrict_restrict measurableSet_Ioi]
  apply (hasIntervalIntegral_iff_of_le hle).mp
  refine intervalIntegral.hasIntervalIntegral_of_hasDerivAt_of_le hle
    (hc.mono Icc_subset_Iic_self) (fun y hy ↦ hderiv y hy.2) ?_
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
  exact f'int.mono_set (fun y hy ↦ hy.2)

theorem integral_Iic_of_hasDerivAt_of_tendsto
    (hcont : ContinuousWithinAt f (Iic a) a)
    (hderiv : ∀ x ∈ Iio a, HasDerivAt f (f' x) x) (f'int : IntegrableOn f' (Iic a))
    (hf : Tendsto f atBot (𝓝 m)) :
    integral (volume.restrict (Iic a)) f'
      (hasBochnerIntegral_Iic_of_hasDerivAt_of_tendsto
         hcont hderiv f'int hf).bochnerIntegralExists =
        f a - m :=
  (hasBochnerIntegral_Iic_of_hasDerivAt_of_tendsto hcont hderiv f'int hf).integral_eq

theorem hasBochnerIntegral_Iic_of_hasDerivAt_of_tendsto'
    (hderiv : ∀ x ∈ Iic a, HasDerivAt f (f' x) x)
    (f'int : IntegrableOn f' (Iic a)) (hf : Tendsto f atBot (𝓝 m)) :
    HasBochnerIntegral f' (f a - m) (volume.restrict (Iic a)) :=
  hasBochnerIntegral_Iic_of_hasDerivAt_of_tendsto
    (hderiv a self_mem_Iic).continuousAt.continuousWithinAt
    (fun x hx ↦ hderiv x hx.out.le) f'int hf

theorem integral_Iic_of_hasDerivAt_of_tendsto'
    (hderiv : ∀ x ∈ Iic a, HasDerivAt f (f' x) x)
    (f'int : IntegrableOn f' (Iic a)) (hf : Tendsto f atBot (𝓝 m)) :
    integral (volume.restrict (Iic a)) f'
      (hasBochnerIntegral_Iic_of_hasDerivAt_of_tendsto'
         hderiv f'int hf).bochnerIntegralExists = f a - m :=
  (hasBochnerIntegral_Iic_of_hasDerivAt_of_tendsto' hderiv f'int hf).integral_eq

theorem _root_.HasCompactSupport.hasBochnerIntegral_Iic_deriv (hf : ContDiff ℝ 1 f)
    (h2f : HasCompactSupport f) (b : ℝ) :
    HasBochnerIntegral (deriv f) (f b) (volume.restrict (Iic b)) := by
  have hi : Integrable (deriv f) volume :=
    (hf.continuous_deriv le_rfl).integrable_of_hasCompactSupport h2f.deriv
  have ht : Tendsto f atBot (𝓝 0) := by
    rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at h2f
    exact (h2f.filter_mono _root_.atBot_le_cocompact).tendsto
  simpa using hasBochnerIntegral_Iic_of_hasDerivAt_of_tendsto' (a := b)
    (fun x _ ↦ (hf.differentiable one_ne_zero x).hasDerivAt) hi.integrableOn ht

theorem _root_.HasCompactSupport.integral_Iic_deriv_eq (hf : ContDiff ℝ 1 f)
    (h2f : HasCompactSupport f) (b : ℝ) :
    integral (volume.restrict (Iic b)) (deriv f)
      (h2f.hasBochnerIntegral_Iic_deriv hf b).bochnerIntegralExists = f b :=
  (h2f.hasBochnerIntegral_Iic_deriv hf b).integral_eq

lemma _root_.HasCompactSupport.enorm_le_lintegral_Ici_deriv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : ContDiff ℝ 1 f) (h'f : HasCompactSupport f) (x : ℝ) :
    ‖f x‖ₑ ≤ ∫⁻ y in Iic x, ‖deriv f y‖ₑ := by
  have hb := enorm_le_iff_norm_le.mpr (h'f.hasBochnerIntegral_Iic_deriv hf x).norm_le
  rwa [Integrable.enorm_toL1] at hb

end IicFTC

section UnivFTC

variable {E : Type*} {f f' : ℝ → E} {m n : E} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasBochnerIntegral_of_hasDerivAt_of_tendsto
    (hderiv : ∀ x, HasDerivAt f (f' x) x) (hf' : Integrable f')
    (hbot : Tendsto f atBot (𝓝 m)) (htop : Tendsto f atTop (𝓝 n)) :
    HasBochnerIntegral f' (n - m) volume := by
  have hl := hasBochnerIntegral_Iic_of_hasDerivAt_of_tendsto' (a := 0)
    (fun x _ ↦ hderiv x) hf'.integrableOn hbot
  have hr := hasBochnerIntegral_Ioi_of_hasDerivAt_of_tendsto' (a := 0)
    (fun x _ ↦ hderiv x) hf'.integrableOn htop
  convert! hl.of_partition hr (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi Iic_union_Ioi using 1
  abel

theorem integral_of_hasDerivAt_of_tendsto
    (hderiv : ∀ x, HasDerivAt f (f' x) x) (hf' : Integrable f')
    (hbot : Tendsto f atBot (𝓝 m)) (htop : Tendsto f atTop (𝓝 n)) :
    integral volume f' (hasBochnerIntegral_of_hasDerivAt_of_tendsto hderiv hf' hbot
      htop).bochnerIntegralExists = n - m :=
  (hasBochnerIntegral_of_hasDerivAt_of_tendsto hderiv hf' hbot htop).integral_eq

theorem hasBochnerIntegral_eq_zero_of_hasDerivAt_of_integrable
    (hderiv : ∀ x, HasDerivAt f (f' x) x) (hf' : Integrable f') (hf : Integrable f) :
    HasBochnerIntegral f' 0 volume := by
  have A := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0)
    (fun x _ ↦ hderiv x) hf'.integrableOn hf.integrableOn
  have B := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
    (fun x _ ↦ hderiv x) hf'.integrableOn hf.integrableOn
  simpa using hasBochnerIntegral_of_hasDerivAt_of_tendsto hderiv hf' A B

theorem integral_eq_zero_of_hasDerivAt_of_integrable
    (hderiv : ∀ x, HasDerivAt f (f' x) x) (hf' : Integrable f') (hf : Integrable f) :
    integral volume f' (hasBochnerIntegral_eq_zero_of_hasDerivAt_of_integrable
      hderiv hf' hf).bochnerIntegralExists = 0 :=
  (hasBochnerIntegral_eq_zero_of_hasDerivAt_of_integrable hderiv hf' hf).integral_eq

end UnivFTC

section IoiChangeVariables

open UniformSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A substitution may pass through the completion on finite intervals. Only the
requested integral on the ray needs a value in the original target. -/
theorem hasBochnerIntegral_deriv_smul_comp_Ioi {f f' : ℝ → ℝ} {g : ℝ → E} {a : ℝ}
    (hf : ContinuousOn f (Ici a)) (hft : Tendsto f atTop atTop)
    (hff' : ∀ x ∈ Ioi a, HasDerivWithinAt f (f' x) (Ioi x) x)
    (hg_cont : ContinuousOn g (f '' Ioi a)) (hg1 : IntegrableOn g (f '' Ici a))
    (hg2 : IntegrableOn (fun x ↦ f' x • (g ∘ f) x) (Ici a)) {v : E}
    (hv : HasBochnerIntegral g v (volume.restrict (Ioi (f a)))) :
    HasBochnerIntegral (fun x ↦ f' x • (g ∘ f) x) v (volume.restrict (Ioi a)) := by
  let T : E →L[ℝ] Completion E := Completion.toComplL
  have hgT : IntegrableOn (T ∘ g) (f '' Ici a) := T.integrable_comp hg1
  have hgT' : IntegrableOn (fun x ↦ f' x • T (g (f x))) (Ici a) := by
    simpa only [IntegrableOn, Function.comp_def, map_smul] using! T.integrable_comp hg2
  have hex (b : ℝ) (hb : a < b) :
      ∃ w, HasIntervalIntegral (T ∘ g) w volume (f a) (f b) := by
    refine (intervalIntegrable_iff.mpr (hgT.mono_set ?_)).intervalIntegralExists
    exact Set.uIoc_subset_uIcc.trans (hf.surjOn_uIcc self_mem_Ici hb.le)
  choose! V hV using hex
  have hright := intervalIntegral_tendsto_integral_Ioi _ (hv.continuousLinearMap T) hft
    (V := V) ((eventually_gt_atTop a).mono hV)
  rw [integrableOn_Ici_iff_integrableOn_Ioi] at hg2
  refine ⟨hg2, ?_⟩
  rw [L1.completedIntegral_apply]
  have hleft := (T.integrable_comp hg2).hasBochnerIntegral
  refine tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi _ hleft tendsto_id ?_) hright
  filter_upwards [eventually_gt_atTop a] with b hb
  have i1 : Ioo (min a b) (max a b) ⊆ Ioi a := by rw [min_eq_left hb.le]; exact Ioo_subset_Ioi_self
  have i2 : [[a, b]] ⊆ Ici a := by rw [uIcc_of_le hb.le]; exact Icc_subset_Ici_self
  have hs := intervalIntegral.hasIntervalIntegral_deriv_smul_comp''' (hf.mono i2)
    (fun x hx ↦ hff' x (i1 hx))
    (T.continuous.comp_continuousOn (hg_cont.mono (image_mono i1)))
    (hgT.mono_set (image_mono i2)) (hgT'.mono_set i2) (hV b hb)
  simpa only [Function.comp_def, map_smul, id_eq] using! hs

theorem integral_deriv_smul_comp_Ioi {f f' : ℝ → ℝ} {g : ℝ → E} {a : ℝ}
    (hf : ContinuousOn f (Ici a)) (hft : Tendsto f atTop atTop)
    (hff' : ∀ x ∈ Ioi a, HasDerivWithinAt f (f' x) (Ioi x) x)
    (hg_cont : ContinuousOn g (f '' Ioi a)) (hg1 : IntegrableOn g (f '' Ici a))
    (hg2 : IntegrableOn (fun x ↦ f' x • (g ∘ f) x) (Ici a))
    (hv : BochnerIntegralExists g (volume.restrict (Ioi (f a)))) :
    integral (volume.restrict (Ioi a)) (fun x ↦ f' x • (g ∘ f) x)
      (hasBochnerIntegral_deriv_smul_comp_Ioi hf hft hff' hg_cont hg1 hg2
        hv.choose_spec).bochnerIntegralExists = ∫ u in Ioi (f a), g u :=
  (hasBochnerIntegral_deriv_smul_comp_Ioi hf hft hff' hg_cont hg1 hg2
    (hasBochnerIntegral_integral hv)).integral_eq

theorem integral_comp_mul_deriv_Ioi {f f' g : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousOn f (Ici a)) (hft : Tendsto f atTop atTop)
    (hff' : ∀ x ∈ Ioi a, HasDerivWithinAt f (f' x) (Ioi x) x)
    (hg_cont : ContinuousOn g (f '' Ioi a)) (hg1 : IntegrableOn g (f '' Ici a))
    (hg2 : IntegrableOn (fun x ↦ (g ∘ f) x * f' x) (Ici a) volume)
    (hv : BochnerIntegralExists g (volume.restrict (Ioi (f a)))) :
    integral (volume.restrict (Ioi a)) (fun x ↦ (g ∘ f) x * f' x)
      (Integrable.bochnerIntegralExists (hg2.mono_set Ioi_subset_Ici_self)) =
      ∫ u in Ioi (f a), g u := by
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  have hg2' : IntegrableOn (fun x ↦ f' x • (g ∘ f) x) (Ici a) := by simpa [mul_comm] using hg2
  simpa only [mul_comm, smul_eq_mul] using!
    hasBochnerIntegral_deriv_smul_comp_Ioi hf hft hff' hg_cont hg1 hg2'
      (hasBochnerIntegral_integral hv)

theorem hasBochnerIntegral_comp_rpow_Ioi (g : ℝ → E) {p : ℝ} (hp : p ≠ 0) {v : E}
    (h : HasBochnerIntegral g v (volume.restrict (Ioi 0))) :
    HasBochnerIntegral (fun x ↦ (|p| * x ^ (p - 1)) • g (x ^ p)) v
      (volume.restrict (Ioi 0)) := by
  have a : (· ^ p) '' (Ioi 0) = Ioi (0 : ℝ) := by
    ext1 x; rw [mem_image]; constructor
    · rintro ⟨y, hy, rfl⟩; exact rpow_pos_of_pos hy p
    · exact fun hx ↦ ⟨x ^ (1 / p), rpow_pos_of_pos hx _, by simp [← rpow_mul (le_of_lt hx)]⟩
  have he := hasBochnerIntegral_image_iff_abs_deriv_smul (v := v) measurableSet_Ioi
    (fun x hx ↦ (hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hx).ne')).hasDerivWithinAt)
    ((rpow_left_injOn hp).mono (by grind)) g
  rw [a] at he
  refine (he.mp h).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
  dsimp only
  rw [abs_mul, abs_of_nonneg (rpow_nonneg (le_of_lt hx) _)]

theorem integral_comp_rpow_Ioi (g : ℝ → E) {p : ℝ} (hp : p ≠ 0)
    (h : BochnerIntegralExists g (volume.restrict (Ioi 0)) := by bochner_integral_exists) :
    integral (volume.restrict (Ioi 0)) (fun x ↦ (|p| * x ^ (p - 1)) • g (x ^ p))
      (hasBochnerIntegral_comp_rpow_Ioi g hp h.choose_spec).bochnerIntegralExists =
        ∫ y in Ioi 0, g y :=
  (hasBochnerIntegral_comp_rpow_Ioi g hp (hasBochnerIntegral_integral h)).integral_eq

theorem integral_comp_rpow_Ioi_of_pos {g : ℝ → E} {p : ℝ} (hp : 0 < p)
    (h : BochnerIntegralExists g (volume.restrict (Ioi 0)) := by bochner_integral_exists) :
    integral (volume.restrict (Ioi 0)) (fun x ↦ (p * x ^ (p - 1)) • g (x ^ p))
      (by simpa only [abs_of_pos hp] using
        (hasBochnerIntegral_comp_rpow_Ioi g hp.ne' h.choose_spec).bochnerIntegralExists) =
        ∫ y in Ioi 0, g y := by
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  simpa only [abs_of_pos hp] using
    hasBochnerIntegral_comp_rpow_Ioi g hp.ne' (hasBochnerIntegral_integral h)

theorem hasBochnerIntegral_comp_rpow_Ioi_of_pos' {g : ℝ → E} {p : ℝ} (hp : 0 < p)
    {c : ℝ} (hc : 0 ≤ c) {v : E} (h : HasBochnerIntegral g v (volume.restrict (Ioi c))) :
    HasBochnerIntegral (fun x ↦ (p * x ^ (p - 1)) • g (x ^ p)) v
      (volume.restrict (Ioi (c ^ p⁻¹))) := by
  have : 0 ≤ c ^ p⁻¹ := by positivity
  have he : Ioi c = (· ^ p) '' Ioi (c ^ p⁻¹) := by
    rw [(continuous_rpow_const hp.le).continuousOn.image_Ioi_of_strictMonoOn
          ((strictMonoOn_rpow_Ici_of_exponent_pos hp).mono (by grind)) (tendsto_rpow_atTop hp)]
    simp [← rpow_mul hc]
  rw [he, hasBochnerIntegral_image_iff_abs_deriv_smul (measurableSet_Ioi (a := c ^ p⁻¹))
    (fun _ _ ↦ (hasDerivAt_rpow_const (by grind)).hasDerivWithinAt)
    ((rpow_left_injOn hp.ne.symm).mono (Set.Ioi_subset_Ici (by positivity)))] at h
  refine h.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
  have : 0 ≤ x := by grind
  dsimp only
  rw [abs_of_nonneg (by positivity)]

theorem integral_comp_rpow_Ioi_of_pos' {g : ℝ → E} {p : ℝ} (hp : 0 < p) {c : ℝ} (hc : 0 ≤ c)
    (h : BochnerIntegralExists g (volume.restrict (Ioi c)) := by bochner_integral_exists) :
    integral (volume.restrict (Ioi (c ^ p⁻¹))) (fun x ↦ (p * x ^ (p - 1)) • g (x ^ p))
      (hasBochnerIntegral_comp_rpow_Ioi_of_pos' hp hc h.choose_spec).bochnerIntegralExists =
        ∫ y in Ioi c, g y :=
  (hasBochnerIntegral_comp_rpow_Ioi_of_pos' hp hc (hasBochnerIntegral_integral h)).integral_eq

theorem hasBochnerIntegral_comp_exp_Ioi_iff (g : ℝ → E) (a : ℝ) {v : E} :
    HasBochnerIntegral (fun x ↦ exp x • g (exp x)) v (volume.restrict (Ioi a)) ↔
      HasBochnerIntegral g v (volume.restrict (Ioi (exp a))) := by
  symm
  rw [← image_exp_Ioi]
  simpa [abs_of_pos (exp_pos _)] using
    hasBochnerIntegral_image_iff_abs_deriv_smul (v := v) (measurableSet_Ioi (a := a))
      (fun x _ ↦ (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn g

theorem integral_comp_exp_Ioi (g : ℝ → E) (a : ℝ)
    (h : BochnerIntegralExists g (volume.restrict (Ioi (exp a))) := by bochner_integral_exists) :
    integral (volume.restrict (Ioi a)) (fun x ↦ exp x • g (exp x))
      ((hasBochnerIntegral_comp_exp_Ioi_iff g a).mpr h.choose_spec).bochnerIntegralExists =
      integral (volume.restrict (Ioi (exp a))) g h :=
  ((hasBochnerIntegral_comp_exp_Ioi_iff g a).mpr (hasBochnerIntegral_integral h)).integral_eq

theorem integrableOn_comp_exp_Ioi (g : ℝ → E) (a : ℝ) :
    IntegrableOn (fun x ↦ exp x • g (exp x)) (Ioi a) ↔ IntegrableOn g (Ioi (exp a)) := by
  symm; rw [← image_exp_Ioi]
  simpa [abs_of_pos (exp_pos _)] using integrableOn_image_iff_integrableOn_abs_deriv_smul
      (measurableSet_Ioi (a := a)) (fun x _ ↦ (hasDerivAt_exp x).hasDerivWithinAt)
      (fun x _ y _ hxy ↦ exp_injective hxy) g

theorem hasBochnerIntegral_comp_exp_iff (g : ℝ → E) {v : E} :
    HasBochnerIntegral (fun x ↦ exp x • g (exp x)) v volume ↔
      HasBochnerIntegral g v (volume.restrict (Ioi 0)) := by
  symm
  rw [← range_exp, ← image_univ]
  simpa using hasBochnerIntegral_image_iff_abs_deriv_smul (v := v) .univ
    (fun x _ ↦ (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn g

theorem integral_comp_exp (g : ℝ → E)
    (h : BochnerIntegralExists g (volume.restrict (Ioi 0)) := by bochner_integral_exists) :
    integral volume (fun x ↦ exp x • g (exp x))
      ((hasBochnerIntegral_comp_exp_iff g).mpr h.choose_spec).bochnerIntegralExists =
      integral (volume.restrict (Ioi 0)) g h :=
  ((hasBochnerIntegral_comp_exp_iff g).mpr (hasBochnerIntegral_integral h)).integral_eq

theorem integrable_comp_exp (g : ℝ → E) :
    Integrable (fun x ↦ exp x • g (exp x)) ↔ IntegrableOn g (Ioi 0) := by
  rw [← integrableOn_univ, ← range_exp, ← image_univ]
  symm
  simpa using integrableOn_image_iff_integrableOn_abs_deriv_smul
    .univ (fun x _ ↦ (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn g

theorem hasBochnerIntegral_comp_log_Ioi (g : ℝ → E) {a : ℝ} (ha : 0 < a) {v : E}
    (hg : HasBochnerIntegral g v (volume.restrict (Ioi (log a)))) :
    HasBochnerIntegral
      (fun x : Ioi a ↦ Checked.inv (x : ℝ) (ha.trans x.2).ne'.isUnit • g (log x)) v
      (volume.comap Subtype.val) := by
  let f (x : ℝ) : E := if hx : 0 < x then Checked.inv x hx.ne'.isUnit • g (log x) else 0
  have h : HasBochnerIntegral f v (volume.restrict (Ioi a)) := by
    rw [← exp_log ha]
    apply (hasBochnerIntegral_comp_exp_Ioi_iff f (log a)).mp
    simpa only [f, dite_eq_left (exp_pos _), log_exp, smul_smul, mul_inv_cancel₀,
      one_smul] using! hg
  refine (h.comp_measurePreserving (measurePreserving_subtype_coe measurableSet_Ioi)).congr
    (Eventually.of_forall fun x ↦ ?_)
  have hx : 0 < (x : ℝ) := ha.trans x.2
  simp only [Function.comp_apply, f, dite_eq_left hx]

theorem integral_comp_log_Ioi (g : ℝ → E) {a : ℝ} (ha : 0 < a)
    (h : BochnerIntegralExists g (volume.restrict (Ioi (log a))) := by bochner_integral_exists) :
    integral (volume.comap Subtype.val)
      (fun x : Ioi a ↦ Checked.inv (x : ℝ) (ha.trans x.2).ne'.isUnit • g (log x))
      (hasBochnerIntegral_comp_log_Ioi g ha h.choose_spec).bochnerIntegralExists =
        integral (volume.restrict (Ioi (log a))) g h :=
  (hasBochnerIntegral_comp_log_Ioi g ha (hasBochnerIntegral_integral h)).integral_eq

theorem integrableOn_comp_log_Ioi (g : ℝ → E) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : Ioi a ↦ Checked.inv (x : ℝ) (ha.trans x.2).ne'.isUnit • g (log x))
      (volume.comap Subtype.val) ↔ IntegrableOn g (Ioi (log a)) := by
  let f (x : ℝ) : E := if hx : 0 < x then Checked.inv x hx.ne'.isUnit • g (log x) else 0
  calc
    _ ↔ IntegrableOn f (Ioi a) := by
      rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
      apply integrable_congr
      refine Eventually.of_forall fun x ↦ ?_
      simp only [Function.comp_apply, f, dite_eq_left (ha.trans x.2)]
    _ ↔ _ := by
      simpa only [f, exp_log ha, dite_eq_left (exp_pos _), log_exp, smul_smul, mul_inv_cancel₀,
        one_smul] using (integrableOn_comp_exp_Ioi f (log a)).symm

theorem hasBochnerIntegral_comp_log_Ioi_zero (g : ℝ → E) {v : E}
    (hg : HasBochnerIntegral g v volume) :
    HasBochnerIntegral
      (fun x : Ioi (0 : ℝ) ↦ Checked.inv (x : ℝ) x.2.ne'.isUnit • g (log x)) v
      (volume.comap Subtype.val) := by
  let f (x : ℝ) : E := if hx : 0 < x then Checked.inv x hx.ne'.isUnit • g (log x) else 0
  have h : HasBochnerIntegral f v (volume.restrict (Ioi (0 : ℝ))) := by
    apply (hasBochnerIntegral_comp_exp_iff f).mp
    simpa only [f, dite_eq_left (exp_pos _), log_exp, smul_smul, mul_inv_cancel₀,
      one_smul] using! hg
  refine (h.comp_measurePreserving (measurePreserving_subtype_coe measurableSet_Ioi)).congr
    (Eventually.of_forall fun x ↦ ?_)
  have hx : 0 < (x : ℝ) := x.2
  simp only [Function.comp_apply, f, dite_eq_left hx]

theorem integral_comp_log_Ioi_zero (g : ℝ → E)
    (h : BochnerIntegralExists g volume := by bochner_integral_exists) :
    integral (volume.comap Subtype.val)
      (fun x : Ioi (0 : ℝ) ↦ Checked.inv (x : ℝ) x.2.ne'.isUnit • g (log x))
      (hasBochnerIntegral_comp_log_Ioi_zero g h.choose_spec).bochnerIntegralExists =
        integral volume g h :=
  (hasBochnerIntegral_comp_log_Ioi_zero g (hasBochnerIntegral_integral h)).integral_eq

theorem integrableOn_comp_log_Ioi_zero (g : ℝ → E) :
    Integrable (fun x : Ioi (0 : ℝ) ↦ Checked.inv (x : ℝ) x.2.ne'.isUnit • g (log x))
      (volume.comap Subtype.val) ↔ Integrable g := by
  let f (x : ℝ) : E := if hx : 0 < x then Checked.inv x hx.ne'.isUnit • g (log x) else 0
  calc
    _ ↔ IntegrableOn f (Ioi 0) := by
      rw [integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
      apply integrable_congr
      refine Eventually.of_forall fun x ↦ ?_
      have hx : 0 < (x : ℝ) := x.2
      simp only [Function.comp_apply, f, dite_eq_left hx]
    _ ↔ _ := by
      simpa only [f, dite_eq_left (exp_pos _), log_exp, smul_smul, mul_inv_cancel₀, one_smul]
        using (integrable_comp_exp f).symm

theorem hasBochnerIntegral_comp_mul_left_Ioi (g : ℝ → E) (a : ℝ) {b : ℝ} (hb : 0 < b)
    {v : E} (h : HasBochnerIntegral g v (volume.restrict (Ioi (b * a)))) :
    HasBochnerIntegral (fun x ↦ g (b * x)) (b⁻¹ • v) (volume.restrict (Ioi a)) := by
  have A : MeasurableEmbedding (fun x : ℝ ↦ b * x) :=
    (Homeomorph.mulLeft₀ _ hb.ne').isClosedEmbedding.measurableEmbedding
  apply (A.hasBochnerIntegral_map_iff (g := g)).mp
  have he := h.smul_measure (c := ENNReal.ofReal |b⁻¹|) ENNReal.ofReal_ne_top
  rw [← Measure.restrict_smul, ← Real.map_volume_mul_left hb.ne', A.restrict_map,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.mpr hb)] at he
  simpa only [preimage_const_mul_Ioi₀ _ hb, mul_div_cancel_left₀] using he

theorem integral_comp_mul_left_Ioi (g : ℝ → E) (a : ℝ) {b : ℝ} (hb : 0 < b)
    (h : BochnerIntegralExists g (volume.restrict (Ioi (b * a))) := by bochner_integral_exists) :
    integral (volume.restrict (Ioi a)) (fun x ↦ g (b * x))
      (hasBochnerIntegral_comp_mul_left_Ioi g a hb h.choose_spec).bochnerIntegralExists =
        b⁻¹ • ∫ x in Ioi (b * a), g x :=
  (hasBochnerIntegral_comp_mul_left_Ioi g a hb (hasBochnerIntegral_integral h)).integral_eq

theorem integral_comp_mul_left_Ioi' (g : ℝ → E) (a : ℝ) {b : ℝ} (hb : 0 < b)
    (h : BochnerIntegralExists g (volume.restrict (Ioi (b * a))) := by bochner_integral_exists) :
    b • integral (volume.restrict (Ioi a)) (fun x ↦ g (b * x))
      (hasBochnerIntegral_comp_mul_left_Ioi g a hb h.choose_spec).bochnerIntegralExists =
        ∫ x in Ioi (b * a), g x := by
  rw [integral_comp_mul_left_Ioi g a hb h, smul_inv_smul₀]

theorem hasBochnerIntegral_comp_mul_right_Ioi (g : ℝ → E) (a : ℝ) {b : ℝ} (hb : 0 < b)
    {v : E} (h : HasBochnerIntegral g v (volume.restrict (Ioi (a * b)))) :
    HasBochnerIntegral (fun x ↦ g (x * b)) (b⁻¹ • v) (volume.restrict (Ioi a)) := by
  simpa only [mul_comm b] using
    hasBochnerIntegral_comp_mul_left_Ioi g a hb (v := v) (by simpa only [mul_comm b] using h)

theorem integral_comp_mul_right_Ioi (g : ℝ → E) (a : ℝ) {b : ℝ} (hb : 0 < b)
    (h : BochnerIntegralExists g (volume.restrict (Ioi (a * b))) := by bochner_integral_exists) :
    integral (volume.restrict (Ioi a)) (fun x ↦ g (x * b))
      (hasBochnerIntegral_comp_mul_right_Ioi g a hb h.choose_spec).bochnerIntegralExists =
        b⁻¹ • ∫ x in Ioi (a * b), g x :=
  (hasBochnerIntegral_comp_mul_right_Ioi g a hb (hasBochnerIntegral_integral h)).integral_eq

theorem integral_comp_mul_right_Ioi' (g : ℝ → E) (a : ℝ) {b : ℝ} (hb : 0 < b)
    (h : BochnerIntegralExists g (volume.restrict (Ioi (a * b))) := by bochner_integral_exists) :
    b • integral (volume.restrict (Ioi a)) (fun x ↦ g (x * b))
      (hasBochnerIntegral_comp_mul_right_Ioi g a hb h.choose_spec).bochnerIntegralExists =
        ∫ x in Ioi (a * b), g x := by
  rw [integral_comp_mul_right_Ioi g a hb h, smul_inv_smul₀]

end IoiChangeVariables

section IoiIntegrability

open Real

open scoped Interval

variable {E : Type*} [NormedAddCommGroup E]

/-- The substitution `y = x ^ p` in integrals over `Ioi 0` preserves integrability. -/
theorem integrableOn_Ioi_comp_rpow_iff [NormedSpace ℝ E] (f : ℝ → E) {p : ℝ} (hp : p ≠ 0) :
    IntegrableOn (fun x => (|p| * x ^ (p - 1)) • f (x ^ p)) (Ioi 0) ↔ IntegrableOn f (Ioi 0) := by
  let S := Ioi (0 : ℝ)
  have a1 : ∀ x : ℝ, x ∈ S → HasDerivWithinAt (fun t : ℝ => t ^ p) (p * x ^ (p - 1)) S x :=
    fun x hx => (hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hx).ne')).hasDerivWithinAt
  have a2 : InjOn (fun x : ℝ => x ^ p) S :=
    (rpow_left_injOn hp).mono Ioi_subset_Ici_self
  have a3 : (fun t : ℝ => t ^ p) '' S = S := by
    ext1 x; rw [mem_image]; constructor
    · rintro ⟨y, hy, rfl⟩; exact rpow_pos_of_pos hy p
    · intro hx; refine ⟨x ^ (1 / p), rpow_pos_of_pos hx _, ?_⟩
      rw [← rpow_mul (le_of_lt hx), one_div_mul_cancel, rpow_one]
  have := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi a1 a2 f
  rw [a3] at this
  rw [this]
  refine integrableOn_congr_fun (fun x hx => ?_) measurableSet_Ioi
  simp_rw [abs_mul, abs_of_nonneg (rpow_nonneg (le_of_lt hx) _)]

/-- The substitution `y = x ^ p` in integrals over `Ioi 0` preserves integrability (version
without `|p|` factor) -/
theorem integrableOn_Ioi_comp_rpow_iff' [NormedSpace ℝ E] (f : ℝ → E) {p : ℝ} (hp : p ≠ 0) :
    IntegrableOn (fun x => x ^ (p - 1) • f (x ^ p)) (Ioi 0) ↔ IntegrableOn f (Ioi 0) := by
  simpa only [← integrableOn_Ioi_comp_rpow_iff f hp, mul_smul] using!
    (integrable_smul_iff (abs_pos.mpr hp).ne' _).symm

theorem integrableOn_Ioi_comp_mul_left_iff (f : ℝ → E) (c : ℝ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x => f (a * x)) (Ioi c) ↔ IntegrableOn f (Ioi <| a * c) := by
  rw [← integrable_indicator_iff (measurableSet_Ioi : MeasurableSet <| Ioi c)]
  rw [← integrable_indicator_iff (measurableSet_Ioi : MeasurableSet <| Ioi <| a * c)]
  convert! integrable_comp_mul_left_iff ((Ioi (a * c)).indicator f) ha.ne' using 2
  ext1 x
  rw [← indicator_comp_right, preimage_const_mul_Ioi₀ _ ha, mul_comm a c,
    mul_div_cancel_right₀, Function.comp_def]

theorem integrableOn_Ioi_comp_mul_right_iff (f : ℝ → E) (c : ℝ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x => f (x * a)) (Ioi c) ↔ IntegrableOn f (Ioi <| c * a) := by
  simpa only [mul_comm, mul_zero] using integrableOn_Ioi_comp_mul_left_iff f c ha

end IoiIntegrability

/-!
## Integration by parts
-/

section IntegrationByPartsBilinear

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {L : E →L[ℝ] F →L[ℝ] G} {u : ℝ → E} {v : ℝ → F} {u' : ℝ → E} {v' : ℝ → F}
  {m n : G}

theorem hasBochnerIntegral_bilinear_hasDerivAt
    (hu : ∀ x ∈ tsupport v, HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x)
    (huv : Integrable (fun x ↦ L (u x) (v' x) + L (u' x) (v x)))
    (h_bot : Tendsto (fun x ↦ L (u x) (v x)) atBot (𝓝 m))
    (h_top : Tendsto (fun x ↦ L (u x) (v x)) atTop (𝓝 n)) :
    HasBochnerIntegral (fun x ↦ L (u x) (v' x) + L (u' x) (v x)) (n - m) volume :=
  hasBochnerIntegral_of_hasDerivAt_of_tendsto
    (fun x ↦ L.hasDerivAt_of_bilinear (hu x) (hv x)) huv h_bot h_top

theorem integral_bilinear_hasDerivAt_eq_sub
    (hu : ∀ x ∈ tsupport v, HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x)
    (huv : Integrable (fun x ↦ L (u x) (v' x) + L (u' x) (v x)))
    (h_bot : Tendsto (fun x ↦ L (u x) (v x)) atBot (𝓝 m))
    (h_top : Tendsto (fun x ↦ L (u x) (v x)) atTop (𝓝 n)) :
    integral volume (fun x ↦ L (u x) (v' x) + L (u' x) (v x))
      (hasBochnerIntegral_bilinear_hasDerivAt hu hv huv h_bot h_top).bochnerIntegralExists =
        n - m :=
  (hasBochnerIntegral_bilinear_hasDerivAt hu hv huv h_bot h_top).integral_eq

theorem HasBochnerIntegral.of_sum_right {X : Type*} [SigmaAlgebra X] {p q : X → G}
    {μ : Measure X}
    (hs : HasBochnerIntegral (fun x ↦ p x + q x) m μ) (hq : HasBochnerIntegral q n μ) :
    HasBochnerIntegral p (m - n) μ := by
  simpa only [Pi.sub_def, add_sub_cancel_right] using hs.sub hq

theorem integral_bilinear_hasDerivAt_right_eq_sub
    (hu : ∀ x ∈ tsupport v, HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x)
    (huv' : Integrable (fun x ↦ L (u x) (v' x)))
    (hu'v : BochnerIntegralExists (fun x ↦ L (u' x) (v x)) volume)
    (h_bot : Tendsto (fun x ↦ L (u x) (v x)) atBot (𝓝 m))
    (h_top : Tendsto (fun x ↦ L (u x) (v x)) atTop (𝓝 n)) :
    integral volume (fun x ↦ L (u x) (v' x))
      ((hasBochnerIntegral_bilinear_hasDerivAt hu hv (huv'.add hu'v.integrable) h_bot h_top
        ).of_sum_right hu'v.choose_spec).bochnerIntegralExists =
      n - m - ∫ x, L (u' x) (v x) :=
  ((hasBochnerIntegral_bilinear_hasDerivAt hu hv (huv'.add hu'v.integrable) h_bot h_top
    ).of_sum_right (hasBochnerIntegral_integral hu'v)).integral_eq

theorem integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
    (hu : ∀ x ∈ tsupport v, HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x)
    (huv' : Integrable (fun x ↦ L (u x) (v' x)))
    (hu'v : BochnerIntegralExists (fun x ↦ L (u' x) (v x)) volume)
    (huv : Integrable (fun x ↦ L (u x) (v x))) :
    integral volume (fun x ↦ L (u x) (v' x))
      ((hasBochnerIntegral_eq_zero_of_hasDerivAt_of_integrable
        (fun x ↦ L.hasDerivAt_of_bilinear (hu x) (hv x)) (huv'.add hu'v.integrable) huv
        ).of_sum_right hu'v.choose_spec).bochnerIntegralExists =
      -∫ x, L (u' x) (v x) := by
  have h := hasBochnerIntegral_eq_zero_of_hasDerivAt_of_integrable
    (fun x ↦ L.hasDerivAt_of_bilinear (hu x) (hv x)) (huv'.add hu'v.integrable) huv
  simpa only [zero_sub] using (h.of_sum_right (hasBochnerIntegral_integral hu'v)).integral_eq

end IntegrationByPartsBilinear

section IntegrationByPartsAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {a : ℝ} {a' b' : A} {u : ℝ → A} {v : ℝ → A} {u' : ℝ → A} {v' : ℝ → A}

/-- For finite intervals, see: `intervalIntegral.integral_deriv_mul_eq_sub`. -/
theorem hasBochnerIntegral_deriv_mul
    (hu : ∀ x ∈ tsupport v, HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x)
    (huv : Integrable (u' * v + u * v'))
    (h_bot : Tendsto (u * v) atBot (𝓝 a')) (h_top : Tendsto (u * v) atTop (𝓝 b')) :
    HasBochnerIntegral (u' * v + u * v') (b' - a') volume := by
  refine hasBochnerIntegral_of_hasDerivAt_of_tendsto (fun x ↦ ?_) huv h_bot h_top
  simpa [add_comm] using! (ContinuousLinearMap.mul ℝ A).hasDerivAt_of_bilinear (hu x) (hv x)

theorem integral_deriv_mul_eq_sub
    (hu : ∀ x ∈ tsupport v, HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x)
    (huv : Integrable (u' * v + u * v'))
    (h_bot : Tendsto (u * v) atBot (𝓝 a')) (h_top : Tendsto (u * v) atTop (𝓝 b')) :
    integral volume (u' * v + u * v')
      (hasBochnerIntegral_deriv_mul hu hv huv h_bot h_top).bochnerIntegralExists = b' - a' :=
  (hasBochnerIntegral_deriv_mul hu hv huv h_bot h_top).integral_eq

theorem integral_mul_deriv_eq_deriv_mul
    (hu : ∀ x ∈ tsupport v, HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x)
    (huv' : Integrable (u * v')) (hu'v : BochnerIntegralExists (u' * v) volume)
    (h_bot : Tendsto (u * v) atBot (𝓝 a')) (h_top : Tendsto (u * v) atTop (𝓝 b')) :
    integral volume (u * v') (by
      have h := hasBochnerIntegral_deriv_mul hu hv (hu'v.integrable.add huv') h_bot h_top
      exact ((h.sub hu'v.choose_spec).congr (ae_of_all _ fun x ↦
        by simp only [Pi.sub_apply, Pi.add_apply, add_sub_cancel_left])).bochnerIntegralExists) =
      b' - a' - integral volume (u' * v) hu'v :=
  integral_bilinear_hasDerivAt_right_eq_sub (L := ContinuousLinearMap.mul ℝ A)
    hu hv huv' hu'v h_bot h_top

theorem integral_mul_deriv_eq_deriv_mul_of_integrable
    (hu : ∀ x ∈ tsupport v, HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x)
    (huv' : Integrable (u * v')) (hu'v : BochnerIntegralExists (u' * v) volume)
    (huv : Integrable (u * v)) :
    integral volume (u * v')
      ((hasBochnerIntegral_eq_zero_of_hasDerivAt_of_integrable
        (fun x ↦ (ContinuousLinearMap.mul ℝ A).hasDerivAt_of_bilinear (hu x) (hv x))
        (huv'.add hu'v.integrable) huv).of_sum_right hu'v.choose_spec).bochnerIntegralExists =
      -integral volume (u' * v) hu'v :=
  integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable (L := ContinuousLinearMap.mul ℝ A)
    hu hv huv' hu'v huv

theorem hasBochnerIntegral_Ioi_deriv_mul
    (hu : ∀ x ∈ Ioi a, HasDerivAt u (u' x) x) (hv : ∀ x ∈ Ioi a, HasDerivAt v (v' x) x)
    (huv : IntegrableOn (u' * v + u * v') (Ioi a))
    (h_zero : Tendsto (u * v) (𝓝[>] a) (𝓝 a')) (h_infty : Tendsto (u * v) atTop (𝓝 b')) :
    HasBochnerIntegral (u' * v + u * v') (b' - a') (volume.restrict (Ioi a)) := by
  rw [← Ici_sdiff_left] at h_zero
  let f := Function.update (u * v) a a'
  have hderiv : ∀ x ∈ Ioi a, HasDerivAt f (u' x * v x + u x * v' x) x := by
    intro x (hx : a < x)
    apply ((hu x hx).mul (hv x hx)).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hx.ne.symm] with y hy
    exact Function.update_of_ne hy a' (u * v)
  have htendsto : Tendsto f atTop (𝓝 b') := by
    apply h_infty.congr'
    filter_upwards [eventually_ne_atTop a] with x hx
    exact (Function.update_of_ne hx a' (u * v)).symm
  simpa using! hasBochnerIntegral_Ioi_of_hasDerivAt_of_tendsto
    (continuousWithinAt_update_same.mpr h_zero) hderiv huv htendsto

theorem integral_Ioi_deriv_mul_eq_sub
    (hu : ∀ x ∈ Ioi a, HasDerivAt u (u' x) x) (hv : ∀ x ∈ Ioi a, HasDerivAt v (v' x) x)
    (huv : IntegrableOn (u' * v + u * v') (Ioi a))
    (h_zero : Tendsto (u * v) (𝓝[>] a) (𝓝 a')) (h_infty : Tendsto (u * v) atTop (𝓝 b')) :
    integral (volume.restrict (Ioi a)) (u' * v + u * v')
      (hasBochnerIntegral_Ioi_deriv_mul hu hv huv h_zero h_infty).bochnerIntegralExists = b' - a' :=
  (hasBochnerIntegral_Ioi_deriv_mul hu hv huv h_zero h_infty).integral_eq

theorem integral_Ioi_mul_deriv_eq_deriv_mul
    (hu : ∀ x ∈ Ioi a, HasDerivAt u (u' x) x) (hv : ∀ x ∈ Ioi a, HasDerivAt v (v' x) x)
    (huv' : IntegrableOn (u * v') (Ioi a))
    (hu'v : BochnerIntegralExists (u' * v) (volume.restrict (Ioi a)))
    (h_zero : Tendsto (u * v) (𝓝[>] a) (𝓝 a')) (h_infty : Tendsto (u * v) atTop (𝓝 b')) :
    integral (volume.restrict (Ioi a)) (u * v') (by
      have h := hasBochnerIntegral_Ioi_deriv_mul hu hv (hu'v.integrable.add huv') h_zero h_infty
      exact ((h.sub hu'v.choose_spec).congr (ae_of_all _ fun x ↦
        by simp only [Pi.sub_apply, Pi.add_apply, add_sub_cancel_left])).bochnerIntegralExists) =
      b' - a' - integral (volume.restrict (Ioi a)) (u' * v) hu'v := by
  have h := hasBochnerIntegral_Ioi_deriv_mul hu hv (hu'v.integrable.add huv') h_zero h_infty
  have he := h.sub (hasBochnerIntegral_integral hu'v)
  rw [add_sub_cancel_left] at he
  exact he.integral_eq

theorem hasBochnerIntegral_Iic_deriv_mul
    (hu : ∀ x ∈ Iio a, HasDerivAt u (u' x) x) (hv : ∀ x ∈ Iio a, HasDerivAt v (v' x) x)
    (huv : IntegrableOn (u' * v + u * v') (Iic a))
    (h_zero : Tendsto (u * v) (𝓝[<] a) (𝓝 a')) (h_infty : Tendsto (u * v) atBot (𝓝 b')) :
    HasBochnerIntegral (u' * v + u * v') (a' - b') (volume.restrict (Iic a)) := by
  rw [← Iic_sdiff_right] at h_zero
  let f := Function.update (u * v) a a'
  have hderiv : ∀ x ∈ Iio a, HasDerivAt f (u' x * v x + u x * v' x) x := by
    intro x hx
    apply ((hu x hx).mul (hv x hx)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with x (hx : x < a)
    exact Function.update_of_ne (ne_of_lt hx) a' (u * v)
  have htendsto : Tendsto f atBot (𝓝 b') := by
    apply h_infty.congr'
    filter_upwards [Iio_mem_atBot a] with x (hx : x < a)
    exact (Function.update_of_ne (ne_of_lt hx) a' (u * v)).symm
  simpa using! hasBochnerIntegral_Iic_of_hasDerivAt_of_tendsto
    (continuousWithinAt_update_same.mpr h_zero) hderiv huv htendsto

theorem integral_Iic_deriv_mul_eq_sub
    (hu : ∀ x ∈ Iio a, HasDerivAt u (u' x) x) (hv : ∀ x ∈ Iio a, HasDerivAt v (v' x) x)
    (huv : IntegrableOn (u' * v + u * v') (Iic a))
    (h_zero : Tendsto (u * v) (𝓝[<] a) (𝓝 a')) (h_infty : Tendsto (u * v) atBot (𝓝 b')) :
    integral (volume.restrict (Iic a)) (u' * v + u * v')
      (hasBochnerIntegral_Iic_deriv_mul hu hv huv h_zero h_infty).bochnerIntegralExists = a' - b' :=
  (hasBochnerIntegral_Iic_deriv_mul hu hv huv h_zero h_infty).integral_eq

theorem integral_Iic_mul_deriv_eq_deriv_mul
    (hu : ∀ x ∈ Iio a, HasDerivAt u (u' x) x) (hv : ∀ x ∈ Iio a, HasDerivAt v (v' x) x)
    (huv' : IntegrableOn (u * v') (Iic a))
    (hu'v : BochnerIntegralExists (u' * v) (volume.restrict (Iic a)))
    (h_zero : Tendsto (u * v) (𝓝[<] a) (𝓝 a')) (h_infty : Tendsto (u * v) atBot (𝓝 b')) :
    integral (volume.restrict (Iic a)) (u * v') (by
      have h := hasBochnerIntegral_Iic_deriv_mul hu hv (hu'v.integrable.add huv') h_zero h_infty
      exact ((h.sub hu'v.choose_spec).congr (ae_of_all _ fun x ↦
        by simp only [Pi.sub_apply, Pi.add_apply, add_sub_cancel_left])).bochnerIntegralExists) =
      a' - b' - integral (volume.restrict (Iic a)) (u' * v) hu'v := by
  have h := hasBochnerIntegral_Iic_deriv_mul hu hv (hu'v.integrable.add huv') h_zero h_infty
  have he := h.sub (hasBochnerIntegral_integral hu'v)
  rw [add_sub_cancel_left] at he
  exact he.integral_eq

end IntegrationByPartsAlgebra

end MeasureTheory
