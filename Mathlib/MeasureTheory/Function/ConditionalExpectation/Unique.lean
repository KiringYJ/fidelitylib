/-
Copyright (c) 2021 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable

/-!
# Uniqueness of the conditional expectation

Two Lp functions `f, g` which are almost everywhere strongly measurable with respect to a σ-algebra
`m` and verify `∫ x in s, f x ∂μ = ∫ x in s, g x ∂μ` for all `m`-measurable sets `s` are equal
almost everywhere. This proves the uniqueness of the conditional expectation, which is not yet
defined in this file but is introduced in
`Mathlib/MeasureTheory/Function/ConditionalExpectation/Basic.lean`.

## Main statements

* `Lp.ae_eq_of_forall_setIntegral_eq'`: two `Lp` functions verifying the equality of integrals
  defining the conditional expectation are equal.
* `ae_eq_of_forall_setIntegral_eq_of_sigma_finite'`: two functions verifying the equality of
  integrals defining the conditional expectation are equal almost everywhere.
  Requires `[SigmaFinite (μ.trim hm)]`.

-/

public section


open scoped ENNReal MeasureTheory

namespace MeasureTheory

variable {α E' F' 𝕜 : Type*} {p : ℝ≥0∞} {m m0 : SigmaAlgebra α} {μ : Measure α} [RCLike 𝕜]
  -- 𝕜 for ℝ or ℂ
  -- E' for an inner product space on which we compute integrals
  [NormedAddCommGroup E']
  [InnerProductSpace 𝕜 E'] [NormedSpace ℝ E']
  -- F' for integrals on a Lp submodule
  [NormedAddCommGroup F']
  [NormedSpace ℝ F']

section UniquenessOfConditionalExpectation

/-! ## Uniqueness of the conditional expectation -/

theorem lpMeas.ae_eq_zero_of_forall_setIntegral_eq_zero (hm : m ≤ m0) (f : lpMeas E' 𝕜 m p μ)
    (hp_ne_zero : p ≠ 0) (hp_ne_top : p ≠ ∞)
    (hf_int_finite : ∀ s, s ∈ m → μ s < ∞ → IntegrableOn (f : Lp E' p μ) s μ)
    (hf_zero : ∀ s : Set α, s ∈ m → μ s < ∞ →
      HasBochnerIntegral (f : Lp E' p μ) 0 (μ.restrict s)) :
    f =ᵐ[μ] (0 : α → E') := by
  obtain ⟨g, hg_sm, hfg⟩ := lpMeas.ae_fin_strongly_measurable' hm f hp_ne_zero hp_ne_top
  refine hfg.trans ?_
  refine ae_eq_zero_of_forall_setIntegral_eq_of_finStronglyMeasurable_trim hm ?_ ?_ hg_sm
  · intro s hs hμs
    have hfg_restrict : f =ᵐ[μ.restrict s] g := ae_restrict_of_ae hfg
    rw [IntegrableOn, integrable_congr hfg_restrict.symm]
    exact hf_int_finite s hs hμs
  · exact fun s hs hμs ↦ (hf_zero s hs hμs).congr (ae_restrict_of_ae hfg)

variable (𝕜)

include 𝕜 in
theorem Lp.ae_eq_zero_of_forall_setIntegral_eq_zero' (hm : m ≤ m0) (f : Lp E' p μ)
    (hp_ne_zero : p ≠ 0) (hp_ne_top : p ≠ ∞)
    (hf_int_finite : ∀ s, s ∈ m → μ s < ∞ → IntegrableOn f s μ)
    (hf_zero : ∀ s : Set α, s ∈ m → μ s < ∞ → HasBochnerIntegral f 0 (μ.restrict s))
    (hf_meas : AEStronglyMeasurable[m] f μ) : f =ᵐ[μ] 0 := by
  let f_meas : lpMeas E' 𝕜 m p μ := ⟨f, hf_meas⟩
  have hf_f_meas : f =ᵐ[μ] f_meas := by simp [f_meas]
  refine hf_f_meas.trans ?_
  exact lpMeas.ae_eq_zero_of_forall_setIntegral_eq_zero
    hm f_meas hp_ne_zero hp_ne_top hf_int_finite hf_zero

include 𝕜 in
/-- **Uniqueness of the conditional expectation** -/
theorem Lp.ae_eq_of_forall_setIntegral_eq' (hm : m ≤ m0) (f g : Lp E' p μ) (hp_ne_zero : p ≠ 0)
    (hp_ne_top : p ≠ ∞) (hf_int_finite : ∀ s, s ∈ m → μ s < ∞ → IntegrableOn f s μ)
    (hg_int_finite : ∀ s, s ∈ m → μ s < ∞ → IntegrableOn g s μ)
    (hfg : ∀ s : Set α, s ∈ m → μ s < ∞ → HasBochnerIntegral (⇑f - ⇑g) 0 (μ.restrict s))
    (hf_meas : AEStronglyMeasurable[m] f μ) (hg_meas : AEStronglyMeasurable[m] g μ) :
    f =ᵐ[μ] g := by
  suffices h_sub : ⇑(f - g) =ᵐ[μ] 0 by
    rw [← sub_ae_eq_zero]; exact (Lp.coeFn_sub f g).symm.trans h_sub
  have hfg' : ∀ s : Set α, s ∈ m → μ s < ∞ → HasBochnerIntegral (⇑(f - g)) 0 (μ.restrict s) :=
    fun s hs hμs ↦ (hfg s hs hμs).congr (ae_restrict_of_ae (Lp.coeFn_sub f g).symm)
  have hfg_int : ∀ s, s ∈ m → μ s < ∞ → IntegrableOn (⇑(f - g)) s μ := by
    intro s hs hμs
    rw [IntegrableOn, integrable_congr (ae_restrict_of_ae (Lp.coeFn_sub f g))]
    exact (hf_int_finite s hs hμs).sub (hg_int_finite s hs hμs)
  exact Lp.ae_eq_zero_of_forall_setIntegral_eq_zero' 𝕜 hm (f - g) hp_ne_zero hp_ne_top hfg_int hfg'
    <| (hf_meas.sub hg_meas).congr (Lp.coeFn_sub f g).symm

variable {𝕜}

theorem ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' (hm : m ≤ m0) [SigmaFinite (μ.trim hm)]
    {f g : α → F'} (hf_int_finite : ∀ s, s ∈ m → μ s < ∞ → IntegrableOn f s μ)
    (hg_int_finite : ∀ s, s ∈ m → μ s < ∞ → IntegrableOn g s μ)
    (hfg_eq : ∀ s : Set α, s ∈ m → μ s < ∞ → HasBochnerIntegral (f - g) 0 (μ.restrict s))
    (hfm : AEStronglyMeasurable[m] f μ) (hgm : AEStronglyMeasurable[m] g μ) : f =ᵐ[μ] g := by
  rw [← ae_eq_trim_iff_of_aestronglyMeasurable hm hfm hgm]
  have hf_mk_int_finite (s) :
      s ∈ m → μ.trim hm s < ∞ → @IntegrableOn _ _ m _ _ (hfm.mk f) s (μ.trim hm) := by
    intro hs hμs
    rw [trim_measurableSet_eq hm hs] at hμs
    rw [IntegrableOn, restrict_trim hm _ hs]
    refine Integrable.trim hm ?_ hfm.stronglyMeasurable_mk
    exact Integrable.congr (hf_int_finite s hs hμs) (ae_restrict_of_ae hfm.ae_eq_mk)
  have hg_mk_int_finite (s) :
      s ∈ m → μ.trim hm s < ∞ → @IntegrableOn _ _ m _ _ (hgm.mk g) s (μ.trim hm) := by
    intro hs hμs
    rw [trim_measurableSet_eq hm hs] at hμs
    rw [IntegrableOn, restrict_trim hm _ hs]
    refine Integrable.trim hm ?_ hgm.stronglyMeasurable_mk
    exact Integrable.congr (hg_int_finite s hs hμs) (ae_restrict_of_ae hgm.ae_eq_mk)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite hf_mk_int_finite hg_mk_int_finite ?_
  intro s hs hμs
  rw [trim_measurableSet_eq hm hs] at hμs
  rw [restrict_trim hm _ hs]
  apply (hasBochnerIntegral_trim_iff hm
    (hfm.stronglyMeasurable_mk.sub hgm.stronglyMeasurable_mk)).mpr
  exact (hfg_eq s hs hμs).congr (ae_restrict_of_ae (hfm.ae_eq_mk.sub hgm.ae_eq_mk))

end UniquenessOfConditionalExpectation

section IntegralNormLE

variable {s : Set α}

/-- Let `m` be a sub-σ-algebra of `m0`, `f` an `m0`-measurable function and `g` an `m`-measurable
function, such that their integrals coincide on `m`-measurable sets with finite measure.
Then `∫ x in s, ‖g x‖ ∂μ ≤ ∫ x in s, ‖f x‖ ∂μ` on all `m`-measurable sets with finite measure. -/
theorem integral_norm_le_of_forall_fin_meas_integral_eq (hm : m ≤ m0) {f g : α → ℝ}
    (hf : StronglyMeasurable f) (hfi : IntegrableOn f s μ) (hg : StronglyMeasurable[m] g)
    (hgi : IntegrableOn g s μ)
    (hgf : ∀ t, t ∈ m → μ t < ∞ → HasBochnerIntegral (g - f) 0 (μ.restrict t))
    (hs : s ∈ m) (hμs : μ s ≠ ∞) :
    integral _ (fun x ↦ ‖g x‖) hgi.norm.bochnerIntegralExists ≤
      integral _ (fun x ↦ ‖f x‖) hfi.norm.bochnerIntegralExists := by
  have he (t : Set α) (ht : t ∈ m) :
      integral ((μ.restrict s).restrict t) g (Integrable.restrict hgi).bochnerIntegralExists =
        integral ((μ.restrict s).restrict t) f (Integrable.restrict hfi).bochnerIntegralExists := by
    apply sub_eq_zero.mp
    apply ((hasBochnerIntegral_integral (Integrable.restrict hgi).bochnerIntegralExists).sub
      (hasBochnerIntegral_integral (Integrable.restrict hfi).bochnerIntegralExists)).unique
    rw [Measure.restrict_restrict (hm ht)]
    exact hgf _ (m.inter_mem ht hs) ((measure_mono Set.inter_subset_right).trans_lt hμs.lt_top)
  rw [integral_norm_eq_pos_sub_neg hgi, integral_norm_eq_pos_sub_neg hfi]
  have h_meas_nonneg_g : {x | 0 ≤ g x} ∈ m :=
    (@stronglyMeasurable_const _ _ m _ _).measurableSet_le hg
  have h_meas_nonpos_g : {x | g x ≤ 0} ∈ m :=
    hg.measurableSet_le (@stronglyMeasurable_const _ _ m _ _)
  refine sub_le_sub ?_ ?_
  · rw [he _ h_meas_nonneg_g]
    exact setIntegral_le_nonneg (hm h_meas_nonneg_g) hf hfi
  · rw [he _ h_meas_nonpos_g]
    exact setIntegral_nonpos_le (hm h_meas_nonpos_g) hf hfi

/-- Let `m` be a sub-σ-algebra of `m0`, `f` an `m0`-measurable function and `g` an `m`-measurable
function, such that their integrals coincide on `m`-measurable sets with finite measure.
Then `∫⁻ x in s, ‖g x‖ₑ ∂μ ≤ ∫⁻ x in s, ‖f x‖ₑ ∂μ` on all `m`-measurable sets with finite
measure. -/
theorem lintegral_enorm_le_of_forall_fin_meas_integral_eq (hm : m ≤ m0) {f g : α → ℝ}
    (hf : StronglyMeasurable f) (hfi : IntegrableOn f s μ) (hg : StronglyMeasurable[m] g)
    (hgi : IntegrableOn g s μ)
    (hgf : ∀ t, t ∈ m → μ t < ∞ → HasBochnerIntegral (g - f) 0 (μ.restrict t))
    (hs : s ∈ m) (hμs : μ s ≠ ∞) : (∫⁻ x in s, ‖g x‖ₑ ∂μ) ≤ ∫⁻ x in s, ‖f x‖ₑ ∂μ := by
  rw [← ofReal_integral_norm_eq_lintegral_enorm hfi, ←
    ofReal_integral_norm_eq_lintegral_enorm hgi, ENNReal.ofReal_le_ofReal_iff]
  · exact integral_norm_le_of_forall_fin_meas_integral_eq hm hf hfi hg hgi hgf hs hμs
  · exact integral_nonneg (fun _ ↦ norm_nonneg _) hfi.norm.bochnerIntegralExists

end IntegralNormLE

end MeasureTheory
