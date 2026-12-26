/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Sébastien Gouëzel, Yury Kudryashov, Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Properties of integration with respect to the Lebesgue measure -/

public section


open Set Filter MeasureTheory MeasureTheory.Measure TopologicalSpace

section regionBetween

variable {α : Type*}
variable [SigmaAlgebra α] {μ : Measure α} {f g : α → ℝ} {s : Set α}

theorem volume_regionBetween_eq_integral' [SigmaFinite μ] (f_int : IntegrableOn f s μ)
    (g_int : IntegrableOn g s μ) (hs : MeasurableSet s) (hfg : f ≤ᵐ[μ.restrict s] g) :
    (μ.prod volume) (regionBetween f g s) =
      ENNReal.ofReal (integral (μ.restrict s) (g - f) (g_int.sub f_int).bochnerIntegralExists) := by
  have h : g - f =ᵐ[μ.restrict s] fun x => Real.toNNReal (g x - f x) :=
    hfg.mono fun x hx => (Real.coe_toNNReal _ <| sub_nonneg.2 hx).symm
  rw [Measure.prod_eq_productBySections μ volume,
    volume_regionBetween_eq_lintegral f_int.aemeasurable g_int.aemeasurable hs,
    integral_congr_ae h (g_int.sub f_int).bochnerIntegralExists, lintegral_congr_ae,
    lintegral_coe_eq_integral _ ((integrable_congr h).mp (g_int.sub f_int))]
  rfl

/-- If two functions are integrable on a measurable set, and one function is less than
or equal to the other on that set, then the volume of the region
between the two functions can be represented as an integral. -/
theorem volume_regionBetween_eq_integral [SigmaFinite μ] (f_int : IntegrableOn f s μ)
    (g_int : IntegrableOn g s μ) (hs : MeasurableSet s) (hfg : ∀ x ∈ s, f x ≤ g x) :
    (μ.prod volume) (regionBetween f g s) =
      ENNReal.ofReal (integral (μ.restrict s) (g - f) (g_int.sub f_int).bochnerIntegralExists) :=
  volume_regionBetween_eq_integral' f_int g_int hs
    ((ae_restrict_iff' hs).mpr (Eventually.of_forall hfg))

end regionBetween

section SummableNormIcc

open ContinuousMap

/- The following lemma is a minor variation on `integrable_of_summable_norm_restrict` in
`Mathlib/MeasureTheory/Integral/Bochner/Set.lean`, but it is placed here because it needs to know
that `Icc a b` has volume `b - a`. -/
/-- If the sequence with `n`-th term the sup norm of `fun x ↦ f (x + n)` on the interval `Icc 0 1`,
for `n ∈ ℤ`, is summable, then `f` is integrable on `ℝ`. -/
theorem Real.integrable_of_summable_norm_Icc {E : Type*} [NormedAddCommGroup E] {f : C(ℝ, E)}
    (hf : Summable fun n : ℤ => ‖(f.comp <| ContinuousMap.addRight n).restrict (Icc 0 1)‖) :
    Integrable f := by
  refine integrable_of_summable_norm_restrict (.of_nonneg_of_le
    (fun n : ℤ => mul_nonneg (norm_nonneg
      (f.restrict (⟨Icc (n : ℝ) ((n : ℝ) + 1), isCompact_Icc⟩ : Compacts ℝ)))
        ENNReal.toReal_nonneg) (fun n => ?_) hf) ?_
  · simp only [Compacts.coe_mk, le_add_iff_nonneg_right, zero_le_one, volume_real_Icc_of_le,
      add_sub_cancel_left, mul_one, norm_le _ (norm_nonneg _), ContinuousMap.restrict_apply]
    intro x
    have := ((f.comp <| ContinuousMap.addRight n).restrict (Icc 0 1)).norm_coe_le_norm
        ⟨x - n, ⟨sub_nonneg.mpr x.2.1, sub_le_iff_le_add'.mpr x.2.2⟩⟩
    simpa only [ContinuousMap.restrict_apply, comp_apply, coe_addRight, Subtype.coe_mk,
      sub_add_cancel] using this
  · exact iUnion_Icc_intCast ℝ

end SummableNormIcc

/-!
### Substituting `-x` for `x`

These lemmas are stated in terms of either `Iic` or `Ioi` (neglecting `Iio` and `Ici`) to match
mathlib's conventions for integrals over finite intervals (see `intervalIntegral`). For the case
of finite integrals, see `intervalIntegral.integral_comp_neg`.
-/


section Neg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {v : E}

theorem hasBochnerIntegral_comp_neg_Iic_iff (c : ℝ) :
    HasBochnerIntegral (fun x ↦ f (-x)) v (volume.restrict (Iic c)) ↔
      HasBochnerIntegral f v (volume.restrict (Ioi (-c))) := by
  have A : MeasurableEmbedding fun x : ℝ ↦ -x :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have he := A.hasBochnerIntegral_restrict_map_iff (μ := volume) (g := f) (v := v)
    (s := Ici (-c))
  rw [Measure.map_neg_eq_self (volume : Measure ℝ)] at he
  simp only [neg_preimage, neg_Ici, neg_neg, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm] at he
  exact he.symm

theorem hasBochnerIntegral_comp_neg_Ioi_iff (c : ℝ) :
    HasBochnerIntegral (fun x ↦ f (-x)) v (volume.restrict (Ioi c)) ↔
      HasBochnerIntegral f v (volume.restrict (Iic (-c))) := by
  simpa only [neg_neg] using
    (hasBochnerIntegral_comp_neg_Iic_iff (f := fun x ↦ f (-x)) (v := v) (-c)).symm

@[simp]
theorem integral_comp_neg_Iic (c : ℝ) (f : ℝ → E)
    (hf : BochnerIntegralExists f (volume.restrict (Ioi (-c))) := by bochner_integral_exists) :
    integral (volume.restrict (Iic c)) (fun x ↦ f (-x))
      ((hasBochnerIntegral_comp_neg_Iic_iff c).mpr hf.choose_spec).bochnerIntegralExists =
        integral (volume.restrict (Ioi (-c))) f hf :=
  ((hasBochnerIntegral_comp_neg_Iic_iff c).mpr (hasBochnerIntegral_integral hf)).integral_eq

@[simp]
theorem integral_comp_neg_Ioi (c : ℝ) (f : ℝ → E)
    (hf : BochnerIntegralExists f (volume.restrict (Iic (-c))) := by bochner_integral_exists) :
    integral (volume.restrict (Ioi c)) (fun x ↦ f (-x))
      ((hasBochnerIntegral_comp_neg_Ioi_iff c).mpr hf.choose_spec).bochnerIntegralExists =
        integral (volume.restrict (Iic (-c))) f hf :=
  ((hasBochnerIntegral_comp_neg_Ioi_iff c).mpr (hasBochnerIntegral_integral hf)).integral_eq

theorem MeasureTheory.HasBochnerIntegral.comp_abs
    (hf : HasBochnerIntegral f v (volume.restrict (Ioi 0))) :
    HasBochnerIntegral (fun x ↦ f |x|) (v + v) volume := by
  have hp : HasBochnerIntegral (fun x ↦ f |x|) v (volume.restrict (Ioi 0)) :=
    hf.congr <| (ae_restrict_iff' measurableSet_Ioi).mpr <|
      ae_of_all _ fun x hx ↦ congrArg f (abs_of_pos hx).symm
  have hn : HasBochnerIntegral (fun x ↦ f |x|) v (volume.restrict (Iic 0)) := by
    have h := (hasBochnerIntegral_comp_neg_Iic_iff (f := f) (v := v) 0).mpr
      (by simpa using hf)
    exact h.congr <| (ae_restrict_iff' measurableSet_Iic).mpr <|
      ae_of_all _ fun x hx ↦ congrArg f (abs_of_nonpos hx).symm
  simpa only [Iic_union_Ioi, Measure.restrict_univ] using
    hn.union hp (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi

theorem integral_comp_abs {f : ℝ → ℝ}
    (hf : BochnerIntegralExists f (volume.restrict (Ioi 0)) := by bochner_integral_exists) :
    integral volume (fun x ↦ f |x|) hf.choose_spec.comp_abs.bochnerIntegralExists =
      2 * integral (volume.restrict (Ioi 0)) f hf := by
  rw [two_mul]
  exact (hasBochnerIntegral_integral hf).comp_abs.integral_eq

end Neg
