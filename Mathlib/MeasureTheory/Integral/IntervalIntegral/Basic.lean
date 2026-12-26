/-
Copyright (c) 2020 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov, Patrick Massot, Sébastien Gouëzel, Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.ChangeMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Series
public import Mathlib.MeasureTheory.Integral.Bochner.Order
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.HasIntegral
public import Mathlib.Analysis.Normed.Operator.CompleteCodomain

import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Integral over an interval

The interval integral uses the unique oriented value specified in
`Mathlib.MeasureTheory.Integral.IntervalIntegral.HasIntegral`. In a complete target,
`IntervalIntegrable` supplies the required evidence. In general, the same laws hold
with explicit `IntervalIntegralExists` witnesses.

Restriction to a subinterval can change whether the integral lies in the target.
The adjacent-interval laws use two pieces of evidence to derive the third.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Function TopologicalSpace
open scoped Topology Filter ENNReal Interval NNReal

variable {ι 𝕜 E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace intervalIntegral

section Basic

variable {a b : ℝ} {f g : ℝ → E} {μ : Measure ℝ}

@[simp]
theorem integral_zero : (∫ _ in a..b, (0 : E) ∂μ) = 0 :=
  HasIntervalIntegral.zero.intervalIntegral_eq

theorem integral_of_le (h : a ≤ b)
    (hf : IntervalIntegralExists f μ a b := by interval_integral_exists) :
    ∫ x in a..b, f x ∂μ = integral (μ.restrict (Ioc a b)) f (hf.bochnerIntegralExists_of_le h) :=
  ((hasIntervalIntegral_iff_of_le h).mp (hasIntervalIntegral_intervalIntegral hf)).integral_eq.symm

@[simp]
theorem integral_same : ∫ x in a..a, f x ∂μ = 0 :=
  HasIntervalIntegral.refl.intervalIntegral_eq

theorem integral_symm (a b : ℝ)
    (hf : IntervalIntegralExists f μ a b := by interval_integral_exists) :
    ∫ x in b..a, f x ∂μ = -∫ x in a..b, f x ∂μ :=
  (hasIntervalIntegral_intervalIntegral hf).symm.intervalIntegral_eq

theorem integral_of_ge (h : b ≤ a)
    (hf : IntervalIntegralExists f μ a b := by interval_integral_exists) :
    ∫ x in a..b, f x ∂μ =
      -integral (μ.restrict (Ioc b a)) f (hf.symm.bochnerIntegralExists_of_le h) := by
  rw [integral_symm b a hf.symm, integral_of_le h hf.symm]

theorem intervalIntegral_eq_integral_uIoc (f : ℝ → E) (a b : ℝ) (μ : Measure ℝ)
    (hf : IntervalIntegralExists f μ a b := by interval_integral_exists) :
    ∫ x in a..b, f x ∂μ =
      (if a ≤ b then 1 else -1 : ℝ) • integral (μ.restrict (Ι a b)) f hf.bochnerIntegralExists := by
  have h : HasBochnerIntegral f (if a ≤ b then intervalIntegral f a b μ hf
      else -intervalIntegral f a b μ hf) (μ.restrict (Ι a b)) :=
    hasIntervalIntegral_intervalIntegral hf
  rw [h.integral_eq]
  split_ifs <;> simp

theorem norm_intervalIntegral_eq (f : ℝ → E) (a b : ℝ) (μ : Measure ℝ)
    (hf : IntervalIntegralExists f μ a b := by interval_integral_exists) :
    ‖∫ x in a..b, f x ∂μ‖ = ‖integral (μ.restrict (Ι a b)) f hf.bochnerIntegralExists‖ := by
  rw [intervalIntegral_eq_integral_uIoc f a b μ hf, norm_smul]
  split_ifs <;> simp only [norm_neg, norm_one, one_mul]

theorem abs_intervalIntegral_eq (f : ℝ → ℝ) (a b : ℝ) (μ : Measure ℝ)
    (hf : IntervalIntegralExists f μ a b := by interval_integral_exists) :
    |∫ x in a..b, f x ∂μ| = |integral (μ.restrict (Ι a b)) f hf.bochnerIntegralExists| :=
  norm_intervalIntegral_eq f a b μ hf

theorem integral_cases (f : ℝ → E) (a b : ℝ)
    (hf : IntervalIntegralExists f μ a b := by interval_integral_exists) :
    (∫ x in a..b, f x ∂μ) ∈
      ({integral (μ.restrict (Ι a b)) f hf.bochnerIntegralExists,
        -integral (μ.restrict (Ι a b)) f hf.bochnerIntegralExists} : Set E) := by
  rw [intervalIntegral_eq_integral_uIoc f a b μ hf]
  split_ifs <;> simp

theorem _root_.MeasureTheory.IntervalIntegralExists.min_max (hf : IntervalIntegralExists f μ a b) :
    IntervalIntegralExists f μ (min a b) (max a b) := by
  rw [intervalIntegralExists_iff, uIoc_of_le min_le_max]
  exact hf.bochnerIntegralExists

theorem norm_integral_min_max (f : ℝ → E)
    (hf : IntervalIntegralExists f μ a b := by interval_integral_exists) :
    ‖intervalIntegral f (min a b) (max a b) μ hf.min_max‖ = ‖∫ x in a..b, f x ∂μ‖ := by
  rw [integral_of_le min_le_max hf.min_max, norm_intervalIntegral_eq f a b μ hf]
  rfl

theorem norm_integral_eq_norm_integral_uIoc (f : ℝ → E)
    (hf : IntervalIntegralExists f μ a b := by interval_integral_exists) :
    ‖∫ x in a..b, f x ∂μ‖ = ‖integral (μ.restrict (Ι a b)) f hf.bochnerIntegralExists‖ :=
  norm_intervalIntegral_eq f a b μ hf

theorem abs_integral_eq_abs_integral_uIoc (f : ℝ → ℝ)
    (hf : IntervalIntegralExists f μ a b := by interval_integral_exists) :
    |∫ x in a..b, f x ∂μ| = |integral (μ.restrict (Ι a b)) f hf.bochnerIntegralExists| :=
  abs_intervalIntegral_eq f a b μ hf

private theorem integral_nonneg_eq_norm {g : ℝ → ℝ} {v : ℝ}
    (hg : HasBochnerIntegral g v μ) (h : 0 ≤ᵐ[μ] g) : v = ‖hg.integrable.toL1 g‖ := by
  let G := hg.integrable.toL1 g
  have hG : 0 ≤ᵐ[μ] G := by
    filter_upwards [h, hg.integrable.coeFn_toL1] with x hx he using he.symm ▸ hx
  have hp : Lp.posPart G = G := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_posPart G, hG] with x hx hnon
    exact hx.trans (max_eq_left hnon)
  have hn : Lp.negPart G = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [Lp.coeFn_negPart G, hG] with x hx hnon
    change 0 ≤ G x at hnon
    rw [hx, min_eq_right hnon, neg_zero, Pi.zero_apply]
  refine (hg.unique hg.integrable.hasBochnerIntegral).trans ?_
  change L1.integral G = ‖G‖
  rw [L1.integral_eq_norm_posPart_sub, hp, hn, norm_zero, sub_zero]

private theorem norm_le_of_norm_le {g : ℝ → ℝ} {v : E} {w : ℝ}
    (hf : HasBochnerIntegral f v μ) (hg : HasBochnerIntegral g w μ)
    (h : ∀ᵐ t ∂μ, ‖f t‖ ≤ g t) : ‖v‖ ≤ w := by
  rw [integral_nonneg_eq_norm hg (h.mono fun _ ht ↦ (norm_nonneg _).trans ht)]
  refine hf.norm_le.trans (Lp.norm_le_norm_of_ae_le ?_)
  filter_upwards [hf.integrable.coeFn_toL1, hg.integrable.coeFn_toL1, h] with x h₁ h₂ hx
  rw [h₁, h₂]
  exact hx.trans (le_abs_self _)

theorem norm_integral_le_integral_norm_uIoc (hf : IntervalIntegralExists f μ a b) :
    ‖∫ x in a..b, f x ∂μ‖ ≤ integral (μ.restrict (Ι a b)) (fun x ↦ ‖f x‖)
      hf.bochnerIntegralExists.integrable.norm.bochnerIntegralExists := by
  rw [norm_intervalIntegral_eq f a b μ hf]
  exact norm_le_of_norm_le (hasBochnerIntegral_integral _) (hasBochnerIntegral_integral _)
    (ae_of_all _ fun _ ↦ le_rfl)

theorem norm_integral_le_abs_integral_norm (hf : IntervalIntegralExists f μ a b) :
    ‖∫ x in a..b, f x ∂μ‖ ≤
      |intervalIntegral (fun x ↦ ‖f x‖) a b μ
        hf.intervalIntegrable.norm.intervalIntegralExists| := by
  rw [abs_intervalIntegral_eq _ a b μ hf.intervalIntegrable.norm.intervalIntegralExists]
  exact (norm_integral_le_integral_norm_uIoc hf).trans (le_abs_self _)

theorem norm_integral_le_integral_norm (h : a ≤ b) (hf : IntervalIntegralExists f μ a b) :
    ‖∫ x in a..b, f x ∂μ‖ ≤
      intervalIntegral (fun x ↦ ‖f x‖) a b μ hf.intervalIntegrable.norm.intervalIntegralExists := by
  rw [intervalIntegral_eq_integral_uIoc _ _ _ _ hf.intervalIntegrable.norm.intervalIntegralExists,
    ite_eq_left h, one_smul]
  exact norm_integral_le_integral_norm_uIoc hf

theorem norm_integral_le_abs_of_norm_le {g : ℝ → ℝ} (h : ∀ᵐ t ∂μ.restrict (Ι a b), ‖f t‖ ≤ g t)
    (hbound : IntervalIntegrable g μ a b) (hf : IntervalIntegralExists f μ a b) :
    ‖∫ t in a..b, f t ∂μ‖ ≤ |∫ t in a..b, g t ∂μ| := by
  rw [norm_intervalIntegral_eq f a b μ hf, abs_intervalIntegral_eq g a b μ
    hbound.intervalIntegralExists]
  exact (norm_le_of_norm_le (hasBochnerIntegral_integral _) (hasBochnerIntegral_integral _) h).trans
    (le_abs_self _)

theorem norm_integral_le_of_norm_le {g : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ᵐ t ∂μ, t ∈ Ioc a b → ‖f t‖ ≤ g t) (hbound : IntervalIntegrable g μ a b)
    (hf : IntervalIntegralExists f μ a b) :
    ‖∫ t in a..b, f t ∂μ‖ ≤ ∫ t in a..b, g t ∂μ := by
  rw [integral_of_le hab hf, integral_of_le hab hbound.intervalIntegralExists]
  exact norm_le_of_norm_le (hasBochnerIntegral_integral _) (hasBochnerIntegral_integral _)
    ((ae_restrict_iff' measurableSet_Ioc).mpr h)

theorem norm_integral_le_of_norm_le_const_ae {a b C : ℝ} {f : ℝ → E}
    (h : ∀ᵐ x, x ∈ Ι a b → ‖f x‖ ≤ C) (hf : IntervalIntegralExists f volume a b) :
    ‖∫ x in a..b, f x‖ ≤ C * |b - a| := by
  rw [norm_intervalIntegral_eq f a b volume hf]
  have : IsFiniteMeasure (volume.restrict (Ι a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hC := hasBochnerIntegral_const (μ := volume.restrict (Ι a b)) C
  rw [measureReal_restrict_apply_univ, uIoc, Real.volume_real_Ioc_of_le inf_le_sup,
    max_sub_min_eq_abs, smul_eq_mul, mul_comm] at hC
  exact norm_le_of_norm_le (hasBochnerIntegral_integral _) hC
    ((ae_restrict_iff' measurableSet_uIoc).mpr h)

theorem norm_integral_le_of_norm_le_const {a b C : ℝ} {f : ℝ → E}
    (h : ∀ x ∈ Ι a b, ‖f x‖ ≤ C) (hf : IntervalIntegralExists f volume a b) :
    ‖∫ x in a..b, f x‖ ≤ C * |b - a| :=
  norm_integral_le_of_norm_le_const_ae (Eventually.of_forall h) hf

@[simp]
nonrec theorem integral_add (hf : IntervalIntegralExists f μ a b)
    (hg : IntervalIntegralExists g μ a b) :
    intervalIntegral (fun x ↦ f x + g x) a b μ (hf.add hg) =
      (∫ x in a..b, f x ∂μ) + ∫ x in a..b, g x ∂μ :=
  ((hasIntervalIntegral_intervalIntegral hf).add
    (hasIntervalIntegral_intervalIntegral hg)).intervalIntegral_eq

nonrec theorem integral_finsetSum {ι} {s : Finset ι} {f : ι → ℝ → E}
    (h : ∀ i ∈ s, IntervalIntegralExists (f i) μ a b) :
    intervalIntegral (∑ i ∈ s, f i) a b μ (IntervalIntegralExists.sum h) =
      ∑ i ∈ s.attach, intervalIntegral (f i.val) a b μ (h i.val i.property) := by
  have hs : HasIntervalIntegral (∑ i ∈ s.attach, f i.val)
      (∑ i ∈ s.attach, intervalIntegral (f i.val) a b μ (h i.val i.property)) μ a b :=
    HasIntervalIntegral.sum (u := fun i : s ↦ f i.val)
      (fun i _ ↦ hasIntervalIntegral_intervalIntegral (h i.val i.property))
  rw [Finset.sum_attach] at hs
  exact hs.intervalIntegral_eq

@[simp]
nonrec theorem integral_neg (hf : IntervalIntegralExists f μ a b) :
    intervalIntegral (fun x ↦ -f x) a b μ hf.neg = -∫ x in a..b, f x ∂μ :=
  (hasIntervalIntegral_intervalIntegral hf).neg.intervalIntegral_eq

@[simp]
theorem integral_sub (hf : IntervalIntegralExists f μ a b) (hg : IntervalIntegralExists g μ a b) :
    intervalIntegral (fun x ↦ f x - g x) a b μ (hf.sub hg) =
      (∫ x in a..b, f x ∂μ) - ∫ x in a..b, g x ∂μ :=
  ((hasIntervalIntegral_intervalIntegral hf).sub
    (hasIntervalIntegral_intervalIntegral hg)).intervalIntegral_eq

/-- A bounded scalar action preserves the existence and value of the integral. -/
@[simp]
nonrec theorem integral_smul {R : Type*} [NormedRing R] [Module R E] [IsBoundedSMul R E]
    [SMulCommClass ℝ R E] (r : R) (f : ℝ → E)
    (hf : IntervalIntegralExists f μ a b := by interval_integral_exists) :
    intervalIntegral (fun x ↦ r • f x) a b μ (hf.smul r) = r • ∫ x in a..b, f x ∂μ :=
  ((hasIntervalIntegral_intervalIntegral hf).smul r).intervalIntegral_eq

theorem _root_.IntervalIntegrable.integral_smul [CompleteSpace E]
    {R : Type*} [NormedRing R] [Module R E] [IsBoundedSMul R E] [SMulCommClass ℝ R E]
    {f : ℝ → E} (r : R) (hf : IntervalIntegrable f μ a b) :
    intervalIntegral (fun x ↦ r • f x) a b μ (hf.intervalIntegralExists.smul r) =
      r • ∫ x in a..b, f x ∂μ :=
  intervalIntegral.integral_smul r f hf.intervalIntegralExists

@[simp]
theorem integral_const_mul [NormedDivisionRing 𝕜] [NormedAlgebra ℝ 𝕜] (r : 𝕜) (f : ℝ → 𝕜)
    (hf : IntervalIntegralExists f μ a b := by interval_integral_exists) :
    intervalIntegral (fun x ↦ r * f x) a b μ (hf.smul r) = r * ∫ x in a..b, f x ∂μ :=
  integral_smul r f hf

theorem integral_const' (c : E) (hμ : μ (Ι a b) ≠ ∞ := by finiteness) :
    ∫ _ in a..b, c ∂μ = (μ.real (Ioc a b) - μ.real (Ioc b a)) • c :=
  (hasIntervalIntegral_const_of_ne_top c hμ).intervalIntegral_eq

@[simp]
theorem integral_const (c : E) : ∫ _ in a..b, c = (b - a) • c := by
  rw [integral_const' _ measure_Ioc_lt_top.ne]
  simp only [Real.volume_Ioc, ENNReal.toReal_ofReal', ← neg_sub b,
    max_zero_sub_eq_self, measureReal_def]

end Basic

section ContinuousLinearMap

variable {a b : ℝ} {μ : Measure ℝ} {f : ℝ → E} [RCLike 𝕜] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem _root_.ContinuousLinearMap.intervalIntegral_apply {φ : ℝ → F →L[𝕜] E}
    (hφ : IntervalIntegralExists φ μ a b) (v : F) :
    (∫ x in a..b, φ x ∂μ) v = intervalIntegral (fun x ↦ φ x v) a b μ
      (hφ.continuousLinearMap ((ContinuousLinearMap.apply 𝕜 E v).restrictScalars ℝ)) :=
  ((hasIntervalIntegral_intervalIntegral hφ).continuousLinearMap
    ((ContinuousLinearMap.apply 𝕜 E v).restrictScalars ℝ)).intervalIntegral_eq.symm

variable [NormedSpace ℝ F]

theorem _root_.ContinuousLinearMap.intervalIntegral_comp_comm (L : E →L[𝕜] F)
    (hf : IntervalIntegralExists f μ a b) :
    intervalIntegral (fun x ↦ L (f x)) a b μ (hf.continuousLinearMap (L.restrictScalars ℝ)) =
      L (∫ x in a..b, f x ∂μ) :=
  ((hasIntervalIntegral_intervalIntegral hf).continuousLinearMap
    (L.restrictScalars ℝ)).intervalIntegral_eq

theorem _root_.LinearIsometry.intervalIntegral_comp_comm (L : E →ₗᵢ[𝕜] F) (f : ℝ → E)
    (hf : IntervalIntegralExists f μ a b := by interval_integral_exists) :
    intervalIntegral (fun x ↦ L (f x)) a b μ
      (hf.continuousLinearMap (L.toContinuousLinearMap.restrictScalars ℝ)) =
        L (∫ x in a..b, f x ∂μ) :=
  L.toContinuousLinearMap.intervalIntegral_comp_comm hf

@[simp]
nonrec theorem integral_smul_const (f : ℝ → 𝕜) (c : E)
    (hf : IntervalIntegralExists f μ a b := by interval_integral_exists) :
    intervalIntegral (fun x ↦ f x • c) a b μ
      (hf.continuousLinearMap ((ContinuousLinearMap.toSpanSingleton 𝕜 c).restrictScalars ℝ)) =
        (∫ x in a..b, f x ∂μ) • c :=
  (ContinuousLinearMap.toSpanSingleton 𝕜 c).intervalIntegral_comp_comm hf

end ContinuousLinearMap

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ} {μ : Measure ℝ}

@[simp]
theorem integral_mul_const (r : 𝕜) (f : ℝ → 𝕜)
    (hf : IntervalIntegralExists f μ a b := by interval_integral_exists) :
    intervalIntegral (fun x ↦ f x * r) a b μ
      (hf.continuousLinearMap ((ContinuousLinearMap.toSpanSingleton 𝕜 r).restrictScalars ℝ)) =
        (∫ x in a..b, f x ∂μ) * r :=
  integral_smul_const f r hf

@[simp]
theorem integral_div (r : 𝕜) (f : ℝ → 𝕜) {hr : IsUnit r}
    (hf : IntervalIntegralExists f μ a b := by interval_integral_exists) :
    intervalIntegral (fun x ↦ f x / r) a b μ
      (by simp only [div_eq_mul_inv₀]
          exact hf.continuousLinearMap
            ((ContinuousLinearMap.toSpanSingleton 𝕜 r⁻¹).restrictScalars ℝ)) =
        (∫ x in a..b, f x ∂μ) / r := by
  simpa only [div_eq_mul_inv₀] using integral_mul_const r⁻¹ f hf

nonrec theorem _root_.RCLike.intervalIntegral_ofReal {f : ℝ → ℝ}
    (hf : IntervalIntegralExists f μ a b := by interval_integral_exists) :
    intervalIntegral (fun x ↦ (f x : 𝕜)) a b μ
      (hf.continuousLinearMap (@RCLike.ofRealLI 𝕜 _).toContinuousLinearMap) =
        ↑(∫ x in a..b, f x ∂μ) :=
  (@RCLike.ofRealLI 𝕜 _).intervalIntegral_comp_comm f hf

nonrec theorem integral_ofReal {f : ℝ → ℝ}
    (hf : IntervalIntegralExists f μ a b := by interval_integral_exists) :
    intervalIntegral (fun x ↦ (f x : ℂ)) a b μ
      (hf.continuousLinearMap (@RCLike.ofRealLI ℂ _).toContinuousLinearMap) =
        ↑(∫ x in a..b, f x ∂μ) :=
  RCLike.intervalIntegral_ofReal hf

theorem intervalIntegral_re (hf : IntervalIntegrable f μ a b) :
    intervalIntegral (fun x ↦ RCLike.re (f x)) a b μ
      (hf.intervalIntegralExists.continuousLinearMap RCLike.reCLM) =
        RCLike.re (∫ x in a..b, f x ∂μ) :=
  RCLike.reCLM.intervalIntegral_comp_comm hf.intervalIntegralExists

theorem intervalIntegral_im (hf : IntervalIntegrable f μ a b) :
    intervalIntegral (fun x ↦ RCLike.im (f x)) a b μ
      (hf.intervalIntegralExists.continuousLinearMap RCLike.imCLM) =
        RCLike.im (∫ x in a..b, f x ∂μ) :=
  RCLike.imCLM.intervalIntegral_comp_comm hf.intervalIntegralExists

open scoped ComplexConjugate in
theorem intervalIntegral_conj (hf : IntervalIntegrable f μ a b) :
    intervalIntegral (fun x ↦ conj (f x)) a b μ
      (hf.intervalIntegralExists.continuousLinearMap
        RCLike.conjLIE.toLinearIsometry.toContinuousLinearMap) = conj (∫ x in a..b, f x ∂μ) :=
  RCLike.conjLIE.toLinearIsometry.intervalIntegral_comp_comm f hf.intervalIntegralExists

end RCLike

section ChangeOfVariables

variable {a b c d : ℝ} {f : ℝ → E} {v : E} {μ : Measure ℝ}

theorem _root_.MeasureTheory.HasIntervalIntegral.smul_measure {r : ℝ≥0∞}
    (h : HasIntervalIntegral f v μ a b) (hr : r ≠ ∞) :
    HasIntervalIntegral f (r.toReal • v) (r • μ) a b := by
  unfold HasIntervalIntegral at *
  rw [Measure.restrict_smul]
  simpa only [smul_ite, smul_neg] using h.smul_measure hr

theorem hasIntervalIntegral_top_smul_measure_iff :
    HasIntervalIntegral f v ((∞ : ℝ≥0∞) • μ) a b ↔ f =ᵐ[μ.restrict (Ι a b)] 0 ∧ v = 0 := by
  rw [HasIntervalIntegral, Measure.restrict_smul, hasBochnerIntegral_top_smul_measure_iff]
  split_ifs <;> simp

theorem integral_smul_measure (r : ℝ≥0∞) (hr : r ≠ ∞)
    (hf : IntervalIntegralExists f μ a b := by interval_integral_exists) :
    intervalIntegral f a b (r • μ) (hf.choose_spec.smul_measure hr).intervalIntegralExists =
      r.toReal • ∫ x in a..b, f x ∂μ :=
  ((hasIntervalIntegral_intervalIntegral hf).smul_measure hr).intervalIntegral_eq

theorem _root_.MeasureTheory.HasIntervalIntegral.comp_add_right
    (hf : HasIntervalIntegral f v volume (a + d) (b + d)) :
    HasIntervalIntegral (fun x ↦ f (x + d)) v volume a b := by
  wlog hab : a ≤ b generalizing a b v
  · simpa only [neg_neg] using (this hf.symm (le_of_not_ge hab)).symm
  rw [hasIntervalIntegral_iff_of_le hab]
  rw [hasIntervalIntegral_iff_of_le (add_le_add_left hab d)] at hf
  have A : MeasurableEmbedding (fun x : ℝ ↦ x + d) :=
    (Homeomorph.addRight d).isClosedEmbedding.measurableEmbedding
  rw [← map_add_right_eq_self volume d, A.restrict_map] at hf
  apply (A.hasBochnerIntegral_map_iff (g := f)).mp
  simpa using hf

theorem _root_.MeasureTheory.HasIntervalIntegral.comp_mul_right
    (hf : HasIntervalIntegral f v volume (a * c) (b * c)) (hc : c ≠ 0) :
    HasIntervalIntegral (fun x ↦ f (x * c)) (Checked.inv c hc.isUnit • v) volume a b := by
  wlog hab : a ≤ b generalizing a b v
  · simpa only [smul_neg, neg_neg] using (this hf.symm (le_of_not_ge hab)).symm
  rw [hasIntervalIntegral_iff_of_le hab]
  have A : MeasurableEmbedding (fun x : ℝ ↦ x * c) :=
    (Homeomorph.mulRight₀ _ hc).isClosedEmbedding.measurableEmbedding
  apply (A.hasBochnerIntegral_map_iff (g := f)).mp
  have hfin : ENNReal.ofReal |c⁻¹| ≠ ∞ := ENNReal.ofReal_ne_top
  rcases hc.lt_or_gt with hn | hp
  · rw [hasIntervalIntegral_iff_of_ge (mul_le_mul_of_nonpos_right hab hn.le)] at hf
    have h := hf.smul_measure hfin
    rw [← Measure.restrict_smul, ← Real.map_volume_mul_right hc, A.restrict_map,
      ENNReal.toReal_ofReal (abs_nonneg _)] at h
    simpa [hn, mul_div_cancel_right₀, abs_of_neg,
      Measure.restrict_congr_set (α := ℝ) (μ := volume) Ico_ae_eq_Ioc] using h
  · rw [hasIntervalIntegral_iff_of_le (mul_le_mul_of_nonneg_right hab hp.le)] at hf
    have h := hf.smul_measure hfin
    rw [← Measure.restrict_smul, ← Real.map_volume_mul_right hc, A.restrict_map,
      ENNReal.toReal_ofReal (abs_nonneg _)] at h
    simpa [hp, mul_div_cancel_right₀, abs_of_pos] using h

theorem _root_.MeasureTheory.IntervalIntegralExists.comp_mul_right
    (hf : IntervalIntegralExists f volume (a * c) (b * c)) :
    IntervalIntegralExists (fun x ↦ f (x * c)) volume a b := by
  by_cases hc : c = 0
  · subst c
    simp only [mul_zero]
    exact (hasIntervalIntegral_const _).intervalIntegralExists
  exact (hf.choose_spec.comp_mul_right hc).intervalIntegralExists

theorem _root_.MeasureTheory.HasIntervalIntegral.comp_mul_left
    (hf : HasIntervalIntegral f v volume (c * a) (c * b)) (hc : c ≠ 0) :
    HasIntervalIntegral (fun x ↦ f (c * x)) (Checked.inv c hc.isUnit • v) volume a b := by
  simpa only [mul_comm c] using
    (HasIntervalIntegral.comp_mul_right (a := a) (b := b)
      (f := f) (v := v) (c := c)
      (by simpa only [mul_comm c] using hf) hc)

theorem _root_.MeasureTheory.IntervalIntegralExists.comp_mul_left
    (hf : IntervalIntegralExists f volume (c * a) (c * b)) :
    IntervalIntegralExists (fun x ↦ f (c * x)) volume a b := by
  by_cases hc : c = 0
  · subst c
    simp only [zero_mul]
    exact (hasIntervalIntegral_const _).intervalIntegralExists
  exact (hf.choose_spec.comp_mul_left hc).intervalIntegralExists

theorem _root_.MeasureTheory.HasIntervalIntegral.comp_div (hc : IsUnit c)
    (hf : HasIntervalIntegral f v volume (a / c) (b / c)) :
    HasIntervalIntegral (fun x ↦ f (x / c)) (c • v) volume a b := by
  simpa only [div_eq_mul_inv₀, inv_inv₀ c (ha := hc)] using
    (HasIntervalIntegral.comp_mul_right (a := a) (b := b)
      (f := f) (v := v) (c := c⁻¹)
      (by simpa only [div_eq_mul_inv₀] using hf) hc.inv₀.ne_zero)

theorem _root_.MeasureTheory.HasIntervalIntegral.comp_add_left
    (hf : HasIntervalIntegral f v volume (d + a) (d + b)) :
    HasIntervalIntegral (fun x ↦ f (d + x)) v volume a b := by
  simpa only [add_comm d] using
    (HasIntervalIntegral.comp_add_right (a := a) (b := b)
      (f := f) (v := v) (d := d)
      (by simpa only [add_comm d] using hf))

theorem _root_.MeasureTheory.HasIntervalIntegral.comp_mul_add
    (hf : HasIntervalIntegral f v volume (c * a + d) (c * b + d)) (hc : c ≠ 0) :
    HasIntervalIntegral (fun x ↦ f (c * x + d)) (Checked.inv c hc.isUnit • v) volume a b := by
  exact hf.comp_add_right.comp_mul_left hc

theorem _root_.MeasureTheory.IntervalIntegralExists.comp_mul_add
    (hf : IntervalIntegralExists f volume (c * a + d) (c * b + d)) :
    IntervalIntegralExists (fun x ↦ f (c * x + d)) volume a b := by
  by_cases hc : c = 0
  · subst c
    simp only [zero_mul]
    exact (hasIntervalIntegral_const _).intervalIntegralExists
  exact (hf.choose_spec.comp_mul_add hc).intervalIntegralExists

theorem _root_.MeasureTheory.HasIntervalIntegral.comp_add_mul
    (hf : HasIntervalIntegral f v volume (d + c * a) (d + c * b)) (hc : c ≠ 0) :
    HasIntervalIntegral (fun x ↦ f (d + c * x)) (Checked.inv c hc.isUnit • v) volume a b := by
  exact hf.comp_add_left.comp_mul_left hc

theorem _root_.MeasureTheory.IntervalIntegralExists.comp_add_mul
    (hf : IntervalIntegralExists f volume (d + c * a) (d + c * b)) :
    IntervalIntegralExists (fun x ↦ f (d + c * x)) volume a b := by
  by_cases hc : c = 0
  · subst c
    simp only [zero_mul]
    exact (hasIntervalIntegral_const _).intervalIntegralExists
  exact (hf.choose_spec.comp_add_mul hc).intervalIntegralExists

theorem _root_.MeasureTheory.HasIntervalIntegral.comp_div_add (hc : IsUnit c)
    (hf : HasIntervalIntegral f v volume (a / c + d) (b / c + d)) :
    HasIntervalIntegral (fun x ↦ f (x / c + d)) (c • v) volume a b := by
  exact hf.comp_add_right.comp_div hc

theorem _root_.MeasureTheory.HasIntervalIntegral.comp_add_div (hc : IsUnit c)
    (hf : HasIntervalIntegral f v volume (d + a / c) (d + b / c)) :
    HasIntervalIntegral (fun x ↦ f (d + x / c)) (c • v) volume a b := by
  exact hf.comp_add_left.comp_div hc

theorem _root_.MeasureTheory.HasIntervalIntegral.comp_mul_sub
    (hf : HasIntervalIntegral f v volume (c * a - d) (c * b - d)) (hc : c ≠ 0) :
    HasIntervalIntegral (fun x ↦ f (c * x - d)) (Checked.inv c hc.isUnit • v) volume a b := by
  simpa only [sub_eq_add_neg] using
    (HasIntervalIntegral.comp_mul_add (a := a) (b := b)
      (f := f) (v := v) (d := -d)
      (by simpa only [sub_eq_add_neg] using hf) hc)

theorem _root_.MeasureTheory.IntervalIntegralExists.comp_mul_sub
    (hf : IntervalIntegralExists f volume (c * a - d) (c * b - d)) :
    IntervalIntegralExists (fun x ↦ f (c * x - d)) volume a b := by
  by_cases hc : c = 0
  · subst c
    simp only [zero_mul]
    exact (hasIntervalIntegral_const _).intervalIntegralExists
  exact (hf.choose_spec.comp_mul_sub hc).intervalIntegralExists

theorem _root_.MeasureTheory.HasIntervalIntegral.comp_sub_mul
    (hf : HasIntervalIntegral f v volume (d - c * b) (d - c * a)) (hc : c ≠ 0) :
    HasIntervalIntegral (fun x ↦ f (d - c * x)) (Checked.inv c hc.isUnit • v) volume a b := by
  simpa only [sub_eq_add_neg, neg_mul_eq_neg_mul, inv_neg₀, smul_neg, neg_smul, neg_neg] using
    (HasIntervalIntegral.comp_add_mul (a := a) (b := b)
      (f := f) (v := -v) (d := d) (c := -c)
      (by simpa only [sub_eq_add_neg, neg_mul_eq_neg_mul] using hf.symm) (neg_ne_zero.mpr hc))

theorem _root_.MeasureTheory.IntervalIntegralExists.comp_sub_mul
    (hf : IntervalIntegralExists f volume (d - c * b) (d - c * a)) :
    IntervalIntegralExists (fun x ↦ f (d - c * x)) volume a b := by
  by_cases hc : c = 0
  · subst c
    simp only [zero_mul]
    exact (hasIntervalIntegral_const _).intervalIntegralExists
  exact (hf.choose_spec.comp_sub_mul hc).intervalIntegralExists

theorem _root_.MeasureTheory.HasIntervalIntegral.comp_div_sub (hc : IsUnit c)
    (hf : HasIntervalIntegral f v volume (a / c - d) (b / c - d)) :
    HasIntervalIntegral (fun x ↦ f (x / c - d)) (c • v) volume a b := by
  simpa only [div_eq_inv_mul₀, inv_inv₀ c (ha := hc)] using
    (HasIntervalIntegral.comp_mul_sub (a := a) (b := b)
      (f := f) (v := v) (d := d) (c := c⁻¹)
      (by simpa only [div_eq_inv_mul₀] using hf) hc.inv₀.ne_zero)

theorem _root_.MeasureTheory.HasIntervalIntegral.comp_sub_div (hc : IsUnit c)
    (hf : HasIntervalIntegral f v volume (d - b / c) (d - a / c)) :
    HasIntervalIntegral (fun x ↦ f (d - x / c)) (c • v) volume a b := by
  simpa only [div_eq_inv_mul₀, inv_inv₀ c (ha := hc)] using
    (HasIntervalIntegral.comp_sub_mul (a := a) (b := b)
      (f := f) (v := v) (d := d) (c := c⁻¹)
      (by simpa only [div_eq_inv_mul₀] using hf) hc.inv₀.ne_zero)

theorem _root_.MeasureTheory.HasIntervalIntegral.comp_sub_right
    (hf : HasIntervalIntegral f v volume (a - d) (b - d)) :
    HasIntervalIntegral (fun x ↦ f (x - d)) v volume a b := by
  simpa only [sub_eq_add_neg] using
    (HasIntervalIntegral.comp_add_right (a := a) (b := b)
      (f := f) (v := v) (d := -d)
      (by simpa only [sub_eq_add_neg] using hf))

theorem _root_.MeasureTheory.HasIntervalIntegral.comp_sub_left
    (hf : HasIntervalIntegral f v volume (d - b) (d - a)) :
    HasIntervalIntegral (fun x ↦ f (d - x)) v volume a b := by
  simpa only [one_mul, one_smul, inv_one₀] using
    (HasIntervalIntegral.comp_sub_mul (a := a) (b := b)
      (f := f) (v := v) (d := d) (c := 1)
      (by simpa only [one_mul] using hf) one_ne_zero)

theorem _root_.MeasureTheory.HasIntervalIntegral.comp_neg
    (hf : HasIntervalIntegral f v volume (-b) (-a)) :
    HasIntervalIntegral (fun x ↦ f (-x)) v volume a b := by
  simpa only [zero_sub] using
    (HasIntervalIntegral.comp_sub_left (a := a) (b := b)
      (f := f) (v := v) (d := 0)
      (by simpa only [zero_sub] using hf))

@[simp]
theorem integral_comp_mul_right (f : ℝ → E) {hc : c ≠ 0}
    (hf : IntervalIntegralExists f volume (a * c) (b * c) := by interval_integral_exists) :
    intervalIntegral (fun x ↦ f (x * c)) a b volume
      (hf.choose_spec.comp_mul_right hc).intervalIntegralExists =
        Checked.inv c hc.isUnit • (∫ x in a * c..b * c, f x) :=
  ((hasIntervalIntegral_intervalIntegral hf).comp_mul_right hc).intervalIntegral_eq

@[simp]
theorem smul_integral_comp_mul_right (f : ℝ → E) (c : ℝ)
    (hf : IntervalIntegralExists f volume (a * c) (b * c) := by interval_integral_exists) :
    c • intervalIntegral (fun x ↦ f (x * c)) a b volume hf.comp_mul_right =
      ∫ x in a * c..b * c, f x := by
  by_cases hc : c = 0
  · subst c
    symm
    apply (intervalIntegral_eq_iff_hasIntervalIntegral hf).mpr
    simp
  rw [integral_comp_mul_right f (hc := hc) hf, smul_inv_smul₀]

@[simp]
theorem integral_comp_mul_left (f : ℝ → E) {hc : c ≠ 0}
    (hf : IntervalIntegralExists f volume (c * a) (c * b) := by interval_integral_exists) :
    intervalIntegral (fun x ↦ f (c * x)) a b volume
      (hf.choose_spec.comp_mul_left hc).intervalIntegralExists =
        Checked.inv c hc.isUnit • (∫ x in c * a..c * b, f x) :=
  ((hasIntervalIntegral_intervalIntegral hf).comp_mul_left hc).intervalIntegral_eq

@[simp]
theorem smul_integral_comp_mul_left (f : ℝ → E) (c : ℝ)
    (hf : IntervalIntegralExists f volume (c * a) (c * b) := by interval_integral_exists) :
    c • intervalIntegral (fun x ↦ f (c * x)) a b volume hf.comp_mul_left =
      ∫ x in c * a..c * b, f x := by
  by_cases hc : c = 0
  · subst c
    symm
    apply (intervalIntegral_eq_iff_hasIntervalIntegral hf).mpr
    simp
  rw [integral_comp_mul_left f (hc := hc) hf, smul_inv_smul₀]

@[simp]
theorem integral_comp_div (f : ℝ → E) {hc : IsUnit c}
    (hf : IntervalIntegralExists f volume (a / c) (b / c) := by interval_integral_exists) :
    intervalIntegral (fun x ↦ f (x / c)) a b volume
      (hf.choose_spec.comp_div hc).intervalIntegralExists =
        c • (∫ x in a / c..b / c, f x) :=
  ((hasIntervalIntegral_intervalIntegral hf).comp_div hc).intervalIntegral_eq

theorem inv_smul_integral_comp_div (f : ℝ → E) (c : ℝ) {hc : IsUnit c}
    (hf : IntervalIntegralExists f volume (a / c) (b / c) := by interval_integral_exists) :
    c⁻¹ • intervalIntegral (fun x ↦ f (x / c)) a b volume
      (hf.choose_spec.comp_div hc).intervalIntegralExists =
        ∫ x in a / c..b / c, f x := by
  rw [integral_comp_div f (hc := hc) hf, inv_smul_smul₀]

@[simp]
theorem integral_comp_add_right (f : ℝ → E) (d : ℝ)
    (hf : IntervalIntegralExists f volume (a + d) (b + d) := by interval_integral_exists) :
    intervalIntegral (fun x ↦ f (x + d)) a b volume
      (hf.choose_spec.comp_add_right).intervalIntegralExists =
        (∫ x in a + d..b + d, f x) :=
  ((hasIntervalIntegral_intervalIntegral hf).comp_add_right).intervalIntegral_eq

@[simp]
theorem integral_comp_add_left (f : ℝ → E) (d : ℝ)
    (hf : IntervalIntegralExists f volume (d + a) (d + b) := by interval_integral_exists) :
    intervalIntegral (fun x ↦ f (d + x)) a b volume
      (hf.choose_spec.comp_add_left).intervalIntegralExists =
        (∫ x in d + a..d + b, f x) :=
  ((hasIntervalIntegral_intervalIntegral hf).comp_add_left).intervalIntegral_eq

@[simp]
theorem integral_comp_mul_add (f : ℝ → E) {hc : c ≠ 0} (d : ℝ)
    (hf : IntervalIntegralExists f volume (c * a + d) (c * b + d) := by interval_integral_exists) :
    intervalIntegral (fun x ↦ f (c * x + d)) a b volume
      (hf.choose_spec.comp_mul_add hc).intervalIntegralExists =
        Checked.inv c hc.isUnit • (∫ x in c * a + d..c * b + d, f x) :=
  ((hasIntervalIntegral_intervalIntegral hf).comp_mul_add hc).intervalIntegral_eq

@[simp]
theorem smul_integral_comp_mul_add (f : ℝ → E) (c : ℝ) (d : ℝ)
    (hf : IntervalIntegralExists f volume (c * a + d) (c * b + d) := by interval_integral_exists) :
    c • intervalIntegral (fun x ↦ f (c * x + d)) a b volume hf.comp_mul_add =
      ∫ x in c * a + d..c * b + d, f x := by
  by_cases hc : c = 0
  · subst c
    symm
    apply (intervalIntegral_eq_iff_hasIntervalIntegral hf).mpr
    simp
  rw [integral_comp_mul_add f (hc := hc) d hf, smul_inv_smul₀]

@[simp]
theorem integral_comp_add_mul (f : ℝ → E) {hc : c ≠ 0} (d : ℝ)
    (hf : IntervalIntegralExists f volume (d + c * a) (d + c * b) := by interval_integral_exists) :
    intervalIntegral (fun x ↦ f (d + c * x)) a b volume
      (hf.choose_spec.comp_add_mul hc).intervalIntegralExists =
        Checked.inv c hc.isUnit • (∫ x in d + c * a..d + c * b, f x) :=
  ((hasIntervalIntegral_intervalIntegral hf).comp_add_mul hc).intervalIntegral_eq

@[simp]
theorem smul_integral_comp_add_mul (f : ℝ → E) (c : ℝ) (d : ℝ)
    (hf : IntervalIntegralExists f volume (d + c * a) (d + c * b) := by interval_integral_exists) :
    c • intervalIntegral (fun x ↦ f (d + c * x)) a b volume hf.comp_add_mul =
      ∫ x in d + c * a..d + c * b, f x := by
  by_cases hc : c = 0
  · subst c
    symm
    apply (intervalIntegral_eq_iff_hasIntervalIntegral hf).mpr
    simp
  rw [integral_comp_add_mul f (hc := hc) d hf, smul_inv_smul₀]

@[simp]
theorem integral_comp_div_add (f : ℝ → E) {hc : IsUnit c} (d : ℝ)
    (hf : IntervalIntegralExists f volume (a / c + d) (b / c + d) := by interval_integral_exists) :
    intervalIntegral (fun x ↦ f (x / c + d)) a b volume
      (hf.choose_spec.comp_div_add hc).intervalIntegralExists =
        c • (∫ x in a / c + d..b / c + d, f x) :=
  ((hasIntervalIntegral_intervalIntegral hf).comp_div_add hc).intervalIntegral_eq

theorem inv_smul_integral_comp_div_add (f : ℝ → E) (c : ℝ) (d : ℝ) {hc : IsUnit c}
    (hf : IntervalIntegralExists f volume (a / c + d) (b / c + d) := by interval_integral_exists) :
    c⁻¹ • intervalIntegral (fun x ↦ f (x / c + d)) a b volume
      (hf.choose_spec.comp_div_add hc).intervalIntegralExists =
        ∫ x in a / c + d..b / c + d, f x := by
  rw [integral_comp_div_add f (hc := hc) d hf, inv_smul_smul₀]

@[simp]
theorem integral_comp_add_div (f : ℝ → E) {hc : IsUnit c} (d : ℝ)
    (hf : IntervalIntegralExists f volume (d + a / c) (d + b / c) := by interval_integral_exists) :
    intervalIntegral (fun x ↦ f (d + x / c)) a b volume
      (hf.choose_spec.comp_add_div hc).intervalIntegralExists =
        c • (∫ x in d + a / c..d + b / c, f x) :=
  ((hasIntervalIntegral_intervalIntegral hf).comp_add_div hc).intervalIntegral_eq

theorem inv_smul_integral_comp_add_div (f : ℝ → E) (c : ℝ) (d : ℝ) {hc : IsUnit c}
    (hf : IntervalIntegralExists f volume (d + a / c) (d + b / c) := by interval_integral_exists) :
    c⁻¹ • intervalIntegral (fun x ↦ f (d + x / c)) a b volume
      (hf.choose_spec.comp_add_div hc).intervalIntegralExists =
        ∫ x in d + a / c..d + b / c, f x := by
  rw [integral_comp_add_div f (hc := hc) d hf, inv_smul_smul₀]

@[simp]
theorem integral_comp_mul_sub (f : ℝ → E) {hc : c ≠ 0} (d : ℝ)
    (hf : IntervalIntegralExists f volume (c * a - d) (c * b - d) := by interval_integral_exists) :
    intervalIntegral (fun x ↦ f (c * x - d)) a b volume
      (hf.choose_spec.comp_mul_sub hc).intervalIntegralExists =
        Checked.inv c hc.isUnit • (∫ x in c * a - d..c * b - d, f x) :=
  ((hasIntervalIntegral_intervalIntegral hf).comp_mul_sub hc).intervalIntegral_eq

@[simp]
theorem smul_integral_comp_mul_sub (f : ℝ → E) (c : ℝ) (d : ℝ)
    (hf : IntervalIntegralExists f volume (c * a - d) (c * b - d) := by interval_integral_exists) :
    c • intervalIntegral (fun x ↦ f (c * x - d)) a b volume hf.comp_mul_sub =
      ∫ x in c * a - d..c * b - d, f x := by
  by_cases hc : c = 0
  · subst c
    symm
    apply (intervalIntegral_eq_iff_hasIntervalIntegral hf).mpr
    simp
  rw [integral_comp_mul_sub f (hc := hc) d hf, smul_inv_smul₀]

@[simp]
theorem integral_comp_sub_mul (f : ℝ → E) {hc : c ≠ 0} (d : ℝ)
    (hf : IntervalIntegralExists f volume (d - c * b) (d - c * a) := by interval_integral_exists) :
    intervalIntegral (fun x ↦ f (d - c * x)) a b volume
      (hf.choose_spec.comp_sub_mul hc).intervalIntegralExists =
        Checked.inv c hc.isUnit • (∫ x in d - c * b..d - c * a, f x) :=
  ((hasIntervalIntegral_intervalIntegral hf).comp_sub_mul hc).intervalIntegral_eq

@[simp]
theorem smul_integral_comp_sub_mul (f : ℝ → E) (c : ℝ) (d : ℝ)
    (hf : IntervalIntegralExists f volume (d - c * b) (d - c * a) := by interval_integral_exists) :
    c • intervalIntegral (fun x ↦ f (d - c * x)) a b volume hf.comp_sub_mul =
      ∫ x in d - c * b..d - c * a, f x := by
  by_cases hc : c = 0
  · subst c
    symm
    apply (intervalIntegral_eq_iff_hasIntervalIntegral hf).mpr
    simp
  rw [integral_comp_sub_mul f (hc := hc) d hf, smul_inv_smul₀]

@[simp]
theorem integral_comp_div_sub (f : ℝ → E) {hc : IsUnit c} (d : ℝ)
    (hf : IntervalIntegralExists f volume (a / c - d) (b / c - d) := by interval_integral_exists) :
    intervalIntegral (fun x ↦ f (x / c - d)) a b volume
      (hf.choose_spec.comp_div_sub hc).intervalIntegralExists =
        c • (∫ x in a / c - d..b / c - d, f x) :=
  ((hasIntervalIntegral_intervalIntegral hf).comp_div_sub hc).intervalIntegral_eq

theorem inv_smul_integral_comp_div_sub (f : ℝ → E) (c : ℝ) (d : ℝ) {hc : IsUnit c}
    (hf : IntervalIntegralExists f volume (a / c - d) (b / c - d) := by interval_integral_exists) :
    c⁻¹ • intervalIntegral (fun x ↦ f (x / c - d)) a b volume
      (hf.choose_spec.comp_div_sub hc).intervalIntegralExists =
        ∫ x in a / c - d..b / c - d, f x := by
  rw [integral_comp_div_sub f (hc := hc) d hf, inv_smul_smul₀]

@[simp]
theorem integral_comp_sub_div (f : ℝ → E) {hc : IsUnit c} (d : ℝ)
    (hf : IntervalIntegralExists f volume (d - b / c) (d - a / c) := by interval_integral_exists) :
    intervalIntegral (fun x ↦ f (d - x / c)) a b volume
      (hf.choose_spec.comp_sub_div hc).intervalIntegralExists =
        c • (∫ x in d - b / c..d - a / c, f x) :=
  ((hasIntervalIntegral_intervalIntegral hf).comp_sub_div hc).intervalIntegral_eq

theorem inv_smul_integral_comp_sub_div (f : ℝ → E) (c : ℝ) (d : ℝ) {hc : IsUnit c}
    (hf : IntervalIntegralExists f volume (d - b / c) (d - a / c) := by interval_integral_exists) :
    c⁻¹ • intervalIntegral (fun x ↦ f (d - x / c)) a b volume
      (hf.choose_spec.comp_sub_div hc).intervalIntegralExists =
        ∫ x in d - b / c..d - a / c, f x := by
  rw [integral_comp_sub_div f (hc := hc) d hf, inv_smul_smul₀]

@[simp]
theorem integral_comp_sub_right (f : ℝ → E) (d : ℝ)
    (hf : IntervalIntegralExists f volume (a - d) (b - d) := by interval_integral_exists) :
    intervalIntegral (fun x ↦ f (x - d)) a b volume
      (hf.choose_spec.comp_sub_right).intervalIntegralExists =
        (∫ x in a - d..b - d, f x) :=
  ((hasIntervalIntegral_intervalIntegral hf).comp_sub_right).intervalIntegral_eq

@[simp]
theorem integral_comp_sub_left (f : ℝ → E) (d : ℝ)
    (hf : IntervalIntegralExists f volume (d - b) (d - a) := by interval_integral_exists) :
    intervalIntegral (fun x ↦ f (d - x)) a b volume
      (hf.choose_spec.comp_sub_left).intervalIntegralExists =
        (∫ x in d - b..d - a, f x) :=
  ((hasIntervalIntegral_intervalIntegral hf).comp_sub_left).intervalIntegral_eq

@[simp]
theorem integral_comp_neg (f : ℝ → E)
    (hf : IntervalIntegralExists f volume (-b) (-a) := by interval_integral_exists) :
    intervalIntegral (fun x ↦ f (-x)) a b volume
      (hf.choose_spec.comp_neg).intervalIntegralExists =
        (∫ x in -b..-a, f x) :=
  ((hasIntervalIntegral_intervalIntegral hf).comp_neg).intervalIntegral_eq

end ChangeOfVariables

section Adjacent

variable {a b c d : ℝ} {f : ℝ → E} {μ : Measure ℝ}

theorem integral_add_adjacent_intervals (hab : IntervalIntegralExists f μ a b)
    (hbc : IntervalIntegralExists f μ b c) :
    ((∫ x in a..b, f x ∂μ) + ∫ x in b..c, f x ∂μ) =
      intervalIntegral f a c μ (hab.trans hbc) :=
  ((hasIntervalIntegral_intervalIntegral hab).trans
    (hasIntervalIntegral_intervalIntegral hbc)).intervalIntegral_eq.symm

theorem integral_add_adjacent_intervals_cancel (hab : IntervalIntegralExists f μ a b)
    (hbc : IntervalIntegralExists f μ b c) :
    ((∫ x in a..b, f x ∂μ) + ∫ x in b..c, f x ∂μ) +
      intervalIntegral f c a μ (hab.trans hbc).symm = 0 := by
  rw [integral_add_adjacent_intervals hab hbc, integral_symm a c (hab.trans hbc), add_neg_cancel]

theorem _root_.MeasureTheory.HasIntervalIntegral.sum_adjacent_Ico {x : ℕ → ℝ} {v : ℕ → E}
    {m n : ℕ} (hmn : m ≤ n) (h : ∀ k ∈ Ico m n, HasIntervalIntegral f (v k) μ (x k) (x (k + 1))) :
    HasIntervalIntegral f (∑ k ∈ Finset.Ico m n, v k) μ (x m) (x n) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ico_succ_top hmn]
    exact (ih fun k hk ↦ h k (Ico_subset_Ico_right n.le_succ hk)).trans (h n ⟨hmn, n.lt_succ_self⟩)

theorem _root_.MeasureTheory.IntervalIntegralExists.trans_iterate_Ico {x : ℕ → ℝ}
    {m n : ℕ} (hmn : m ≤ n)
    (h : ∀ k ∈ Ico m n, IntervalIntegralExists f μ (x k) (x (k + 1))) :
    IntervalIntegralExists f μ (x m) (x n) := by
  unfold IntervalIntegralExists at h
  choose! v hv using h
  exact (HasIntervalIntegral.sum_adjacent_Ico hmn hv).intervalIntegralExists

theorem sum_integral_adjacent_intervals_Ico {a : ℕ → ℝ} {m n : ℕ} (hmn : m ≤ n)
    (hint : ∀ k ∈ Ico m n, IntervalIntegralExists f μ (a k) (a (k + 1))) :
    ∑ k ∈ (Finset.Ico m n).attach, intervalIntegral f (a k) (a (k.val + 1)) μ
      (hint k (Finset.mem_Ico.mp k.property)) =
        intervalIntegral f (a m) (a n) μ (IntervalIntegralExists.trans_iterate_Ico hmn hint) := by
  have h : ∀ k ∈ Ico m n, ∃ v, HasIntervalIntegral f v μ (a k) (a (k + 1)) := hint
  choose! v hv using h
  have hsum := HasIntervalIntegral.sum_adjacent_Ico hmn hv
  rw [hsum.intervalIntegral_eq]
  conv_rhs => rw [← Finset.sum_attach]
  exact Finset.sum_congr rfl fun k _ ↦ (hv k (Finset.mem_Ico.mp k.property)).intervalIntegral_eq

theorem sum_integral_adjacent_intervals {a : ℕ → ℝ} {n : ℕ}
    (hint : ∀ k < n, IntervalIntegralExists f μ (a k) (a (k + 1))) :
    ∑ k ∈ (Finset.range n).attach, intervalIntegral f (a k) (a (k.val + 1)) μ
      (hint k (Finset.mem_range.mp k.property)) =
        intervalIntegral f (a 0) (a n) μ
          (IntervalIntegralExists.trans_iterate_Ico zero_le fun k hk ↦ hint k hk.2) := by
  have h : ∀ k < n, ∃ v, HasIntervalIntegral f v μ (a k) (a (k + 1)) := hint
  choose! v hv using h
  have hsum := HasIntervalIntegral.sum_adjacent_Ico (x := a) (n := n) zero_le
    (fun k hk ↦ hv k hk.2)
  rw [Nat.Ico_zero_eq_range] at hsum
  rw [hsum.intervalIntegral_eq]
  conv_rhs => rw [← Finset.sum_attach]
  exact Finset.sum_congr rfl fun k _ ↦ (hv k (Finset.mem_range.mp k.property)).intervalIntegral_eq

theorem integral_interval_sub_left (hab : IntervalIntegralExists f μ a b)
    (hac : IntervalIntegralExists f μ a c) :
    ((∫ x in a..b, f x ∂μ) - ∫ x in a..c, f x ∂μ) = intervalIntegral f c b μ
      (hac.symm.trans hab) :=
  ((hasIntervalIntegral_intervalIntegral hab).right_of_trans
    (hasIntervalIntegral_intervalIntegral hac)).intervalIntegral_eq.symm

theorem integral_interval_add_interval_comm (hab : IntervalIntegralExists f μ a b)
    (hcd : IntervalIntegralExists f μ c d) (hac : IntervalIntegralExists f μ a c) :
    ((∫ x in a..b, f x ∂μ) + ∫ x in c..d, f x ∂μ) =
      intervalIntegral f a d μ (hac.trans hcd) + intervalIntegral f c b μ (hac.symm.trans hab) := by
  rw [← integral_add_adjacent_intervals hac hcd, ← integral_interval_sub_left hab hac]
  abel

theorem integral_interval_sub_interval_comm (hab : IntervalIntegralExists f μ a b)
    (hcd : IntervalIntegralExists f μ c d) (hac : IntervalIntegralExists f μ a c) :
    ((∫ x in a..b, f x ∂μ) - ∫ x in c..d, f x ∂μ) =
      (∫ x in a..c, f x ∂μ) - intervalIntegral f b d μ (hab.symm.trans (hac.trans hcd)) := by
  rw [← integral_interval_sub_left (hac.trans hcd) hab,
    ← integral_add_adjacent_intervals hac hcd]
  abel

theorem integral_interval_sub_interval_comm' (hab : IntervalIntegralExists f μ a b)
    (hcd : IntervalIntegralExists f μ c d) (hac : IntervalIntegralExists f μ a c) :
    ((∫ x in a..b, f x ∂μ) - ∫ x in c..d, f x ∂μ) =
      intervalIntegral f d b μ ((hac.trans hcd).symm.trans hab) -
        intervalIntegral f c a μ hac.symm := by
  rw [integral_interval_sub_interval_comm hab hcd hac,
    integral_symm b d (hab.symm.trans (hac.trans hcd)), integral_symm a c hac]
  abel

end Adjacent

section Rays

variable {a b : ℝ} {f : ℝ → E} {v w : E} {μ : Measure ℝ}

theorem _root_.MeasureTheory.HasBochnerIntegral.interval_of_Iic
    (ha : HasBochnerIntegral f v (μ.restrict (Iic a)))
    (hb : HasBochnerIntegral f w (μ.restrict (Iic b))) :
    HasIntervalIntegral f (w - v) μ a b := by
  rcases le_total a b with hab | hba
  · rw [hasIntervalIntegral_iff_of_le hab]
    rw [← Iic_union_Ioc_eq_Iic hab] at hb
    exact hb.right_of_union ha (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
  · rw [hasIntervalIntegral_iff_of_ge hba, neg_sub]
    rw [← Iic_union_Ioc_eq_Iic hba] at ha
    exact ha.right_of_union hb (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc

theorem _root_.MeasureTheory.HasBochnerIntegral.interval_of_Ioi
    (ha : HasBochnerIntegral f v (μ.restrict (Ioi a)))
    (hb : HasBochnerIntegral f w (μ.restrict (Ioi b))) :
    HasIntervalIntegral f (v - w) μ a b := by
  rcases le_total a b with hab | hba
  · rw [hasIntervalIntegral_iff_of_le hab]
    rw [← Ioc_union_Ioi_eq_Ioi hab] at ha
    exact ha.left_of_union hb Ioc_disjoint_Ioi_same measurableSet_Ioi
  · rw [hasIntervalIntegral_iff_of_ge hba, neg_sub]
    rw [← Ioc_union_Ioi_eq_Ioi hba] at hb
    exact hb.left_of_union ha Ioc_disjoint_Ioi_same measurableSet_Ioi

theorem _root_.MeasureTheory.HasIntervalIntegral.add_Ioi
    (h : HasIntervalIntegral f v μ a b) (hb : HasBochnerIntegral f w (μ.restrict (Ioi b))) :
    HasBochnerIntegral f (v + w) (μ.restrict (Ioi a)) := by
  rcases le_total a b with hab | hba
  · rw [hasIntervalIntegral_iff_of_le hab] at h
    rw [← Ioc_union_Ioi_eq_Ioi hab]
    exact h.union hb Ioc_disjoint_Ioi_same measurableSet_Ioi
  · rw [hasIntervalIntegral_iff_of_ge hba] at h
    rw [← Ioc_union_Ioi_eq_Ioi hba] at hb
    simpa only [sub_neg_eq_add, add_comm w v] using
      hb.right_of_union h Ioc_disjoint_Ioi_same measurableSet_Ioi

theorem integral_Iic_sub_Iic (ha : BochnerIntegralExists f (μ.restrict (Iic a)))
    (hb : BochnerIntegralExists f (μ.restrict (Iic b))) :
    ((∫ x in Iic b, f x ∂μ) - ∫ x in Iic a, f x ∂μ) =
      intervalIntegral f a b μ
        (ha.choose_spec.interval_of_Iic hb.choose_spec).intervalIntegralExists :=
  ((hasBochnerIntegral_integral ha).interval_of_Iic
    (hasBochnerIntegral_integral hb)).intervalIntegral_eq.symm

theorem integral_interval_add_Ioi (ha : BochnerIntegralExists f (μ.restrict (Ioi a)))
    (hb : BochnerIntegralExists f (μ.restrict (Ioi b))) :
    intervalIntegral f a b μ
        (ha.choose_spec.interval_of_Ioi hb.choose_spec).intervalIntegralExists +
      (∫ x in Ioi b, f x ∂μ) = ∫ x in Ioi a, f x ∂μ :=
  (eq_sub_iff_add_eq.mp ((hasBochnerIntegral_integral ha).interval_of_Ioi
    (hasBochnerIntegral_integral hb)).intervalIntegral_eq)

theorem integral_interval_add_Ioi' (ha : IntervalIntegralExists f μ a b)
    (hb : BochnerIntegralExists f (μ.restrict (Ioi b))) :
    (∫ x in a..b, f x ∂μ) + (∫ x in Ioi b, f x ∂μ) =
      integral (μ.restrict (Ioi a)) f
        (ha.choose_spec.add_Ioi hb.choose_spec).bochnerIntegralExists :=
  ((hasIntervalIntegral_intervalIntegral ha).add_Ioi
    (hasBochnerIntegral_integral hb)).integral_eq.symm

theorem integral_Ioi_sub_Ioi' (ha : BochnerIntegralExists f (μ.restrict (Ioi a)))
    (hb : BochnerIntegralExists f (μ.restrict (Ioi b))) :
    ((∫ x in Ioi a, f x ∂μ) - ∫ x in Ioi b, f x ∂μ) =
      intervalIntegral f a b μ
        (ha.choose_spec.interval_of_Ioi hb.choose_spec).intervalIntegralExists :=
  ((hasBochnerIntegral_integral ha).interval_of_Ioi
    (hasBochnerIntegral_integral hb)).intervalIntegral_eq.symm

theorem integral_Ioi_sub_Ioi [CompleteSpace E] (hf : IntegrableOn f (Ioi a) μ) (hab : a ≤ b) :
    integral (μ.restrict (Ioi a)) f (Integrable.bochnerIntegralExists hf) -
      integral (μ.restrict (Ioi b)) f
        (Integrable.bochnerIntegralExists (hf.mono_set (Ioi_subset_Ioi hab))) =
      intervalIntegral f a b μ
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
          (hf.mono_set Ioc_subset_Ioi_self)).intervalIntegralExists :=
  integral_Ioi_sub_Ioi' (Integrable.bochnerIntegralExists hf)
    (Integrable.bochnerIntegralExists (hf.mono_set (Ioi_subset_Ioi hab)))

theorem _root_.MeasureTheory.HasBochnerIntegral.Ico_of_Iio
    (hb : HasBochnerIntegral f v (μ.restrict (Iio b)))
    (ha : HasBochnerIntegral f w (μ.restrict (Iio a))) (hab : a ≤ b) :
    HasBochnerIntegral f (v - w) (μ.restrict (Ico a b)) := by
  rw [← Iio_union_Ico_eq_Iio hab] at hb
  exact hb.right_of_union ha (by grind) measurableSet_Ico

theorem integral_Iio_sub_Iio (hb : BochnerIntegralExists f (μ.restrict (Iio b)))
    (ha : BochnerIntegralExists f (μ.restrict (Iio a))) (hab : a ≤ b) :
    ((∫ x in Iio b, f x ∂μ) - ∫ x in Iio a, f x ∂μ) =
      integral (μ.restrict (Ico a b)) f
        (hb.choose_spec.Ico_of_Iio ha.choose_spec hab).bochnerIntegralExists :=
  ((hasBochnerIntegral_integral hb).Ico_of_Iio
    (hasBochnerIntegral_integral ha) hab).integral_eq.symm

theorem _root_.MeasureTheory.HasBochnerIntegral.interval_of_Iio [NullSingletonClass μ]
    (ha : HasBochnerIntegral f v (μ.restrict (Iio a)))
    (hb : HasBochnerIntegral f w (μ.restrict (Iio b))) :
    HasIntervalIntegral f (w - v) μ a b := by
  rw [Measure.restrict_congr_set Iio_ae_eq_Iic] at ha hb
  exact ha.interval_of_Iic hb

theorem integral_Iio_sub_Iio' [NullSingletonClass μ]
    (hb : BochnerIntegralExists f (μ.restrict (Iio b)))
    (ha : BochnerIntegralExists f (μ.restrict (Iio a))) :
    ((∫ x in Iio b, f x ∂μ) - ∫ x in Iio a, f x ∂μ) =
      intervalIntegral f a b μ
        (ha.choose_spec.interval_of_Iio hb.choose_spec).intervalIntegralExists :=
  ((hasBochnerIntegral_integral ha).interval_of_Iio
    (hasBochnerIntegral_integral hb)).intervalIntegral_eq.symm

theorem _root_.MeasureTheory.HasBochnerIntegral.Ico_of_Ici
    (ha : HasBochnerIntegral f v (μ.restrict (Ici a)))
    (hb : HasBochnerIntegral f w (μ.restrict (Ici b))) (hab : a ≤ b) :
    HasBochnerIntegral f (v - w) (μ.restrict (Ico a b)) := by
  rw [← Ico_union_Ici_eq_Ici hab] at ha
  exact ha.left_of_union hb (by grind) measurableSet_Ici

theorem integral_Ici_sub_Ici (ha : BochnerIntegralExists f (μ.restrict (Ici a)))
    (hb : BochnerIntegralExists f (μ.restrict (Ici b))) (hab : a ≤ b) :
    ((∫ x in Ici a, f x ∂μ) - ∫ x in Ici b, f x ∂μ) =
      integral (μ.restrict (Ico a b)) f
        (ha.choose_spec.Ico_of_Ici hb.choose_spec hab).bochnerIntegralExists :=
  ((hasBochnerIntegral_integral ha).Ico_of_Ici
    (hasBochnerIntegral_integral hb) hab).integral_eq.symm

theorem _root_.MeasureTheory.HasBochnerIntegral.interval_of_Ici [NullSingletonClass μ]
    (ha : HasBochnerIntegral f v (μ.restrict (Ici a)))
    (hb : HasBochnerIntegral f w (μ.restrict (Ici b))) :
    HasIntervalIntegral f (v - w) μ a b := by
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici] at ha hb
  exact ha.interval_of_Ioi hb

theorem integral_Ici_sub_Ici' [NullSingletonClass μ]
    (ha : BochnerIntegralExists f (μ.restrict (Ici a)))
    (hb : BochnerIntegralExists f (μ.restrict (Ici b))) :
    ((∫ x in Ici a, f x ∂μ) - ∫ x in Ici b, f x ∂μ) =
      intervalIntegral f a b μ
        (ha.choose_spec.interval_of_Ici hb.choose_spec).intervalIntegralExists :=
  ((hasBochnerIntegral_integral ha).interval_of_Ici
    (hasBochnerIntegral_integral hb)).intervalIntegral_eq.symm

theorem _root_.MeasureTheory.HasBochnerIntegral.of_partition {s t : Set ℝ}
    (hs : HasBochnerIntegral f v (μ.restrict s))
    (ht : HasBochnerIntegral f w (μ.restrict t)) (hd : Disjoint s t)
    (hm : MeasurableSet t) (hu : s ∪ t = univ) : HasBochnerIntegral f (v + w) μ := by
  simpa only [hu, Measure.restrict_univ] using hs.union ht hd hm

theorem integral_Iic_add_Ioi (hl : BochnerIntegralExists f (μ.restrict (Iic b)))
    (hr : BochnerIntegralExists f (μ.restrict (Ioi b))) :
    (∫ x in Iic b, f x ∂μ) + (∫ x in Ioi b, f x ∂μ) =
      integral μ f (hl.choose_spec.of_partition hr.choose_spec (Iic_disjoint_Ioi le_rfl)
        measurableSet_Ioi Iic_union_Ioi).bochnerIntegralExists :=
  ((hasBochnerIntegral_integral hl).of_partition (hasBochnerIntegral_integral hr)
    (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi Iic_union_Ioi).integral_eq.symm

theorem integral_Iio_add_Ici (hl : BochnerIntegralExists f (μ.restrict (Iio b)))
    (hr : BochnerIntegralExists f (μ.restrict (Ici b))) :
    (∫ x in Iio b, f x ∂μ) + (∫ x in Ici b, f x ∂μ) =
      integral μ f (hl.choose_spec.of_partition hr.choose_spec (Iio_disjoint_Ici le_rfl)
        measurableSet_Ici Iio_union_Ici).bochnerIntegralExists :=
  ((hasBochnerIntegral_integral hl).of_partition (hasBochnerIntegral_integral hr)
    (Iio_disjoint_Ici le_rfl) measurableSet_Ici Iio_union_Ici).integral_eq.symm

theorem integral_const_of_cdf [IsFiniteMeasure μ] (v : E) :
    ∫ _ in a..b, v ∂μ = (μ.real (Iic b) - μ.real (Iic a)) • v := by
  have h (x : ℝ) : HasBochnerIntegral (fun _ ↦ v) (μ.real (Iic x) • v)
      (μ.restrict (Iic x)) := by
    simpa only [measureReal_restrict_apply_univ] using
      (hasBochnerIntegral_const (μ := μ.restrict (Iic x)) v)
  rw [sub_smul]
  exact ((h a).interval_of_Iic (h b)).intervalIntegral_eq

end Rays

section Congruence

variable {a b : ℝ} {f g : ℝ → E} {μ : Measure ℝ}

/-- A.e. agreement on the restricted measure transports existence and the value. -/
theorem integral_congr_ae_restrict (h : f =ᵐ[μ.restrict (Ι a b)] g)
    (hf : IntervalIntegralExists f μ a b := by interval_integral_exists) :
    ∫ x in a..b, f x ∂μ = intervalIntegral g a b μ (hf.congr_ae h) :=
  ((hasIntervalIntegral_intervalIntegral hf).congr_ae h).intervalIntegral_eq.symm

theorem integral_congr_ae (h : ∀ᵐ x ∂μ, x ∈ Ι a b → f x = g x)
    (hf : IntervalIntegralExists f μ a b := by interval_integral_exists) :
    ∫ x in a..b, f x ∂μ =
      intervalIntegral g a b μ (hf.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr h)) :=
  integral_congr_ae_restrict ((ae_restrict_iff' measurableSet_uIoc).mpr h) hf

theorem integral_congr_ae' (h : ∀ᵐ x ∂μ, x ∈ Ioc a b → f x = g x)
    (h' : ∀ᵐ x ∂μ, x ∈ Ioc b a → f x = g x)
    (hf : IntervalIntegralExists f μ a b := by interval_integral_exists) :
    ∫ x in a..b, f x ∂μ = intervalIntegral g a b μ
      (hf.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (ae_uIoc_iff.mpr ⟨h, h'⟩))) :=
  integral_congr_ae (ae_uIoc_iff.mpr ⟨h, h'⟩) hf

theorem integral_congr (h : EqOn f g [[a, b]])
    (hf : IntervalIntegralExists f μ a b := by interval_integral_exists) :
    ∫ x in a..b, f x ∂μ = intervalIntegral g a b μ
      (hf.congr_ae ((ae_restrict_mem measurableSet_uIoc).mono
        (fun _ hx ↦ h (uIoc_subset_uIcc hx)))) :=
  integral_congr_ae_restrict
    ((ae_restrict_mem measurableSet_uIoc).mono (fun _ hx ↦ h (uIoc_subset_uIcc hx))) hf

theorem _root_.MeasureTheory.IntervalIntegralExists.congr_uIoo [NullSingletonClass μ]
    (hf : IntervalIntegralExists f μ a b) (h : (uIoo a b).EqOn f g) :
    IntervalIntegralExists g μ a b := by
  apply hf.congr_ae
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [μ.ae_ne <| a ⊔ b] with x _ hx
  exact h ⟨hx.left, lt_of_le_of_ne hx.right ‹_›⟩

theorem integral_congr_uIoo [NullSingletonClass μ] (h : (uIoo a b).EqOn f g)
    (hf : IntervalIntegralExists f μ a b := by interval_integral_exists) :
    ∫ x in a..b, f x ∂μ = intervalIntegral g a b μ (hf.congr_uIoo h) := by
  refine integral_congr_ae ?_ hf
  filter_upwards [μ.ae_ne <| a ⊔ b] with x _ hx
  exact h ⟨hx.left, lt_of_le_of_ne hx.right ‹_›⟩

theorem integral_congr_Ioo_of_le [NullSingletonClass μ] (hab : a ≤ b) (h : (Ioo a b).EqOn f g)
    (hf : IntervalIntegralExists f μ a b := by interval_integral_exists) :
    ∫ x in a..b, f x ∂μ = intervalIntegral g a b μ (hf.congr_uIoo (uIoo_of_le hab ▸ h)) :=
  integral_congr_uIoo (uIoo_of_le hab ▸ h) hf

theorem integral_congr_codiscreteWithin {f₁ f₂ : ℝ → ℝ}
    (h : f₁ =ᶠ[codiscreteWithin (Ι a b)] f₂)
    (hf : IntervalIntegralExists f₁ volume a b := by interval_integral_exists) :
    ∫ x in a..b, f₁ x = intervalIntegral f₂ a b volume
      (hf.congr_ae (ae_restrict_le_codiscreteWithin measurableSet_uIoc h)) :=
  integral_congr_ae_restrict (ae_restrict_le_codiscreteWithin measurableSet_uIoc h) hf

theorem integral_zero_ae (h : ∀ᵐ x ∂μ, x ∈ Ι a b → f x = 0) :
    intervalIntegral f a b μ (IntervalIntegralExists.zero.congr_ae
      (EventuallyEq.symm ((ae_restrict_iff' measurableSet_uIoc).mpr h))) = 0 :=
  (HasIntervalIntegral.zero.congr_ae
    (EventuallyEq.symm ((ae_restrict_iff' measurableSet_uIoc).mpr h))).intervalIntegral_eq

theorem _root_.MeasureTheory.HasBochnerIntegral.interval_of_support_subset
    {v : E} (hf : HasBochnerIntegral f v μ) (hs : support f ⊆ Ioc a b) :
    HasIntervalIntegral f v μ a b := by
  rcases le_total a b with hab | hba
  · rw [hasIntervalIntegral_iff_of_le hab]
    have hz : HasBochnerIntegral f 0 (μ.restrict (Ioc a b)ᶜ) := by
      apply HasBochnerIntegral.zero.congr
      filter_upwards [ae_restrict_mem measurableSet_Ioc.compl] with x hx
      exact (notMem_support.mp fun h ↦ hx (hs h)).symm
    have hu : HasBochnerIntegral f v (μ.restrict (Ioc a b ∪ (Ioc a b)ᶜ)) := by
      simpa using hf
    simpa only [sub_zero] using
      hu.left_of_union hz disjoint_compl_right measurableSet_Ioc.compl
  · rw [Ioc_eq_empty hba.not_gt, subset_empty_iff, support_eq_empty_iff] at hs
    subst f
    rw [hf.unique .zero]
    exact .zero

theorem integral_eq_integral_of_support_subset (h : support f ⊆ Ioc a b)
    (hf : BochnerIntegralExists f μ := by bochner_integral_exists) :
    intervalIntegral f a b μ (hf.choose_spec.interval_of_support_subset h).intervalIntegralExists =
      ∫ x, f x ∂μ :=
  ((hasBochnerIntegral_integral hf).interval_of_support_subset h).intervalIntegral_eq

theorem _root_.MeasureTheory.HasBochnerIntegral.of_restrict_indicator {v : E} {s : Set ℝ}
    (hf : HasBochnerIntegral f v (μ.restrict s)) (hs : MeasurableSet s) :
    HasBochnerIntegral (s.indicator f) v μ := by
  have hl := hf.congr (g := s.indicator f)
    ((ae_restrict_mem hs).mono fun _ hx ↦ (indicator_of_mem hx f).symm)
  have hr : HasBochnerIntegral (s.indicator f) 0 (μ.restrict sᶜ) :=
    HasBochnerIntegral.zero.congr
      ((ae_restrict_mem hs.compl).mono fun _ hx ↦ (indicator_of_notMem hx f).symm)
  simpa only [add_zero] using hl.of_partition hr disjoint_compl_right hs.compl
    (union_compl_self s)

theorem _root_.MeasureTheory.HasIntervalIntegral.indicator {a₁ a₂ a₃ : ℝ} {v : E}
    (hf : HasIntervalIntegral f v μ a₁ a₂) (h : a₂ ∈ Icc a₁ a₃) :
    HasIntervalIntegral ((Iic a₂).indicator f) v μ a₁ a₃ := by
  rw [hasIntervalIntegral_iff_of_le (h.1.trans h.2)]
  apply HasBochnerIntegral.of_restrict_indicator _ measurableSet_Iic
  rw [Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioc_of_le h.2]
  exact (hasIntervalIntegral_iff_of_le h.1).mp hf

nonrec theorem integral_indicator {a₁ a₂ a₃ : ℝ} (h : a₂ ∈ Icc a₁ a₃)
    (hf : IntervalIntegralExists f μ a₁ a₂ := by interval_integral_exists) :
    intervalIntegral ((Iic a₂).indicator f) a₁ a₃ μ
      (hf.choose_spec.indicator h).intervalIntegralExists = ∫ x in a₁..a₂, f x ∂μ :=
  ((hasIntervalIntegral_intervalIntegral hf).indicator h).intervalIntegral_eq

end Congruence

section Order

variable {f g : ℝ → ℝ} {a b : ℝ} {μ : Measure ℝ}

private theorem eq_zero_iff_of_nonneg {v : ℝ} (hf : HasBochnerIntegral f v μ)
    (h : 0 ≤ᵐ[μ] f) : v = 0 ↔ f =ᵐ[μ] 0 := by
  rw [integral_nonneg_eq_norm hf h, norm_eq_zero, Lp.eq_zero_iff_ae_eq_zero]
  exact ⟨hf.integrable.coeFn_toL1.symm.trans, hf.integrable.coeFn_toL1.trans⟩

private theorem pos_iff_support_of_nonneg {v : ℝ} (hf : HasBochnerIntegral f v μ)
    (h : 0 ≤ᵐ[μ] f) : 0 < v ↔ 0 < μ (support f) := by
  rw [lt_iff_le_and_ne, and_iff_right (hf.nonneg h), ne_eq, eq_comm,
    eq_zero_iff_of_nonneg hf h, pos_iff_ne_zero, EventuallyEq, ae_iff]
  rfl

theorem integral_eq_zero_iff_of_le_of_nonneg_ae (hab : a ≤ b)
    (hf : 0 ≤ᵐ[μ.restrict (Ioc a b)] f) (hfi : IntervalIntegrable f μ a b) :
    ∫ x in a..b, f x ∂μ = 0 ↔ f =ᵐ[μ.restrict (Ioc a b)] 0 :=
  eq_zero_iff_of_nonneg ((hasIntervalIntegral_iff_of_le hab).mp hfi.hasIntervalIntegral) hf

theorem integral_eq_zero_iff_of_nonneg_ae (hf : 0 ≤ᵐ[μ.restrict (Ioc a b ∪ Ioc b a)] f)
    (hfi : IntervalIntegrable f μ a b) :
    ∫ x in a..b, f x ∂μ = 0 ↔ f =ᵐ[μ.restrict (Ioc a b ∪ Ioc b a)] 0 := by
  rcases le_total a b with hab | hab <;>
    simp only [Ioc_eq_empty hab.not_gt, empty_union, union_empty] at hf ⊢
  · exact integral_eq_zero_iff_of_le_of_nonneg_ae hab hf hfi
  · rw [integral_symm _ _ hfi.symm.intervalIntegralExists, neg_eq_zero,
      integral_eq_zero_iff_of_le_of_nonneg_ae hab hf hfi.symm]

theorem integral_pos_iff_support_of_nonneg_ae' (hf : 0 ≤ᵐ[μ.restrict (Ι a b)] f)
    (hfi : IntervalIntegrable f μ a b) :
    (0 < ∫ x in a..b, f x ∂μ) ↔ a < b ∧ 0 < μ (support f ∩ Ioc a b) := by
  rcases lt_or_ge a b with hab | hba
  · rw [uIoc_of_le hab.le] at hf
    rw [and_iff_right hab, pos_iff_support_of_nonneg
      ((hasIntervalIntegral_iff_of_le hab.le).mp hfi.hasIntervalIntegral) hf,
      Measure.restrict_apply' measurableSet_Ioc]
  · rw [uIoc_of_ge hba] at hf
    have hn := ((hasIntervalIntegral_iff_of_ge hba).mp hfi.hasIntervalIntegral).nonneg hf
    simp only [(neg_nonneg.mp hn).not_gt, hba.not_gt, false_and]

/-- If `f` is nonnegative a.e.-everywhere and it is integrable on the unordered interval
`Set.uIoc a b`, then its integral over `a..b` is positive if and only if `a < b` and the
measure of `Function.support f ∩ Set.Ioc a b` is positive. -/
theorem integral_pos_iff_support_of_nonneg_ae (hf : 0 ≤ᵐ[μ] f) (hfi : IntervalIntegrable f μ a b) :
    (0 < ∫ x in a..b, f x ∂μ) ↔ a < b ∧ 0 < μ (support f ∩ Ioc a b) :=
  integral_pos_iff_support_of_nonneg_ae' (ae_mono Measure.restrict_le_self hf) hfi

/-- If `f : ℝ → ℝ` is integrable on `(a, b]` for real numbers `a < b`, and positive on the interior
of the interval, then its integral over `a..b` is strictly positive. -/
theorem intervalIntegral_pos_of_pos_on {f : ℝ → ℝ} {a b : ℝ} (hfi : IntervalIntegrable f volume a b)
    (hpos : ∀ x : ℝ, x ∈ Ioo a b → 0 < f x) (hab : a < b) : 0 < ∫ x : ℝ in a..b, f x := by
  have hsupp : Ioo a b ⊆ support f ∩ Ioc a b := fun x hx =>
    ⟨mem_support.mpr (hpos x hx).ne', Ioo_subset_Ioc_self hx⟩
  have h₀ : 0 ≤ᵐ[volume.restrict (uIoc a b)] f := by
    rw [EventuallyLE, uIoc_of_le hab.le]
    refine ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards with x hx using (hpos x hx).le
  rw [integral_pos_iff_support_of_nonneg_ae' h₀ hfi]
  exact ⟨hab, ((Measure.measure_Ioo_pos _).mpr hab).trans_le (measure_mono hsupp)⟩

/-- If `f : ℝ → ℝ` is strictly positive everywhere, and integrable on `(a, b]` for real numbers
`a < b`, then its integral over `a..b` is strictly positive. (See `intervalIntegral_pos_of_pos_on`
for a version only assuming positivity of `f` on `(a, b)` rather than everywhere.) -/
theorem intervalIntegral_pos_of_pos {f : ℝ → ℝ} {a b : ℝ}
    (hfi : IntervalIntegrable f MeasureSpace.volume a b) (hpos : ∀ x, 0 < f x) (hab : a < b) :
    0 < ∫ x in a..b, f x :=
  intervalIntegral_pos_of_pos_on hfi (fun x _ => hpos x) hab

theorem integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero (hab : a ≤ b)
    (hfi : IntervalIntegrable f μ a b) (hgi : IntervalIntegrable g μ a b)
    (hle : f ≤ᵐ[μ.restrict (Ioc a b)] g) (hlt : μ.restrict (Ioc a b) {x | f x < g x} ≠ 0) :
    (∫ x in a..b, f x ∂μ) < ∫ x in a..b, g x ∂μ := by
  rw [← sub_pos]
  have hs := (hasIntervalIntegral_iff_of_le hab).mp
    (hgi.hasIntervalIntegral.sub hfi.hasIntervalIntegral)
  apply (pos_iff_support_of_nonneg hs (hle.mono fun _ h ↦ sub_nonneg.mpr h)).mpr
  refine pos_iff_ne_zero.mpr (mt (measure_mono_null ?_) hlt)
  exact fun _ hx ↦ (sub_pos.mpr hx.out).ne'

theorem integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (hab : a < b) (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hle : ∀ x ∈ Ioc a b, f x ≤ g x) (hlt : ∃ c ∈ Icc a b, f c < g c) :
    intervalIntegral f a b volume (hfc.intervalIntegrable_of_Icc hab.le).intervalIntegralExists <
      intervalIntegral g a b volume
        (hgc.intervalIntegrable_of_Icc hab.le).intervalIntegralExists := by
  apply integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero hab.le
    (hfc.intervalIntegrable_of_Icc hab.le) (hgc.intervalIntegrable_of_Icc hab.le)
  · simpa only [measurableSet_Ioc, ae_restrict_eq]
      using! (ae_restrict_mem measurableSet_Ioc).mono hle
  contrapose! hlt
  have h_eq : f =ᵐ[volume.restrict (Ioc a b)] g := by
    simp only [← not_le, ← ae_iff] at hlt
    exact EventuallyLE.antisymm ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.of_forall hle)) hlt
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc] at h_eq
  exact fun c hc ↦ (Measure.eqOn_Icc_of_ae_eq volume hab.ne h_eq hfc hgc hc).ge

theorem integral_nonneg_of_ae_restrict (hab : a ≤ b) (hf : 0 ≤ᵐ[μ.restrict (Icc a b)] f)
    (hfi : IntervalIntegrable f μ a b) : 0 ≤ ∫ u in a..b, f u ∂μ :=
  ((hasIntervalIntegral_iff_of_le hab).mp hfi.hasIntervalIntegral).nonneg
    (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hf)

theorem integral_nonneg_of_ae (hab : a ≤ b) (hf : 0 ≤ᵐ[μ] f)
    (hfi : IntervalIntegrable f μ a b) : 0 ≤ ∫ u in a..b, f u ∂μ :=
  integral_nonneg_of_ae_restrict hab (ae_restrict_of_ae hf) hfi

theorem integral_nonneg_of_forall (hab : a ≤ b) (hf : ∀ u, 0 ≤ f u)
    (hfi : IntervalIntegrable f μ a b) : 0 ≤ ∫ u in a..b, f u ∂μ :=
  integral_nonneg_of_ae hab (Eventually.of_forall hf) hfi

theorem integral_nonneg (hab : a ≤ b) (hf : ∀ u, u ∈ Icc a b → 0 ≤ f u)
    (hfi : IntervalIntegrable f μ a b) : 0 ≤ ∫ u in a..b, f u ∂μ :=
  integral_nonneg_of_ae_restrict hab ((ae_restrict_mem measurableSet_Icc).mono hf) hfi

theorem abs_integral_le_integral_abs (hab : a ≤ b) (hfi : IntervalIntegrable f μ a b) :
    |∫ x in a..b, f x ∂μ| ≤ intervalIntegral (fun x ↦ |f x|) a b μ
      hfi.norm.intervalIntegralExists :=
  norm_integral_le_integral_norm hab hfi.intervalIntegralExists

lemma integral_pos (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hle : ∀ x ∈ Ioc a b, 0 ≤ f x) (hlt : ∃ c ∈ Icc a b, 0 < f c) :
    0 < intervalIntegral f a b volume
      (hfc.intervalIntegrable_of_Icc hab.le).intervalIntegralExists :=
  (integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
    continuousOn_const hfc hle hlt).trans_eq' integral_zero

private theorem integral_mono_restriction {s t : Set ℝ} (hs : MeasurableSet s) (hst : s ⊆ t)
    (hf : 0 ≤ᵐ[μ.restrict t] f) (hi : IntegrableOn f t μ) :
    integral (μ.restrict s) f (Integrable.bochnerIntegralExists (hi.mono_set hst)) ≤
      integral (μ.restrict t) f (Integrable.bochnerIntegralExists hi) := by
  have hu := hasBochnerIntegral_integral (Integrable.bochnerIntegralExists hi)
  have hs' := hasBochnerIntegral_integral (Integrable.bochnerIntegralExists (hi.mono_set hst))
  have he : HasBochnerIntegral f (integral _ _ (Integrable.bochnerIntegralExists hi))
      (μ.restrict (t \ s ∪ s)) := by
    rw [sdiff_union_of_subset hst]
    exact hu
  exact sub_nonneg.mp ((he.left_of_union hs' disjoint_sdiff_left hs).nonneg
    (ae_restrict_of_ae_restrict_of_subset sdiff_subset hf))

theorem integral_mono_interval {c d} (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d)
    (hf : 0 ≤ᵐ[μ.restrict (Ioc c d)] f) (hfi : IntervalIntegrable f μ c d) :
    intervalIntegral f a b μ ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (hfi.1.mono_set (Ioc_subset_Ioc hca hbd))).intervalIntegralExists ≤
        ∫ x in c..d, f x ∂μ := by
  have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (hfi.1.mono_set (Ioc_subset_Ioc hca hbd))
  rw [integral_of_le hab h.intervalIntegralExists,
    integral_of_le (hca.trans (hab.trans hbd)) hfi.intervalIntegralExists]
  exact integral_mono_restriction measurableSet_Ioc (Ioc_subset_Ioc hca hbd) hf hfi.1

theorem abs_integral_mono_interval {c d} (h : Ι a b ⊆ Ι c d) (hf : 0 ≤ᵐ[μ.restrict (Ι c d)] f)
    (hfi : IntervalIntegrable f μ c d) :
    |intervalIntegral f a b μ (intervalIntegrable_iff.mpr
      (hfi.def'.mono_set h)).intervalIntegralExists| ≤ |∫ x in c..d, f x ∂μ| := by
  have hi := (intervalIntegrable_iff.mpr (hfi.def'.mono_set h)).intervalIntegralExists
  rw [abs_intervalIntegral_eq f a b μ hi,
    abs_intervalIntegral_eq f c d μ hfi.intervalIntegralExists,
    abs_of_nonneg ((hasBochnerIntegral_integral hi.bochnerIntegralExists).nonneg
      (ae_restrict_of_ae_restrict_of_subset h hf))]
  exact (integral_mono_restriction measurableSet_uIoc h hf hfi.def').trans (le_abs_self _)

section Mono

variable (hab : a ≤ b) (hf : IntervalIntegrable f μ a b) (hg : IntervalIntegrable g μ a b)
include hab hf hg

theorem integral_mono_ae_restrict (h : f ≤ᵐ[μ.restrict (Icc a b)] g) :
    (∫ u in a..b, f u ∂μ) ≤ ∫ u in a..b, g u ∂μ :=
  ((hasIntervalIntegral_iff_of_le hab).mp hf.hasIntervalIntegral).mono
    ((hasIntervalIntegral_iff_of_le hab).mp hg.hasIntervalIntegral)
    (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self h)

theorem integral_mono_ae (h : f ≤ᵐ[μ] g) : (∫ u in a..b, f u ∂μ) ≤ ∫ u in a..b, g u ∂μ :=
  integral_mono_ae_restrict hab hf hg (ae_restrict_of_ae h)

theorem integral_mono_on (h : ∀ x ∈ Icc a b, f x ≤ g x) :
    (∫ u in a..b, f u ∂μ) ≤ ∫ u in a..b, g u ∂μ :=
  integral_mono_ae_restrict hab hf hg ((ae_restrict_mem measurableSet_Icc).mono h)

theorem integral_mono_on_of_le_Ioo [NullSingletonClass μ] (h : ∀ x ∈ Ioo a b, f x ≤ g x) :
    (∫ u in a..b, f u ∂μ) ≤ ∫ u in a..b, g u ∂μ := by
  apply integral_mono_ae_restrict hab hf hg
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact (ae_restrict_mem measurableSet_Ioo).mono h

theorem integral_mono (h : f ≤ g) : (∫ u in a..b, f u ∂μ) ≤ ∫ u in a..b, g u ∂μ :=
  integral_mono_ae hab hf hg (ae_of_all _ h)

end Mono

end Order

section HasSum

variable {μ : Measure ℝ} {f : ℝ → E} {v : E} {w : ℤ → E}

/-- The integrals of the unit pieces sum to the whole integral when all these values
exist in the target. -/
theorem _root_.MeasureTheory.HasBochnerIntegral.hasSum_intervalIntegral
    (hf : HasBochnerIntegral f v μ) (y : ℝ)
    (hw : ∀ n : ℤ, HasIntervalIntegral f (w n) μ (y + n) (y + n + 1)) :
    HasSum w v := by
  have h : HasBochnerIntegral f v (Measure.sum fun n : ℤ ↦
      μ.restrict (Ioc (y + n) (y + n + 1))) := by
    rw [← Measure.restrict_iUnion (pairwise_disjoint_Ioc_add_intCast y)
      (fun _ ↦ measurableSet_Ioc), iUnion_Ioc_add_intCast, Measure.restrict_univ]
    exact hf
  exact h.hasSum_measure fun n ↦ (hasIntervalIntegral_iff_of_le
    (le_add_of_nonneg_right zero_le_one)).mp (hw n)

variable [CompleteSpace E]

theorem _root_.MeasureTheory.Integrable.hasSum_intervalIntegral (hfi : Integrable f μ) (y : ℝ) :
    HasSum (fun n : ℤ ↦ intervalIntegral f (y + n) (y + n + 1) μ
      hfi.intervalIntegrable.intervalIntegralExists) (∫ x, f x ∂μ) :=
  (hasBochnerIntegral_integral hfi.bochnerIntegralExists).hasSum_intervalIntegral y
    fun _ ↦ hfi.intervalIntegrable.hasIntervalIntegral

theorem _root_.MeasureTheory.Integrable.hasSum_intervalIntegral_comp_add_int (hfi : Integrable f) :
    HasSum (fun n : ℤ ↦ intervalIntegral (fun x ↦ f (x + n)) 0 1 volume
      hfi.intervalIntegrable.hasIntervalIntegral.comp_add_right.intervalIntegralExists)
      (∫ x, f x) := by
  refine (hfi.hasSum_intervalIntegral 0).congr_fun fun n ↦ ?_
  rw [integral_comp_add_right f _ hfi.intervalIntegrable.intervalIntegralExists]
  simp only [zero_add, add_comm (1 : ℝ)]

end HasSum

end intervalIntegral
