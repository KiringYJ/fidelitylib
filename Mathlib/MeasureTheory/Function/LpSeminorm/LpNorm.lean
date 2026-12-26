/-
Copyright (c) 2024 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Tactic.Positivity.Finset

/-!
# Real-valued Lᵖ norm

This file proves theorems about `MeasureTheory.lpNorm`,
the finite real-valued projection of `MeasureTheory.eLpNorm` on the domain given by
`p ≠ 0` and `MemLp f p μ`. Its nonnegativity and `ofReal_lpNorm` characterize it uniquely.
For a finite sum, only the terms in the indexing set need witnesses.
-/

open Filter
open scoped BigOperators ComplexConjugate ENNReal NNReal

public section

namespace MeasureTheory
variable {α E : Type*} {m : SigmaAlgebra α} {p : ℝ≥0∞} {μ : Measure α}
  [NormedAddCommGroup E] {f g h : α → E}

lemma toReal_eLpNorm (hp : p ≠ 0) (hf : MemLp f p μ) :
    (eLpNorm f p μ).toReal = lpNorm f p μ hp hf := rfl

lemma ofReal_lpNorm (hp : p ≠ 0) (hf : MemLp f p μ) :
    .ofReal (lpNorm f p μ hp hf) = eLpNorm f p μ :=
  ENNReal.ofReal_toReal hf.eLpNorm_ne_top

@[simp] lemma lpNorm_nonneg (hp : p ≠ 0) (hf : MemLp f p μ) :
    0 ≤ lpNorm f p μ hp hf := ENNReal.toReal_nonneg

lemma lpNorm_eq_iff (hp : p ≠ 0) (hf : MemLp f p μ) {r : ℝ} :
    lpNorm f p μ hp hf = r ↔ 0 ≤ r ∧ ENNReal.ofReal r = eLpNorm f p μ := by
  constructor
  · rintro rfl
    exact ⟨lpNorm_nonneg hp hf, ofReal_lpNorm hp hf⟩
  · rintro ⟨hr, h⟩
    exact (congrArg ENNReal.toReal h.symm).trans (ENNReal.toReal_ofReal hr)

lemma lpNorm_congr_ae (hp : p ≠ 0) (hf : MemLp f p μ) (hfg : f =ᵐ[μ] g) :
    lpNorm f p μ hp hf = lpNorm g p μ hp (hf.ae_eq hfg) :=
  congrArg ENNReal.toReal (eLpNorm_congr_ae hfg)

lemma Lp.norm_eq_lpNorm (hp : p ≠ 0) (u : Lp E p μ) :
    ‖u‖ = lpNorm u p μ hp (Lp.memLp u) := rfl

lemma MemLp.lpNorm_eq_norm_toLp (hf : MemLp f p μ) (hp : p ≠ 0) :
    lpNorm f p μ hp hf = ‖hf.toLp f‖ :=
  (Lp.norm_toLp f hf).symm

lemma lpNorm_eq_integral_norm_rpow_toReal (hp₀ : p ≠ 0) (hp : p ≠ ∞) (hf : MemLp f p μ) :
    lpNorm f p μ hp₀ hf = (integral μ (fun x ↦ ‖f x‖ ^ p.toReal)
      (hf.integrable_norm_rpow hp₀ hp).bochnerIntegralExists) ^ (p⁻¹).toReal := by
  rw [lpNorm, hf.eLpNorm_eq_integral_rpow_norm hp₀ hp, ENNReal.toReal_ofReal]
  exact Real.rpow_nonneg (integral_nonneg (fun x ↦ by exact Real.rpow_nonneg (norm_nonneg _) _)
    (hf.integrable_norm_rpow hp₀ hp).bochnerIntegralExists) _

lemma lpNorm_nnreal_eq_integral_norm_rpow {p : ℝ≥0} (hp : p ≠ 0) (hf : MemLp f p μ) :
    lpNorm f p μ (by positivity) hf = (integral μ (fun x ↦ ‖f x‖ ^ (p : ℝ))
      (hf.integrable_norm_rpow (by positivity) (by simp)).bochnerIntegralExists) ^
        (p⁻¹ : ℝ) := by
  have hpUnit : IsUnit ((p : ℝ≥0∞).toReal) := (NNReal.coe_ne_zero.mpr hp).isUnit
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp) hf]
  simp only [ENNReal.toReal_inv (ha := hpUnit), ENNReal.coe_toReal]

lemma lpNorm_one_eq_integral_norm (hf : Integrable f μ) :
    lpNorm f 1 μ one_ne_zero (memLp_one_iff_integrable.mpr hf) =
      integral μ (fun x ↦ ‖f x‖) hf.norm.bochnerIntegralExists := by
  rw [lpNorm, eLpNorm_one_eq_lintegral_enorm, integral_norm_eq_lintegral_enorm hf]

@[simp] lemma lpNorm_measure_zero (f : α → E) (hp : p ≠ 0) :
    lpNorm f p (0 : Measure α) hp memLp_measure_zero = 0 := by simp [lpNorm]

lemma ae_le_lpNorm_exponent_top (hf : MemLp f ∞ μ) :
    ∀ᵐ x ∂μ, ‖f x‖ ≤ lpNorm f ∞ μ ENNReal.top_ne_zero hf := by
  simpa only [lpNorm, ← ENNReal.ofReal_le_iff_le_toReal hf.2.ne, ofReal_norm]
    using! ae_le_eLpNormEssSup

lemma ofReal_lpNorm_exponent_top (hf : MemLp f ∞ μ) :
    ENNReal.ofReal (lpNorm f ∞ μ ENNReal.top_ne_zero hf) = essSup (‖f ·‖ₑ) μ := by
  rw [ofReal_lpNorm, eLpNorm_exponent_top, eLpNormEssSup]

lemma lpNorm_exponent_top_eq_essSup [NeZero μ] (hf : MemLp f ∞ μ) :
    lpNorm f ∞ μ ENNReal.top_ne_zero hf = essSup (‖f ·‖) μ := by
  have hb : IsBoundedUnder (· ≤ ·) (ae μ) (‖f ·‖) := ⟨_, ae_le_lpNorm_exponent_top hf⟩
  have hc : IsCoboundedUnder (· ≤ ·) (ae μ) (‖f ·‖) :=
    .of_frequently_ge (a := 0) (.of_forall fun _ ↦ norm_nonneg _)
  obtain ⟨x, hx⟩ := (ae_le_essSup hb).exists
  refine (lpNorm_eq_iff ENNReal.top_ne_zero hf).2 ⟨(norm_nonneg _).trans hx, ?_⟩
  simp only [ENNReal.ofReal_essSup hc hb, ofReal_norm, eLpNorm_exponent_top, eLpNormEssSup]

@[simp] lemma lpNorm_zero (hp : p ≠ 0) (μ : Measure α) :
    lpNorm (0 : α → E) p μ hp MemLp.zero = 0 := by simp [lpNorm]

@[simp] lemma lpNorm_fun_zero (hp : p ≠ 0) (μ : Measure α) :
    lpNorm (fun _ ↦ 0 : α → E) p μ hp MemLp.zero' = 0 := by simp [lpNorm]

@[simp] lemma lpNorm_eq_zero (hf : MemLp f p μ) (hp : p ≠ 0) :
    lpNorm f p μ hp hf = 0 ↔ f =ᵐ[μ] 0 := by
  simp [lpNorm, ENNReal.toReal_eq_zero_iff, hf.eLpNorm_ne_top, eLpNorm_eq_zero_iff hf.1 hp]

@[simp] lemma lpNorm_of_isEmpty [IsEmpty α] (f : α → E) (hp : p ≠ 0) :
    lpNorm f p μ hp (by rw [Subsingleton.elim f 0]; exact MemLp.zero) = 0 := by
  simp [lpNorm, Subsingleton.elim f 0]

@[simp] lemma lpNorm_neg (hp : p ≠ 0) (hf : MemLp f p μ) :
    lpNorm (-f) p μ hp hf.neg = lpNorm f p μ hp hf := by simp [lpNorm]

@[simp] lemma lpNorm_fun_neg (hp : p ≠ 0) (hf : MemLp f p μ) :
    lpNorm (fun x ↦ -f x) p μ hp hf.neg = lpNorm f p μ hp hf := lpNorm_neg hp hf

lemma lpNorm_sub_comm (hp : p ≠ 0) (hfg : MemLp (f - g) p μ) :
    lpNorm (f - g) p μ hp hfg = lpNorm (g - f) p μ hp (by simpa using hfg.neg) := by
  simpa only [lpNorm, neg_sub] using (lpNorm_neg hp hfg).symm

@[simp] lemma lpNorm_norm (hp : p ≠ 0) (hf : MemLp f p μ) :
    lpNorm (fun x ↦ ‖f x‖) p μ hp hf.norm = lpNorm f p μ hp hf := by simp [lpNorm]

@[simp] lemma lpNorm_abs {f : α → ℝ} (hp : p ≠ 0) (hf : MemLp f p μ) :
    lpNorm (|f|) p μ hp hf.norm = lpNorm f p μ hp hf := lpNorm_norm hp hf

@[simp] lemma lpNorm_fun_abs {f : α → ℝ} (hp : p ≠ 0) (hf : MemLp f p μ) :
    lpNorm (fun x ↦ |f x|) p μ hp hf.norm = lpNorm f p μ hp hf := lpNorm_abs hp hf

@[simp] lemma lpNorm_const_exponent_top (hμ : μ ≠ 0) (c : E) :
    lpNorm (fun _x ↦ c) ∞ μ ENNReal.top_ne_zero (memLp_top_const c) = ‖c‖ := by
  simp [lpNorm, eLpNorm_const c ENNReal.top_ne_zero hμ]

@[simp] lemma lpNorm_const [IsFiniteMeasure μ] (hp : p ≠ 0) (hμ : μ ≠ 0) (c : E) :
    lpNorm (fun _x ↦ c) p μ hp (memLp_const c) = ‖c‖ * μ.real .univ ^ (p⁻¹).toReal := by
  simp [lpNorm, eLpNorm_const c hp hμ, Measure.real, ENNReal.toReal_rpow]

@[simp] lemma lpNorm_const' [IsFiniteMeasure μ] (hp₀ : p ≠ 0) (hp : p ≠ ∞) (c : E) :
    lpNorm (fun _x ↦ c) p μ hp₀ (memLp_const c) = ‖c‖ * μ.real .univ ^ (p⁻¹).toReal := by
  simp [lpNorm, eLpNorm_const' c hp₀ hp, Measure.real, ENNReal.toReal_rpow]

section NormedField
variable {𝕜 : Type*} [NormedField 𝕜]

@[simp] lemma lpNorm_one_exponent_top (hμ : μ ≠ 0) :
    lpNorm (1 : α → 𝕜) ∞ μ ENNReal.top_ne_zero (memLp_top_const 1) = 1 := by
  simpa only [Pi.one_def, norm_one] using lpNorm_const_exponent_top hμ (1 : 𝕜)

@[simp] lemma lpNorm_one [IsFiniteMeasure μ] (hp : p ≠ 0) (hμ : μ ≠ 0) :
    lpNorm (1 : α → 𝕜) p μ hp (memLp_const 1) = μ.real .univ ^ ((p⁻¹).toReal : ℝ) := by
  simpa only [Pi.one_def, norm_one, one_mul] using lpNorm_const hp hμ (1 : 𝕜)

@[simp] lemma lpNorm_one' (hp₀ : p ≠ 0) (hp : p ≠ ∞) (μ : Measure α) [IsFiniteMeasure μ] :
    lpNorm (1 : α → 𝕜) p μ hp₀ (memLp_const 1) = μ.real .univ ^ ((p⁻¹).toReal : ℝ) := by
  simpa only [Pi.one_def, norm_one, one_mul] using lpNorm_const' (μ := μ) hp₀ hp (1 : 𝕜)

lemma lpNorm_const_smul [Module 𝕜 E] [NormSMulClass 𝕜 E] (c : 𝕜) (hp : p ≠ 0)
    (hf : MemLp f p μ) :
    lpNorm (c • f) p μ hp (hf.const_smul c) = ‖c‖₊ * lpNorm f p μ hp hf := by
  simp [lpNorm, eLpNorm_const_smul]

lemma lpNorm_nsmul [NormedSpace ℝ E] (n : ℕ) (hp : p ≠ 0) (hf : MemLp f p μ) :
    lpNorm (n • f) p μ hp (by simpa [Nat.cast_smul_eq_nsmul] using hf.const_smul (n : ℝ)) =
      n • lpNorm f p μ hp hf := by
  simpa [lpNorm, Nat.cast_smul_eq_nsmul] using lpNorm_const_smul (n : ℝ) hp hf

variable [NormedSpace ℝ 𝕜]

lemma lpNorm_natCast_mul (n : ℕ) {f : α → 𝕜} (hp : p ≠ 0) (hf : MemLp f p μ) :
    lpNorm ((n : α → 𝕜) * f) p μ hp (hf.const_mul n) = n * lpNorm f p μ hp hf := by
  simpa only [lpNorm, nsmul_eq_mul] using lpNorm_nsmul n hp hf

lemma lpNorm_fun_natCast_mul (n : ℕ) {f : α → 𝕜} (hp : p ≠ 0) (hf : MemLp f p μ) :
    lpNorm (n * f ·) p μ hp (hf.const_mul n) = n * lpNorm f p μ hp hf :=
  lpNorm_natCast_mul n hp hf

lemma lpNorm_mul_natCast {f : α → 𝕜} (n : ℕ) (hp : p ≠ 0) (hf : MemLp f p μ) :
    lpNorm (f * (n : α → 𝕜)) p μ hp (hf.mul_const n) = lpNorm f p μ hp hf * n := by
  simpa only [lpNorm, mul_comm] using lpNorm_natCast_mul n hp hf

lemma lpNorm_fun_mul_natCast {f : α → 𝕜} (n : ℕ) (hp : p ≠ 0) (hf : MemLp f p μ) :
    lpNorm (f · * n) p μ hp (hf.mul_const n) = lpNorm f p μ hp hf * n :=
  lpNorm_mul_natCast n hp hf

omit [NormedSpace ℝ 𝕜] in
lemma MemLp.div_natCast [CharZero 𝕜] {n : ℕ} (hn : n ≠ 0) {f : α → 𝕜} (hf : MemLp f p μ) :
    MemLp (f / (n : α → 𝕜)) p μ := by
  have h : f / (n : α → 𝕜) = fun x ↦ f x / (n : 𝕜) := by
    funext x
    exact Pi.div_apply₀ f (n : α → 𝕜) x
  rw [h]
  simpa [div_eq_mul_inv₀] using hf.mul_const (n : 𝕜)⁻¹

lemma lpNorm_div_natCast [CharZero 𝕜] {n : ℕ} (hn : n ≠ 0) {f : α → 𝕜} (hp : p ≠ 0)
    (hf : MemLp f p μ) :
    lpNorm (f / (n : α → 𝕜)) p μ hp (hf.div_natCast hn) = lpNorm f p μ hp hf / (n : ℝ) := by
  rw [eq_div_iff, ← lpNorm_mul_natCast n hp (hf.div_natCast hn)]
  simp [lpNorm]

lemma lpNorm_fun_div_natCast [CharZero 𝕜] {n : ℕ} (hn : n ≠ 0) {f : α → 𝕜} (hp : p ≠ 0)
    (hf : MemLp f p μ) :
    lpNorm (f · / (n : 𝕜)) p μ hp (by simpa [div_eq_mul_inv₀] using hf.mul_const (n : 𝕜)⁻¹) =
      lpNorm f p μ hp hf / (n : ℝ) := by
  have h : f / (n : α → 𝕜) = fun x ↦ f x / (n : 𝕜) := by
    funext x
    exact Pi.div_apply₀ f (n : α → 𝕜) x
  simpa only [lpNorm, h] using lpNorm_div_natCast hn hp hf

end NormedField

lemma lpNorm_add_le (hf : MemLp f p μ) (hg : MemLp g p μ) (hp : 1 ≤ p) :
    lpNorm (f + g) p μ (zero_lt_one.trans_le hp).ne' (hf.add hg) ≤
      lpNorm f p μ (zero_lt_one.trans_le hp).ne' hf +
      lpNorm g p μ (zero_lt_one.trans_le hp).ne' hg := by
  simp only [lpNorm, ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le hf.1 hg.1 hp)

lemma lpNorm_sub_le (hf : MemLp f p μ) (hg : MemLp g p μ) (hp : 1 ≤ p) :
    lpNorm (f - g) p μ (zero_lt_one.trans_le hp).ne' (hf.sub hg) ≤
      lpNorm f p μ (zero_lt_one.trans_le hp).ne' hf +
      lpNorm g p μ (zero_lt_one.trans_le hp).ne' hg := by
  simpa only [lpNorm, sub_eq_add_neg, eLpNorm_neg] using lpNorm_add_le hf hg.neg hp

lemma lpNorm_le_lpNorm_add_lpNorm_sub' (hf : MemLp f p μ) (hg : MemLp g p μ) (hp : 1 ≤ p) :
    lpNorm f p μ (zero_lt_one.trans_le hp).ne' hf ≤
      lpNorm g p μ (zero_lt_one.trans_le hp).ne' hg +
      lpNorm (f - g) p μ (zero_lt_one.trans_le hp).ne' (hf.sub hg) := by
  simpa [lpNorm] using lpNorm_add_le hg (hf.sub hg) hp

lemma lpNorm_le_lpNorm_add_lpNorm_sub (hf : MemLp f p μ) (hg : MemLp g p μ) (hp : 1 ≤ p) :
    lpNorm f p μ (zero_lt_one.trans_le hp).ne' hf ≤
      lpNorm g p μ (zero_lt_one.trans_le hp).ne' hg +
      lpNorm (g - f) p μ (zero_lt_one.trans_le hp).ne' (hg.sub hf) := by
  rw [lpNorm_sub_comm _ (hg.sub hf)]
  exact lpNorm_le_lpNorm_add_lpNorm_sub' hf hg hp

lemma lpNorm_le_add_lpNorm_add (hf : MemLp f p μ) (hg : MemLp g p μ) (hp : 1 ≤ p) :
    lpNorm f p μ (zero_lt_one.trans_le hp).ne' hf ≤
      lpNorm (f + g) p μ (zero_lt_one.trans_le hp).ne' (hf.add hg) +
      lpNorm g p μ (zero_lt_one.trans_le hp).ne' hg := by
  simpa [lpNorm] using lpNorm_sub_le (hf.add hg) hg hp

lemma lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (hfg : MemLp (f - g) p μ)
    (hgh : MemLp (g - h) p μ) (hp : 1 ≤ p) :
    lpNorm (f - h) p μ (zero_lt_one.trans_le hp).ne' (by simpa using hfg.add hgh) ≤
      lpNorm (f - g) p μ (zero_lt_one.trans_le hp).ne' hfg +
      lpNorm (g - h) p μ (zero_lt_one.trans_le hp).ne' hgh := by
  simpa [lpNorm] using lpNorm_add_le hfg hgh hp

lemma lpNorm_sum_le {ι : Type*} {s : Finset ι} {f : ι → α → E} (hf : ∀ i ∈ s, MemLp (f i) p μ)
    (hp : 1 ≤ p) :
    lpNorm (∑ i ∈ s, f i) p μ (zero_lt_one.trans_le hp).ne' (memLp_finsetSum' s hf) ≤
      ∑ i ∈ s.attach, lpNorm (f i) p μ (zero_lt_one.trans_le hp).ne' (hf i i.property) := by
  simp only [lpNorm]
  rw [Finset.sum_attach s (fun i ↦ (eLpNorm (f i) p μ).toReal),
    ← ENNReal.toReal_sum fun i hi ↦ (hf i hi).2.ne]
  exact ENNReal.toReal_mono (by simpa using fun i hi ↦ (hf i hi).2.ne)
    (eLpNorm_sum_le (fun i hi ↦ (hf i hi).1) hp)

lemma memLp_finsetExpect [Module ℚ≥0 E] [NormedSpace ℝ E] {ι : Type*} {s : Finset ι}
    {f : ι → α → E} (hf : ∀ i ∈ s, MemLp (f i) p μ) {hs : s.Nonempty} :
    MemLp (𝔼 i ∈ s, f i) p μ := by
  rw [Finset.expect_def, ← NNRat.cast_smul_eq_nnqsmul ℝ]
  exact (memLp_finsetSum' s hf).const_smul _

lemma lpNorm_expect_le [Module ℚ≥0 E] [NormedSpace ℝ E] {ι : Type*} {s : Finset ι}
    {f : ι → α → E} (hf : ∀ i ∈ s, MemLp (f i) p μ) (hp : 1 ≤ p) {hs : s.Nonempty} :
    lpNorm (𝔼 i ∈ s, f i) p μ (zero_lt_one.trans_le hp).ne' (memLp_finsetExpect hf) ≤
      Finset.expect s.attach
        (fun i ↦ lpNorm (f i) p μ (zero_lt_one.trans_le hp).ne' (hf i i.property))
        (by simpa using hs) := by
  simp only [lpNorm, Finset.expect_def, Finset.card_attach]
  rw [← NNRat.cast_smul_eq_nnqsmul ℝ, ← NNRat.cast_smul_eq_nnqsmul ℝ,
    eLpNorm_const_smul, ENNReal.toReal_mul, toReal_enorm, Real.norm_of_nonneg (by positivity),
    smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (lpNorm_sum_le hf hp) (by positivity)

lemma lpNorm_mono_real {g : α → ℝ} (hp : p ≠ 0) (hg : MemLp g p μ)
    (hf : AEStronglyMeasurable f μ) (h : ∀ x, ‖f x‖ ≤ g x) :
    lpNorm f p μ hp (hg.mono' hf (ae_of_all μ h)) ≤ lpNorm g p μ hp hg :=
  ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_real h)

lemma lpNorm_smul_measure_of_ne_zero {c : ℝ≥0} (hc : c ≠ 0) (hp : p ≠ 0) (hf : MemLp f p μ) :
    lpNorm f p (c • μ) hp (hf.smul_measure (c := c) ENNReal.coe_ne_top) =
      c ^ (p⁻¹).toReal • lpNorm f p μ hp hf := by
  simp [lpNorm, eLpNorm_smul_measure_of_ne_zero' hc f p μ]
  simp [ENNReal.smul_def, NNReal.smul_def]

lemma lpNorm_smul_measure_of_ne_top (hp₀ : p ≠ 0) (hp : p ≠ ∞) (hf : MemLp f p μ) (c : ℝ≥0) :
    lpNorm f p (c • μ) hp₀ (hf.smul_measure (c := c) ENNReal.coe_ne_top) =
      c ^ (p⁻¹).toReal • lpNorm f p μ hp₀ hf := by
  simp [lpNorm, eLpNorm_smul_measure_of_ne_top' hp]
  simp [ENNReal.smul_def, NNReal.smul_def]

@[simp] lemma lpNorm_conj {K : Type*} [RCLike K] {f : α → K} (hp : p ≠ 0) (hf : MemLp f p μ) :
    lpNorm (conj f) p μ hp hf.star = lpNorm f p μ hp hf := by
  change lpNorm (star f) p μ hp hf.star = _
  simp [lpNorm]

end MeasureTheory
