/-
Copyright (c) 2024 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Loeffler
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Deligne's archimedean Gamma-factors

In the theory of L-series one frequently encounters the following functions (of a complex variable
`s`) introduced in Deligne's landmark paper *Valeurs de fonctions L et périodes d'intégrales*:

$$ \Gamma_{\mathbb{R}}(s) = \pi ^ {-s / 2} \Gamma (s / 2) $$

and

$$ \Gamma_{\mathbb{C}}(s) = 2 (2 \pi) ^ {-s} \Gamma (s). $$

These are the factors that need to be included in the Dedekind zeta function of a number field
for each real, resp. complex, infinite place.

Both factors take a complex argument. The real-place factor excludes the nonpositive
even integers, and the complex-place factor excludes all nonpositive integers.
Their entire reciprocals vanish at the excluded points.

This file defines these functions, and proves some elementary properties, including a reflection
formula which is an important input in functional equations of (un-completed) Dirichlet L-functions.
-/

@[expose] public section

open Filter Asymptotics Real Set MeasureTheory
open Complex

open scoped Topology

namespace Complex

/-- The regular domain of the real-place Gamma factor. -/
abbrev GammaℝDomain : Set ℂ := {s | ∀ n : ℕ, s ≠ -(2 * n)}

lemma Gammaℝ_regular_of_regular {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) (n : ℕ) : s ≠ -(2 * n) := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using hs (2 * n)

lemma Gammaℝ_regular_of_re_pos {s : ℂ} (hs : 0 < s.re) (n : ℕ) : s ≠ -(2 * n) :=
  Gammaℝ_regular_of_regular (Gamma_regular_of_re_pos hs) n

lemma Gamma_regular_half {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(2 * n)) (n : ℕ) : s / 2 ≠ -n := by
  intro hn
  apply hs n
  have := div_eq_iff.mp hn
  linear_combination this

lemma Gamma_regular_half_iff {s : ℂ} : s / 2 ∈ GammaDomain ↔ s ∈ GammaℝDomain := by
  refine ⟨fun h n hn ↦ h n ?_, Gamma_regular_half⟩
  apply div_eq_iff.mpr
  linear_combination hn

lemma isOpen_GammaℝDomain : IsOpen GammaℝDomain := by
  have he : GammaℝDomain = (fun z : ℂ ↦ z / 2) ⁻¹' GammaDomain :=
    Set.ext fun _ ↦ Gamma_regular_half_iff.symm
  rw [he]
  exact isOpen_GammaDomain.preimage (continuous_id.div_const₀ 2)

lemma Gammaℝ_regular_add_two {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(2 * n)) (n : ℕ) :
    s + 2 ≠ -(2 * n) := by
  intro hn
  apply hs (n + 1)
  push_cast
  linear_combination hn

/-- Deligne's archimedean Gamma factor for a real infinite place.
See "Valeurs de fonctions L et périodes d'intégrales" § 5.3. -/
@[pp_nodot] noncomputable def Gammaℝ (s : ℂ) (hs : ∀ n : ℕ, s ≠ -(2 * n)) : ℂ :=
  π ^ (-s / 2) * Gamma (s / 2) (Gamma_regular_half hs)

lemma Gammaℝ_def (s : ℂ) (hs : ∀ n : ℕ, s ≠ -(2 * n)) :
    Gammaℝ s hs = π ^ (-s / 2) * Gamma (s / 2) (Gamma_regular_half hs) := rfl

/-- Deligne's archimedean Gamma factor for a complex infinite place.
See "Valeurs de fonctions L et périodes d'intégrales" § 5.3. Some authors omit the factor of 2. -/
@[pp_nodot] noncomputable def Gammaℂ (s : ℂ) (hs : ∀ n : ℕ, s ≠ -n) : ℂ :=
  2 * (2 * π) ^ (-s) * Gamma s hs

lemma Gammaℂ_def (s : ℂ) (hs : ∀ n : ℕ, s ≠ -n) :
    Gammaℂ s hs = 2 * (2 * π) ^ (-s) * Gamma s hs := rfl

/-- The real-place Gamma factor on its regular domain. -/
noncomputable abbrev GammaℝOn (s : GammaℝDomain) : ℂ := Gammaℝ s s.property

/-- The complex-place Gamma factor on its regular domain. -/
noncomputable abbrev GammaℂOn (s : GammaDomain) : ℂ := Gammaℂ s s.property

/-- The entire reciprocal of Deligne's Gamma factor for a real infinite place. -/
noncomputable def reciprocalGammaℝ (s : ℂ) := π ^ (s / 2) * reciprocalGamma (s / 2)

/-- The entire reciprocal of Deligne's Gamma factor for a complex infinite place. -/
noncomputable def reciprocalGammaℂ (s : ℂ) := (2 * π) ^ s * reciprocalGamma s / 2

lemma Gammaℝ_add_two {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(2 * n)) :
    Gammaℝ (s + 2) (Gammaℝ_regular_add_two hs) = Gammaℝ s hs * s / 2 / (π : ℂ) := by
  have hp : IsUnit (π : ℂ) := (ofReal_ne_zero.mpr pi_ne_zero).isUnit
  have hg : Gamma ((s + 2) / 2) (Gamma_regular_half (Gammaℝ_regular_add_two hs)) =
      s / 2 * Gamma (s / 2) (Gamma_regular_half hs) :=
    (Gamma_congr (show (s + 2) / 2 = s / 2 + 1 by ring)).trans
      (Gamma_add_one _ (Gamma_regular_half hs))
  rw [Gammaℝ_def, Gammaℝ_def, hg, neg_div₀, add_div, neg_add, div_self,
    cpow_add _ _ hp.ne_zero, cpow_neg_one _ (hx := hp)]
  simp only [div_eq_mul_inv₀]
  ring_nf

lemma Gammaℂ_add_one {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) :
    Gammaℂ (s + 1) (Gamma_regular_add_one hs) = Gammaℂ s hs * s / 2 / (π : ℂ) := by
  have hp : IsUnit (2 * π : ℂ) := (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr pi_ne_zero)).isUnit
  rw [Gammaℂ_def, Gammaℂ_def, Gamma_add_one _ hs, neg_add,
    cpow_add _ _ hp.ne_zero, cpow_neg_one _ (hx := hp), div_div₀]
  simp only [div_eq_mul_inv₀]
  ring

lemma Gammaℝ_ne_zero {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(2 * n)) : Gammaℝ s hs ≠ 0 := by
  apply mul_ne_zero
  · simp [pi_ne_zero]
  · exact Gamma_ne_zero (Gamma_regular_half hs)

lemma Gammaℝ_ne_zero_of_re_pos {s : ℂ} (hs : 0 < re s) :
    Gammaℝ s (Gammaℝ_regular_of_re_pos hs) ≠ 0 :=
  Gammaℝ_ne_zero (Gammaℝ_regular_of_re_pos hs)

lemma Gammaℂ_ne_zero {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) : Gammaℂ s hs ≠ 0 := by
  rw [Gammaℂ_def]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (cpow_ne_zero_iff.mpr
    (Or.inl (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr pi_ne_zero))))) (Gamma_ne_zero hs)

lemma reciprocalGammaℝ_mul_Gammaℝ {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(2 * n)) :
    reciprocalGammaℝ s * Gammaℝ s hs = 1 := by
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
  have hhalf := Gamma_regular_half hs
  have hpowers : (π : ℂ) ^ (s / 2) * (π : ℂ) ^ (-s / 2) = 1 := by
    rw [← cpow_add _ _ hp, show s / 2 + -s / 2 = 0 by ring, cpow_zero]
  rw [reciprocalGammaℝ, Gammaℝ_def, mul_mul_mul_comm, hpowers, reciprocalGamma_mul_Gamma hhalf,
    one_mul]

lemma reciprocalGammaℂ_mul_Gammaℂ {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) :
    reciprocalGammaℂ s * Gammaℂ s hs = 1 := by
  have hp : (2 * π : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr pi_ne_zero)
  have hpowers : (2 * π : ℂ) ^ s * (2 * π : ℂ) ^ (-s) = 1 := by
    rw [← cpow_add _ _ hp, add_neg_cancel, cpow_zero]
  rw [reciprocalGammaℂ, Gammaℂ_def, ← mul_assoc, ← mul_assoc, div_mul_cancel₀]
  rw [mul_assoc ((2 * π : ℂ) ^ s * reciprocalGamma s), mul_mul_mul_comm, hpowers,
    reciprocalGamma_mul_Gamma hs, one_mul]

lemma reciprocalGammaℝ_eq_inv {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(2 * n)) :
    reciprocalGammaℝ s = Checked.inv (Gammaℝ s hs) (Gammaℝ_ne_zero hs).isUnit := by
  apply mul_right_cancel₀ (Gammaℝ_ne_zero hs)
  rw [reciprocalGammaℝ_mul_Gammaℝ hs, inv_mul_cancel₀]

lemma reciprocalGammaℂ_eq_inv {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) :
    reciprocalGammaℂ s = Checked.inv (Gammaℂ s hs) (Gammaℂ_ne_zero hs).isUnit := by
  apply mul_right_cancel₀ (Gammaℂ_ne_zero hs)
  rw [reciprocalGammaℂ_mul_Gammaℂ hs, inv_mul_cancel₀]

@[simp]
lemma reciprocalGammaℝ_eq_zero_iff {s : ℂ} :
    reciprocalGammaℝ s = 0 ↔ ∃ n : ℕ, s = -(2 * n) := by
  simp [reciprocalGammaℝ, reciprocalGamma_eq_zero_iff, pi_ne_zero,
    div_eq_iff, mul_comm]

@[simp]
lemma reciprocalGammaℂ_eq_zero_iff {s : ℂ} :
    reciprocalGammaℂ s = 0 ↔ ∃ n : ℕ, s = -n := by
  simp [reciprocalGammaℂ, reciprocalGamma_eq_zero_iff, pi_ne_zero]

@[simp]
lemma Gammaℝ_one : Gammaℝ 1 (Gammaℝ_regular_of_re_pos (by simp)) = 1 := by
  rw [Gammaℝ_def, Complex.Gamma_one_half_eq]
  simp [neg_div₀, cpow_neg, pi_ne_zero]

@[simp]
lemma Gammaℂ_one : Gammaℂ 1 (Gamma_regular_of_re_pos (by simp)) = 1 / (π : ℂ) := by
  have hp : IsUnit (2 * π : ℂ) := (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr pi_ne_zero)).isUnit
  rw [Gammaℂ_def, cpow_neg_one _ (hx := hp), Complex.Gamma_one, mul_one]
  apply (eq_div_iff).mpr
  calc
    _ = Checked.inv (2 * π : ℂ) hp * (2 * π) := by ring
    _ = 1 := inv_mul_cancel₀ (ha := hp)

section analyticity

@[fun_prop]
lemma differentiable_reciprocalGammaℝ : Differentiable ℂ reciprocalGammaℝ := by
  unfold reciprocalGammaℝ
  refine Differentiable.mul ?_ ?_
  · exact (differentiable_id.div_const (2 : ℂ)).const_cpow
      (Or.inl (ofReal_ne_zero.mpr pi_ne_zero))
  · exact differentiable_reciprocalGamma.comp (differentiable_id.div_const _)

@[fun_prop]
lemma differentiable_reciprocalGammaℂ : Differentiable ℂ reciprocalGammaℂ := by
  unfold reciprocalGammaℂ
  refine (Differentiable.mul ?_ differentiable_reciprocalGamma).div_const _
  exact differentiable_id.const_cpow
    (Or.inl (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr pi_ne_zero)))

@[simp]
lemma reciprocalGammaℝ_one : reciprocalGammaℝ 1 = 1 := by
  rw [reciprocalGammaℝ_eq_inv (by intro n; exact_mod_cast (by omega : (1 : ℤ) ≠ -(2 * n)))]
  simp

@[simp]
lemma reciprocalGammaℂ_one : reciprocalGammaℂ 1 = π := by
  simp [reciprocalGammaℂ]

@[simp]
lemma reciprocalGammaℝ_two : reciprocalGammaℝ 2 = π := by
  simp [reciprocalGammaℝ]

/-- The recurrence for the entire reciprocal real-place Gamma factor, including its zeros. -/
lemma reciprocalGammaℝ_eq_self_mul_reciprocalGammaℝ_add_two (s : ℂ) :
    reciprocalGammaℝ s = s * reciprocalGammaℝ (s + 2) / 2 / (π : ℂ) := by
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
  rw [reciprocalGammaℝ, reciprocalGammaℝ,
    show (s + 2) / 2 = s / 2 + 1 by ring,
    reciprocalGamma_eq_self_mul_reciprocalGamma_add_one (s / 2), cpow_add _ _ hp, cpow_one]
  field_simp

/-- The residue at zero of the real-place Gamma factor is two. -/
lemma Gammaℝ_residue_zero : Tendsto (fun s : GammaℝDomain ↦ s.val * GammaℝOn s)
    (comap Subtype.val (𝓝 (0 : ℂ))) (𝓝 2) := by
  let f (s : GammaℝDomain) : GammaDomain := ⟨s.val / 2, Gamma_regular_half s.property⟩
  have ht : Tendsto (Subtype.val : GammaℝDomain → ℂ) (comap Subtype.val (𝓝 (0 : ℂ)))
      (𝓝 0) := tendsto_comap
  have hhalf : Tendsto f (comap Subtype.val (𝓝 (0 : ℂ))) (comap Subtype.val (𝓝 (0 : ℂ))) := by
    apply tendsto_comap_iff.mpr
    simpa only [Function.comp_def, f, zero_div] using
      ht.div_const₀ (2 : ℂ) (hy := two_ne_zero.isUnit)
  have hpow : Tendsto (fun s : GammaℝDomain ↦ 2 * (π : ℂ) ^ (-s.val / 2))
      (comap Subtype.val (𝓝 (0 : ℂ))) (𝓝 2) := by
    have hc : ContinuousAt (fun s : ℂ ↦ 2 * (π : ℂ) ^ (-s / 2)) 0 :=
      continuousAt_const.mul ((continuousAt_const_cpow (ofReal_ne_zero.mpr pi_ne_zero)).comp
        (by fun_prop))
    simpa only [Function.comp_def, neg_zero, zero_div, cpow_zero, mul_one] using hc.tendsto.comp ht
  have h := hpow.mul (tendsto_self_mul_Gamma_nhds_zero.comp hhalf)
  rw [mul_one] at h
  refine h.congr fun s ↦ ?_
  simp only [Function.comp_apply, f, GammaOn, GammaℝOn, Gammaℝ]
  ring

end analyticity

section reflection

private lemma ofReal_sqrt_pi_eq_cpow_half : (↑(√π) : ℂ) = (π : ℂ) ^ (1 / 2 : ℂ) := by
  have hhalf : (↑(1 / 2 : ℝ) : ℂ) = 1 / 2 := by
    apply (eq_div_iff).mpr
    rw [← ofReal_ofNat 2, ← ofReal_mul]
    norm_num
  rw [sqrt_eq_rpow, ofReal_cpow pi_pos.le, hhalf]

/-- The duplication formula for the entire reciprocal completed Gamma factors. -/
lemma reciprocalGammaℝ_mul_reciprocalGammaℝ_add_one (s : ℂ) :
    reciprocalGammaℝ s * reciprocalGammaℝ (s + 1) = reciprocalGammaℂ s := by
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
  have hsq : (↑(√π) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr pi_pos)
  calc
    _ = π ^ (s + 1 / 2) *
        (reciprocalGamma (s / 2) * reciprocalGamma (s / 2 + 1 / 2)) := by
      simp only [reciprocalGammaℝ]
      rw [show (s + 1) / 2 = s / 2 + 1 / 2 by ring]
      rw [mul_mul_mul_comm, ← cpow_add _ _ hp]
      congr 2
      ring
    _ = π ^ (s + 1 / 2) * (reciprocalGamma s * (2 : ℂ) ^ (s - 1) / ↑(√π)) := by
      rw [reciprocalGamma_mul_reciprocalGamma_add_half]
      congr 2
      ring_nf
    _ = π ^ s * (2 : ℂ) ^ s * reciprocalGamma s / 2 := by
      have hpow : (2 : ℂ) ^ (s - 1) * 2 = (2 : ℂ) ^ s := by
        calc
          _ = (2 : ℂ) ^ (s - 1) * (2 : ℂ) ^ (1 : ℂ) := by rw [cpow_one]
          _ = _ := by rw [← cpow_add _ _ two_ne_zero, sub_add_cancel]
      rw [← mul_div_assoc₀, div_eq_div_iff, cpow_add _ _ hp, ofReal_sqrt_pi_eq_cpow_half]
      calc
        _ = (π ^ s * π ^ (1 / 2 : ℂ)) * reciprocalGamma s * ((2 : ℂ) ^ (s - 1) * 2) := by ring
        _ = _ := by rw [hpow]; ring
    _ = reciprocalGammaℂ s := by
      have hpow : (π : ℂ) ^ s * (2 : ℂ) ^ s = (2 * π) ^ s := by
        rw [mul_comm, ← ofReal_ofNat 2, ← mul_cpow_ofReal_nonneg two_pos.le pi_pos.le]
      rw [hpow, reciprocalGammaℂ]

/-- Reformulation of the duplication formula on the common domain of all three factors. -/
lemma Gammaℝ_mul_Gammaℝ_add_one (s : ℂ) (hs : ∀ n : ℕ, s ≠ -n) :
    Gammaℝ s (Gammaℝ_regular_of_regular hs) *
      Gammaℝ (s + 1) (Gammaℝ_regular_of_regular (Gamma_regular_add_one hs)) = Gammaℂ s hs := by
  apply mul_left_cancel₀ (show reciprocalGammaℂ s ≠ 0 from fun he ↦ by
    obtain ⟨n, hn⟩ := reciprocalGammaℂ_eq_zero_iff.mp he
    exact hs n hn)
  rw [reciprocalGammaℂ_mul_Gammaℂ hs, ← reciprocalGammaℝ_mul_reciprocalGammaℝ_add_one,
    mul_mul_mul_comm, reciprocalGammaℝ_mul_Gammaℝ, reciprocalGammaℝ_mul_Gammaℝ, one_mul]

/-- The reflection formula for the entire reciprocal completed Gamma factor. -/
lemma reciprocalGammaℝ_one_sub_mul_reciprocalGammaℝ_one_add (s : ℂ) :
    reciprocalGammaℝ (1 - s) * reciprocalGammaℝ (1 + s) = cos (π * s / 2) := by
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
  calc
    _ = π ^ (1 : ℂ) *
        (reciprocalGamma ((1 - s) / 2) * reciprocalGamma (1 - (1 - s) / 2)) := by
      simp only [reciprocalGammaℝ]
      rw [mul_mul_mul_comm, ← cpow_add _ _ hp]
      congr 2 <;> ring_nf
    _ = π * (sin (π * ((1 - s) / 2)) / (π : ℂ)) := by
      rw [cpow_one, reciprocalGamma_mul_reciprocalGamma_one_sub]
    _ = cos (π * s / 2) := by
      rw [mul_div_cancel₀, show π * ((1 - s) / 2) = (π : ℂ) / 2 - π * s / 2 by ring,
        sin_pi_div_two_sub]

lemma Gammaℝ_regular_one_sub_and_one_add {s : ℂ} (hs : cos (π * s / 2) ≠ 0) :
    (∀ n : ℕ, 1 - s ≠ -(2 * n)) ∧ (∀ n : ℕ, 1 + s ≠ -(2 * n)) := by
  have hprod : reciprocalGammaℝ (1 - s) * reciprocalGammaℝ (1 + s) ≠ 0 := by
    rwa [reciprocalGammaℝ_one_sub_mul_reciprocalGammaℝ_one_add]
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hprod
  exact ⟨fun n hn ↦ h₁ (reciprocalGammaℝ_eq_zero_iff.mpr ⟨n, hn⟩),
    fun n hn ↦ h₂ (reciprocalGammaℝ_eq_zero_iff.mpr ⟨n, hn⟩)⟩

/-- Reflection for the real-place factors, away from their poles. -/
lemma Gammaℝ_one_sub_mul_Gammaℝ_one_add (s : ℂ) (hs : cos (π * s / 2) ≠ 0) :
    Gammaℝ (1 - s) (Gammaℝ_regular_one_sub_and_one_add hs).1 *
      Gammaℝ (1 + s) (Gammaℝ_regular_one_sub_and_one_add hs).2 = (cos (π * s / 2))⁻¹ := by
  apply eq_inv_of_mul_eq_one_left₀
  rw [← reciprocalGammaℝ_one_sub_mul_reciprocalGammaℝ_one_add, mul_mul_mul_comm,
    mul_comm (Gammaℝ (1 - s) _), reciprocalGammaℝ_mul_Gammaℝ, mul_comm (Gammaℝ (1 + s) _),
    reciprocalGammaℝ_mul_Gammaℝ, one_mul]

/-- Formulation of reflection formula tailored to functional equations of L-functions of even
Dirichlet characters (including Riemann zeta). -/
lemma reciprocalGammaℝ_one_sub {s : ℂ} (hs : ∀ (n : ℕ), s ≠ -n) :
    reciprocalGammaℝ (1 - s) = Gammaℂ s hs * cos (π * s / 2) * reciprocalGammaℝ s := by
  calc
    _ = Gammaℂ s hs * (reciprocalGammaℂ s * reciprocalGammaℝ (1 - s)) := by
      rw [← mul_assoc, mul_comm (Gammaℂ s hs), reciprocalGammaℂ_mul_Gammaℂ hs, one_mul]
    _ = Gammaℂ s hs *
        (reciprocalGammaℝ s * (reciprocalGammaℝ (1 - s) * reciprocalGammaℝ (1 + s))) := by
      rw [← reciprocalGammaℝ_mul_reciprocalGammaℝ_add_one]
      ring_nf
    _ = _ := by rw [reciprocalGammaℝ_one_sub_mul_reciprocalGammaℝ_one_add]; ring

/-- The quotient form of the reflection identity, on the domain of both Gamma factors. -/
lemma Gammaℝ_div_Gammaℝ_one_sub {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n)
    (hsub : ∀ n : ℕ, 1 - s ≠ -(2 * n)) :
    Checked.div (Gammaℝ s (Gammaℝ_regular_of_regular hs)) (Gammaℝ (1 - s) hsub)
      (Gammaℝ_ne_zero hsub).isUnit =
      Gammaℂ s hs * cos (π * s / 2) := by
  have heven := Gammaℝ_regular_of_regular hs
  rw [div_eq_mul_inv₀, ← reciprocalGammaℝ_eq_inv hsub, reciprocalGammaℝ_one_sub hs]
  calc
    _ = (Gammaℂ s hs * cos (π * s / 2)) * (reciprocalGammaℝ s * Gammaℝ s heven) := by ring
    _ = _ := by rw [reciprocalGammaℝ_mul_Gammaℝ heven, mul_one]

/-- Formulation of reflection formula tailored to functional equations of L-functions of odd
Dirichlet characters. -/
lemma reciprocalGammaℝ_two_sub {s : ℂ} (hs : ∀ (n : ℕ), s ≠ -n) :
    reciprocalGammaℝ (2 - s) = Gammaℂ s hs * sin (π * s / 2) * reciprocalGammaℝ (s + 1) := by
  have hreflect : reciprocalGammaℝ (2 - s) * reciprocalGammaℝ s = sin (π * s / 2) := by
    convert reciprocalGammaℝ_one_sub_mul_reciprocalGammaℝ_one_add (s - 1) using 1
    · congr 2 <;> ring
    · rw [show π * (s - 1) / 2 = π * s / 2 - (π : ℂ) / 2 by ring, cos_sub_pi_div_two]
  calc
    _ = Gammaℂ s hs * (reciprocalGammaℂ s * reciprocalGammaℝ (2 - s)) := by
      rw [← mul_assoc, mul_comm (Gammaℂ s hs), reciprocalGammaℂ_mul_Gammaℂ hs, one_mul]
    _ = Gammaℂ s hs *
        ((reciprocalGammaℝ (2 - s) * reciprocalGammaℝ s) * reciprocalGammaℝ (s + 1)) := by
      rw [← reciprocalGammaℝ_mul_reciprocalGammaℝ_add_one]
      ring
    _ = _ := by rw [hreflect]; ring

end reflection

end Complex
