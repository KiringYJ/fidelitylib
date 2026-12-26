/-
Copyright (c) 2025 Louis (Yiyang) Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Louis (Yiyang) Liu
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Real

/-!
# First mean value theorem for set integrals

We prove versions of the first mean value theorem for set integrals.

## Main results

* `exists_eq_const_mul_setIntegral_of_ae_nonneg` (a.e. nonnegativity of `g` on `s`):
    `∃ c ∈ s, (∫ x in s, f x * g x ∂μ) = f c * (∫ x in s, g x ∂μ)`.
* `exists_eq_const_mul_setIntegral_of_nonneg` (pointwise nonnegativity of `g` on `s`):
    `∃ c ∈ s, (∫ x in s, f x * g x ∂μ) = f c * (∫ x in s, g x ∂μ)`.

## Tags

first mean value theorem, set integral
-/

public section

open MeasureTheory

variable {α : Type*} [TopologicalSpace α] [SigmaAlgebra α]
  {s : Set α} {f g : α → ℝ} {μ : Measure α}

/-- **First mean value theorem for set integrals (a.e. nonnegativity).**
Let `s` be a connected measurable set. If `f` is continuous on `s`, `g` is integrable on `s`,
`f * g` is integrable on `s`, and `g` is nonnegative a.e. on `s` w.r.t. `μ.restrict s`, then
`∃ c ∈ s, (∫ x in s, f x * g x ∂μ) = f c * (∫ x in s, g x ∂μ)`. -/
theorem exists_eq_const_mul_setIntegral_of_ae_nonneg
    (hs_conn : IsConnected s) (hs_meas : MeasurableSet s) (hf : ContinuousOn f s)
    (hg : IntegrableOn g s μ) (hfg : IntegrableOn (fun x ↦ f x * g x) s μ)
    (hg0 : ∀ᵐ x ∂(μ.restrict s), 0 ≤ g x) :
    ∃ c ∈ s, integral (μ.restrict s) (fun x ↦ f x * g x)
      (Integrable.bochnerIntegralExists hfg) =
        f c * integral (μ.restrict s) g (Integrable.bochnerIntegralExists hg) := by
  let I := integral (μ.restrict s) (fun x ↦ f x * g x) (Integrable.bochnerIntegralExists hfg)
  let J := integral (μ.restrict s) g (Integrable.bochnerIntegralExists hg)
  have hi : HasBochnerIntegral (fun x ↦ f x * g x) I (μ.restrict s) :=
    hasBochnerIntegral_integral _
  have hj : HasBochnerIntegral g J (μ.restrict s) := hasBochnerIntegral_integral _
  by_contra! h
  have hs : (∀ x ∈ s, f x * J ≤ I) ∨ ∀ x ∈ s, I ≤ f x * J := by
    by_contra! hb
    obtain ⟨⟨x, hx, h₁⟩, y, hy, h₂⟩ := hb
    obtain ⟨c, hc, he⟩ := hs_conn.isPreconnected.intermediate_value hy hx
      (hf.mul continuousOn_const) (show I ∈ Set.Icc (f y * J) (f x * J) from ⟨h₂.le, h₁.le⟩)
    exact h c hc he.symm
  have h₁ := hi.smul_of_comm J
  have h₂ := hj.smul_of_comm I
  have he : (fun x ↦ J * (f x * g x)) =ᵐ[μ.restrict s] fun x ↦ I * g x := by
    rcases hs with hle | hle
    · refine (integral_eq_iff_of_ae_le h₁.integrable h₂.integrable ?_).mp ?_
      · filter_upwards [hg0, ae_restrict_mem hs_meas] with x h₀ hx
        simpa only [smul_eq_mul, mul_left_comm J, mul_assoc] using
          mul_le_mul_of_nonneg_right (hle x hx) h₀
      · rw [h₁.integral_eq, h₂.integral_eq, smul_eq_mul, smul_eq_mul, mul_comm]
    · symm
      refine (integral_eq_iff_of_ae_le h₂.integrable h₁.integrable ?_).mp ?_
      · filter_upwards [hg0, ae_restrict_mem hs_meas] with x h₀ hx
        simpa only [smul_eq_mul, mul_left_comm J, mul_assoc] using
          mul_le_mul_of_nonneg_right (hle x hx) h₀
      · rw [h₁.integral_eq, h₂.integral_eq, smul_eq_mul, smul_eq_mul, mul_comm]
  have hz : g =ᵐ[μ.restrict s] 0 := by
    filter_upwards [he, ae_restrict_mem hs_meas] with x hx hxs
    rw [← mul_assoc, mul_comm J] at hx
    exact Classical.byContradiction fun hn ↦ h x hxs (mul_right_cancel₀ hn hx.symm)
  have hz' : (fun x ↦ f x * g x) =ᵐ[μ.restrict s] 0 :=
    hz.mono fun x hx ↦ by simp [hx]
  obtain ⟨c, hc⟩ := hs_conn.nonempty
  have hI := hi.unique (HasBochnerIntegral.zero.congr hz'.symm)
  have hJ := hj.unique (HasBochnerIntegral.zero.congr hz.symm)
  exact h c hc (by change I = f c * J; rw [hI, hJ, mul_zero])

/-- **First mean value theorem for set integrals (pointwise nonnegativity).**
Let `s` be a connected measurable set. If `f` is continuous on `s`, `g` is integrable on `s`,
`f * g` is integrable on `s`, and `g` is nonnegative on `s`, then
`∃ c ∈ s, (∫ x in s, f x * g x ∂μ) = f c * (∫ x in s, g x ∂μ)` -/
theorem exists_eq_const_mul_setIntegral_of_nonneg
    (hs_conn : IsConnected s) (hs_meas : MeasurableSet s) (hf : ContinuousOn f s)
    (hg : IntegrableOn g s μ) (hfg : IntegrableOn (fun x ↦ f x * g x) s μ)
    (hg0 : ∀ x ∈ s, 0 ≤ g x) :
    ∃ c ∈ s, integral (μ.restrict s) (fun x ↦ f x * g x)
      (Integrable.bochnerIntegralExists hfg) =
        f c * integral (μ.restrict s) g (Integrable.bochnerIntegralExists hg) := by
  have hg0_ae : ∀ᵐ x ∂(μ.restrict s), 0 ≤ g x := by
    rw [ae_restrict_iff' hs_meas]
    exact ae_of_all μ hg0
  exact exists_eq_const_mul_setIntegral_of_ae_nonneg hs_conn hs_meas hf hg hfg hg0_ae
