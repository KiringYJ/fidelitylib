/-
Copyright (c) 2019 Zhouhang Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhouhang Zhou, Yury Kudryashov, Sébastien Gouëzel, Rémy Degenne
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Real
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Inequalities for integrable functions

Hölder's inequality supplies integrability of the product and of the powers on the right.
Markov's inequality uses a finite upper level set when its measure is real-valued.
-/

@[expose] public section

open Filter ENNReal Set Topology
open scoped NNReal ENNReal MeasureTheory

namespace MeasureTheory

variable {α : Type*} {m : SigmaAlgebra α} {μ : Measure α}

/-- **Markov's inequality** for a finite upper level set. At a positive threshold the
finiteness follows from `Integrable.measure_ge_lt_top`. -/
theorem mul_meas_ge_le_integral_of_nonneg {f : α → ℝ} (hf_nonneg : 0 ≤ᵐ[μ] f)
    (hf_int : Integrable f μ) (ε : ℝ) (hμ : μ {x | ε ≤ f x} ≠ ∞ := by finiteness) :
    ε * μ.real {x | ε ≤ f x} ≤ ∫ x, f x ∂μ := by
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hf_nonneg),
    ENNReal.ofReal_mul' measureReal_nonneg, measureReal_def, ENNReal.ofReal_toReal hμ,
    ofReal_integral_eq_lintegral_ofReal hf_int hf_nonneg]
  refine le_trans ?_
    (mul_meas_ge_le_lintegral₀ hf_int.aemeasurable.ennreal_ofReal (ENNReal.ofReal ε))
  exact mul_le_mul_of_nonneg_left (measure_mono fun _ hx ↦ ofReal_le_ofReal hx) zero_le

/-- The integrable product underlying Hölder's inequality, for real exponents. -/
theorem MemLp.integrable_mul_of_holderConjugate {p q : ℝ} {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal q) μ)
    (hpq : p.HolderConjugate q) : Integrable (fun x ↦ f x * g x) μ := by
  have := hpq.ennrealOfReal
  exact hf.integrable_mul hg

theorem MemLp.integrable_norm_rpow_ofReal {E} [NormedAddCommGroup E] {f : α → E} {p : ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hp : 0 < p) :
    Integrable (fun x ↦ ‖f x‖ ^ p) μ := by
  simpa only [toReal_ofReal hp.le] using
    hf.integrable_norm_rpow (ofReal_pos.mpr hp).ne' ofReal_ne_top

theorem MemLp.integrable_rpow_of_nonneg {f : α → ℝ} {p : ℝ} (hf : MemLp f (ENNReal.ofReal p) μ)
    (hp : 0 < p) (hf_nonneg : 0 ≤ᵐ[μ] f) :
    Integrable (fun x ↦ f x ^ p) μ :=
  (hf.integrable_norm_rpow_ofReal hp).congr
    (hf_nonneg.mono fun x hx ↦ by dsimp only; rw [Real.norm_of_nonneg hx])

/-- Hölder's inequality for the integral of a product of norms. The integral of the product of two
norms of functions is bounded by the product of their `ℒp` and `ℒq` seminorms when `p` and `q` are
conjugate exponents. -/
theorem integral_mul_norm_le_Lp_mul_Lq {E} [NormedAddCommGroup E] {f g : α → E} {p q : ℝ}
    (hpq : p.HolderConjugate q) (hf : MemLp f (ENNReal.ofReal p) μ)
    (hg : MemLp g (ENNReal.ofReal q) μ) :
    integral μ (fun a ↦ ‖f a‖ * ‖g a‖)
      (hf.norm.integrable_mul_of_holderConjugate hg.norm hpq).bochnerIntegralExists ≤
      (integral μ (fun a ↦ ‖f a‖ ^ p)
        (hf.integrable_norm_rpow_ofReal hpq.pos).bochnerIntegralExists) ^ (1 / p) *
      (integral μ (fun a ↦ ‖g a‖ ^ q)
        (hg.integrable_norm_rpow_ofReal hpq.symm.pos).bochnerIntegralExists) ^ (1 / q) := by
  rw [integral_eq_lintegral_of_nonneg_ae _
      (hf.norm.integrable_mul_of_holderConjugate hg.norm hpq),
    integral_eq_lintegral_of_nonneg_ae _ (hf.integrable_norm_rpow_ofReal hpq.pos),
    integral_eq_lintegral_of_nonneg_ae _ (hg.integrable_norm_rpow_ofReal hpq.symm.pos)]
  rotate_left
  · exact Eventually.of_forall fun x ↦ by positivity
  · exact Eventually.of_forall fun x ↦ by positivity
  · exact Eventually.of_forall fun x ↦ by positivity
  rw [ENNReal.toReal_rpow, ENNReal.toReal_rpow, ← ENNReal.toReal_mul]
  -- replace norms by nnnorm
  have h_left : ∫⁻ a, ENNReal.ofReal (‖f a‖ * ‖g a‖) ∂μ =
      ∫⁻ a, ((‖f ·‖ₑ) * (‖g ·‖ₑ)) a ∂μ := by
    simp_rw [Pi.mul_apply, ← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg _)]
  have h_right_f : ∫⁻ a, .ofReal (‖f a‖ ^ p) ∂μ = ∫⁻ a, ‖f a‖ₑ ^ p ∂μ := by
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpq.nonneg]
  have h_right_g : ∫⁻ a, .ofReal (‖g a‖ ^ q) ∂μ = ∫⁻ a, ‖g a‖ₑ ^ q ∂μ := by
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpq.symm.nonneg]
  rw [h_left, h_right_f, h_right_g]
  -- we can now apply `ENNReal.lintegral_mul_le_Lp_mul_Lq` (up to the `toReal` application)
  refine ENNReal.toReal_mono ?_ ?_
  · refine ENNReal.mul_ne_top ?_ ?_
    · convert! hf.eLpNorm_ne_top
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal]
      · simp only [ENNReal.toReal_ofReal hpq.nonneg]
      · rw [Ne, ENNReal.ofReal_eq_zero, not_le]
        exact hpq.pos
      · finiteness
    · convert! hg.eLpNorm_ne_top
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal]
      · simp only [ENNReal.toReal_ofReal hpq.symm.nonneg]
      · rw [Ne, ENNReal.ofReal_eq_zero, not_le]
        exact hpq.symm.pos
      · finiteness
  · exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf.1.nnnorm.aemeasurable.coe_nnreal_ennreal
      hg.1.nnnorm.aemeasurable.coe_nnreal_ennreal

/-- Hölder's inequality for functions `α → ℝ`. The integral of the product of two nonnegative
functions is bounded by the product of their `ℒp` and `ℒq` seminorms when `p` and `q` are conjugate
exponents. -/
theorem integral_mul_le_Lp_mul_Lq_of_nonneg {p q : ℝ} (hpq : p.HolderConjugate q) {f g : α → ℝ}
    (hf_nonneg : 0 ≤ᵐ[μ] f) (hg_nonneg : 0 ≤ᵐ[μ] g) (hf : MemLp f (ENNReal.ofReal p) μ)
    (hg : MemLp g (ENNReal.ofReal q) μ) :
    integral μ (fun a ↦ f a * g a)
      (hf.integrable_mul_of_holderConjugate hg hpq).bochnerIntegralExists ≤
      (integral μ (fun a ↦ f a ^ p)
        (hf.integrable_rpow_of_nonneg hpq.pos hf_nonneg).bochnerIntegralExists) ^ (1 / p) *
      (integral μ (fun a ↦ g a ^ q)
        (hg.integrable_rpow_of_nonneg hpq.symm.pos hg_nonneg).bochnerIntegralExists) ^ (1 / q) := by
  have hm : (fun a ↦ f a * g a) =ᵐ[μ] fun a ↦ ‖f a‖ * ‖g a‖ := by
    filter_upwards [hf_nonneg, hg_nonneg] with x hxf hxg
    rw [Real.norm_of_nonneg hxf, Real.norm_of_nonneg hxg]
  have hfp : (fun a ↦ f a ^ p) =ᵐ[μ] fun a ↦ ‖f a‖ ^ p :=
    hf_nonneg.mono fun x hx ↦ by dsimp only; rw [Real.norm_of_nonneg hx]
  have hgq : (fun a ↦ g a ^ q) =ᵐ[μ] fun a ↦ ‖g a‖ ^ q :=
    hg_nonneg.mono fun x hx ↦ by dsimp only; rw [Real.norm_of_nonneg hx]
  rw [integral_congr_ae hm (hf.integrable_mul_of_holderConjugate hg hpq).bochnerIntegralExists,
    integral_congr_ae hfp (hf.integrable_rpow_of_nonneg hpq.pos hf_nonneg).bochnerIntegralExists,
    integral_congr_ae hgq
      (hg.integrable_rpow_of_nonneg hpq.symm.pos hg_nonneg).bochnerIntegralExists]
  exact integral_mul_norm_le_Lp_mul_Lq hpq hf hg

theorem integral_pos_of_integrable_nonneg_nonzero [TopologicalSpace α] [Measure.IsOpenPosMeasure μ]
    {f : α → ℝ} {x : α} (f_cont : Continuous f) (f_int : Integrable f μ) (f_nonneg : 0 ≤ f)
    (f_x : f x ≠ 0) : 0 < ∫ x, f x ∂μ :=
  (integral_pos_iff_support_of_nonneg f_nonneg f_int).2
    (IsOpen.measure_pos μ f_cont.isOpen_support ⟨x, f_x⟩)

section SnormBound

variable {f : α → ℝ}

theorem eLpNorm_one_le_of_le {r : ℝ≥0} (hfint : Integrable f μ) (hfint' : 0 ≤ ∫ x, f x ∂μ)
    (hf : ∀ᵐ ω ∂μ, f ω ≤ r) : eLpNorm f 1 μ ≤ 2 * μ Set.univ * r := by
  by_cases hr : r = 0
  · suffices f =ᵐ[μ] 0 by
      rw [eLpNorm_congr_ae this, eLpNorm_zero, hr, ENNReal.coe_zero, mul_zero]
    rw [hr] at hf
    norm_cast at hf
    have hnegf : integral μ (-f) hfint.neg.bochnerIntegralExists = 0 := by
      rw [integral_neg hfint.bochnerIntegralExists, neg_eq_zero]
      exact le_antisymm (integral_nonpos_of_ae hf) hfint'
    have := (integral_eq_zero_iff_of_nonneg_ae ?_ hfint.neg).1 hnegf
    · filter_upwards [this] with ω hω
      rwa [Pi.neg_apply, Pi.zero_apply, neg_eq_zero] at hω
    · filter_upwards [hf] with ω hω
      rwa [Pi.zero_apply, Pi.neg_apply, Right.nonneg_neg_iff]
  by_cases hμ : IsFiniteMeasure μ
  swap
  · have : μ Set.univ = ∞ := by
      by_contra hμ'
      exact hμ (IsFiniteMeasure.mk <| lt_top_iff_ne_top.2 hμ')
    rw [this, ENNReal.mul_top', ite_eq_right, ENNReal.top_mul', ite_eq_right]
    · exact le_top
    · simp [hr]
    · simp
  have hc : Integrable (fun _ : α ↦ 2 * (r : ℝ)) μ := integrable_const _
  have hb : (fun x ↦ ‖f x‖) ≤ᵐ[μ] (fun _ ↦ 2 * (r : ℝ)) - f := by
    filter_upwards [hf] with x hx
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [r.coe_nonneg]
  have hle := integral_mono_ae hfint.norm.bochnerIntegralExists
    (hc.sub hfint).bochnerIntegralExists hb
  rw [integral_sub hc.bochnerIntegralExists hfint.bochnerIntegralExists,
    integral_const, smul_eq_mul] at hle
  rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hfint,
    ENNReal.ofReal_le_iff_le_toReal (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_ofNat, measureReal_def] at hle ⊢
  linarith

theorem eLpNorm_one_le_of_le' {r : ℝ} (hfint : Integrable f μ) (hfint' : 0 ≤ ∫ x, f x ∂μ)
    (hf : ∀ᵐ ω ∂μ, f ω ≤ r) : eLpNorm f 1 μ ≤ 2 * μ Set.univ * ENNReal.ofReal r := by
  refine eLpNorm_one_le_of_le hfint hfint' ?_
  simp only [Real.coe_toNNReal', le_max_iff]
  filter_upwards [hf] with ω hω using Or.inl hω

end SnormBound

end MeasureTheory

namespace Mathlib.Meta.Positivity

open Qq Lean Meta MeasureTheory

attribute [local instance] monadLiftOptionMetaM in
/-- Positivity extension for integrals.

Apply nonnegativity using the integral's own existence certificate. Strict positivity
requires additional hypotheses on the support. -/
@[positivity MeasureTheory.integral _ _ _]
meta def evalIntegral : PositivityExt where eval {u α} zα pα? e :=
  match pα? with | none => pure .none | some pα => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@MeasureTheory.integral $i ℝ _ $inst2 _ _ $f $h) =>
    let i : Q($i) ← mkFreshExprMVarQ q($i) .syntheticOpaque
    have body : Q(ℝ) := .betaRev f #[i]
    let rbody ← core zα pα body
    let pbody ← rbody.toNonneg
    let pr : Q(∀ x, 0 ≤ $f x) ← mkLambdaFVars #[i] pbody
    assertInstancesCommute
    return .nonnegative q(integral_nonneg $pr $h)
  | _ => throwError "not MeasureTheory.integral"

end Mathlib.Meta.Positivity
