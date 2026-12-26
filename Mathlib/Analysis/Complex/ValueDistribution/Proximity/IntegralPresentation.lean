/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Stefan Kebekus
-/

module

public import Mathlib.Analysis.Complex.ValueDistribution.Proximity.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integral Presentation of the Proximity Function

If `f : ℂ → ℂ` is meromorphic, this file establishes a presentation of the proximity function
`proximity f ⊤` as iterated circle averages. This statement can be used to compare the proximity-
and logarithmic counting functions, and is one of the key ingredients in the proof of Cartan's
classic formula for the characteristic function.

See Section VI.2 of [Lang, *Introduction to Complex Hyperbolic Spaces*][MR886677] for a detailed
discussion.
-/

public section

open Filter MeasureTheory Real Set

namespace ValueDistribution

variable {f : ℂ → ℂ} {R : ℝ}

namespace Cartan

/-!
### Integrability of the Cartan Kernel

The proof of the integral presentation of the proximity function relies on an extended computation,
applying Fubini's theorem to the Cartan kernel of integration. This section defines the kernel and
establishes its integrability, as a function of two variables.
-/

/--
Given `f : ℂ → ℂ` and `R : ℝ`, define the Cartan kernel of integration as the function
`α β ↦ log ‖f (circleMap 0 R β) - circleMap 0 1 α‖`.
-/
noncomputable def cartanKernel (f : ℂ → ℂ) (R : ℝ) (α β : ℝ) : ℝ :=
  log ‖f (circleMap 0 R β) - circleMap 0 1 α‖

/--
For every function `f : ℂ → ℂ`, the Cartan kernel of integration `cartanKernel f R α β` is
integrable as a function in `α`.
-/
lemma integrableOn_cartanKernel_left (f : ℂ → ℂ) (R : ℝ) (β : ℝ) :
    IntegrableOn (cartanKernel f R · β) (Ioc 0 (2 * π)) := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le).1
  simpa [cartanKernel, norm_sub_rev, CircleIntegrable] using circleIntegrable_log_norm_sub_const 1

/--
If `f : ℂ → ℂ` is measurable, then the Cartan kernel of integration is measurable as a function in
the two variables `α` and `β`.
-/
@[fun_prop]
theorem measurable_cartanKernel (hf : Measurable f) :
    Measurable (fun p : ℝ × ℝ ↦ cartanKernel f R p.1 p.2) := by
  unfold cartanKernel; fun_prop

lemma hasBochnerIntegral_cartanKernel_left (f : ℂ → ℂ) (R β : ℝ) :
    HasBochnerIntegral (fun α ↦ cartanKernel f R α β) ((2 * π) * log⁺ ‖f (circleMap 0 R β)‖)
      (volume.restrict (Ioc 0 (2 * π))) := by
  let z := f (circleMap 0 R β)
  have hi := (circleIntegrable_log_norm_sub_const (a := z) (c := 0) 1).circleAverageExists
    |>.hasCircleAverage
  rw [circleAverage_log_norm_sub_const_eq_posLog] at hi
  refine ((hasIntervalIntegral_iff_of_le two_pi_pos.le).mp hi).congr (.of_forall fun α ↦ ?_)
  exact congrArg log (norm_sub_rev _ _)

/- Formula for the `L¹` norm of an angular slice of the Cartan kernel. -/
private lemma integral_norm_cartanKernel_eq (f : ℂ → ℂ) (R β : ℝ) :
    integral (volume.restrict (Ioc 0 (2 * π))) (fun α ↦ ‖cartanKernel f R α β‖)
        (integrableOn_cartanKernel_left f R β).norm.bochnerIntegralExists =
      2 * integral (volume.restrict (Ioc 0 (2 * π))) (fun α ↦ (cartanKernel f R α β)⁺)
          (integrableOn_cartanKernel_left f R β).pos_part.bochnerIntegralExists -
        (2 * π) * log⁺ ‖f (circleMap 0 R β)‖ := by
  have he := integral_abs_eq_two_mul_integral_posPart_sub_integral
    (integrableOn_cartanKernel_left f R β)
  rw [(hasBochnerIntegral_cartanKernel_left f R β).integral_eq] at he
  exact he

/-
If `f : ℂ → ℂ` is meromorphic,, then the `L¹` norms of the angular slices of the Cartan kernel form
an integrable family.
-/
lemma integrable_integral_norm_cartanKernel (h : Meromorphic f) :
    Integrable (fun β ↦ integral (volume.restrict (Ioc 0 (2 * π)))
      (fun α ↦ ‖cartanKernel f R α β‖)
      (integrableOn_cartanKernel_left f R β).norm.bochnerIntegralExists)
      (volume.restrict (Ioc 0 (2 * π))) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2 * π))
  have h_meas_K : Measurable (fun a : ℝ × ℝ ↦ (cartanKernel f R a.1 a.2)⁺) := by fun_prop
  have h_int_posLog : Integrable (fun β ↦ log⁺ ‖f (circleMap 0 R β)‖) μ := by
    have : CircleIntegrable (log⁺ ‖f ·‖) 0 R := h.meromorphicOn.circleIntegrable_posLog_norm
    rwa [CircleIntegrable, intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le] at this
  have h_int_Bound : Integrable (fun β ↦ log⁺ ‖f (circleMap 0 R β)‖ + log 2) μ :=
    h_int_posLog.add (integrable_const _)
  have hp (β : ℝ) : Integrable (fun α ↦ (cartanKernel f R α β)⁺) μ :=
    (integrableOn_cartanKernel_left f R β).pos_part
  have h_int_Term1 : Integrable (fun β ↦ integral μ (fun α ↦ (cartanKernel f R α β)⁺)
      (hp β).bochnerIntegralExists) μ := by
    apply Integrable.mono (h_int_Bound.const_mul (2 * π))
      (h_meas_K.stronglyMeasurable.integral_prod_left'
        (fun β ↦ hasBochnerIntegral_integral (hp β).bochnerIntegralExists)).aestronglyMeasurable
    filter_upwards with β
    have h_int_nonneg := integral_nonneg (f := fun α ↦ (cartanKernel f R α β)⁺)
      (fun _ ↦ posPart_nonneg _) (hp β).bochnerIntegralExists
    have h_bound_nonneg : 0 ≤ (2 * π) * (log⁺ ‖f (circleMap 0 R β)‖ + log 2) := by
      positivity [posLog_nonneg (x := ‖f (circleMap 0 R β)‖)]
    rw [norm_of_nonneg h_int_nonneg, norm_of_nonneg h_bound_nonneg]
    have : integral μ (fun α ↦ (cartanKernel f R α β)⁺) (hp β).bochnerIntegralExists ≤
        ∫ _, log⁺ ‖f (circleMap 0 R β)‖ + log 2 ∂μ := by
      refine integral_mono (hp β).bochnerIntegralExists
        (hasBochnerIntegral_const _).bochnerIntegralExists ?_
      intro α
      calc (cartanKernel f R α β)⁺
        _ = log⁺ ‖f (circleMap 0 R β) + (-circleMap 0 1 α)‖ := by
          simp [cartanKernel, posLog_def, posPart, max_comm, sub_eq_add_neg]
        _ ≤ log⁺ ‖f (circleMap 0 R β)‖ + log⁺ ‖-circleMap 0 1 α‖ + log 2 :=
          posLog_norm_add_le (f (circleMap 0 R β)) (-circleMap 0 1 α)
        _ = log⁺ ‖f (circleMap 0 R β)‖ + log 2 := by
          simp [norm_circleMap_zero, add_comm]
    unfold μ at this
    rwa [integral_const, smul_eq_mul, measureReal_restrict_apply_univ,
      volume_real_Ioc_of_le two_pi_pos.le, sub_zero] at this
  exact Integrable.congr ((h_int_Term1.const_mul 2).sub (h_int_posLog.const_mul (2 * π)))
    (Eventually.of_forall fun β ↦ (integral_norm_cartanKernel_eq f R β).symm)

/--
If `f : ℂ → ℂ` is meromorphic, then the Cartan kernel of integration is integrable as a function in
the two variables `α` and `β`.
-/
theorem integrableOn_cartanKernel (h : Meromorphic f) :
    IntegrableOn (fun p ↦ cartanKernel f R p.1 p.2) (uIoc 0 (2 * π) ×ˢ uIoc 0 (2 * π)) := by
  rw [IntegrableOn, Measure.volume_eq_productBySections, ← Measure.productBySections_restrict]
  have := h.measurable
  simpa [uIoc_of_le two_pi_pos.le] using (integrable_prod_iff' (by fun_prop)).2
    ⟨Eventually.of_forall (integrableOn_cartanKernel_left f R),
      ⟨_, Eventually.of_forall fun β ↦ hasBochnerIntegral_integral
        (integrableOn_cartanKernel_left f R β).norm.bochnerIntegralExists,
        integrable_integral_norm_cartanKernel h⟩⟩

private theorem integrable_cartanKernel (h : Meromorphic f) :
    Integrable (fun p : ℝ × ℝ ↦ cartanKernel f R p.1 p.2)
      ((volume.restrict (Ioc 0 (2 * π))).productBySections (volume.restrict (Ioc 0 (2 * π)))) := by
  have hi := integrableOn_cartanKernel (R := R) h
  rwa [uIoc_of_le two_pi_pos.le, IntegrableOn, Measure.volume_eq_productBySections,
    ← Measure.productBySections_restrict] at hi

lemma hasBochnerIntegral_cartanKernel_right (h : Meromorphic f) (R α : ℝ) :
    HasBochnerIntegral (cartanKernel f R α)
      ((2 * π) * circleAverage (log ‖f · - circleMap 0 1 α‖) 0 R
        ((h.fun_sub (.const (circleMap 0 1 α))).meromorphicOn.circleIntegrable_log_norm
        |>.circleAverageExists))
      (volume.restrict (Ioc 0 (2 * π))) :=
  (hasIntervalIntegral_iff_of_le two_pi_pos.le).mp
    ((h.fun_sub (.const (circleMap 0 1 α))).meromorphicOn.circleIntegrable_log_norm
      |>.circleAverageExists.hasCircleAverage)

/--
Corollary of `integrableOn_cartanKernel`: If `f : ℂ → ℂ` is meromorphic, then the function
`β ↦ ∫ α in 0..2 * π, Cartan.cartanKernel f R α β` is integrable.
-/
lemma integrableOn_intervalIntegral_cartanKernel_left (h : Meromorphic f) :
    IntegrableOn (fun β ↦ (2 * π) * log⁺ ‖f (circleMap 0 R β)‖) (Ioc 0 (2 * π)) :=
  (integrable_cartanKernel (R := R) h).integral_prod_right
    (Eventually.of_forall (hasBochnerIntegral_cartanKernel_left f R))

/--
Corollary of `integrableOn_cartanKernel`: If `f : ℂ → ℂ` is meromorphic, then the function
`α ↦ ∫ β in 0..2 * π, Cartan.cartanKernel f R α β` is integrable.
-/
lemma integrableOn_intervalIntegral_cartanKernel_right (h : Meromorphic f) :
    IntegrableOn (fun α ↦ (2 * π) * circleAverage (log ‖f · - circleMap 0 1 α‖) 0 R
      ((h.fun_sub (.const (circleMap 0 1 α))).meromorphicOn.circleIntegrable_log_norm
        |>.circleAverageExists))
      (Ioc 0 (2 * π)) :=
  (integrable_cartanKernel (R := R) h).integral_prod_left
    (Eventually.of_forall (hasBochnerIntegral_cartanKernel_right h R))

end Cartan

/-- The positive-log proximity equals the mean of the circular logarithmic potentials.
Both orders of integration are specified by target-valued section integrals. -/
theorem hasCircleAverage_circleAverage_log_norm_sub (h : Meromorphic f) :
    HasCircleAverage (fun a ↦ circleAverage (log ‖f · - a‖) 0 R
      (h.fun_sub (.const a)).meromorphicOn.circleIntegrable_log_norm.circleAverageExists)
      (proximity f ⊤ h (frequently_coe_ne_top f) R) 0 1 := by
  let μ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  let K (p : ℝ × ℝ) := Cartan.cartanKernel f R p.1 p.2
  let U (α : ℝ) := circleAverage (log ‖f · - circleMap 0 1 α‖) 0 R
    ((h.fun_sub (.const (circleMap 0 1 α))).meromorphicOn.circleIntegrable_log_norm
        |>.circleAverageExists)
  have hu : HasBochnerSectionIntegrals K (fun α ↦ (2 * π) • U α) μ μ :=
    Eventually.of_forall (Cartan.hasBochnerIntegral_cartanKernel_right h R)
  have hv : HasBochnerSectionIntegrals (K ∘ Prod.swap)
      (fun β ↦ (2 * π) • log⁺ ‖f (circleMap 0 R β)‖) μ μ :=
    Eventually.of_forall (Cartan.hasBochnerIntegral_cartanKernel_left f R)
  have htop := (h.meromorphicOn.circleIntegrable_posLog_norm (c := 0) (R := R)).circleAverageExists
    |>.hasCircleAverage
  have ht := (hasIntervalIntegral_iff_of_le two_pi_pos.le).mp htop
  have hi := (hu.swap_iff hv (Cartan.integrable_cartanKernel h)).mpr (ht.smul_of_comm (2 * π))
  rw [HasCircleAverage, hasIntervalIntegral_iff_of_le two_pi_pos.le, proximity_top_apply]
  have hh := hi.smul_of_comm ((2 * π : ℝ)⁻¹)
  rw [inv_smul_smul₀] at hh
  exact hh.congr (.of_forall fun _ ↦ inv_smul_smul₀ _)

/-- The inner circle averages are circle integrable in the remaining variable. -/
theorem circleIntegrable_circleAverage_log_norm_sub (h : Meromorphic f) :
    CircleIntegrable (fun a ↦ circleAverage (log ‖f · - a‖) 0 R
      (h.fun_sub (.const a)).meromorphicOn.circleIntegrable_log_norm.circleAverageExists) 0 1 :=
  (hasCircleAverage_circleAverage_log_norm_sub h).circleIntegrable

/-- Presentation of the proximity function as iterated circle averages. -/
theorem circleAverage_circleAverage_eq_proximity_top (h : Meromorphic f) :
    (fun R ↦ circleAverage (fun a ↦ circleAverage (log ‖f · - a‖) 0 R
      (h.fun_sub (.const a)).meromorphicOn.circleIntegrable_log_norm.circleAverageExists)
      0 1 (circleIntegrable_circleAverage_log_norm_sub h).circleAverageExists) = proximity f ⊤ h :=
  funext fun _ ↦ (hasCircleAverage_circleAverage_log_norm_sub h).circleAverage_eq

end ValueDistribution
