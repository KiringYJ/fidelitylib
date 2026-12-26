/-
Copyright (c) 2022 Floris van Doorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Bochner Integration on Groups

We develop properties of integrals with a group as domain.
This file contains properties about integrability and Bochner integration.
-/

public section

namespace MeasureTheory

open Measure TopologicalSpace

open scoped ENNReal

variable {α G E F : Type*} [SigmaAlgebra G]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
variable {μ : Measure G} {f : G → E} {g : G}

theorem HasBochnerIntegral.of_invariant {A : Type*} {m : SigmaAlgebra A} {ρ : Measure A}
    (u : A → A) (hu : Measurable u) (he : ρ.map u hu.aemeasurable = ρ)
    {f : A → E} {v : E} (hf : HasBochnerIntegral f v ρ) :
    HasBochnerIntegral (fun x ↦ f (u x)) v ρ :=
  hf.comp_measurePreserving ⟨hu, he⟩

theorem Integrable.hasBochnerIntegral_zero_of_neg {A : Type*} {m : SigmaAlgebra A} {ρ : Measure A}
    (u : A → A) (hu : Measurable u) (he : ρ.map u hu.aemeasurable = ρ)
    {f : A → E} (hf : Integrable f ρ) (h : ∀ x, f (u x) = -f x) :
    HasBochnerIntegral f 0 ρ := by
  let j : E →L[ℝ] UniformSpace.Completion E := UniformSpace.Completion.toComplL
  have hi := (j.integrable_comp hf).hasBochnerIntegral
  have hn := (HasBochnerIntegral.of_invariant u hu he hi).congr (g := -(j ∘ f))
    (Filter.Eventually.of_forall fun x ↦ by simp [Function.comp_def, h])
  have hz := hn.unique hi.neg
  have : IsAddTorsionFree (UniformSpace.Completion E) := .of_isTorsionFree ℝ _
  refine ⟨hf, ?_⟩
  rw [L1.completedIntegral_apply, UniformSpace.Completion.coe_zero]
  exact self_eq_neg.mp hz

section MeasurableInv

variable [Group G] [MeasurableInv G]

@[to_additive]
theorem Integrable.comp_inv [IsInvInvariant μ] {f : G → F} (hf : Integrable f μ) :
    Integrable (fun t => f t⁻¹) μ :=
  (hf.mono_measure (map_inv_eq_self μ).le).comp_measurable measurable_inv

@[to_additive]
theorem integral_inv_eq_self (f : G → E) (μ : Measure G) [IsInvInvariant μ]
    (hf : BochnerIntegralExists f μ := by bochner_integral_exists) :
    integral μ (fun x ↦ f x⁻¹)
      (HasBochnerIntegral.of_invariant (fun x ↦ x⁻¹) measurable_inv
        (map_inv_eq_self μ) hf.choose_spec).bochnerIntegralExists =
        integral μ f hf :=
  (HasBochnerIntegral.of_invariant (fun x ↦ x⁻¹) measurable_inv (map_inv_eq_self μ)
    (hasBochnerIntegral_integral hf)).integral_eq

@[to_additive]
theorem IntegrableOn.comp_inv [IsInvInvariant μ] {f : G → F} {s : Set G} (hf : IntegrableOn f s μ) :
    IntegrableOn (fun x => f x⁻¹) s⁻¹ μ := by
  apply (integrable_map_equiv (MeasurableEquiv.inv G) f).mp
  have : s⁻¹ = MeasurableEquiv.inv G ⁻¹' s := by simp
  rw [this, ← MeasurableEquiv.restrict_map]
  simpa using! hf

end MeasurableInv

section MeasurableInvOrder

variable [PartialOrder G] [CommGroup G] [IsOrderedMonoid G] [MeasurableInv G]
variable [IsInvInvariant μ]

@[to_additive]
theorem IntegrableOn.comp_inv_Iic {c : G} {f : G → F} (hf : IntegrableOn f (Set.Ici c⁻¹) μ) :
    IntegrableOn (fun x => f x⁻¹) (Set.Iic c) μ := by
  simpa using hf.comp_inv

@[to_additive]
theorem IntegrableOn.comp_inv_Ici {c : G} {f : G → F} (hf : IntegrableOn f (Set.Iic c⁻¹) μ) :
    IntegrableOn (fun x => f x⁻¹) (Set.Ici c) μ := by
  simpa using hf.comp_inv

@[to_additive]
theorem IntegrableOn.comp_inv_Iio {c : G} {f : G → F} (hf : IntegrableOn f (Set.Ioi c⁻¹) μ) :
    IntegrableOn (fun x => f x⁻¹) (Set.Iio c) μ := by
  simpa using hf.comp_inv

@[to_additive]
theorem IntegrableOn.comp_inv_Ioi {c : G} {f : G → F} (hf : IntegrableOn f (Set.Iio c⁻¹) μ) :
    IntegrableOn (fun x => f x⁻¹) (Set.Ioi c) μ := by
  simpa using hf.comp_inv

end MeasurableInvOrder

section MeasurableMul

variable [Group G] [MeasurableMul G]

/-- Translating a function by left-multiplication does not change its integral with respect to a
left-invariant measure. -/
@[to_additive
      /-- Translating a function by left-addition does not change its integral with respect to a
      left-invariant measure. -/]
theorem integral_mul_left_eq_self [IsMulLeftInvariant μ] (f : G → E) (g : G)
    (hf : BochnerIntegralExists f μ := by bochner_integral_exists) :
    integral μ (fun x ↦ f (g * x))
      (HasBochnerIntegral.of_invariant (fun x ↦ g * x) (measurable_const_mul g)
    (map_mul_left_eq_self μ g (measurable_const_mul g)) hf.choose_spec).bochnerIntegralExists =
        integral μ f hf :=
  (HasBochnerIntegral.of_invariant (fun x ↦ g * x) (measurable_const_mul g)
    (map_mul_left_eq_self μ g (measurable_const_mul g))
    (hasBochnerIntegral_integral hf)).integral_eq

/-- Translating a function by right-multiplication does not change its integral with respect to a
right-invariant measure. -/
@[to_additive
      /-- Translating a function by right-addition does not change its integral with respect to a
      right-invariant measure. -/]
theorem integral_mul_right_eq_self [IsMulRightInvariant μ] (f : G → E) (g : G)
    (hf : BochnerIntegralExists f μ := by bochner_integral_exists) :
    integral μ (fun x ↦ f (x * g))
      (HasBochnerIntegral.of_invariant (fun x ↦ x * g) (measurable_mul_const g)
    (map_mul_right_eq_self μ g (measurable_mul_const g)) hf.choose_spec).bochnerIntegralExists =
        integral μ f hf :=
  (HasBochnerIntegral.of_invariant (fun x ↦ x * g) (measurable_mul_const g)
    (map_mul_right_eq_self μ g (measurable_mul_const g))
    (hasBochnerIntegral_integral hf)).integral_eq

@[to_additive]
theorem integral_div_right_eq_self [IsMulRightInvariant μ] (f : G → E) (g : G)
    (hf : BochnerIntegralExists f μ := by bochner_integral_exists) :
    integral μ (fun x ↦ f (x / g)) (by
      have h := hf.choose_spec
      refine ⟨hf.choose, ?_⟩
      simp_rw [div_eq_mul_inv]
      exact HasBochnerIntegral.of_invariant (fun x ↦ x * g⁻¹) (measurable_mul_const g⁻¹)
        (map_mul_right_eq_self μ g⁻¹ (measurable_mul_const g⁻¹)) h) = integral μ f hf := by
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  have h := hasBochnerIntegral_integral hf
  simp_rw [div_eq_mul_inv]
  exact HasBochnerIntegral.of_invariant (fun x ↦ x * g⁻¹) (measurable_mul_const g⁻¹)
    (map_mul_right_eq_self μ g⁻¹ (measurable_mul_const g⁻¹)) h

/-- If some left-translate of a function negates it, then the integral of the function with respect
to a left-invariant measure is 0. -/
@[to_additive
      /-- If some left-translate of a function negates it, then the integral of the function with
      respect to a left-invariant measure is 0. -/]
theorem integral_eq_zero_of_mul_left_eq_neg [IsMulLeftInvariant μ] (hf' : ∀ x, f (g * x) = -f x)
    (hf : Integrable f μ) :
    integral μ f (Integrable.hasBochnerIntegral_zero_of_neg (fun x ↦ g * x) (measurable_const_mul g)
        (map_mul_left_eq_self μ g (measurable_const_mul g)) hf hf').bochnerIntegralExists =
        0 :=
  (Integrable.hasBochnerIntegral_zero_of_neg (fun x ↦ g * x) (measurable_const_mul g)
        (map_mul_left_eq_self μ g (measurable_const_mul g)) hf hf').integral_eq

/-- If some right-translate of a function negates it, then the integral of the function with respect
to a right-invariant measure is 0. -/
@[to_additive
      /-- If some right-translate of a function negates it, then the integral of the function with
      respect to a right-invariant measure is 0. -/]
theorem integral_eq_zero_of_mul_right_eq_neg [IsMulRightInvariant μ] (hf' : ∀ x, f (x * g) = -f x)
    (hf : Integrable f μ) :
    integral μ f (Integrable.hasBochnerIntegral_zero_of_neg (fun x ↦ x * g) (measurable_mul_const g)
        (map_mul_right_eq_self μ g (measurable_mul_const g)) hf hf').bochnerIntegralExists =
        0 :=
  (Integrable.hasBochnerIntegral_zero_of_neg (fun x ↦ x * g) (measurable_mul_const g)
        (map_mul_right_eq_self μ g (measurable_mul_const g)) hf hf').integral_eq

@[to_additive]
theorem Integrable.comp_mul_left {f : G → F} [IsMulLeftInvariant μ] (hf : Integrable f μ) (g : G) :
    Integrable (fun t => f (g * t)) μ :=
  (hf.mono_measure (map_mul_left_eq_self μ g).le).comp_measurable <| measurable_const_mul g

@[to_additive]
theorem Integrable.comp_mul_right {f : G → F} [IsMulRightInvariant μ] (hf : Integrable f μ)
    (g : G) : Integrable (fun t => f (t * g)) μ :=
  (hf.mono_measure (map_mul_right_eq_self μ g).le).comp_measurable <| measurable_mul_const g

@[to_additive]
theorem Integrable.comp_div_right {f : G → F} [IsMulRightInvariant μ] (hf : Integrable f μ)
    (g : G) : Integrable (fun t => f (t / g)) μ := by
  simp_rw [div_eq_mul_inv]
  exact hf.comp_mul_right g⁻¹

variable [MeasurableInv G]

@[to_additive]
theorem Integrable.comp_div_left {f : G → F} [IsInvInvariant μ] [IsMulLeftInvariant μ]
    (hf : Integrable f μ) (g : G) : Integrable (fun t => f (g / t)) μ :=
  ((measurePreserving_div_left μ g).integrable_comp hf.aestronglyMeasurable).mpr hf

@[to_additive]
theorem integrable_comp_div_left (f : G → F) [IsInvInvariant μ] [IsMulLeftInvariant μ] (g : G) :
    Integrable (fun t => f (g / t)) μ ↔ Integrable f μ := by
  refine ⟨fun h => ?_, fun h => h.comp_div_left g⟩
  convert! h.comp_inv.comp_mul_left g⁻¹
  simp_rw [div_inv_eq_mul, mul_inv_cancel_left]

@[to_additive]
theorem integral_div_left_eq_self (f : G → E) (μ : Measure G) [IsInvInvariant μ]
    [IsMulLeftInvariant μ] (x' : G)
    (hf : BochnerIntegralExists f μ := by bochner_integral_exists) :
    integral μ (fun x ↦ f (x' / x)) (by
      have h := hf.choose_spec
      refine ⟨hf.choose, ?_⟩
      simp_rw [div_eq_mul_inv]
      exact HasBochnerIntegral.of_invariant (fun x ↦ x⁻¹) measurable_inv (map_inv_eq_self μ)
        (HasBochnerIntegral.of_invariant (fun x ↦ x' * x) (measurable_const_mul x')
          (map_mul_left_eq_self μ x' (measurable_const_mul x')) h)) = integral μ f hf := by
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  have h := hasBochnerIntegral_integral hf
  simp_rw [div_eq_mul_inv]
  exact HasBochnerIntegral.of_invariant (fun x ↦ x⁻¹) measurable_inv (map_inv_eq_self μ)
    (HasBochnerIntegral.of_invariant (fun x ↦ x' * x) (measurable_const_mul x')
      (map_mul_left_eq_self μ x' (measurable_const_mul x')) h)

end MeasurableMul

section SMul

variable {G : Type*} [Group G] [SigmaAlgebra α] [MulAction G α] [MeasurableConstSMul G α]

@[to_additive]
theorem integral_smul_eq_self {μ : Measure α} [SMulInvariantMeasure G α μ] (f : α → E) {g : G}
    (hf : BochnerIntegralExists f μ := by bochner_integral_exists) :
    integral μ (fun x ↦ f (g • x))
      (HasBochnerIntegral.of_invariant (fun x ↦ g • x) ((MeasurableEquiv.smul g).measurable)
        (MeasureTheory.map_smul g μ)
         hf.choose_spec).bochnerIntegralExists =
        integral μ f hf :=
  (HasBochnerIntegral.of_invariant (fun x ↦ g • x) ((MeasurableEquiv.smul g).measurable)
        (MeasureTheory.map_smul g μ)
    (hasBochnerIntegral_integral hf)).integral_eq

end SMul

end MeasureTheory
