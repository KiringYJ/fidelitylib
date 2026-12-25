/-
Copyright (c) 2019 Zhouhang Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhouhang Zhou, Yury Kudryashov, Sébastien Gouëzel, Rémy Degenne
-/
module

public import Mathlib.MeasureTheory.Integral.FiniteEventL1
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.SetToL1.L1

/-!
# Bochner integral

The Bochner integral extends the definition of the Lebesgue integral to functions that map from a
measure space into a Banach space (complete normed vector space). It is constructed here
for L1 functions by extending the integral on simple functions. See the file
`Mathlib/MeasureTheory/Integral/Bochner/Basic.lean` for the integral of functions
and corresponding API.

## Main definitions

An integrable simple function has a finite event for each nonzero fiber. Its integral sums
the real masses of these events times the corresponding values. The zero fiber can have
infinite mass and is excluded before evaluating any real mass.

1. Define `Measure.FiniteEvent.weightedSMul` as the linear action of the mass of a finite event.
2. Use `Measure.FiniteEvent.applySimple` to integrate simple functions with an explicit
   integrability proof. This only requires a real normed space.

3. Transfer this definition to define the integral on `L1.simpleFunc α E` (notation :
  `α →₁ₛ[μ] E`), see `L1.simpleFunc.integral`. Show that this integral is a continuous linear
  map from `α →₁ₛ[μ] E` to `E`.

4. Define the Bochner integral on L1 functions by extending the integral on integrable simple
  functions `α →₁ₛ[μ] E` using `ContinuousLinearMap.extend` and the fact that the embedding of
  `α →₁ₛ[μ] E` into `α →₁[μ] E` is dense.

## Notation

* `α →ₛ E` : simple functions (defined in `Mathlib/MeasureTheory/Function/SimpleFunc.lean`)
* `α →₁[μ] E` : functions in L1 space, i.e., equivalence classes of integrable functions (defined in
                `Mathlib/MeasureTheory/Function/LpSpace/Basic.lean`)
* `α →₁ₛ[μ] E` : simple functions in L1 space, i.e., equivalence classes of integrable simple
                 functions (defined in `Mathlib/MeasureTheory/Function/SimpleFuncDenseLp.lean`)

Note: `ₛ` is typed using `\_s`. Sometimes it shows as a box if the font is missing.

## Tags

Bochner integral, simple function, function space, Lebesgue dominated convergence theorem

-/

@[expose] public section


assert_not_exists Differentiable

noncomputable section

open Filter ENNReal Set
open scoped NNReal ENNReal MeasureTheory

namespace MeasureTheory

variable {α E F 𝕜 : Type*}

namespace Measure.FiniteEvent

variable {m : SigmaAlgebra α} {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (E) in
/-- The integral of a vector over an event of finite measure, linear in the vector. -/
def weightedSMul (A : μ.FiniteEvent) : E →L[ℝ] E :=
  μ.real A • ContinuousLinearMap.id ℝ E

@[simp]
theorem weightedSMul_apply (A : μ.FiniteEvent) (x : E) :
    weightedSMul E A x = μ.real A • x :=
  rfl

variable (E) in
theorem dominated_weightedSMul (μ : Measure α) : Dominated (μ := μ) (weightedSMul E) 1 := by
  constructor
  · intro A B hd
    rw [weightedSMul, coe_union, measureReal_union hd B.measurableSet A.measure_ne_top
      B.measure_ne_top, add_smul]
    rfl
  · intro A
    rw [one_mul, weightedSMul, norm_smul, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le measureReal_nonneg).trans
      (mul_one _).le

end Measure.FiniteEvent

section WeightedSMul

open ContinuousLinearMap

variable [NormedAddCommGroup F] [NormedSpace ℝ F] {m : SigmaAlgebra α} {μ : Measure α}

/-- Given a set `s`, return the continuous linear map `fun x => μ.real s • x`. The extension
of that set function through `setToL1` gives the Bochner integral of L1 functions. -/
def weightedSMul {_ : SigmaAlgebra α} (μ : Measure α) (s : Set α) : F →L[ℝ] F :=
  μ.real s • ContinuousLinearMap.id ℝ F

theorem weightedSMul_apply {m : SigmaAlgebra α} (μ : Measure α) (s : Set α) (x : F) :
    weightedSMul μ s x = μ.real s • x := by simp [weightedSMul]

@[simp]
theorem weightedSMul_zero_measure {m : SigmaAlgebra α} :
    weightedSMul (0 : Measure α) = (0 : Set α → F →L[ℝ] F) := by ext1; simp [weightedSMul]

@[simp]
theorem weightedSMul_empty {m : SigmaAlgebra α} (μ : Measure α) :
    weightedSMul μ ∅ = (0 : F →L[ℝ] F) := by ext1 x; rw [weightedSMul_apply]; simp

theorem weightedSMul_add_measure {m : SigmaAlgebra α} (μ ν : Measure α) {s : Set α}
    (hμs : μ s ≠ ∞) (hνs : ν s ≠ ∞) :
    (weightedSMul (μ + ν) s : F →L[ℝ] F) = weightedSMul μ s + weightedSMul ν s := by
  ext1 x
  push_cast
  simp_rw [Pi.add_apply, weightedSMul_apply]
  rw [measureReal_add_apply, add_smul]

theorem weightedSMul_smul_measure {m : SigmaAlgebra α} (μ : Measure α) (c : ℝ≥0∞) {s : Set α} :
    (weightedSMul (c • μ) s : F →L[ℝ] F) = c.toReal • weightedSMul μ s := by
  ext1 x
  simp [weightedSMul_apply, smul_smul]

theorem weightedSMul_congr (s t : Set α) (hst : μ s = μ t) :
    (weightedSMul μ s : F →L[ℝ] F) = weightedSMul μ t := by
  ext1 x; simp_rw [weightedSMul_apply, measureReal_def]; congr 2

theorem weightedSMul_null {s : Set α} (h_zero : μ s = 0) : (weightedSMul μ s : F →L[ℝ] F) = 0 := by
  ext1 x; rw [weightedSMul_apply, measureReal_def, h_zero]; simp

theorem weightedSMul_union' (s t : Set α) (ht : MeasurableSet t) (hs_finite : μ s ≠ ∞)
    (ht_finite : μ t ≠ ∞) (hdisj : Disjoint s t) :
    (weightedSMul μ (s ∪ t) : F →L[ℝ] F) = weightedSMul μ s + weightedSMul μ t := by
  ext1 x
  simp_rw [add_apply, weightedSMul_apply, measureReal_union hdisj ht, add_smul]

@[nolint unusedArguments]
theorem weightedSMul_union (s t : Set α) (_hs : MeasurableSet s) (ht : MeasurableSet t)
    (hs_finite : μ s ≠ ∞) (ht_finite : μ t ≠ ∞) (hdisj : Disjoint s t) :
    (weightedSMul μ (s ∪ t) : F →L[ℝ] F) = weightedSMul μ s + weightedSMul μ t :=
  weightedSMul_union' s t ht hs_finite ht_finite hdisj

theorem weightedSMul_smul [SMul 𝕜 F] [SMulCommClass ℝ 𝕜 F] (c : 𝕜)
    (s : Set α) (x : F) : weightedSMul μ s (c • x) = c • weightedSMul μ s x := by
  simp_rw [weightedSMul_apply, smul_comm]

theorem norm_weightedSMul_le (s : Set α) : ‖(weightedSMul μ s : F →L[ℝ] F)‖ ≤ μ.real s :=
  calc
    ‖(weightedSMul μ s : F →L[ℝ] F)‖ = ‖μ.real s‖ * ‖ContinuousLinearMap.id ℝ F‖ :=
      norm_smul (μ.real s) (ContinuousLinearMap.id ℝ F)
    _ ≤ ‖μ.real s‖ :=
      ((mul_le_mul_of_nonneg_left norm_id_le (norm_nonneg _)).trans (mul_one _).le)
    _ = abs μ.real s := Real.norm_eq_abs _
    _ = μ.real s := abs_eq_self.mpr ENNReal.toReal_nonneg

theorem dominatedFinMeasAdditive_weightedSMul {_ : SigmaAlgebra α} (μ : Measure α) :
    DominatedFinMeasAdditive μ (weightedSMul μ : Set α → F →L[ℝ] F) 1 :=
  ⟨weightedSMul_union, fun s _ _ => (norm_weightedSMul_le s).trans (one_mul _).symm.le⟩

theorem weightedSMul_nonneg [PartialOrder F] [IsOrderedModule ℝ F]
    (s : Set α) (x : F) (hx : 0 ≤ x) : 0 ≤ weightedSMul μ s x := by
  simp only [weightedSMul, _root_.id, coe_id', smul_apply]
  exact smul_nonneg toReal_nonneg hx

end WeightedSMul

local infixr:25 " →ₛ " => SimpleFunc

namespace SimpleFunc

section PosPart

variable [LinearOrder E] [Zero E] [SigmaAlgebra α]

/-- Positive part of a simple function. -/
def posPart (f : α →ₛ E) : α →ₛ E :=
  f.map fun b => max b 0

/-- Negative part of a simple function. -/
def negPart [Neg E] (f : α →ₛ E) : α →ₛ E :=
  posPart (-f)

theorem posPart_map_norm (f : α →ₛ ℝ) : (posPart f).map norm = posPart f := by
  ext; rw [map_apply, Real.norm_eq_abs, abs_of_nonneg]; exact le_max_right _ _

theorem negPart_map_norm (f : α →ₛ ℝ) : (negPart f).map norm = negPart f := by
  rw [negPart]; exact posPart_map_norm _

theorem posPart_sub_negPart (f : α →ₛ ℝ) : f.posPart - f.negPart = f := by
  simp only [posPart, negPart]
  ext a
  rw [coe_sub]
  exact max_zero_sub_eq_self (f a)

end PosPart

section Integral

/-!
### The Bochner integral of simple functions

Define the Bochner integral of simple functions of the type `α →ₛ β` where `β` is a normed group,
and prove basic properties of this integral.
-/


open Finset

variable [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m : SigmaAlgebra α} {μ : Measure α}

/-- The integral of an integrable simple function is its finite sum over the nonzero
fibers. Its value belongs to the given real normed space, even if it is incomplete. -/
def integral {_ : SigmaAlgebra α} (μ : Measure α) (f : α →ₛ F) (hf : Integrable f μ) : F :=
  Measure.FiniteEvent.applySimple (Measure.FiniteEvent.weightedSMul F) f hf

theorem integral_def (μ : Measure α) (f : α →ₛ F) (hf : Integrable f μ) :
    f.integral μ hf =
      Measure.FiniteEvent.applySimple (Measure.FiniteEvent.weightedSMul F) f hf := rfl

theorem integral_eq (μ : Measure α) (f : α →ₛ F) (hf : Integrable f μ) :
    f.integral μ hf =
      ∑ x ∈ f.nonzeroRange, μ.real (f.finiteFiber hf x.val x.property) • x.val := rfl

theorem integral_eq_sum_filter [DecidablePred fun x : F => x ≠ 0]
    (f : α →ₛ F) (μ : Measure α) (hf : Integrable f μ) :
    f.integral μ hf = ∑ x ∈ f.range with x ≠ 0, μ.real (f ⁻¹' {x}) • x := by
  rw [integral_eq, nonzeroRange]
  simp only [coe_finiteFiber]
  convert! Finset.sum_subtype_eq_sum_filter (s := f.range)
    (p := fun x : F ↦ x ≠ 0) (fun x ↦ μ.real (f ⁻¹' {x}) • x) using 1
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  exact congrArg (fun h : DecidablePred (fun x : F ↦ x ≠ 0) ↦
    @Finset.subtype F (· ≠ 0) h f.range) (Subsingleton.elim _ _)

/-- The integral can be computed over any finite set containing the nonzero values of `f`. -/
theorem integral_eq_sum_of_subset [DecidablePred fun x : F => x ≠ 0] {f : α →ₛ F} {s : Finset F}
    (hs : {x ∈ f.range | x ≠ 0} ⊆ s) (hf : Integrable f μ) :
    f.integral μ hf = ∑ x ∈ s with x ≠ 0, μ.real (f ⁻¹' {x}) • x := by
  rw [integral_eq_sum_filter]
  refine Finset.sum_subset (fun x hx ↦ mem_filter.mpr ⟨hs hx, (mem_filter.mp hx).2⟩) ?_
  intro x hx h
  have h' : x ∉ f.range := fun hmem ↦ h (mem_filter.mpr ⟨hmem, (mem_filter.mp hx).2⟩)
  rw [SimpleFunc.mem_range] at h'
  rw [preimage_eq_empty] <;> simp [Set.disjoint_singleton_left, h']

@[simp]
theorem integral_const (μ : Measure α) [IsFiniteMeasure μ] (y : F) :
    (const α y).integral μ (integrable_const y) = μ.real univ • y := by
  classical
  refine (integral_eq_sum_of_subset (f := const α y)
    ((filter_subset _ _).trans (range_const_subset _ _)) (integrable_const y)).trans ?_
  rw [Finset.sum_filter, Finset.sum_singleton]
  by_cases h : y = 0 <;> simp [Set.preimage, h]

set_option backward.defeqAttrib.useBackward true in
@[simp]
theorem integral_piecewise_zero (f : α →ₛ F) (μ : Measure α) {s : Set α}
    (hs : MeasurableSet s) (hf : Integrable f (μ.restrict s)) :
    (piecewise s hs f 0).integral μ ((integrable_indicator_iff hs).mpr hf) =
      f.integral (μ.restrict s) hf := by
  classical
  refine (integral_eq_sum_of_subset (s := f.range) ?_ _).trans
    ((sum_congr rfl fun y hy ↦ ?_).trans (integral_eq_sum_filter _ _ hf).symm)
  · intro y hy
    simp only [mem_filter, mem_range, coe_piecewise, coe_zero, piecewise_eq_indicator,
      mem_range_indicator] at *
    rcases hy with ⟨⟨rfl, -⟩ | ⟨x, -, rfl⟩, h₀⟩
    exacts [(h₀ rfl).elim, Set.mem_range_self _]
  · dsimp
    rw [Set.piecewise_eq_indicator, indicator_preimage_of_notMem,
      measureReal_restrict_apply (f.measurableSet_preimage _)]
    exact fun h₀ => (mem_filter.1 hy).2 (Eq.symm h₀)

/-- Evaluate the integral of a zero-preserving image on the original nonzero fibers. -/
theorem map_integral (f : α →ₛ E) (g : E → F) (hf : Integrable f μ) (hg : g 0 = 0) :
    (f.map g).integral μ (integrable_map_of_map_zero hf hg) =
      ∑ x ∈ f.nonzeroRange, μ.real (f.finiteFiber hf x.val x.property) • g x.val :=
  (Measure.FiniteEvent.dominated_weightedSMul F μ).additive.applySimple_map hf hg

/-- The finite sum for an integrable simple function agrees with the lower integral
of a finite-valued, zero-preserving image. -/
theorem integral_eq_lintegral' {f : α →ₛ E} {g : E → ℝ≥0∞} (hf : Integrable f μ) (hg0 : g 0 = 0)
    (ht : ∀ b, g b ≠ ∞) :
    (f.map (ENNReal.toReal ∘ g)).integral μ
        (integrable_map_of_map_zero hf (by simp [hg0])) =
      ENNReal.toReal (∫⁻ a, g (f a) ∂μ) := by
  classical
  simp only [← map_apply g f, lintegral_eq_lintegral]
  have hsum : ∑ x ∈ f.nonzeroRange, g x.val * μ (f ⁻¹' {x.val}) =
      ∑ x ∈ f.range, g x * μ (f ⁻¹' {x}) := by
    rw [nonzeroRange, Finset.sum_subtype_eq_sum_filter (fun x : E ↦ g x * μ (f ⁻¹' {x}))]
    exact Finset.sum_filter_of_ne fun x _ ↦ mt fun hx ↦ by simp [hx, hg0]
  rw [map_integral f _ hf (by simp [hg0]), map_lintegral, ← hsum, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_eq_mul, toReal_mul, mul_comm, Function.comp_apply, measureReal_def, coe_finiteFiber]
  · exact fun b _ ↦ mul_ne_top (ht b.val) (f.finiteFiber hf b.val b.property).measure_ne_top

theorem integral_map_norm (f : α →ₛ E) (hf : Integrable f μ) :
    (f.map norm).integral μ hf.norm = ‖hf.toL1 f‖ := by
  rw [map_integral f norm hf norm_zero, norm_toL1_eq_sum_finiteFiber]
  simp only [smul_eq_mul]

variable [NormedSpace ℝ E]

theorem integral_congr {f g : α →ₛ E} (hf : Integrable f μ) (h : f =ᵐ[μ] g) :
    f.integral μ hf = g.integral μ (hf.congr h) :=
  (Measure.FiniteEvent.dominated_weightedSMul E μ).applySimple_congr hf h

/-- The real integral of an a.e. nonnegative integrable simple function agrees with the
lower integral of its image in the extended nonnegative reals. -/
theorem integral_eq_lintegral {f : α →ₛ ℝ} (hf : Integrable f μ) (h_pos : 0 ≤ᵐ[μ] f) :
    f.integral μ hf = ENNReal.toReal (∫⁻ a, ENNReal.ofReal (f a) ∂μ) := by
  have h : f =ᵐ[μ] f.map (ENNReal.toReal ∘ ENNReal.ofReal) :=
    h_pos.mono fun a ha => (ENNReal.toReal_ofReal ha).symm
  exact (integral_congr hf h).trans
    (integral_eq_lintegral' hf ENNReal.ofReal_zero fun _ ↦ ENNReal.ofReal_ne_top)

theorem integral_add {f g : α →ₛ E} (hf : Integrable f μ) (hg : Integrable g μ) :
    integral μ (f + g) (hf.add hg) = integral μ f hf + integral μ g hg :=
  (Measure.FiniteEvent.dominated_weightedSMul E μ).additive.applySimple_add hf hg

theorem integral_neg {f : α →ₛ E} (hf : Integrable f μ) :
    integral μ (-f) hf.neg = -integral μ f hf := by
  refine (map_integral f Neg.neg hf neg_zero).trans ?_
  simp only [integral_eq, Finset.sum_neg_distrib, smul_neg]

theorem integral_sub {f g : α →ₛ E} (hf : Integrable f μ) (hg : Integrable g μ) :
    integral μ (f - g) (hf.sub hg) = integral μ f hf - integral μ g hg := by
  have h := (integral_add (g := -g) hf hg.neg).trans
    (congrArg (fun v ↦ integral μ f hf + v) (integral_neg hg))
  simpa only [sub_eq_add_neg] using h

theorem integral_smul [DistribSMul 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    (c : 𝕜) {f : α →ₛ E} (hf : Integrable f μ) :
    integral μ (c • f) (integrable_map_of_map_zero (g := (c • ·)) hf (smul_zero c)) =
      c • integral μ f hf :=
  (Measure.FiniteEvent.dominated_weightedSMul E μ).additive.applySimple_smul_of_comm
    (fun k A x ↦ smul_comm (μ.real A) k x) hf c _

theorem norm_applySimple_le_integral_norm {T : μ.FiniteEvent → E →L[ℝ] F} {C : ℝ}
    (hT : Measure.FiniteEvent.Dominated T C) {f : α →ₛ E} (hf : Integrable f μ) :
    ‖Measure.FiniteEvent.applySimple T f hf‖ ≤ C * (f.map norm).integral μ hf.norm := by
  rw [integral_map_norm]
  exact hT.norm_applySimple_le hf

theorem norm_integral_le_integral_norm (f : α →ₛ E) (hf : Integrable f μ) :
    ‖f.integral μ hf‖ ≤ (f.map norm).integral μ hf.norm :=
  (norm_applySimple_le_integral_norm (Measure.FiniteEvent.dominated_weightedSMul E μ)
    hf).trans (one_mul _).le

theorem integral_add_measure {ν} (f : α →ₛ E) (hf : Integrable f (μ + ν)) :
    f.integral (μ + ν) hf =
      f.integral μ hf.left_of_add_measure + f.integral ν hf.right_of_add_measure := by
  simp only [integral_eq, coe_finiteFiber, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [measureReal_add_apply (f.measure_preimage_lt_top_of_integrable
    hf.left_of_add_measure x.property).ne
    (f.measure_preimage_lt_top_of_integrable hf.right_of_add_measure x.property).ne, add_smul]

section Order

variable [PartialOrder F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F]

lemma integral_nonneg {f : α →ₛ F} (hf : 0 ≤ᵐ[μ] f) (hfi : Integrable f μ) :
    0 ≤ f.integral μ hfi := by
  rw [integral_eq]
  refine Finset.sum_nonneg fun y _ ↦ ?_
  by_cases hy : 0 ≤ y.val
  · exact smul_nonneg measureReal_nonneg hy
  · have hzero : μ (f ⁻¹' {y.val}) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hf)
      change f x = y.val at hx
      exact fun h ↦ hy (hx ▸ h)
    simp [measureReal_def, hzero]

lemma integral_mono {f g : α →ₛ F} (h : f ≤ᵐ[μ] g) (hf : Integrable f μ) (hg : Integrable g μ) :
    f.integral μ hf ≤ g.integral μ hg := by
  rw [← sub_nonneg, ← integral_sub hg hf]
  rw [← sub_nonneg_ae] at h
  exact integral_nonneg h _

lemma integral_mono_measure {ν} {f : α →ₛ F} (hf : 0 ≤ᵐ[ν] f) (hμν : μ ≤ ν)
    (hfν : Integrable f ν) :
    f.integral μ (hfν.mono_measure hμν) ≤ f.integral ν hfν := by
  simp only [integral_eq, coe_finiteFiber]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx : 0 ≤ x.val
  · exact smul_le_smul_of_nonneg_right
      (ENNReal.toReal_mono (f.finiteFiber hfν x.val x.property).measure_ne_top (hμν _)) hx
  · have hzero : ν (f ⁻¹' {x.val}) = 0 := by
      refine measure_mono_null (fun a ha ↦ ?_) (ae_iff.mp hf)
      exact fun h ↦ hx ((show f a = x.val from ha) ▸ h)
    have hzero' : μ (f ⁻¹' {x.val}) = 0 := (hμν _).trans_eq hzero |>.antisymm bot_le
    simp [measureReal_def, hzero, hzero']

end Order

end Integral

end SimpleFunc

namespace L1

open AEEqFun Lp.simpleFunc Lp

variable [NormedAddCommGroup E] {m : SigmaAlgebra α} {μ : Measure α}

namespace SimpleFunc

theorem norm_eq_integral (f : α →₁ₛ[μ] E) :
    ‖f‖ = ((toSimpleFunc f).map norm).integral μ (SimpleFunc.integrable f).norm := by
  rw [MeasureTheory.SimpleFunc.integral_map_norm _ (SimpleFunc.integrable f)]
  have h : (SimpleFunc.integrable f).toL1 (toSimpleFunc f) = (f : α →₁[μ] E) :=
    Lp.ext ((SimpleFunc.integrable f).coeFn_toL1.trans (toSimpleFunc_eq_toFun f))
  rw [h]
  rfl

section PosPart

/-- Positive part of a simple function in L1 space. -/
nonrec def posPart (f : α →₁ₛ[μ] ℝ) : α →₁ₛ[μ] ℝ :=
  ⟨Lp.posPart (f : α →₁[μ] ℝ), by
    rcases f with ⟨f, s, hsf⟩
    use s.posPart
    simp only [SimpleFunc.posPart, SimpleFunc.coe_map, Function.comp_def, coe_posPart, ← hsf,
      posPart_mk] ⟩

/-- Negative part of a simple function in L1 space. -/
def negPart (f : α →₁ₛ[μ] ℝ) : α →₁ₛ[μ] ℝ :=
  posPart (-f)

@[norm_cast]
theorem coe_posPart (f : α →₁ₛ[μ] ℝ) : (posPart f : α →₁[μ] ℝ) = Lp.posPart (f : α →₁[μ] ℝ) := rfl

@[norm_cast]
theorem coe_negPart (f : α →₁ₛ[μ] ℝ) : (negPart f : α →₁[μ] ℝ) = Lp.negPart (f : α →₁[μ] ℝ) := rfl

end PosPart

section SimpleFuncIntegral

/-!
### The Bochner integral of `L1`

Define the Bochner integral on `α →₁ₛ[μ] E` by extension from the simple functions `α →₁ₛ[μ] E`,
and prove basic properties of this integral. -/

variable [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [NormedSpace ℝ E] [SMulCommClass ℝ 𝕜 E]

attribute [local instance] simpleFunc.isBoundedSMul simpleFunc.module simpleFunc.normedSpace

/-- The Bochner integral over simple functions in L1 space. -/
def integral (f : α →₁ₛ[μ] E) : E :=
  (toSimpleFunc f).integral μ (SimpleFunc.integrable f)

theorem integral_eq_integral (f : α →₁ₛ[μ] E) :
    integral f = (toSimpleFunc f).integral μ (SimpleFunc.integrable f) := rfl

nonrec theorem integral_eq_lintegral {f : α →₁ₛ[μ] ℝ} (h_pos : 0 ≤ᵐ[μ] toSimpleFunc f) :
    integral f = ENNReal.toReal (∫⁻ a, ENNReal.ofReal ((toSimpleFunc f) a) ∂μ) := by
  rw [integral, SimpleFunc.integral_eq_lintegral (SimpleFunc.integrable f) h_pos]

theorem integral_eq_setToL1S (f : α →₁ₛ[μ] E) : integral f = setToL1S (weightedSMul μ) f := by
  classical
  rw [integral_eq_integral, MeasureTheory.SimpleFunc.integral_eq_sum_filter,
    setToL1S_eq_setToSimpleFunc, MeasureTheory.SimpleFunc.setToSimpleFunc_eq_sum_filter]
  simp only [weightedSMul_apply]

nonrec theorem integral_congr {f g : α →₁ₛ[μ] E} (h : toSimpleFunc f =ᵐ[μ] toSimpleFunc g) :
    integral f = integral g :=
  SimpleFunc.integral_congr (SimpleFunc.integrable f) h

theorem integral_add (f g : α →₁ₛ[μ] E) : integral (f + g) = integral f + integral g :=
  map_add (Measure.FiniteEvent.dominated_weightedSMul E μ).toL1Simple f g

theorem integral_smul (c : 𝕜) (f : α →₁ₛ[μ] E) : integral (c • f) = c • integral f := by
  refine (MeasureTheory.SimpleFunc.integral_congr (g := c • toSimpleFunc f)
    (SimpleFunc.integrable (c • f)) (smul_toSimpleFunc c f)).trans ?_
  exact MeasureTheory.SimpleFunc.integral_smul c (SimpleFunc.integrable f)

theorem norm_integral_le_norm (f : α →₁ₛ[μ] E) : ‖integral f‖ ≤ ‖f‖ := by
  rw [integral, norm_eq_integral]
  exact (toSimpleFunc f).norm_integral_le_integral_norm (SimpleFunc.integrable f)

variable (α E μ 𝕜)

/-- The Bochner integral over simple functions in L1 space as a continuous linear map. -/
def integralCLM' : (α →₁ₛ[μ] E) →L[𝕜] E :=
  LinearMap.mkContinuous ⟨⟨integral, integral_add⟩, integral_smul⟩ 1 fun f =>
    le_trans (norm_integral_le_norm _) <| by rw [one_mul]

/-- The Bochner integral over simple functions in L1 space as a continuous linear map over ℝ. -/
def integralCLM : (α →₁ₛ[μ] E) →L[ℝ] E :=
  integralCLM' α E ℝ μ

variable {α E μ 𝕜}

local notation "Integral" => integralCLM α E μ

open ContinuousLinearMap

theorem norm_Integral_le_one : ‖Integral‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one fun f ↦ by
    simpa [one_mul] using norm_integral_le_norm f

section PosPart

theorem posPart_toSimpleFunc (f : α →₁ₛ[μ] ℝ) :
    toSimpleFunc (posPart f) =ᵐ[μ] (toSimpleFunc f).posPart := by
  have eq : ∀ a, (toSimpleFunc f).posPart a = max ((toSimpleFunc f) a) 0 := fun a => rfl
  have ae_eq : ∀ᵐ a ∂μ, toSimpleFunc (posPart f) a = max ((toSimpleFunc f) a) 0 := by
    filter_upwards [toSimpleFunc_eq_toFun (posPart f), Lp.coeFn_posPart (f : α →₁[μ] ℝ),
      toSimpleFunc_eq_toFun f] with _ _ h₂ h₃
    convert! h₂ using 1
    rw [h₃]
  refine ae_eq.mono fun a h => ?_
  rw [h, eq]

theorem negPart_toSimpleFunc (f : α →₁ₛ[μ] ℝ) :
    toSimpleFunc (negPart f) =ᵐ[μ] (toSimpleFunc f).negPart := by
  rw [SimpleFunc.negPart, MeasureTheory.SimpleFunc.negPart]
  filter_upwards [posPart_toSimpleFunc (-f), neg_toSimpleFunc f]
  intro a h₁ h₂
  rw [h₁]
  change max _ _ = max _ _
  rw [h₂]
  simp

theorem integral_eq_norm_posPart_sub (f : α →₁ₛ[μ] ℝ) : integral f = ‖posPart f‖ - ‖negPart f‖ := by
  -- Convert things in `L¹` to their `SimpleFunc` counterpart
  have ae_eq₁ : (toSimpleFunc f).posPart =ᵐ[μ] (toSimpleFunc (posPart f)).map norm := by
    filter_upwards [posPart_toSimpleFunc f] with _ h
    rw [SimpleFunc.map_apply, h]
    conv_lhs => rw [← SimpleFunc.posPart_map_norm, SimpleFunc.map_apply]
  -- Convert things in `L¹` to their `SimpleFunc` counterpart
  have ae_eq₂ : (toSimpleFunc f).negPart =ᵐ[μ] (toSimpleFunc (negPart f)).map norm := by
    filter_upwards [negPart_toSimpleFunc f] with _ h
    rw [SimpleFunc.map_apply, h]
    conv_lhs => rw [← SimpleFunc.negPart_map_norm, SimpleFunc.map_apply]
  rw [integral, norm_eq_integral, norm_eq_integral]
  refine Eq.trans ?_ (MeasureTheory.SimpleFunc.integral_sub
    (f := (toSimpleFunc (posPart f)).map norm) (g := (toSimpleFunc (negPart f)).map norm)
    (SimpleFunc.integrable (posPart f)).norm (SimpleFunc.integrable (negPart f)).norm)
  apply MeasureTheory.SimpleFunc.integral_congr (SimpleFunc.integrable f)
  filter_upwards [ae_eq₁, ae_eq₂] with _ h₁ h₂
  rw [SimpleFunc.sub_apply, ← h₁, ← h₂]
  exact DFunLike.congr_fun (toSimpleFunc f).posPart_sub_negPart.symm _

end PosPart

end SimpleFuncIntegral

end SimpleFunc

open L1.SimpleFunc

local notation "Integral" => @integralCLM α E _ _ _ _ _ μ _

variable [NormedSpace ℝ E] [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] [SMulCommClass ℝ 𝕜 E]
  [CompleteSpace E]

section IntegrationInL1

attribute [local instance] simpleFunc.isBoundedSMul simpleFunc.module

open ContinuousLinearMap

variable (𝕜) in
/-- The Bochner integral in L1 space as a continuous linear map. -/
nonrec def integralCLM' : (α →₁[μ] E) →L[𝕜] E :=
  (integralCLM' α E 𝕜 μ).extend (coeToLp α E 𝕜) (simpleFunc.denseRange one_ne_top)
    simpleFunc.isUniformInducing

/-- The Bochner integral in L1 space as a continuous linear map over ℝ. -/
def integralCLM : (α →₁[μ] E) →L[ℝ] E :=
  integralCLM' ℝ

/-- The Bochner integral in L1 space -/
irreducible_def integral : (α →₁[μ] E) → E :=
  integralCLM

theorem integral_eq (f : α →₁[μ] E) : integral f = integralCLM f := by
  simp only [integral]

@[norm_cast]
theorem SimpleFunc.integral_L1_eq_integral (f : α →₁ₛ[μ] E) :
    L1.integral (f : α →₁[μ] E) = SimpleFunc.integral f := by
  rw [L1.integral_eq]
  exact (Measure.FiniteEvent.dominated_weightedSMul E μ).toL1_simpleFunc f

theorem integral_eq_setToL1 (f : α →₁[μ] E) :
    integral f = setToL1 (dominatedFinMeasAdditive_weightedSMul μ) f := by
  rw [integral_eq]
  symm
  apply setToL1_unique
  intro s
  rw [← L1.integral_eq, SimpleFunc.integral_L1_eq_integral, SimpleFunc.integral_eq_setToL1S]
  rfl

@[norm_cast]
theorem SimpleFunc.integralCLM'_L1_eq_integral (f : α →₁ₛ[μ] E) :
    L1.integralCLM' 𝕜 (f : α →₁[μ] E) = SimpleFunc.integral f := by
  apply ContinuousLinearMap.extend_eq

variable (𝕜) in
theorem integral_eq' (f : α →₁[μ] E) : integral f = integralCLM' 𝕜 f := by
  apply isClosed_property (simpleFunc.denseRange one_ne_top)
    (isClosed_eq _ (integralCLM' 𝕜).continuous) _ f
  · simp_rw [integral_def]
    exact (integralCLM (E := E)).continuous
  intro f
  norm_cast

variable (α E)

@[simp]
theorem integral_zero : integral (0 : α →₁[μ] E) = 0 := by
  simp only [integral]
  exact map_zero integralCLM

variable {α E}

@[integral_simps]
theorem integral_add (f g : α →₁[μ] E) : integral (f + g) = integral f + integral g := by
  simp only [integral]
  exact map_add integralCLM f g

@[integral_simps]
theorem integral_neg (f : α →₁[μ] E) : integral (-f) = -integral f := by
  simp only [integral]
  exact map_neg integralCLM f

@[integral_simps]
theorem integral_sub (f g : α →₁[μ] E) : integral (f - g) = integral f - integral g := by
  simp only [integral]
  exact map_sub integralCLM f g

@[integral_simps]
theorem integral_smul (c : 𝕜) (f : α →₁[μ] E) : integral (c • f) = c • integral f := by
  rw [integral_eq' 𝕜 f, integral_eq' 𝕜 (c • f), map_smul (integralCLM' 𝕜) c f]

theorem norm_Integral_le_one : ‖integralCLM (α := α) (E := E) (μ := μ)‖ ≤ 1 :=
  (Measure.FiniteEvent.dominated_weightedSMul E μ).norm_toL1_le zero_le_one

theorem nnnorm_Integral_le_one : ‖integralCLM (α := α) (E := E) (μ := μ)‖₊ ≤ 1 :=
  norm_Integral_le_one

theorem norm_integral_le (f : α →₁[μ] E) : ‖integral f‖ ≤ ‖f‖ :=
  calc
    ‖integral f‖ = ‖integralCLM f‖ := by simp only [integral]
    _ ≤ ‖integralCLM (α := α) (μ := μ)‖ * ‖f‖ := le_opNorm _ _
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right norm_Integral_le_one <| norm_nonneg _
    _ = ‖f‖ := one_mul _

theorem nnnorm_integral_le (f : α →₁[μ] E) : ‖integral f‖₊ ≤ ‖f‖₊ :=
  norm_integral_le f

@[continuity]
theorem continuous_integral : Continuous fun f : α →₁[μ] E => integral f := by
  simp only [integral]
  exact L1.integralCLM.continuous

section PosPart

theorem integral_eq_norm_posPart_sub (f : α →₁[μ] ℝ) :
    integral f = ‖Lp.posPart f‖ - ‖Lp.negPart f‖ := by
  -- Use `isClosed_property` and `isClosed_eq`
  refine @isClosed_property _ _ _ ((↑) : (α →₁ₛ[μ] ℝ) → α →₁[μ] ℝ)
      (fun f : α →₁[μ] ℝ => integral f = ‖Lp.posPart f‖ - ‖Lp.negPart f‖)
      (simpleFunc.denseRange one_ne_top) (isClosed_eq ?_ ?_) ?_ f
  · simp only [integral]
    exact cont _
  · refine Continuous.sub (continuous_norm.comp Lp.continuous_posPart)
      (continuous_norm.comp Lp.continuous_negPart)
  -- Show that the property holds for all simple functions in the `L¹` space.
  · intro s
    norm_cast
    exact SimpleFunc.integral_eq_norm_posPart_sub _

end PosPart

end IntegrationInL1

end L1

end MeasureTheory
