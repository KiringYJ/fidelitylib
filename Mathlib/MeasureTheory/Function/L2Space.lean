/-
Copyright (c) 2021 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.InnerProductSpace.Completion

/-! # `L^2` space

If `E` is an inner product space over `𝕜` (`ℝ` or `ℂ`), then `Lp E 2 μ`
(defined in `Mathlib/MeasureTheory/Function/LpSpace/Basic.lean`)
is also an inner product space, with inner product defined as `inner f g := ∫ a, ⟪f a, g a⟫ ∂μ`.

### Main results

* `mem_L1_inner` : for `f` and `g` in `Lp E 2 μ`, the pointwise inner product `fun x ↦ ⟪f x, g x⟫`
  belongs to `Lp 𝕜 1 μ`.
* `integrable_inner` : for `f` and `g` in `Lp E 2 μ`, the pointwise inner product
  `fun x ↦ ⟪f x, g x⟫` is integrable.
* `L2.innerProductSpace` : `Lp E 2 μ` is an inner product space.
-/

public section

noncomputable section

open TopologicalSpace MeasureTheory MeasureTheory.Lp Filter

open scoped NNReal ENNReal MeasureTheory InnerProductSpace

namespace MeasureTheory

section

variable {α F : Type*} {m : SigmaAlgebra α} {μ : Measure α} [NormedAddCommGroup F]

theorem MemLp.integrable_sq {f : α → ℝ} (h : MemLp f 2 μ) : Integrable (fun x => f x ^ 2) μ := by
  simpa [← memLp_one_iff_integrable] using h.norm_rpow two_ne_zero ENNReal.ofNat_ne_top

theorem memLp_two_iff_integrable_sq_norm {f : α → F} (hf : AEStronglyMeasurable f μ) :
    MemLp f 2 μ ↔ Integrable (fun x => ‖f x‖ ^ 2) μ := by
  rw [← memLp_one_iff_integrable]
  convert! (memLp_norm_rpow_iff hf two_ne_zero ENNReal.ofNat_ne_top).symm
  · simp
  · exact (ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top).symm

theorem memLp_two_iff_integrable_sq {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    MemLp f 2 μ ↔ Integrable (fun x => f x ^ 2) μ := by
  convert! memLp_two_iff_integrable_sq_norm hf using 3
  simp

end

section InnerProductSpace

variable {α : Type*} {m : SigmaAlgebra α} {p : ℝ≥0∞} {μ : Measure α}
variable {E 𝕜 : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

theorem MemLp.const_inner (c : E) {f : α → E} (hf : MemLp f p μ) : MemLp (fun a => ⟪c, f a⟫) p μ :=
  hf.of_le_mul (AEStronglyMeasurable.inner aestronglyMeasurable_const hf.1)
    (Eventually.of_forall fun _ => norm_inner_le_norm _ _)

theorem MemLp.inner_const {f : α → E} (hf : MemLp f p μ) (c : E) : MemLp (fun a => ⟪f a, c⟫) p μ :=
  hf.of_le_mul (c := ‖c‖) (AEStronglyMeasurable.inner hf.1 aestronglyMeasurable_const)
    (Eventually.of_forall fun x => by rw [mul_comm]; exact norm_inner_le_norm _ _)

variable {f : α → E}

@[fun_prop]
theorem Integrable.const_inner (c : E) (hf : Integrable f μ) :
    Integrable (fun x => ⟪c, f x⟫) μ := by
  rw [← memLp_one_iff_integrable] at hf ⊢; exact hf.const_inner c

@[fun_prop]
theorem Integrable.inner_const (hf : Integrable f μ) (c : E) :
    Integrable (fun x => ⟪f x, c⟫) μ := by
  rw [← memLp_one_iff_integrable] at hf ⊢; exact hf.inner_const c

variable [NormedSpace ℝ E]

theorem HasBochnerIntegral.const_inner {v : E} (hf : HasBochnerIntegral f v μ) (c : E) :
    HasBochnerIntegral (fun x ↦ ⟪c, f x⟫) ⟪c, v⟫ μ :=
  hf.continuousLinearMap ((innerSL 𝕜 c).restrictScalars ℝ)

theorem _root_.integral_inner {f : α → E} (hf : BochnerIntegralExists f μ) (c : E) :
    integral μ (fun x ↦ ⟪c, f x⟫) (hf.integrable.const_inner c).bochnerIntegralExists =
      ⟪c, integral μ f hf⟫ :=
  ((hasBochnerIntegral_integral hf).const_inner c).integral_eq

variable (𝕜)

open UniformSpace in
/-- Vanishing of all scalar inner integrals forces the completed integral to be zero,
so it has a value even in an incomplete target. -/
theorem hasBochnerIntegral_zero_of_forall_integral_inner_eq_zero (hf : Integrable f μ)
    (h : ∀ c : E, HasBochnerIntegral (fun x ↦ ⟪c, f x⟫) 0 μ) : HasBochnerIntegral f 0 μ := by
  let j : E →L[ℝ] Completion E := Completion.toComplL
  let w := L1.completedIntegral (hf.toL1 f)
  have hw : HasBochnerIntegral (j ∘ f) w μ := by
    unfold w
    rw [L1.completedIntegral_apply]
    exact (j.integrable_comp hf).hasBochnerIntegral
  have he (y : Completion E) : ⟪y, w⟫ = 0 := by
    refine Completion.induction_on y ?_ ?_
    · exact isClosed_eq (continuous_id.inner continuous_const) continuous_const
    · intro c
      refine (hw.const_inner (c : Completion E)).unique ?_
      exact (h c).congr (ae_of_all _ fun x ↦ (Completion.inner_coe c (f x)).symm)
  refine ⟨hf, ?_⟩
  rw [Completion.coe_zero]
  exact inner_self_eq_zero.mp (he w)

theorem _root_.integral_eq_zero_of_forall_integral_inner_eq_zero (f : α → E)
    (hf : Integrable f μ) (h : ∀ c : E, HasBochnerIntegral (fun x ↦ ⟪c, f x⟫) 0 μ) :
    integral μ f
      (hasBochnerIntegral_zero_of_forall_integral_inner_eq_zero 𝕜 hf h).bochnerIntegralExists =
        0 :=
  (hasBochnerIntegral_zero_of_forall_integral_inner_eq_zero 𝕜 hf h).integral_eq

end InnerProductSpace

namespace L2

variable {α E F 𝕜 : Type*} [RCLike 𝕜] {m : SigmaAlgebra α} {μ : Measure α} [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [NormedAddCommGroup F]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

theorem eLpNorm_rpow_two_norm_lt_top (f : Lp F 2 μ) :
    eLpNorm (fun x => ‖f x‖ ^ (2 : ℝ)) 1 μ < ∞ := by
  have h_two : ENNReal.ofReal (2 : ℝ) = 2 := by simp
  rw [eLpNorm_norm_rpow f zero_lt_two, one_mul, h_two]
  exact ENNReal.rpow_lt_top_of_nonneg zero_le_two (Lp.eLpNorm_ne_top f)

theorem eLpNorm_inner_lt_top (f g : α →₂[μ] E) : eLpNorm (fun x : α => ⟪f x, g x⟫) 1 μ < ∞ := by
  have h : ∀ x, ‖⟪f x, g x⟫‖ ≤ ‖‖f x‖ ^ (2 : ℝ) + ‖g x‖ ^ (2 : ℝ)‖ := by
    intro x
    rw [← @Nat.cast_two ℝ, Real.rpow_natCast, Real.rpow_natCast]
    calc
      ‖⟪f x, g x⟫‖ ≤ ‖f x‖ * ‖g x‖ := norm_inner_le_norm _ _
      _ ≤ 2 * ‖f x‖ * ‖g x‖ := by
        gcongr
        exact le_mul_of_one_le_left (norm_nonneg _) one_le_two
      -- TODO(kmill): the type ascription is getting around an elaboration error
      _ ≤ ‖(‖f x‖ ^ 2 + ‖g x‖ ^ 2 : ℝ)‖ := (two_mul_le_add_sq _ _).trans (le_abs_self _)
  refine (eLpNorm_mono_ae (ae_of_all _ h)).trans_lt ((eLpNorm_add_le ?_ ?_ le_rfl).trans_lt ?_)
  · exact ((Lp.aestronglyMeasurable f).norm.aemeasurable.pow_const _).aestronglyMeasurable
  · exact ((Lp.aestronglyMeasurable g).norm.aemeasurable.pow_const _).aestronglyMeasurable
  rw [ENNReal.add_lt_top]
  exact ⟨eLpNorm_rpow_two_norm_lt_top f, eLpNorm_rpow_two_norm_lt_top g⟩

section InnerProductSpace

open scoped ComplexConjugate

theorem mem_L1_inner (f g : α →₂[μ] E) :
    AEEqFun.mk (fun x => ⟪f x, g x⟫)
        ((Lp.aestronglyMeasurable f).inner (Lp.aestronglyMeasurable g)) ∈
      Lp 𝕜 1 μ := by
  simp_rw [mem_Lp_iff_eLpNorm_lt_top, eLpNorm_aeeqFun]; exact eLpNorm_inner_lt_top f g

theorem integrable_inner (f g : α →₂[μ] E) : Integrable (fun x : α => ⟪f x, g x⟫) μ :=
  (integrable_congr
        (AEEqFun.coeFn_mk (fun x => ⟪f x, g x⟫)
          ((Lp.aestronglyMeasurable f).inner (Lp.aestronglyMeasurable g)))).mp
    (AEEqFun.integrable_iff_mem_L1.mpr (mem_L1_inner f g))

instance : Inner 𝕜 (α →₂[μ] E) :=
  ⟨fun f g ↦ integral μ (fun a ↦ ⟪f a, g a⟫)
    (integrable_inner f g).bochnerIntegralExists⟩

theorem inner_def (f g : α →₂[μ] E) : ⟪f, g⟫ =
    integral μ (fun a ↦ ⟪f a, g a⟫) (integrable_inner f g).bochnerIntegralExists :=
  rfl

theorem hasBochnerIntegral_inner (f g : α →₂[μ] E) :
    HasBochnerIntegral (fun a ↦ ⟪f a, g a⟫) ⟪f, g⟫ μ :=
  hasBochnerIntegral_integral (integrable_inner f g).bochnerIntegralExists

theorem integral_inner_eq_sq_eLpNorm (f : α →₂[μ] E) :
    integral μ (fun x ↦ ⟪f x, f x⟫) (integrable_inner f f).bochnerIntegralExists =
      ENNReal.toReal (∫⁻ a, (‖f a‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂μ) := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have he : (fun a ↦ ⟪f a, f a⟫) = fun a ↦ ((‖f a‖ ^ 2 : ℝ) : 𝕜) := by
    funext a
    simp [inner_self_eq_norm_sq_to_K]
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  rw [he]
  apply (integral_eq_iff_hasBochnerIntegral hi.ofReal.bochnerIntegralExists).mp
  rw [integral_ofReal hi, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun x ↦ sq_nonneg _) hi]
  congr
  ext1 x
  have h_two : (2 : ℝ) = ((2 : ℕ) : ℝ) := by simp
  rw [← Real.rpow_natCast _ 2, ← h_two, ←
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, ofReal_norm]
  norm_cast

private theorem norm_sq_eq_re_inner (f : α →₂[μ] E) : ‖f‖ ^ 2 = RCLike.re ⟪f, f⟫ := by
  have h_two : (2 : ℝ≥0∞).toReal = 2 := by simp
  rw [inner_def, integral_inner_eq_sq_eLpNorm, norm_def, ← ENNReal.toReal_pow, RCLike.ofReal_re,
    ENNReal.toReal_eq_toReal_iff' (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top f)) _]
  · rw [← ENNReal.rpow_natCast, eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top, eLpNorm', ←
      ENNReal.rpow_mul]
    simp [enorm_eq_nnnorm]
  · refine (lintegral_rpow_enorm_lt_top_of_eLpNorm'_lt_top zero_lt_two (ε := E) ?_).ne
    have htop := (Lp.eLpNorm_ne_top f).lt_top
    rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top] at htop
    simpa only [h_two] using htop

private theorem add_left' (f f' g : α →₂[μ] E) : ⟪f + f', g⟫ = ⟪f, g⟫ + ⟪f', g⟫ := by
  refine (hasBochnerIntegral_inner (𝕜 := 𝕜) _ _).unique
    (((hasBochnerIntegral_inner f g).add (hasBochnerIntegral_inner f' g)).congr ?_)
  filter_upwards [coeFn_add f f'] with x hx
  rw [hx, Pi.add_apply, Pi.add_apply, inner_add_left]

private theorem smul_left' (f g : α →₂[μ] E) (r : 𝕜) : ⟪r • f, g⟫ = conj r * ⟪f, g⟫ := by
  refine (hasBochnerIntegral_inner (𝕜 := 𝕜) _ _).unique
    (((hasBochnerIntegral_inner f g).smul_of_comm (conj r)).congr ?_)
  filter_upwards [coeFn_smul r f] with x hx
  rw [hx, Pi.smul_apply, inner_smul_left, smul_eq_mul]

instance innerProductSpace : InnerProductSpace 𝕜 (α →₂[μ] E) where
  norm_sq_eq_re_inner := private norm_sq_eq_re_inner
  conj_inner_symm f g := by
    have h := (hasBochnerIntegral_inner (𝕜 := 𝕜) g f).continuousLinearMap
      (@RCLike.conjLIE 𝕜 _).toLinearIsometry.toContinuousLinearMap
    exact h.unique ((hasBochnerIntegral_inner f g).congr
      (ae_of_all _ fun _ ↦ (inner_conj_symm _ _).symm))
  add_left := private add_left'
  smul_left := private smul_left'

end InnerProductSpace

section IndicatorConstLp

variable (𝕜) {s t : Set α}

theorem hasBochnerIntegral_indicatorConstLp_inner (f : Lp E 2 μ) (hs : MeasurableSet s)
    (c : E) (hμs : μ s ≠ ∞) :
    HasBochnerIntegral (fun x ↦ ⟪c, f x⟫) ⟪indicatorConstLp 2 hs hμs c, f⟫ (μ.restrict s) := by
  apply (hasBochnerIntegral_indicator_iff hs).mp
  apply (hasBochnerIntegral_inner (𝕜 := 𝕜) _ _).congr
  filter_upwards [@indicatorConstLp_coeFn _ _ _ 2 μ _ s hs hμs c] with x hx
  by_cases hxs : x ∈ s <;> simp [hx, hxs]

/-- The inner product in `L2` of the indicator of a set `indicatorConstLp 2 hs hμs c` and `f` is
equal to the integral of the inner product over `s`: `∫ x in s, ⟪c, f x⟫ ∂μ`. -/
theorem inner_indicatorConstLp_eq_setIntegral_inner (f : Lp E 2 μ) (hs : MeasurableSet s) (c : E)
    (hμs : μ s ≠ ∞) : (⟪indicatorConstLp 2 hs hμs c, f⟫ : 𝕜) =
      integral (μ.restrict s) (fun x ↦ ⟪c, f x⟫)
        (hasBochnerIntegral_indicatorConstLp_inner 𝕜 f hs c hμs).bochnerIntegralExists :=
  (hasBochnerIntegral_indicatorConstLp_inner 𝕜 f hs c hμs).integral_eq.symm

/-- The inner product in `L2` of the indicator of a set `indicatorConstLp 2 hs hμs c` and `f` is
equal to the inner product of the constant `c` and the integral of `f` over `s`. -/
theorem inner_indicatorConstLp_eq_inner_setIntegral [NormedSpace ℝ E]
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (c : E) (f : Lp E 2 μ)
    (hf : BochnerIntegralExists f (μ.restrict s)) :
    (⟪indicatorConstLp 2 hs hμs c, f⟫ : 𝕜) = ⟪c, integral _ f hf⟫ :=
  (hasBochnerIntegral_indicatorConstLp_inner 𝕜 f hs c hμs).unique
    ((hasBochnerIntegral_integral hf).const_inner c)

variable {𝕜}

/-- The inner product in `L2` of the indicator of a set `indicatorConstLp 2 hs hμs (1 : 𝕜)` and
a real or complex function `f` is equal to the integral of `f` over `s`. -/
theorem inner_indicatorConstLp_one (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (f : Lp 𝕜 2 μ) :
    ⟪indicatorConstLp 2 hs hμs (1 : 𝕜), f⟫ =
      integral (μ.restrict s) f
        (integrableOn_Lp_of_measure_ne_top f
          fact_one_le_two_ennreal.elim hμs).bochnerIntegralExists := by
  rw [inner_indicatorConstLp_eq_inner_setIntegral 𝕜 hs hμs (1 : 𝕜) f
    (integrableOn_Lp_of_measure_ne_top f fact_one_le_two_ennreal.elim hμs).bochnerIntegralExists]
  simp

/-- The inner product in `L2` of two `indicatorConstLp`s, i.e. functions which are constant `a : E`
and `b : E` on measurable `s t : Set α` with finite measure, respectively, is `⟪a, b⟫` times the
measure of `s ∩ t`. -/
lemma inner_indicatorConstLp_indicatorConstLp
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hμs : μ s ≠ ∞ := by finiteness)
    (hμt : μ t ≠ ∞ := by finiteness) (a b : E) :
    ⟪indicatorConstLp 2 hs hμs a, indicatorConstLp 2 ht hμt b⟫ = μ.real (s ∩ t) • ⟪a, b⟫ := by
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal 𝕜 E
  have h := HasBochnerIntegral.restrict_indicatorConstLp (p := 2) s ht hμt b
  rw [inner_indicatorConstLp_eq_inner_setIntegral 𝕜 hs hμs a _ h.bochnerIntegralExists,
    h.integral_eq, inner_smul_right_eq_smul, Set.inter_comm]

/-- The inner product in `L2` of indicators of two sets with finite measure
is the measure of the intersection. -/
lemma inner_indicatorConstLp_one_indicatorConstLp_one
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hμs : μ s ≠ ∞ := by finiteness) (hμt : μ t ≠ ∞ := by finiteness) :
    ⟪indicatorConstLp 2 hs hμs (1 : 𝕜), indicatorConstLp 2 ht hμt (1 : 𝕜)⟫ = μ.real (s ∩ t) := by
  simp [inner_indicatorConstLp_indicatorConstLp, RCLike.ofReal_alg]

lemma real_inner_indicatorConstLp_one_indicatorConstLp_one
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hμs : μ s ≠ ∞ := by finiteness) (hμt : μ t ≠ ∞ := by finiteness) :
    ⟪indicatorConstLp 2 hs hμs (1 : ℝ), indicatorConstLp 2 ht hμt (1 : ℝ)⟫_ℝ = μ.real (s ∩ t) := by
  simp [inner_indicatorConstLp_indicatorConstLp]

lemma _root_.MeasureTheory.posSemidef_matrix_measure_inter {ι : Type*} [Finite ι] {s : ι → (Set α)}
    (mv : ∀ j, MeasurableSet (s j)) (hv : ∀ j, μ (s j) ≠ ∞ := by finiteness) :
    Matrix.PosSemidef (Matrix.of fun i j : ι ↦ μ.real (s i ∩ s j)) := by
  simp only [mv, ne_eq, hv, not_false_eq_true,
    ← real_inner_indicatorConstLp_one_indicatorConstLp_one]
  exact Matrix.posSemidef_gram _ _

end IndicatorConstLp

end L2

section InnerContinuous

variable {α 𝕜 : Type*} [TopologicalSpace α] [SigmaAlgebra α] [BorelSpace α] [RCLike 𝕜]
variable (μ : Measure α) [IsFiniteMeasure μ]

open scoped BoundedContinuousFunction ComplexConjugate

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

theorem BoundedContinuousFunction.hasBochnerIntegral_inner_toLp (f g : α →ᵇ 𝕜) :
    HasBochnerIntegral (fun x ↦ g x * conj (f x))
      ⟪BoundedContinuousFunction.toLp 2 μ 𝕜 f, BoundedContinuousFunction.toLp 2 μ 𝕜 g⟫ μ := by
  apply (L2.hasBochnerIntegral_inner (𝕜 := 𝕜) _ _).congr
  filter_upwards [f.coeFn_toLp 2 μ 𝕜, g.coeFn_toLp 2 μ 𝕜] with x hx hy
  rw [hx, hy]
  simp

/-- For bounded continuous functions `f`, `g` on a finite-measure topological space `α`, the L^2
inner product is the integral of their pointwise inner product. -/
theorem BoundedContinuousFunction.inner_toLp (f g : α →ᵇ 𝕜) :
    ⟪BoundedContinuousFunction.toLp 2 μ 𝕜 f, BoundedContinuousFunction.toLp 2 μ 𝕜 g⟫ =
      integral μ (fun x ↦ g x * conj (f x))
        (BoundedContinuousFunction.hasBochnerIntegral_inner_toLp μ f g).bochnerIntegralExists :=
  (BoundedContinuousFunction.hasBochnerIntegral_inner_toLp μ f g).integral_eq.symm

variable [CompactSpace α]

theorem ContinuousMap.hasBochnerIntegral_inner_toLp (f g : C(α, 𝕜)) :
    HasBochnerIntegral (fun x ↦ g x * conj (f x))
      ⟪ContinuousMap.toLp 2 μ 𝕜 f, ContinuousMap.toLp 2 μ 𝕜 g⟫ μ := by
  apply (L2.hasBochnerIntegral_inner (𝕜 := 𝕜) _ _).congr
  filter_upwards [f.coeFn_toLp (p := 2) (𝕜 := 𝕜) μ,
    g.coeFn_toLp (p := 2) (𝕜 := 𝕜) μ] with x hx hy
  rw [hx, hy]
  simp

/-- For continuous functions `f`, `g` on a compact, finite-measure topological space `α`, the L^2
inner product is the integral of their pointwise inner product. -/
theorem ContinuousMap.inner_toLp (f g : C(α, 𝕜)) :
    ⟪ContinuousMap.toLp 2 μ 𝕜 f, ContinuousMap.toLp 2 μ 𝕜 g⟫ =
      integral μ (fun x ↦ g x * conj (f x))
        (ContinuousMap.hasBochnerIntegral_inner_toLp μ f g).bochnerIntegralExists :=
  (ContinuousMap.hasBochnerIntegral_inner_toLp μ f g).integral_eq.symm

end InnerContinuous

end MeasureTheory
