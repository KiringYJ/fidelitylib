/-
Copyright (c) 2022 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov, Yaël Dillies, Louis (Yiyang) Liu, Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integral average of a function

The Bochner average of `f` against `μ` is defined when the total mass is positive and finite
and the integral of `f` exists in its target. It is the integral against the probability
measure obtained by normalizing `μ`. The predicate `HasAverage` specifies the value directly,
and `AverageExists` records the domain of `⨍ x, f x ∂μ`.

For the average on a set, we use `⨍ x in s, f x ∂μ` (notation for `⨍ x, f x ∂(μ.restrict s)`).

For nonnegative functions, `⨍⁻ x, f x ∂μ` requires only positive finite mass. Its value may be
infinite. Multiplication by the mass recovers the lower integral, even in that case.
Both binders use the specified measure. See `Mathlib.MeasureTheory.Integral.IntervalAverage`
for the Lebesgue interval convention.

We prove several versions of the first moment method: An integrable function is below/above its
average on a set of positive measure:
* `measure_le_setLAverage_pos` for the Lebesgue integral
* `measure_le_setAverage_pos` for the Bochner integral

## Tags

integral, center mass, average value, set average
-/

@[expose] public section

open ENNReal MeasureTheory MeasureTheory.Measure Set Filter TopologicalSpace Function

open scoped BigOperators Topology ENNReal Convex

variable {α E F : Type*} {m0 : SigmaAlgebra α} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ ν : Measure α}
  {s t : Set α}

namespace MeasureTheory
section ENNReal
variable (μ) {f g : α → ℝ≥0∞}

/-- Normalization to a probability measure requires finite nonzero mass. -/
structure LAverageExists (μ : Measure α) : Prop where
  /-- The measure has positive mass. -/
  mass_ne_zero : μ univ ≠ 0
  /-- The measure has finite mass. -/
  mass_ne_top : μ univ ≠ ∞

variable {μ}

theorem LAverageExists.of_finite [IsFiniteMeasure μ] [NeZero μ] : LAverageExists μ :=
  ⟨NeZero.ne _, measure_ne_top _ _⟩

theorem LAverageExists.restrict (h₀ : μ s ≠ 0) (h : μ s ≠ ∞) :
    LAverageExists (μ.restrict s) :=
  ⟨by rwa [restrict_apply_univ], by rwa [restrict_apply_univ]⟩

theorem LAverageExists.add (h : LAverageExists μ) (k : LAverageExists ν) :
    LAverageExists (μ + ν) := by
  exact ⟨by rw [Measure.add_apply]; exact add_eq_zero.not.mpr fun e => h.mass_ne_zero e.1,
    by rw [Measure.add_apply]; exact ENNReal.add_ne_top.mpr ⟨h.mass_ne_top, k.mass_ne_top⟩⟩

theorem LAverageExists.union (h : LAverageExists (μ.restrict s))
    (k : LAverageExists (μ.restrict t)) (hd : AEDisjoint μ s t) (ht : NullMeasurableSet t μ) :
    LAverageExists (μ.restrict (s ∪ t)) := by
  rw [restrict_union₀ hd ht]
  exact h.add k

/-- Check the mass of the measure actually used for normalization. -/
syntax (name := laverageExistsTac) "laverage_exists" : tactic

macro_rules
  | `(tactic| laverage_exists) => `(tactic| first
    | assumption
    | exact MeasureTheory.LAverageExists.of_finite
    | exact MeasureTheory.LAverageExists.mk (by assumption) (by assumption)
    | exact MeasureTheory.LAverageExists.mk
        (MeasureTheory.Measure.measure_univ_ne_zero.mpr (by assumption)) (by finiteness)
    | exact MeasureTheory.LAverageExists.restrict (by assumption)
        (by first | assumption | finiteness)
    | exact MeasureTheory.LAverageExists.add (by assumption) (by assumption)
    | exact MeasureTheory.LAverageExists.union
        (by first | assumption | exact .restrict (by assumption) (by assumption))
        (by first | assumption | exact .restrict (by assumption) (by assumption))
        (by assumption) (by assumption)
    | fail "expected positive finite mass")

variable (μ)

/-- Nonnegative average against the probability measure obtained by normalizing `μ`. -/
noncomputable def laverage (f : α → ℝ≥0∞) (_h : LAverageExists μ := by laverage_exists) :=
  ∫⁻ x, f x ∂(μ univ)⁻¹ • μ

@[inherit_doc laverage]
notation3 (prettyPrint := false) "⨍⁻ " (...) ", " r:60:(scoped f => f) " ∂" μ:70 => laverage μ r

@[inherit_doc laverage]
notation3 (prettyPrint := false) "⨍⁻ " (...) " in " s ", " r:60:(scoped f => f) " ∂" μ:70 =>
  laverage (Measure.restrict μ s) r

/-- Restore the nonnegative average binder without its mass proof. -/
@[app_unexpander MeasureTheory.laverage]
meta def laverageUnexpander : Lean.PrettyPrinter.Unexpander
  | `($_ $μ (fun $x:ident ↦ $body) $_) => `(⨍⁻ $x:ident, $body ∂$μ)
  | `($_ $μ (fun ($x:ident : $α) ↦ $body) $_) => `(⨍⁻ $x:ident : $α, $body ∂$μ)
  | _ => throw ()

@[simp]
theorem laverage_zero (h : LAverageExists μ) : ⨍⁻ _x, (0 : ℝ≥0∞) ∂μ = 0 := by
  rw [laverage, lintegral_zero]

theorem laverage_eq' (f : α → ℝ≥0∞) (h : LAverageExists μ) :
    ⨍⁻ x, f x ∂μ = ∫⁻ x, f x ∂(μ univ)⁻¹ • μ := rfl

theorem laverage_eq (f : α → ℝ≥0∞) (h : LAverageExists μ) :
    ⨍⁻ x, f x ∂μ = ENNReal.divInf (∫⁻ x, f x ∂μ) (μ univ) := by
  rw [laverage_eq', lintegral_smul_measure, smul_eq_mul, ENNReal.divInf]
  exact mul_comm _ _

theorem laverage_eq_lintegral [IsProbabilityMeasure μ] (f : α → ℝ≥0∞) :
    ⨍⁻ x, f x ∂μ = ∫⁻ x, f x ∂μ := by rw [laverage, measure_univ, ENNReal.inv_one, one_smul]

@[simp]
theorem measure_mul_laverage (f : α → ℝ≥0∞) (h : LAverageExists μ) :
    μ univ * ⨍⁻ x, f x ∂μ = ∫⁻ x, f x ∂μ := by
  rw [mul_comm, laverage_eq, ENNReal.divInf,
    ENNReal.inv_mul_cancel_right h.mass_ne_zero h.mass_ne_top]

theorem laverage_eq_iff (f : α → ℝ≥0∞) (h : LAverageExists μ) {y : ℝ≥0∞} :
    ⨍⁻ x, f x ∂μ = y ↔ μ univ * y = ∫⁻ x, f x ∂μ := by
  constructor
  · rintro rfl
    exact measure_mul_laverage μ f h
  · intro hy
    rw [laverage_eq, ← hy, ENNReal.divInf, mul_comm (μ univ),
      ENNReal.mul_inv_cancel_right h.mass_ne_zero h.mass_ne_top]

theorem setLAverage_eq (f : α → ℝ≥0∞) (s : Set α)
    (hm : LAverageExists (μ.restrict s)) :
    ⨍⁻ x in s, f x ∂μ = ENNReal.divInf (∫⁻ x in s, f x ∂μ) (μ s) := by
  rw [laverage_eq, restrict_apply_univ]

theorem setLAverage_eq' (f : α → ℝ≥0∞) (s : Set α)
    (hm : LAverageExists (μ.restrict s)) :
    ⨍⁻ x in s, f x ∂μ = ∫⁻ x, f x ∂(μ s)⁻¹ • μ.restrict s := by
  simp only [laverage_eq', restrict_apply_univ]

variable {μ}

theorem laverage_congr (hm : LAverageExists μ) (h : f =ᵐ[μ] g) : ⨍⁻ x, f x ∂μ = ⨍⁻ x, g x ∂μ := by
  simp only [laverage_eq, lintegral_congr_ae h]

theorem setLAverage_congr (h : s =ᵐ[μ] t) (hm : LAverageExists (μ.restrict s)) :
    let ht : LAverageExists (μ.restrict t) := (restrict_congr_set h) ▸ hm
    ⨍⁻ x in s, f x ∂μ = ⨍⁻ x in t, f x ∂μ := by
  simp only [setLAverage_eq, setLIntegral_congr h, measure_congr h]

theorem setLAverage_congr_fun_ae (hm : LAverageExists (μ.restrict s))
    (hs : MeasurableSet s) (h : ∀ᵐ x ∂μ, x ∈ s → f x = g x) :
    ⨍⁻ x in s, f x ∂μ = ⨍⁻ x in s, g x ∂μ := by
  simp only [laverage_eq, setLIntegral_congr_fun_ae hs h]

theorem setLAverage_congr_fun (hm : LAverageExists (μ.restrict s))
    (hs : MeasurableSet s) (h : EqOn f g s) :
    ⨍⁻ x in s, f x ∂μ = ⨍⁻ x in s, g x ∂μ := by
  simp only [laverage_eq, setLIntegral_congr_fun hs h]

theorem laverage_lt_top (hf : ∫⁻ x, f x ∂μ ≠ ∞) (hm : LAverageExists μ) :
    ⨍⁻ x, f x ∂μ < ∞ := by
  rw [laverage_eq]
  exact ENNReal.div_lt_top hf hm.mass_ne_zero

theorem setLAverage_lt_top (hf : ∫⁻ x in s, f x ∂μ ≠ ∞)
    (hm : LAverageExists (μ.restrict s) := by laverage_exists) :
    ⨍⁻ x in s, f x ∂μ < ∞ :=
  laverage_lt_top hf hm

theorem laverage_add_measure (hμ : LAverageExists μ) (hν : LAverageExists ν) :
    ⨍⁻ x, f x ∂(μ + ν) =
      ENNReal.divInf (μ univ) (μ univ + ν univ) * ⨍⁻ x, f x ∂μ +
        ENNReal.divInf (ν univ) (μ univ + ν univ) * ⨍⁻ x, f x ∂ν := by
  calc
    _ = ((∫⁻ x, f x ∂μ) + ∫⁻ x, f x ∂ν) * (μ univ + ν univ)⁻¹ := by
      rw [laverage_eq, ENNReal.divInf, lintegral_add_measure, Measure.add_apply]
    _ = _ := by
      rw [← measure_mul_laverage μ f hμ, ← measure_mul_laverage ν f hν]
      simp only [ENNReal.divInf, add_mul]
      ac_rfl

theorem measure_mul_setLAverage (f : α → ℝ≥0∞) (h : LAverageExists (μ.restrict s)) :
    μ s * ⨍⁻ x in s, f x ∂μ = ∫⁻ x in s, f x ∂μ := by
  simpa only [restrict_apply_univ] using measure_mul_laverage _ f h

theorem laverage_union (hd : AEDisjoint μ s t) (ht : NullMeasurableSet t μ)
    (hs' : LAverageExists (μ.restrict s)) (ht' : LAverageExists (μ.restrict t)) :
    ⨍⁻ x in s ∪ t, f x ∂μ =
      ENNReal.divInf (μ s) (μ s + μ t) * ⨍⁻ x in s, f x ∂μ +
        ENNReal.divInf (μ t) (μ s + μ t) * ⨍⁻ x in t, f x ∂μ := by
  simp only [laverage_eq, restrict_union₀ hd ht, lintegral_add_measure, Measure.add_apply,
    restrict_apply_univ]
  have H := laverage_add_measure (f := f) hs' ht'
  simpa only [laverage_eq, lintegral_add_measure, Measure.add_apply, restrict_apply_univ] using H

theorem laverage_union_mem_openSegment (hd : AEDisjoint μ s t) (ht : NullMeasurableSet t μ)
    (hs₀ : μ s ≠ 0) (ht₀ : μ t ≠ 0) (hsμ : μ s ≠ ∞) (htμ : μ t ≠ ∞) :
    ⨍⁻ x in s ∪ t, f x ∂μ ∈ openSegment ℝ≥0∞ (⨍⁻ x in s, f x ∂μ) (⨍⁻ x in t, f x ∂μ) := by
  have h₀ : μ s + μ t ≠ 0 := add_eq_zero.not.2 fun h => hs₀ h.1
  have hfin : μ s + μ t ≠ ∞ := ENNReal.add_ne_top.2 ⟨hsμ, htμ⟩
  refine ⟨μ s / (μ s + μ t), μ t / (μ s + μ t),
    ENNReal.div_pos hs₀ h₀ hfin, ENNReal.div_pos ht₀ h₀ hfin, ?_,
    (laverage_union hd ht (.restrict hs₀ hsμ) (.restrict ht₀ htμ)).symm⟩
  simp only [ENNReal.div_eq_mul_inv, ← add_mul, ENNReal.mul_inv_cancel h₀ hfin]

theorem laverage_union_mem_segment (hd : AEDisjoint μ s t) (ht : NullMeasurableSet t μ)
    (hs₀ : μ s ≠ 0) (ht₀ : μ t ≠ 0) (hsμ : μ s ≠ ∞) (htμ : μ t ≠ ∞) :
    ⨍⁻ x in s ∪ t, f x ∂μ ∈ [⨍⁻ x in s, f x ∂μ -[ℝ≥0∞] ⨍⁻ x in t, f x ∂μ] :=
  openSegment_subset_segment _ _ _ (laverage_union_mem_openSegment hd ht hs₀ ht₀ hsμ htμ)

theorem laverage_mem_openSegment_compl_self [IsFiniteMeasure μ] (hs : NullMeasurableSet s μ)
    (hs₀ : μ s ≠ 0) (hsc₀ : μ sᶜ ≠ 0) :
    let hm : LAverageExists μ :=
      ⟨(hs₀.bot_lt.trans_le (measure_mono (subset_univ s))).ne', measure_ne_top _ _⟩
    ⨍⁻ x, f x ∂μ ∈ openSegment ℝ≥0∞ (⨍⁻ x in s, f x ∂μ) (⨍⁻ x in sᶜ, f x ∂μ) := by
  simpa only [union_compl_self, restrict_univ] using
    laverage_union_mem_openSegment aedisjoint_compl_right hs.compl hs₀ hsc₀ (measure_ne_top _ _)
      (measure_ne_top _ _)

@[simp]
theorem laverage_const (μ : Measure α) [IsFiniteMeasure μ] [h : NeZero μ] (c : ℝ≥0∞) :
    ⨍⁻ _x, c ∂μ = c := by
  simp only [laverage, lintegral_const, measure_univ, mul_one]

theorem setLAverage_const (hs₀ : μ s ≠ 0) (hs : μ s ≠ ∞) (c : ℝ≥0∞) : ⨍⁻ _x in s, c ∂μ = c := by
  simp only [setLAverage_eq, lintegral_const, Measure.restrict_apply, MeasurableSet.univ,
    univ_inter, ENNReal.divInf, ENNReal.mul_inv_cancel_right hs₀ hs]

theorem laverage_one [IsFiniteMeasure μ] [NeZero μ] : ⨍⁻ _x, (1 : ℝ≥0∞) ∂μ = 1 :=
  laverage_const _ _

theorem setLAverage_one (hs₀ : μ s ≠ 0) (hs : μ s ≠ ∞) : ⨍⁻ _x in s, (1 : ℝ≥0∞) ∂μ = 1 :=
  setLAverage_const hs₀ hs _

@[simp]
theorem laverage_mul_measure_univ (μ : Measure α) (f : α → ℝ≥0∞) (h : LAverageExists μ) :
    (⨍⁻ (a : α), f a ∂μ) * μ univ = ∫⁻ x, f x ∂μ := by
  rw [mul_comm, measure_mul_laverage]

theorem lintegral_laverage (μ : Measure α) (f : α → ℝ≥0∞) (h : LAverageExists μ) :
    ∫⁻ _x, ⨍⁻ a, f a ∂μ ∂μ = ∫⁻ x, f x ∂μ := by
  simp

theorem setLIntegral_setLAverage (μ : Measure α) (f : α → ℝ≥0∞) (s : Set α)
    (hm : LAverageExists (μ.restrict s)) :
    ∫⁻ _x in s, ⨍⁻ a in s, f a ∂μ ∂μ = ∫⁻ x in s, f x ∂μ :=
  lintegral_laverage _ _ hm

@[gcongr]
theorem laverage_mono_ae (hm : LAverageExists μ) (h : f ≤ᶠ[ae μ] g) :
    ⨍⁻ a, f a ∂μ ≤ ⨍⁻ a, g a ∂μ :=
  lintegral_mono_ae <| h.filter_mono <| Measure.ae_mono' Measure.smul_absolutelyContinuous

@[gcongr]
theorem setLAverage_mono_ae (hm : LAverageExists (μ.restrict s))
    (h : f ≤ᶠ[ae μ] g) :
    ⨍⁻ a in s, f a ∂μ ≤ ⨍⁻ a in s, g a ∂μ :=
  laverage_mono_ae hm <| h.filter_mono <| ae_mono Measure.restrict_le_self

theorem setLAverage_le_essSup (hm : LAverageExists (μ.restrict s))
    (f : α → ℝ≥0∞) : ⨍⁻ x in s, f x ∂μ ≤ essSup f μ := by
  apply le_of_le_of_eq (laverage_mono_ae hm <| Eventually.filter_mono ae_restrict_le ae_le_essSup)
  rw [laverage_eq_iff, lintegral_const, mul_comm]

theorem laverage_le_essSup (f : α → ℝ≥0∞) (hm : LAverageExists μ) :
    ⨍⁻ x, f x ∂μ ≤ essSup f μ := by
  apply le_of_le_of_eq (laverage_mono_ae hm ae_le_essSup)
  rw [laverage_eq_iff, lintegral_const, mul_comm]

end ENNReal

section NormedAddCommGroup

variable {f g : α → E} {v : E}

/-- A Bochner average requires finite positive mass and a target-valued integral. -/
structure AverageExists (f : α → E) (μ : Measure α) : Prop where
  /-- The mass is nonzero, so the normalization is defined. -/
  mass_ne_zero : μ univ ≠ 0
  /-- The mass is finite, so the normalized measure has mass one. -/
  mass_ne_top : μ univ ≠ ∞
  /-- The Bochner integral belongs to the specified target. -/
  integralExists : BochnerIntegralExists f μ

/-- A vector is the average of a function when it is its integral against the normalized
probability measure. -/
def HasAverage (f : α → E) (v : E) (μ : Measure α) : Prop :=
  μ univ ≠ 0 ∧ μ univ ≠ ∞ ∧ HasBochnerIntegral f v ((μ univ)⁻¹ • μ)

namespace AverageExists

theorem of_finite [IsFiniteMeasure μ] (hμ : μ ≠ 0) (hf : BochnerIntegralExists f μ) :
    AverageExists f μ :=
  ⟨measure_univ_ne_zero.mpr hμ, measure_ne_top _ _, hf⟩

theorem restrict (h₀ : μ s ≠ 0) (h : μ s ≠ ∞) (hf : BochnerIntegralExists f (μ.restrict s)) :
    AverageExists f (μ.restrict s) :=
  ⟨by rwa [restrict_apply_univ], by rwa [restrict_apply_univ], hf⟩

theorem normalized (h : AverageExists f μ) : BochnerIntegralExists f ((μ univ)⁻¹ • μ) :=
  h.integralExists.smul_measure (ENNReal.inv_ne_top.mpr h.mass_ne_zero)

theorem mass_pos (h : AverageExists f μ) : 0 < μ.real univ :=
  ENNReal.toReal_pos h.mass_ne_zero h.mass_ne_top

theorem mass_pos_restrict (h : AverageExists f (μ.restrict s)) : 0 < μ.real s := by
  simpa only [measureReal_restrict_apply_univ] using h.mass_pos

theorem congr (h : AverageExists f μ) (hfg : f =ᵐ[μ] g) : AverageExists g μ :=
  ⟨h.mass_ne_zero, h.mass_ne_top, h.integralExists.congr hfg⟩

theorem add (hf : AverageExists f μ) (hg : AverageExists g μ) : AverageExists (f + g) μ :=
  ⟨hf.mass_ne_zero, hf.mass_ne_top, hf.integralExists.add hg.integralExists⟩

theorem neg (hf : AverageExists f μ) : AverageExists (-f) μ :=
  ⟨hf.mass_ne_zero, hf.mass_ne_top, hf.integralExists.neg⟩

theorem sub (hf : AverageExists f μ) (hg : AverageExists g μ) : AverageExists (f - g) μ :=
  ⟨hf.mass_ne_zero, hf.mass_ne_top, hf.integralExists.sub hg.integralExists⟩

end AverageExists

theorem HasAverage.averageExists (h : HasAverage f v μ) : AverageExists f μ :=
  ⟨h.1, h.2.1, (bochnerIntegralExists_smul_measure_iff (ENNReal.inv_ne_zero.mpr h.2.1)
    (ENNReal.inv_ne_top.mpr h.1)).mp h.2.2.bochnerIntegralExists⟩

theorem HasAverage.unique {w : E} (h : HasAverage f v μ) (h' : HasAverage f w μ) : v = w :=
  h.2.2.unique h'.2.2

/-- Discharge the normalization and target-valued existence obligations independently. -/
syntax (name := averageExistsTac) "average_exists" : tactic

macro_rules
  | `(tactic| average_exists) => `(tactic| first
    | assumption
    | exact MeasureTheory.AverageExists.of_finite
        (by first | assumption | exact NeZero.ne _) (by bochner_integral_exists)
    | exact MeasureTheory.AverageExists.restrict (by first | assumption | positivity)
        (by first | assumption | finiteness) (by bochner_integral_exists)
    | exact MeasureTheory.AverageExists.mk (by assumption) (by assumption)
        (by bochner_integral_exists)
    | fail "expected positive finite mass and a target-valued Bochner integral")

variable (μ) in
/-- The average with respect to a positive finite measure, evaluated in the original target. -/
noncomputable def average (f : α → E) (h : AverageExists f μ := by average_exists) : E :=
  integral ((μ univ)⁻¹ • μ) f h.normalized

@[inherit_doc average]
notation3 (prettyPrint := false) "⨍ " (...) ", " r:60:(scoped f => f) " ∂" μ:70 => average μ r

@[inherit_doc average]
notation3 (prettyPrint := false) "⨍ " (...) " in " s ", " r:60:(scoped f => f) " ∂" μ:70 =>
  average (Measure.restrict μ s) r

/-- Restore the average binder without displaying its proof argument. -/
@[app_unexpander MeasureTheory.average]
meta def averageUnexpander : Lean.PrettyPrinter.Unexpander
  | `($_ $μ (fun $x:ident ↦ $body) $_) => `(⨍ $x:ident, $body ∂$μ)
  | `($_ $μ (fun ($x:ident : $α) ↦ $body) $_) => `(⨍ $x:ident : $α, $body ∂$μ)
  | _ => throw ()

theorem hasAverage_average (h : AverageExists f μ) : HasAverage f (average μ f h) μ :=
  ⟨h.mass_ne_zero, h.mass_ne_top, hasBochnerIntegral_integral h.normalized⟩

theorem averageExists_iff : AverageExists f μ ↔ ∃ v, HasAverage f v μ :=
  ⟨fun h ↦ ⟨_, hasAverage_average h⟩, fun ⟨_, h⟩ ↦ h.averageExists⟩

theorem average_eq_iff_hasAverage (h : AverageExists f μ) : average μ f h = v ↔ HasAverage f v μ :=
  ⟨fun e ↦ e ▸ hasAverage_average h, (hasAverage_average h).unique⟩

variable (μ f) in
theorem average_eq' (h : AverageExists f μ := by average_exists) :
    average μ f h = integral ((μ univ)⁻¹ • μ) f h.normalized := rfl

variable (μ f) in
theorem average_eq (h : AverageExists f μ := by average_exists)
    (hμ : IsUnit (μ.real univ) := h.mass_pos.ne'.isUnit) :
    average μ f h = (μ.real univ)⁻¹ • integral μ f h.integralExists := by
  rw [average_eq' μ f h, integral_smul_measure f _ (ENNReal.inv_ne_top.mpr h.mass_ne_zero)
    h.integralExists]
  exact congrArg (· • integral μ f h.integralExists) (ENNReal.toReal_inv (μ univ) (ha := hμ))

variable (μ f) in
theorem average_eq_integral [IsProbabilityMeasure μ] (h : AverageExists f μ := by average_exists) :
    average μ f h = integral μ f h.integralExists := by
  rw [average_eq μ f h]
  simp

theorem measure_smul_average (h : AverageExists f μ) :
    μ.real univ • average μ f h = integral μ f h.integralExists := by
  have hμ := h.mass_pos.ne'.isUnit
  rw [average_eq μ f h hμ, smul_inv_smul₀]

variable (μ f) in
theorem setAverage_eq (s : Set α) (h : AverageExists f (μ.restrict s) := by average_exists)
    (hs : IsUnit (μ.real s) := h.mass_pos_restrict.ne'.isUnit) :
    average (μ.restrict s) f h = (μ.real s)⁻¹ • integral (μ.restrict s) f h.integralExists := by
  rw [average_eq (μ.restrict s) f h]
  simp only [measureReal_restrict_apply_univ]

variable (μ f) in
theorem setAverage_eq' (s : Set α) (h : AverageExists f (μ.restrict s) := by average_exists) :
    average (μ.restrict s) f h =
      integral ((μ s)⁻¹ • μ.restrict s) f (h.integralExists.smul_measure
        (inv_ne_top.mpr (by simpa only [restrict_apply_univ] using h.mass_ne_zero))) := by
  rw [average_eq' _ _ h]
  congr 1
  rw [restrict_apply_univ]

theorem measure_smul_setAverage (h : AverageExists f (μ.restrict s)) :
    μ.real s • average (μ.restrict s) f h = integral (μ.restrict s) f h.integralExists := by
  simpa only [measureReal_restrict_apply_univ] using measure_smul_average h

theorem average_congr (h : f =ᵐ[μ] g) (hf : AverageExists f μ := by average_exists) :
    average μ f hf = average μ g (hf.congr h) :=
  integral_congr_ae (Measure.ae_smul_measure h _) hf.normalized

theorem setAverage_congr (h : s =ᵐ[μ] t)
    (hf : AverageExists f (μ.restrict s) := by average_exists) :
    average (μ.restrict s) f hf =
      average (μ.restrict t) f (by rwa [← restrict_congr_set h]) := by
  congr 1
  exact restrict_congr_set h

theorem setAverage_congr_fun (hs : MeasurableSet s) (h : ∀ᵐ x ∂μ, x ∈ s → f x = g x)
    (hf : AverageExists f (μ.restrict s) := by average_exists) :
    average (μ.restrict s) f hf =
      average (μ.restrict s) g (hf.congr ((ae_restrict_iff' hs).2 h)) :=
  average_congr ((ae_restrict_iff' hs).2 h) hf

@[simp]
theorem average_zero (h : AverageExists (0 : α → E) μ := by average_exists) :
    average μ (0 : α → E) h = 0 :=
  HasBochnerIntegral.zero.integral_eq

theorem average_add (hf : AverageExists f μ) (hg : AverageExists g μ) :
    average μ (f + g) (hf.add hg) = average μ f hf + average μ g hg :=
  integral_add hf.normalized hg.normalized

theorem setAverage_add (hf : AverageExists f (μ.restrict s)) (hg : AverageExists g (μ.restrict s)) :
    average (μ.restrict s) (f + g) (hf.add hg) = ⨍ a in s, f a ∂μ + ⨍ a in s, g a ∂μ :=
  average_add hf hg

@[simp]
theorem average_neg (hf : AverageExists f μ) :
    average μ (-f) hf.neg = -average μ f hf :=
  integral_neg hf.normalized

@[simp]
theorem average_fun_neg (hf : AverageExists f μ) :
    average μ (fun x ↦ -f x) hf.neg = -average μ f hf :=
  average_neg hf

theorem average_sub (hf : AverageExists f μ) (hg : AverageExists g μ) :
    average μ (f - g) (hf.sub hg) = average μ f hf - average μ g hg :=
  integral_sub hf.normalized hg.normalized

theorem setAverage_sub (hf : AverageExists f (μ.restrict s)) (hg : AverageExists g (μ.restrict s)) :
    average (μ.restrict s) (f - g) (hf.sub hg) = ⨍ a in s, f a ∂μ - ⨍ a in s, g a ∂μ :=
  average_sub hf hg

variable (μ) in
theorem average_finsetSum {ι : Type*} {s : Finset ι} {u : ι → α → E}
    (h₀ : μ univ ≠ 0) (h : μ univ ≠ ∞) (hu : ∀ i ∈ s, BochnerIntegralExists (u i) μ) :
    average μ (∑ i ∈ s, u i) ⟨h₀, h, BochnerIntegralExists.sum hu⟩ =
      ∑ i ∈ s.attach, average μ (u i.val) ⟨h₀, h, hu i.val i.property⟩ :=
  integral_finsetSum s fun i hi ↦ (hu i hi).smul_measure (ENNReal.inv_ne_top.mpr h₀)

theorem average_pair {g : α → F} (hf : AverageExists f μ) (hg : AverageExists g μ) :
    average μ (fun x ↦ (f x, g x))
      ⟨hf.mass_ne_zero, hf.mass_ne_top, hf.integralExists.prodMk hg.integralExists⟩ =
        (average μ f hf, average μ g hg) :=
  integral_pair hf.normalized hg.normalized

variable (μ) in
theorem average_const_smul {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] (r : 𝕜) (f : α → E)
    (h : AverageExists f μ := by average_exists) :
    average μ (fun x ↦ r • f x) ⟨h.mass_ne_zero, h.mass_ne_top,
      (h.integralExists.choose_spec.smul_of_comm r).bochnerIntegralExists⟩ = r • average μ f h :=
  integral_smul r f h.normalized

variable (μ) in
theorem average_const_mul {𝕜 : Type*} [RCLike 𝕜] (r : 𝕜) (f : α → 𝕜)
    (h : AverageExists f μ := by average_exists) :
    average μ (fun x ↦ r * f x) ⟨h.mass_ne_zero, h.mass_ne_top,
      (h.integralExists.choose_spec.smul_of_comm r).bochnerIntegralExists⟩ = r * average μ f h :=
  average_const_smul μ r f h

variable (μ) in
theorem average_mul_const {𝕜 : Type*} [RCLike 𝕜] (f : α → 𝕜) (r : 𝕜)
    (h : AverageExists f μ := by average_exists) :
    average μ (fun x ↦ f x * r) ⟨h.mass_ne_zero, h.mass_ne_top,
      (h.integralExists.integrable.mul_const r).bochnerIntegralExists⟩ = average μ f h * r :=
  integral_mul_const r f h.normalized

variable (μ) in
theorem average_smul_const {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] (f : α → 𝕜) (c : E)
    (h : AverageExists f μ := by average_exists) :
    average μ (fun x ↦ f x • c) ⟨h.mass_ne_zero, h.mass_ne_top,
      h.integralExists.continuousSemilinearMap ((1 : 𝕜 →L[𝕜] 𝕜).smulRight c)⟩ =
        average μ f h • c :=
  integral_smul_const f c h.normalized.integrable

theorem setAverage_finsetSum {ι : Type*} {t : Finset ι} {u : ι → α → E}
    (h₀ : μ s ≠ 0) (h : μ s ≠ ∞) (hu : ∀ i ∈ t, BochnerIntegralExists (u i) (μ.restrict s)) :
    average (μ.restrict s) (∑ i ∈ t, u i) (.restrict h₀ h (BochnerIntegralExists.sum hu)) =
      ∑ i ∈ t.attach, average (μ.restrict s) (u i.val)
        (.restrict h₀ h (hu i.val i.property)) :=
  average_finsetSum _ (by rwa [restrict_apply_univ]) (by rwa [restrict_apply_univ]) hu

theorem AverageExists.add_measure (hf : AverageExists f μ) (hg : AverageExists f ν) :
    AverageExists f (μ + ν) := by
  refine ⟨?_, ?_, hf.integralExists.add_measure hg.integralExists⟩
  · exact ne_of_gt ((pos_iff_ne_zero.mpr hf.mass_ne_zero).trans_le (Measure.le_add_right le_rfl _))
  · rw [Measure.add_apply]
    exact ENNReal.add_ne_top.mpr ⟨hf.mass_ne_top, hg.mass_ne_top⟩

theorem AverageExists.union (hs : AverageExists f (μ.restrict s))
    (ht : AverageExists f (μ.restrict t)) (hd : AEDisjoint μ s t) (hm : NullMeasurableSet t μ) :
    AverageExists f (μ.restrict (s ∪ t)) := by
  rw [restrict_union₀ hd hm]
  exact hs.add_measure ht

theorem average_add_measure (hμ : AverageExists f μ) (hν : AverageExists f ν)
    (hμν : IsUnit (μ.real univ + ν.real univ) :=
      (add_pos hμ.mass_pos hν.mass_pos).ne'.isUnit) :
    average (μ + ν) f (hμ.add_measure hν) =
      (μ.real univ / (μ.real univ + ν.real univ)) • average μ f hμ +
        (ν.real univ / (μ.real univ + ν.real univ)) • average ν f hν := by
  have h : (μ + ν).real univ = μ.real univ + ν.real univ :=
    measureReal_add_apply hμ.mass_ne_top hν.mass_ne_top
  rw [average_eq _ _ (hμ.add_measure hν)]
  simp only [div_eq_inv_mul₀, mul_smul, measure_smul_average, ← smul_add,
    integral_add_measure hμ.integralExists hν.integralExists, h]

theorem average_union (hd : AEDisjoint μ s t) (hm : NullMeasurableSet t μ)
    (hs : AverageExists f (μ.restrict s)) (ht : AverageExists f (μ.restrict t))
    (hst : IsUnit (μ.real s + μ.real t) :=
      (add_pos hs.mass_pos_restrict ht.mass_pos_restrict).ne'.isUnit) :
    average (μ.restrict (s ∪ t)) f (hs.union ht hd hm) =
      (μ.real s / (μ.real s + μ.real t)) • average (μ.restrict s) f hs +
        (μ.real t / (μ.real s + μ.real t)) • average (μ.restrict t) f ht := by
  have he : average (μ.restrict (s ∪ t)) f (hs.union ht hd hm) =
      average (μ.restrict s + μ.restrict t) f (hs.add_measure ht) := by
    congr 1
    exact restrict_union₀ hd hm
  exact he.trans (by simpa only [measureReal_restrict_apply_univ] using average_add_measure hs ht)

theorem average_union_mem_openSegment (hd : AEDisjoint μ s t) (hm : NullMeasurableSet t μ)
    (hs : AverageExists f (μ.restrict s)) (ht : AverageExists f (μ.restrict t)) :
    average (μ.restrict (s ∪ t)) f (hs.union ht hd hm) ∈
      openSegment ℝ (average (μ.restrict s) f hs) (average (μ.restrict t) f ht) := by
  have h₁ : 0 < μ.real s := by simpa only [measureReal_restrict_apply_univ] using hs.mass_pos
  have h₂ : 0 < μ.real t := by simpa only [measureReal_restrict_apply_univ] using ht.mass_pos
  exact mem_openSegment_iff_div.mpr ⟨μ.real s, μ.real t, h₁, h₂, (average_union hd hm hs ht).symm⟩

theorem average_union_mem_segment (hd : AEDisjoint μ s t) (hm : NullMeasurableSet t μ)
    (hs : AverageExists f (μ.restrict s)) (ht : AverageExists f (μ.restrict t)) :
    average (μ.restrict (s ∪ t)) f (hs.union ht hd hm) ∈
      [average (μ.restrict s) f hs -[ℝ] average (μ.restrict t) f ht] :=
  openSegment_subset_segment _ _ _ (average_union_mem_openSegment hd hm hs ht)

theorem average_mem_openSegment_compl_self (hm : NullMeasurableSet s μ)
    (hs : AverageExists f (μ.restrict s)) (ht : AverageExists f (μ.restrict sᶜ)) :
    average μ f (by
      simpa only [union_compl_self, restrict_univ] using
        hs.union ht aedisjoint_compl_right hm.compl) ∈
      openSegment ℝ (average (μ.restrict s) f hs) (average (μ.restrict sᶜ) f ht) := by
  have h := average_union_mem_openSegment aedisjoint_compl_right hm.compl hs ht
  simpa only [union_compl_self, restrict_univ] using h

section PartialOrder
variable [PartialOrder E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] [ClosedIciTopology E]

lemma average_nonneg_of_ae (hf : 0 ≤ᵐ[μ] f) (h : AverageExists f μ := by average_exists) :
    0 ≤ average μ f h :=
  integral_nonneg_of_ae (hf.filter_mono (Measure.ae_smul_measure_le _)) h.normalized

lemma average_nonneg (hf : 0 ≤ f) (h : AverageExists f μ := by average_exists) :
    0 ≤ average μ f h :=
  integral_nonneg hf h.normalized

end PartialOrder

@[simp]
theorem average_const (μ : Measure α) [IsFiniteMeasure μ] [NeZero μ] (c : E) :
    ⨍ _x, c ∂μ = c := by
  have h : AverageExists (fun _ : α ↦ c) μ := by average_exists
  have hμ := h.mass_pos.ne'.isUnit
  rw [average_eq μ _ h hμ, integral_const, inv_smul_smul₀]

theorem setAverage_const {s : Set α} (hs₀ : μ s ≠ 0) (hs : μ s ≠ ∞) (c : E) :
    average (μ.restrict s) (fun _ ↦ c) (.restrict hs₀ hs
      (by
        have := Fact.mk hs.lt_top
        exact (hasBochnerIntegral_const c).bochnerIntegralExists)) = c :=
  have := NeZero.mk hs₀
  have := Fact.mk hs.lt_top
  average_const _ _

theorem AverageExists.isFiniteMeasure (h : AverageExists f μ) : IsFiniteMeasure μ :=
  ⟨h.mass_ne_top.lt_top⟩

theorem integral_average (μ : Measure α) (f : α → E)
    (h : AverageExists f μ := by average_exists) :
    integral μ (fun _ ↦ average μ f h)
        (by have := h.isFiniteMeasure; exact (hasBochnerIntegral_const _).bochnerIntegralExists) =
      integral μ f h.integralExists := by
  have := h.isFiniteMeasure
  rw [integral_const, measure_smul_average]

theorem setIntegral_setAverage (μ : Measure α) (f : α → E) (s : Set α)
    (h : AverageExists f (μ.restrict s) := by average_exists) :
    integral (μ.restrict s) (fun _ ↦ average (μ.restrict s) f h)
        (by have := h.isFiniteMeasure; exact (hasBochnerIntegral_const _).bochnerIntegralExists) =
      integral (μ.restrict s) f h.integralExists :=
  integral_average _ _ h

theorem AverageExists.integral_const (h : AverageExists f μ) (c : E) :
    BochnerIntegralExists (fun _ : α ↦ c) μ :=
  have := h.isFiniteMeasure
  (hasBochnerIntegral_const c).bochnerIntegralExists

theorem integral_sub_average (μ : Measure α) (f : α → E)
    (h : AverageExists f μ := by average_exists) :
    integral μ (fun x ↦ f x - average μ f h)
      (h.integralExists.sub (h.integral_const _)) = 0 := by
  exact (integral_sub h.integralExists (h.integral_const (average μ f h))).trans
    (sub_eq_zero.mpr (integral_average _ _ h).symm)

theorem integral_average_sub (h : AverageExists f μ) :
    integral μ (fun x ↦ average μ f h - f x)
      ((h.integral_const _).sub h.integralExists) = 0 :=
  (integral_sub (h.integral_const (average μ f h)) h.integralExists).trans
    (sub_eq_zero.mpr (integral_average _ _ h))

theorem setAverage_sub_setAverage (h : AverageExists f (μ.restrict s)) :
    integral (μ.restrict s) (fun x ↦ f x - average (μ.restrict s) f h)
      (h.integralExists.sub (h.integral_const _)) = 0 :=
  integral_sub_average _ _ h

theorem setIntegral_setAverage_sub (h : AverageExists f (μ.restrict s)) :
    integral (μ.restrict s) (fun x ↦ average (μ.restrict s) f h - f x)
      ((h.integral_const _).sub h.integralExists) = 0 :=
  integral_average_sub h

@[simp]
theorem average_count [Module ℚ≥0 E] [MeasurableSingletonClass α] [Fintype α] [Nonempty α]
    (f : α → E) :
    average Measure.count f (.of_finite (NeZero.ne _)
      (HasBochnerIntegral.fintype (Integrable.of_finite ..)).bochnerIntegralExists) =
        𝔼 a, f a := by
  have h : AverageExists f Measure.count :=
    .of_finite (NeZero.ne _)
      (HasBochnerIntegral.fintype (Integrable.of_finite ..)).bochnerIntegralExists
  rw [average_eq' _ _ h, integral_smul_measure _ _ (inv_ne_top.mpr h.mass_ne_zero)
    h.integralExists, integral_count]
  simp only [count_univ, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe, toReal_natCast, ne_eq,
    Nat.cast_eq_zero, Fintype.card_ne_zero, not_false_eq_true, toReal_inv_of_toReal_ne_zero,
    Finset.expect, Finset.card_univ]
  rw [← NNRat.cast_smul_eq_nnqsmul ℝ]
  simp only [NNRat.cast_divNat, Nat.cast_one, one_div₀]

end NormedAddCommGroup

theorem ofReal_average {f : α → ℝ} (hf : Integrable f μ) (hf₀ : 0 ≤ᵐ[μ] f)
    (h : AverageExists f μ := by average_exists) :
    ENNReal.ofReal (average μ f h) = ENNReal.divInf (∫⁻ x, ENNReal.ofReal (f x) ∂μ) (μ univ) := by
  rw [average_eq' μ f h, integral_smul_measure f _ (inv_ne_top.mpr h.mass_ne_zero)
    h.integralExists, smul_eq_mul, ofReal_mul toReal_nonneg, ofReal_toReal
      (inv_ne_top.mpr h.mass_ne_zero), ofReal_integral_eq_lintegral_ofReal hf hf₀,
    ENNReal.divInf, mul_comm]

theorem ofReal_setAverage {f : α → ℝ} (hf : IntegrableOn f s μ) (hf₀ : 0 ≤ᵐ[μ.restrict s] f)
    (h : AverageExists f (μ.restrict s) := by average_exists) :
    ENNReal.ofReal (average (μ.restrict s) f h) =
      ENNReal.divInf (∫⁻ x in s, ENNReal.ofReal (f x) ∂μ) (μ s) := by
  simpa only [restrict_apply_univ] using ofReal_average hf hf₀ h

theorem toReal_laverage {f : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hi : ∫⁻ x, f x ∂μ ≠ ∞) (h₀ : μ univ ≠ 0) (h : μ univ ≠ ∞) :
    (⨍⁻ x, f x ∂μ).toReal = average μ (fun x ↦ (f x).toReal)
      ⟨h₀, h, (integrable_toReal_of_lintegral_ne_top hf hi).bochnerIntegralExists⟩ := by
  rw [average, integral_smul_measure _ _ (inv_ne_top.mpr h₀)
    (integrable_toReal_of_lintegral_ne_top hf hi).bochnerIntegralExists, laverage_eq',
    lintegral_smul_measure, integral_toReal hf hi, smul_eq_mul, toReal_mul, smul_eq_mul]

theorem toReal_setLAverage {f : α → ℝ≥0∞} (hf : AEMeasurable f (μ.restrict s))
    (hi : ∫⁻ x in s, f x ∂μ ≠ ∞) (h₀ : μ s ≠ 0) (h : μ s ≠ ∞) :
    (⨍⁻ x in s, f x ∂μ).toReal = average (μ.restrict s) (fun x ↦ (f x).toReal)
      (.restrict h₀ h (integrable_toReal_of_lintegral_ne_top hf hi).bochnerIntegralExists) :=
  toReal_laverage hf hi (by rwa [restrict_apply_univ]) (by rwa [restrict_apply_univ])

/-! ### First moment method -/

section FirstMomentReal
variable {N : Set α} {f : α → ℝ}

/-- **First moment method**. An integrable function is smaller than its mean on a set of positive
measure. -/
theorem measure_le_setAverage_pos (hμ : μ s ≠ 0) (hμ₁ : μ s ≠ ∞) (hf : IntegrableOn f s μ) :
    0 < μ ({x ∈ s | f x ≤ ⨍ a in s, f a ∂μ}) := by
  refine pos_iff_ne_zero.2 fun H => ?_
  replace H : (μ.restrict s) {x | f x ≤ ⨍ a in s, f a ∂μ} = 0 := by
    rwa [restrict_apply₀, inter_comm]
    exact AEStronglyMeasurable.nullMeasurableSet_le hf.1 aestronglyMeasurable_const
  have := Fact.mk hμ₁.lt_top
  have h := AverageExists.restrict hμ hμ₁ hf.bochnerIntegralExists
  refine (integral_sub_average (μ.restrict s) f h).not_gt ?_
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hf.sub (integrableOn_const hμ₁))).2 ?_
  · refine measure_mono_null (fun x hx ↦ ?_) H
    simp only [Pi.zero_apply, Pi.sub_apply, sub_nonneg, mem_compl_iff, mem_ofPred_eq, not_le] at hx
    exact hx.le
  · rwa [pos_iff_ne_zero, inter_comm, ← Set.sdiff_compl, ← sdiff_inter_self_eq_sdiff,
      measure_sdiff_null]
    refine measure_mono_null ?_ (measure_inter_eq_zero_of_restrict H)
    exact inter_subset_inter_left _ fun a ha => (sub_eq_zero.1 <| of_not_not ha).le

/-- **First moment method**. An integrable function is greater than its mean on a set of positive
measure. -/
theorem measure_setAverage_le_pos (hμ : μ s ≠ 0) (hμ₁ : μ s ≠ ∞) (hf : IntegrableOn f s μ) :
    0 < μ ({x ∈ s | ⨍ a in s, f a ∂μ ≤ f x}) := by
  have h := AverageExists.restrict hμ hμ₁ hf.bochnerIntegralExists
  simpa [average_fun_neg h] using measure_le_setAverage_pos hμ hμ₁ hf.neg

/-- **First moment method**. The minimum of an integrable function is smaller than its mean. -/
theorem exists_le_setAverage (hμ : μ s ≠ 0) (hμ₁ : μ s ≠ ∞) (hf : IntegrableOn f s μ) :
    ∃ x ∈ s, f x ≤ ⨍ a in s, f a ∂μ :=
  let ⟨x, hx, h⟩ := nonempty_of_measure_ne_zero (measure_le_setAverage_pos hμ hμ₁ hf).ne'
  ⟨x, hx, h⟩

/-- **First moment method**. The maximum of an integrable function is greater than its mean. -/
theorem exists_setAverage_le (hμ : μ s ≠ 0) (hμ₁ : μ s ≠ ∞) (hf : IntegrableOn f s μ) :
    ∃ x ∈ s, ⨍ a in s, f a ∂μ ≤ f x :=
  let ⟨x, hx, h⟩ := nonempty_of_measure_ne_zero (measure_setAverage_le_pos hμ hμ₁ hf).ne'
  ⟨x, hx, h⟩

section FiniteMeasure

variable [IsFiniteMeasure μ]

/-- **First moment method**. An integrable function is smaller than its mean on a set of positive
measure. -/
theorem measure_le_average_pos (hμ : μ ≠ 0) (hf : Integrable f μ) :
    0 < μ {x | f x ≤ ⨍ a, f a ∂μ} := by
  simpa using measure_le_setAverage_pos (Measure.measure_univ_ne_zero.2 hμ) (measure_ne_top _ _)
    hf.integrableOn

/-- **First moment method**. An integrable function is greater than its mean on a set of positive
measure. -/
theorem measure_average_le_pos (hμ : μ ≠ 0) (hf : Integrable f μ) :
    0 < μ {x | ⨍ a, f a ∂μ ≤ f x} := by
  simpa using measure_setAverage_le_pos (Measure.measure_univ_ne_zero.2 hμ) (measure_ne_top _ _)
    hf.integrableOn

/-- **First moment method**. The minimum of an integrable function is smaller than its mean. -/
theorem exists_le_average (hμ : μ ≠ 0) (hf : Integrable f μ) : ∃ x, f x ≤ ⨍ a, f a ∂μ :=
  let ⟨x, hx⟩ := nonempty_of_measure_ne_zero (measure_le_average_pos hμ hf).ne'
  ⟨x, hx⟩

/-- **First moment method**. The maximum of an integrable function is greater than its mean. -/
theorem exists_average_le (hμ : μ ≠ 0) (hf : Integrable f μ) : ∃ x, ⨍ a, f a ∂μ ≤ f x :=
  let ⟨x, hx⟩ := nonempty_of_measure_ne_zero (measure_average_le_pos hμ hf).ne'
  ⟨x, hx⟩

/-- **First moment method**. The minimum of an integrable function is smaller than its mean, while
avoiding a null set. -/
theorem exists_notMem_null_le_average (hμ : μ ≠ 0) (hf : Integrable f μ) (hN : μ N = 0) :
    ∃ x, x ∉ N ∧ f x ≤ ⨍ a, f a ∂μ := by
  have := measure_le_average_pos hμ hf
  rw [← measure_sdiff_null hN] at this
  obtain ⟨x, hx, hxN⟩ := nonempty_of_measure_ne_zero this.ne'
  exact ⟨x, hxN, hx⟩

/-- **First moment method**. The maximum of an integrable function is greater than its mean, while
avoiding a null set. -/
theorem exists_notMem_null_average_le (hμ : μ ≠ 0) (hf : Integrable f μ) (hN : μ N = 0) :
    ∃ x, x ∉ N ∧ ⨍ a, f a ∂μ ≤ f x := by
  have h := AverageExists.of_finite hμ hf.bochnerIntegralExists
  simpa [average_fun_neg h] using exists_notMem_null_le_average hμ hf.neg hN

end FiniteMeasure

section ProbabilityMeasure

variable [IsProbabilityMeasure μ]

/-- **First moment method**. An integrable function is smaller than its integral on a set of
positive measure. -/
theorem measure_le_integral_pos (hf : Integrable f μ) : 0 < μ {x | f x ≤ ∫ a, f a ∂μ} := by
  simpa only [average_eq_integral] using
    measure_le_average_pos (IsProbabilityMeasure.ne_zero μ) hf

/-- **First moment method**. An integrable function is greater than its integral on a set of
positive measure. -/
theorem measure_integral_le_pos (hf : Integrable f μ) : 0 < μ {x | ∫ a, f a ∂μ ≤ f x} := by
  simpa only [average_eq_integral] using
    measure_average_le_pos (IsProbabilityMeasure.ne_zero μ) hf

/-- **First moment method**. The minimum of an integrable function is smaller than its integral. -/
theorem exists_le_integral (hf : Integrable f μ) : ∃ x, f x ≤ ∫ a, f a ∂μ := by
  simpa only [average_eq_integral] using exists_le_average (IsProbabilityMeasure.ne_zero μ) hf

/-- **First moment method**. The maximum of an integrable function is greater than its integral. -/
theorem exists_integral_le (hf : Integrable f μ) : ∃ x, ∫ a, f a ∂μ ≤ f x := by
  simpa only [average_eq_integral] using exists_average_le (IsProbabilityMeasure.ne_zero μ) hf

/-- **First moment method**. The minimum of an integrable function is smaller than its integral,
while avoiding a null set. -/
theorem exists_notMem_null_le_integral (hf : Integrable f μ) (hN : μ N = 0) :
    ∃ x, x ∉ N ∧ f x ≤ ∫ a, f a ∂μ := by
  simpa only [average_eq_integral] using
    exists_notMem_null_le_average (IsProbabilityMeasure.ne_zero μ) hf hN

/-- **First moment method**. The maximum of an integrable function is greater than its integral,
while avoiding a null set. -/
theorem exists_notMem_null_integral_le (hf : Integrable f μ) (hN : μ N = 0) :
    ∃ x, x ∉ N ∧ ∫ a, f a ∂μ ≤ f x := by
  simpa only [average_eq_integral] using
    exists_notMem_null_average_le (IsProbabilityMeasure.ne_zero μ) hf hN

end ProbabilityMeasure
end FirstMomentReal

section FirstMomentENNReal
variable {N : Set α} {f : α → ℝ≥0∞}

/-- **First moment method**. A measurable function is smaller than its mean on a set of positive
measure. -/
theorem measure_le_setLAverage_pos (hμ : μ s ≠ 0) (hμ₁ : μ s ≠ ∞)
    (hf : AEMeasurable f (μ.restrict s)) : 0 < μ {x ∈ s | f x ≤ ⨍⁻ a in s, f a ∂μ} := by
  obtain h | h := eq_or_ne (∫⁻ a in s, f a ∂μ) ∞
  · have havg : ⨍⁻ a in s, f a ∂μ = ∞ := by
      rw [setLAverage_eq, h, ENNReal.divInf, ENNReal.top_mul (ENNReal.inv_ne_zero.2 hμ₁)]
    simpa [havg, pos_iff_ne_zero] using hμ
  have := measure_le_setAverage_pos hμ hμ₁ (integrable_toReal_of_lintegral_ne_top hf h)
  rw [← ofPred_inter_eq_sep, ← Measure.restrict_apply₀
    (hf.aestronglyMeasurable.nullMeasurableSet_le aestronglyMeasurable_const)]
  rw [← ofPred_inter_eq_sep, ← Measure.restrict_apply₀
    (hf.ennreal_toReal.aestronglyMeasurable.nullMeasurableSet_le aestronglyMeasurable_const),
    ← measure_sdiff_null (measure_eq_top_of_lintegral_ne_top hf h)] at this
  refine this.trans_le (measure_mono ?_)
  rintro x ⟨hfx, hx⟩
  dsimp at hfx
  rwa [← toReal_setLAverage hf h hμ hμ₁, toReal_le_toReal hx (setLAverage_lt_top h).ne] at hfx

/-- **First moment method**. A measurable function is greater than its mean on a set of positive
measure. -/
theorem measure_setLAverage_le_pos (hμ : μ s ≠ 0) (hμ₁ : μ s ≠ ∞) (hs : NullMeasurableSet s μ)
    (hint : ∫⁻ a in s, f a ∂μ ≠ ∞) : 0 < μ {x ∈ s | ⨍⁻ a in s, f a ∂μ ≤ f x} := by
  obtain ⟨g, hg, hgf, hfg⟩ := exists_measurable_le_lintegral_eq (μ.restrict s) f
  have hfg' : ⨍⁻ a in s, f a ∂μ = ⨍⁻ a in s, g a ∂μ := by simp_rw [laverage_eq, hfg]
  rw [hfg] at hint
  have :=
    measure_setAverage_le_pos hμ hμ₁ (integrable_toReal_of_lintegral_ne_top hg.aemeasurable hint)
  simp_rw [← ofPred_inter_eq_sep, ← Measure.restrict_apply₀' hs, hfg']
  rw [← ofPred_inter_eq_sep, ← Measure.restrict_apply₀' hs, ←
    measure_sdiff_null (measure_eq_top_of_lintegral_ne_top hg.aemeasurable hint)] at this
  refine this.trans_le (measure_mono ?_)
  rintro x ⟨hfx, hx⟩
  dsimp at hfx
  rw [← toReal_setLAverage hg.aemeasurable hint hμ hμ₁,
    toReal_le_toReal (setLAverage_lt_top hint).ne hx] at hfx
  exact hfx.trans (hgf _)

/-- **First moment method**. The minimum of a measurable function is smaller than its mean. -/
theorem exists_le_setLAverage (hμ : μ s ≠ 0) (hμ₁ : μ s ≠ ∞) (hf : AEMeasurable f (μ.restrict s)) :
    ∃ x ∈ s, f x ≤ ⨍⁻ a in s, f a ∂μ :=
  let ⟨x, hx, h⟩ := nonempty_of_measure_ne_zero (measure_le_setLAverage_pos hμ hμ₁ hf).ne'
  ⟨x, hx, h⟩

/-- **First moment method**. The maximum of a measurable function is greater than its mean. -/
theorem exists_setLAverage_le (hμ : μ s ≠ 0) (hμ₁ : μ s ≠ ∞) (hs : NullMeasurableSet s μ)
    (hint : ∫⁻ a in s, f a ∂μ ≠ ∞) : ∃ x ∈ s, ⨍⁻ a in s, f a ∂μ ≤ f x :=
  let ⟨x, hx, h⟩ := nonempty_of_measure_ne_zero (measure_setLAverage_le_pos hμ hμ₁ hs hint).ne'
  ⟨x, hx, h⟩

section FiniteMeasure
variable [IsFiniteMeasure μ]

/-- **First moment method**. A measurable function is greater than its mean on a set of positive
measure. -/
theorem measure_laverage_le_pos (hμ : μ ≠ 0) (hint : ∫⁻ a, f a ∂μ ≠ ∞) :
    0 < μ {x | ⨍⁻ a, f a ∂μ ≤ f x} := by
  simpa [hint] using
    @measure_setLAverage_le_pos _ _ _ _ f (measure_univ_ne_zero.2 hμ) (measure_ne_top _ _)
      nullMeasurableSet_univ

/-- **First moment method**. The maximum of a measurable function is greater than its mean. -/
theorem exists_laverage_le (hμ : μ ≠ 0) (hint : ∫⁻ a, f a ∂μ ≠ ∞) : ∃ x, ⨍⁻ a, f a ∂μ ≤ f x :=
  let ⟨x, hx⟩ := nonempty_of_measure_ne_zero (measure_laverage_le_pos hμ hint).ne'
  ⟨x, hx⟩

/-- **First moment method**. The maximum of a measurable function is greater than its mean, while
avoiding a null set. -/
theorem exists_notMem_null_laverage_le (hμ : μ ≠ 0) (hint : ∫⁻ a : α, f a ∂μ ≠ ∞) (hN : μ N = 0) :
    ∃ x, x ∉ N ∧ ⨍⁻ a, f a ∂μ ≤ f x := by
  have := measure_laverage_le_pos hμ hint
  rw [← measure_sdiff_null hN] at this
  obtain ⟨x, hx, hxN⟩ := nonempty_of_measure_ne_zero this.ne'
  exact ⟨x, hxN, hx⟩

/-- **First moment method**. A measurable function is smaller than its mean on a set of positive
measure. -/
theorem measure_le_laverage_pos (hμ : μ ≠ 0) (hf : AEMeasurable f μ) :
    0 < μ {x | f x ≤ ⨍⁻ a, f a ∂μ} := by
  simpa using
    measure_le_setLAverage_pos (measure_univ_ne_zero.2 hμ) (measure_ne_top _ _) hf.restrict

/-- **First moment method**. The minimum of a measurable function is smaller than its mean. -/
theorem exists_le_laverage (hμ : μ ≠ 0) (hf : AEMeasurable f μ) : ∃ x, f x ≤ ⨍⁻ a, f a ∂μ :=
  let ⟨x, hx⟩ := nonempty_of_measure_ne_zero (measure_le_laverage_pos hμ hf).ne'
  ⟨x, hx⟩

/-- **First moment method**. The minimum of a measurable function is smaller than its mean, while
avoiding a null set. -/
theorem exists_notMem_null_le_laverage (hμ : μ ≠ 0) (hf : AEMeasurable f μ) (hN : μ N = 0) :
    ∃ x, x ∉ N ∧ f x ≤ ⨍⁻ a, f a ∂μ := by
  have := measure_le_laverage_pos hμ hf
  rw [← measure_sdiff_null hN] at this
  obtain ⟨x, hx, hxN⟩ := nonempty_of_measure_ne_zero this.ne'
  exact ⟨x, hxN, hx⟩

end FiniteMeasure

section ProbabilityMeasure

variable [IsProbabilityMeasure μ]

/-- **First moment method**. A measurable function is smaller than its integral on a set f
positive measure. -/
theorem measure_le_lintegral_pos (hf : AEMeasurable f μ) : 0 < μ {x | f x ≤ ∫⁻ a, f a ∂μ} := by
  simpa only [laverage_eq_lintegral] using
    measure_le_laverage_pos (IsProbabilityMeasure.ne_zero μ) hf

/-- **First moment method**. A measurable function is greater than its integral on a set f
positive measure. -/
theorem measure_lintegral_le_pos (hint : ∫⁻ a, f a ∂μ ≠ ∞) : 0 < μ {x | ∫⁻ a, f a ∂μ ≤ f x} := by
  simpa only [laverage_eq_lintegral] using
    measure_laverage_le_pos (IsProbabilityMeasure.ne_zero μ) hint

/-- **First moment method**. The minimum of a measurable function is smaller than its integral. -/
theorem exists_le_lintegral (hf : AEMeasurable f μ) : ∃ x, f x ≤ ∫⁻ a, f a ∂μ := by
  simpa only [laverage_eq_lintegral] using exists_le_laverage (IsProbabilityMeasure.ne_zero μ) hf

/-- **First moment method**. The maximum of a measurable function is greater than its integral. -/
theorem exists_lintegral_le (hint : ∫⁻ a, f a ∂μ ≠ ∞) : ∃ x, ∫⁻ a, f a ∂μ ≤ f x := by
  simpa only [laverage_eq_lintegral] using
    exists_laverage_le (IsProbabilityMeasure.ne_zero μ) hint

/-- **First moment method**. The minimum of a measurable function is smaller than its integral,
while avoiding a null set. -/
theorem exists_notMem_null_le_lintegral (hf : AEMeasurable f μ) (hN : μ N = 0) :
    ∃ x, x ∉ N ∧ f x ≤ ∫⁻ a, f a ∂μ := by
  simpa only [laverage_eq_lintegral] using
    exists_notMem_null_le_laverage (IsProbabilityMeasure.ne_zero μ) hf hN

/-- **First moment method**. The maximum of a measurable function is greater than its integral,
while avoiding a null set. -/
theorem exists_notMem_null_lintegral_le (hint : ∫⁻ a, f a ∂μ ≠ ∞) (hN : μ N = 0) :
    ∃ x, x ∉ N ∧ ∫⁻ a, f a ∂μ ≤ f x := by
  simpa only [laverage_eq_lintegral] using
    exists_notMem_null_laverage_le (IsProbabilityMeasure.ne_zero μ) hint hN

end ProbabilityMeasure
end FirstMomentENNReal

/-- If local averages of the distance to `c` tend to zero, then normalized weighted
integrals with supports in those sets also tend to `c`. Only indices eventually in the filter
need witnesses for the three integrals. -/
theorem tendsto_integral_smul_of_tendsto_average_norm_sub
    {ι : Type*} {a : ι → Set α} {l : Filter ι} {f : α → E} {c : E} {g : ι → α → ℝ} (K : ℝ)
    {u z : ι → ℝ} {w : ι → E}
    (hu : ∀ᶠ i in l, HasAverage (fun y ↦ ‖f y - c‖) (u i) (μ.restrict (a i)))
    (hf : Tendsto u l (𝓝 0)) (hz : ∀ᶠ i in l, HasBochnerIntegral (g i) (z i) μ)
    (hg : Tendsto z l (𝓝 1)) (hw : ∀ᶠ i in l, HasBochnerIntegral (fun y ↦ g i y • f y) (w i) μ)
    (g_supp : ∀ᶠ i in l, Function.support (g i) ⊆ a i)
    (g_bound : ∀ᶠ i in l, ∃ (_ : 0 < μ.real (a i)), ∀ x, |g i x| ≤ K / μ.real (a i)) :
    Tendsto w l (𝓝 c) := by
  have hlim : Tendsto (fun i ↦ w i - z i • c) l (𝓝 0) := by
    have h := hf.const_mul K
    rw [mul_zero] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [hu, hz, hw, g_supp, g_bound] with i hui hzi hwi hi hb
    obtain ⟨hai, hb⟩ := hb
    have hdiff : HasBochnerIntegral (fun y ↦ g i y • (f y - c)) (w i - z i • c) μ := by
      refine (hwi.sub (hzi.continuousLinearMap ((1 : ℝ →L[ℝ] ℝ).smulRight c))).congr ?_
      exact Eventually.of_forall fun y ↦ (smul_sub _ _ _).symm
    have hd := hdiff.restrict_of_ae_compl_eq_zero (s := a i) (Eventually.of_forall fun x hx ↦ by
      have hz : g i x = 0 := Function.notMem_support.mp (fun h ↦ hx (hi h))
      simp [hz])
    have h₀ := hui.averageExists
    have hi' := h₀.integralExists.integrable.const_mul (K / μ.real (a i))
    have he : average (μ.restrict (a i)) (fun y ↦ ‖f y - c‖) h₀ = u i :=
      (average_eq_iff_hasAverage _).mpr hui
    rw [← he, setAverage_eq μ _ _ h₀ hai.ne'.isUnit, smul_eq_mul, ← mul_assoc, ← div_eq_mul_inv₀]
    rw [← integral_const_mul _ _ h₀.integralExists, ← hd.integral_eq]
    refine norm_integral_le_of_norm_le hi' ?_ hd.bochnerIntegralExists
    exact Eventually.of_forall fun x ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  simpa only [sub_add_cancel, one_smul, zero_add] using hlim.add (hg.smul_const c)

/-- If `s` is a connected set of finite, nonzero `μ`-measure and `f : α → ℝ` is continuous on `s`
and integrable on `s` w.r.t. `μ`, then `f` attains its `μ`-average on `s`. -/
theorem exists_eq_setAverage
    [TopologicalSpace α] {f : α → ℝ} (hs : IsConnected s) (hf : ContinuousOn f s)
    (hint : IntegrableOn f s μ) (hμfin : μ s ≠ ⊤) (hμ0 : μ s ≠ 0) :
    ∃ c ∈ s, f c = ⨍ x in s, f x ∂μ := by
  let ave := ⨍ x in s, f x ∂μ
  let S₁ : Set α := {x | x ∈ s ∧ f x ≤ ave}
  let S₂ : Set α := {x | x ∈ s ∧ ave ≤ f x}
  have hS₁ : 0 < μ S₁ := measure_le_setAverage_pos hμ0 hμfin hint
  have hS₂ : 0 < μ S₂ := measure_setAverage_le_pos hμ0 hμfin hint
  rcases nonempty_of_measure_ne_zero hS₁.ne' with ⟨c₁, hc₁⟩
  rcases nonempty_of_measure_ne_zero hS₂.ne' with ⟨c₂, hc₂⟩
  apply hs.isPreconnected.intermediate_value hc₁.1 hc₂.1 hf
  grind

end MeasureTheory
