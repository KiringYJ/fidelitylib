/-
Copyright (c) 2024 Enrico Z. Borba. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Enrico Z. Borba
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Notation
public import Mathlib.MeasureTheory.Measure.Prod

/-!

# Freek № 99: Buffon's Needle

This file proves Theorem 99 from the [100 Theorems List](https://www.cs.ru.nl/~freek/100/), also
known as Buffon's Needle, which gives the probability of a needle of length `l > 0` crossing any
one of infinite vertical lines spaced out `d > 0` apart.

The two cases are proven in `buffon_short` and `buffon_long`.

## Overview of the Proof

We define a random variable `B : Ω → ℝ × ℝ` with a uniform distribution on `[-d/2, d/2] × [0, π]`.
This represents the needle's x-position and angle with respect to a vertical line. By symmetry, we
need to consider only a single vertical line positioned at `x = 0`. A needle therefore crosses the
vertical line if its projection onto the x-axis contains `0`.

We define a random variable `N : Ω → ℝ` that is `1` if the needle crosses a vertical line, and `0`
otherwise. This is defined as `fun ω => Set.indicator (needleProjX l (B ω).1 (B ω).2) 1 0`.
As in many references, the problem is split into two cases, `l ≤ d` (`buffon_short`), and `d ≤ l`
(`buffon_long`). For both cases, we show that
```lean
∫ ω, N ω ∂ℙ = (d * π) ⁻¹ *
    ∫ θ in 0..π,
      ∫ x in Set.Icc (-d / 2) (d / 2) ∩ Set.Icc (-θ.sin * l / 2) (θ.sin * l / 2), 1
```
In the short case `l ≤ d`, we show that `[-l * θ.sin/2, l * θ.sin/2] ⊆ [-d/2, d/2]`
(`short_needle_inter_eq`), and therefore the inner integral simplifies to
```lean
∫ x in (-θ.sin * l / 2)..(θ.sin * l / 2), 1 = θ.sin * l
```
Which then concludes in the short case being `∫ ω, N ω ∂ℙ = (2 * l) / (d * π)`.

In the long case, `d ≤ l` (`buffon_long`), we show the outer integral simplifies to
```lean
∫ θ in 0..π, min d (θ.sin * l)
```
which can be expanded to
```lean
2 * (
  ∫ θ in 0..(d / l).arcsin, min d (θ.sin * l) +
  ∫ θ in (d / l).arcsin..(π / 2), min d (θ.sin * l)
)
```
We then show the two integrals equal their respective values `l - √(l^2 - d^2)` and
`(π / 2 - (d / l).arcsin) * d`. Then with some algebra we conclude
```lean
∫ ω, N ω ∂ℙ = (2 * l) / (d * π) - 2 / (d * π) * (√(l^2 - d^2) + d * (d / l).arcsin) + 1
```

## References

* https://en.wikipedia.org/wiki/Buffon%27s_needle_problem
* https://www.math.leidenuniv.nl/~hfinkeln/seminarium/stelling_van_Buffon.pdf
* https://www.isa-afp.org/entries/Buffons_Needle.html

-/

@[expose] public section

open MeasureTheory (MeasureSpace IsProbabilityMeasure Measure pdf.IsUniform)
open ProbabilityTheory Real

namespace BuffonsNeedle

variable
  /- Probability theory variables. -/
  {Ω : Type*} [MeasureSpace Ω]
  /- Buffon's needle variables. -/
  /-
    - `d > 0` is the distance between parallel lines.
    - `l > 0` is the length of the needle.
  -/
  (d l : ℝ)
  (hd : 0 < d)
  (hl : 0 < l)
  /- `B = (X, Θ)` is the joint random variable for the x-position and angle of the needle. -/
  (B : Ω → ℝ × ℝ)
  (hBₘ : Measurable B)
  /- `B` is uniformly distributed on `[-d/2, d/2] × [0, π]`. -/
  (hB : pdf.IsUniform B ((Set.Icc (-d / 2) (d / 2)) ×ˢ (Set.Icc 0 π)) ℙ MeasureTheory.volume)

/--
Projection of a needle onto the x-axis. The needle's center is at x-coordinate `x`, of length
`l` and angle `θ`. Note, `θ` is measured relative to the y-axis, that is, a vertical needle has
`θ = 0`.
-/
noncomputable def needleProjX (x θ : ℝ) : Set ℝ := Set.Icc (x - θ.sin * l / 2) (x + θ.sin * l / 2)

/--
The indicator function of whether a needle at position `⟨x, θ⟩ : ℝ × ℝ` crosses the line `x = 0`.

In order to faithfully model the problem, we compose `needleCrossesIndicator` with a random
variable `B : Ω → ℝ × ℝ` with uniform distribution on `[-d/2, d/2] × [0, π]`. Then, by symmetry,
the probability that the needle crosses `x = 0`, is the same as the probability of a needle
crossing any of the infinitely spaced vertical lines distance `d` apart.
-/
noncomputable def needleCrossesIndicator (p : ℝ × ℝ) : ℝ :=
  Set.indicator (needleProjX l p.1 p.2) 1 0

/--
A random variable representing whether the needle crosses a line.

The line is at `x = 0`, and therefore a needle crosses the line if its projection onto the x-axis
contains `0`. This random variable is `1` if the needle crosses the line, and `0` otherwise.
-/
noncomputable def N : Ω → ℝ := needleCrossesIndicator l ∘ B

/--
The possible x-positions and angle relative to the y-axis of a needle.
-/
noncomputable abbrev needleSpace : Set (ℝ × ℝ) := Set.Icc (-d / 2) (d / 2) ×ˢ Set.Icc 0 π

include hd in
lemma volume_needleSpace : ℙ (needleSpace d) = ENNReal.ofReal (d * π) := by
  simp_rw [MeasureTheory.Measure.volume_eq_productBySections,
    MeasureTheory.Measure.productBySections_prod, Real.volume_Icc, ENNReal.ofReal_mul hd.le]
  ring_nf

lemma measurable_needleCrossesIndicator : Measurable (needleCrossesIndicator l) := by
  unfold needleCrossesIndicator
  refine Measurable.indicator measurable_const (IsClosed.measurableSet (IsClosed.and ?_ ?_)) <;>
    simp only [tsub_le_iff_right, zero_add, ← neg_le_iff_add_nonneg']
  · exact isClosed_le continuous_fst (by fun_prop)
  · exact isClosed_le continuous_fst.neg (by fun_prop)

lemma stronglyMeasurable_needleCrossesIndicator :
    MeasureTheory.StronglyMeasurable (needleCrossesIndicator l) := by
  refine stronglyMeasurable_iff_measurable_separable.mpr
    ⟨measurable_needleCrossesIndicator l, {0, 1}, ?separable⟩
  have range_finite : Set.Finite ({0, 1} : Set ℝ) := by
    simp only [Set.finite_singleton, Set.Finite.insert]
  refine ⟨range_finite.countable, ?subset_closure⟩
  rw [IsClosed.closure_eq range_finite.isClosed, Set.subset_def, Set.range]
  intro x ⟨p, hxp⟩
  by_cases hp : 0 ∈ needleProjX l p.1 p.2
  · simp_rw [needleCrossesIndicator, Set.indicator_of_mem hp, Pi.one_apply] at hxp
    apply Or.inr hxp.symm
  · simp_rw [needleCrossesIndicator, Set.indicator_of_notMem hp] at hxp
    apply Or.inl hxp.symm

include hd in
lemma integrable_needleCrossesIndicator :
    MeasureTheory.Integrable (needleCrossesIndicator l)
      (Measure.prod
        (Measure.restrict ℙ (Set.Icc (-d / 2) (d / 2)))
        (Measure.restrict ℙ (Set.Icc 0 π))) := by
  have needleCrossesIndicator_nonneg p : 0 ≤ needleCrossesIndicator l p := by
    apply Set.indicator_apply_nonneg
    simp only [Pi.one_apply, zero_le_one, implies_true]
  have needleCrossesIndicator_le_one p : needleCrossesIndicator l p ≤ 1 := by
    unfold needleCrossesIndicator
    by_cases hp : 0 ∈ needleProjX l p.1 p.2
    · simp_rw [Set.indicator_of_mem hp, Pi.one_apply, le_refl]
    · simp_rw [Set.indicator_of_notMem hp, zero_le_one]
  refine And.intro
    (stronglyMeasurable_needleCrossesIndicator l).aestronglyMeasurable
    ((MeasureTheory.hasFiniteIntegral_iff_norm (needleCrossesIndicator l)).mpr ?_)
  refine lt_of_le_of_lt (MeasureTheory.lintegral_mono (g := 1) ?le_const) ?lt_top
  case le_const =>
    intro p
    simp only [Real.norm_eq_abs, abs_of_nonneg (needleCrossesIndicator_nonneg _),
      ENNReal.ofReal_le_one, Pi.one_apply]
    exact needleCrossesIndicator_le_one p
  case lt_top =>
    rw [Measure.prod_eq_productBySections
      (Measure.restrict ℙ (Set.Icc (-d / 2) (d / 2)))
      (Measure.restrict ℙ (Set.Icc 0 π))]
    simp_rw [Pi.one_apply, MeasureTheory.lintegral_const, one_mul,
      Measure.productBySections_restrict,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Measure.productBySections_prod,
      Real.volume_Icc, neg_div₀ (2 : ℝ), sub_neg_eq_add, add_halves, sub_zero,
      ← ENNReal.ofReal_mul hd.le, ENNReal.ofReal_lt_top]

/-- Length of the set of horizontal positions giving a crossing at the prescribed angle. -/
noncomputable def crossingLength (θ : ℝ) :=
  Measure.real ℙ (Set.Icc (-d / 2) (d / 2) ∩ Set.Icc (-θ.sin * l / 2) (θ.sin * l / 2))

open MeasureTheory in
lemma hasBochnerIntegral_crossingLength (θ : ℝ) :
    HasBochnerIntegral (fun x ↦ needleCrossesIndicator l (x, θ)) (crossingLength d l θ)
      (Measure.restrict ℙ (Set.Icc (-d / 2) (d / 2))) := by
  have indicator_eq (x θ : ℝ) :
      Set.indicator (Set.Icc (x - θ.sin * l / 2) (x + θ.sin * l / 2)) 1 0 =
      Set.indicator (Set.Icc (-θ.sin * l / 2) (θ.sin * l / 2)) (1 : ℝ → ℝ) x := by
    simp_rw [Set.indicator, Pi.one_apply, Set.mem_Icc, tsub_le_iff_right, zero_add, neg_mul]
    have :
        x ≤ Real.sin θ * l / 2 ∧ 0 ≤ x + Real.sin θ * l / 2 ↔
        -(Real.sin θ * l) / 2 ≤ x ∧ x ≤ Real.sin θ * l / 2 := by
      rw [neg_div₀, and_comm, ← tsub_le_iff_right, zero_sub]
    by_cases h : x ≤ Real.sin θ * l / 2 ∧ 0 ≤ x + Real.sin θ * l / 2
    · rw [ite_eq_left h, ite_eq_left (this.mp h)]
    · rw [ite_eq_right h, ite_eq_right (this.not.mp h)]
  have hfin : ℙ (Set.Icc (-d / 2) (d / 2) ∩ Set.Icc (-θ.sin * l / 2) (θ.sin * l / 2)) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.inter_subset_left) measure_Icc_lt_top).ne
  have hi := (hasBochnerIntegral_restrict_indicator_iff measurableSet_Icc).mpr
    (hasBochnerIntegral_one_restrict hfin)
  exact hi.congr (.of_forall fun x ↦ (indicator_eq x θ).symm)

open MeasureTheory in
private lemma hasCrossingSections :
    HasBochnerSectionIntegrals (needleCrossesIndicator l ∘ Prod.swap) (crossingLength d l)
      (Measure.restrict ℙ (Set.Icc 0 π)) (Measure.restrict ℙ (Set.Icc (-d / 2) (d / 2))) :=
  Filter.Eventually.of_forall (hasBochnerIntegral_crossingLength d l)

include hd in
lemma integrable_crossingLength :
    MeasureTheory.IntegrableOn (crossingLength d l) (Set.Icc 0 π) := by
  have hi := integrable_needleCrossesIndicator d l hd
  rw [Measure.prod_eq_productBySections
    (Measure.restrict ℙ (Set.Icc (-d / 2) (d / 2))) (Measure.restrict ℙ (Set.Icc 0 π))] at hi
  exact (hasCrossingSections d l).integrable hi.swap

open MeasureTheory in
include hd hB hBₘ in
/-- Integrating the crossing indicator first over horizontal positions gives the
mean crossing length, divided by the distance between the parallel lines. -/
lemma buffon_integral :
    HasBochnerIntegral (N l B)
      ((d * π)⁻¹ * integral (Measure.restrict ℙ (Set.Icc 0 π)) (crossingLength d l)
        (integrable_crossingLength d l hd).bochnerIntegralExists) ℙ := by
  have hi := integrable_needleCrossesIndicator d l hd
  rw [Measure.prod_eq_productBySections
    (Measure.restrict ℙ (Set.Icc (-d / 2) (d / 2))) (Measure.restrict ℙ (Set.Icc 0 π))] at hi
  have hv := (hasBochnerIntegral_prod_swap_iff hi).mp
    (((hasCrossingSections d l).hasBochnerIntegral_iff hi.swap).mpr
      (hasBochnerIntegral_integral (integrable_crossingLength d l hd).bochnerIntegralExists))
  rw [Measure.productBySections_restrict, ← Measure.volume_eq_productBySections] at hv
  have hm : MeasurePreserving B ℙ (ProbabilityTheory.cond ℙ (needleSpace d) hB.isConditionable) :=
    ⟨hBₘ, hB.map_eq⟩
  refine HasBochnerIntegral.comp_measurePreserving ?_ hm
  have hs := hv.smul_measure (c := (ℙ (needleSpace d))⁻¹)
    (ENNReal.inv_ne_top.mpr hB.isConditionable.measure_ne_zero)
  rw [ProbabilityTheory.cond]
  simpa only [volume_needleSpace d hd, ← ENNReal.ofReal_inv_of_pos (mul_pos hd Real.pi_pos),
    ENNReal.toReal_ofReal (inv_nonneg.mpr (mul_nonneg hd.le Real.pi_pos.le)), smul_eq_mul] using hs

include hl in
/-- In the short case the intersection defining `crossingLength` consists of the full
interval of positions at which the needle crosses a line. -/
lemma short_needle_inter_eq (h : l ≤ d) (θ : ℝ) :
    Set.Icc (-d / 2) (d / 2) ∩ Set.Icc (-θ.sin * l / 2) (θ.sin * l / 2) =
    Set.Icc (-θ.sin * l / 2) (θ.sin * l / 2) := by
  rw [Set.Icc_inter_Icc, max_div_div_right zero_le_two,
    min_div_div_right zero_le_two, neg_mul, max_neg_neg, mul_comm,
    min_eq_right ((mul_le_of_le_one_right hl.le θ.sin_le_one).trans h)]

open MeasureTheory in
include hd hBₘ hB hl in
lemma buffon_integral_min :
    integral ℙ (N l B) (buffon_integral d l hd B hBₘ hB).bochnerIntegralExists =
      (d * π)⁻¹ * ∫ θ in 0..π, min d (θ.sin * l) := by
  rw [(buffon_integral d l hd B hBₘ hB).integral_eq]
  congr 1
  apply HasBochnerIntegral.integral_eq
  have hi : IntervalIntegrable (fun θ ↦ min d (θ.sin * l)) volume 0 π :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h := ((hasIntervalIntegral_iff_of_le Real.pi_pos.le).mp hi.hasIntervalIntegral
    ).congr_set Ioc_ae_eq_Icc
  refine h.congr ((ae_restrict_mem measurableSet_Icc).mono fun θ hθ ↦ ?_)
  have hn : 0 ≤ min d (θ.sin * l) :=
    le_min hd.le (mul_nonneg (Real.sin_nonneg_of_mem_Icc hθ) hl.le)
  simp only [crossingLength, MeasureTheory.measureReal_def, Set.Icc_inter_Icc, Real.volume_Icc,
    min_div_div_right zero_le_two d, max_div_div_right zero_le_two (-d),
    div_sub_div_same, neg_mul, max_neg_neg, sub_neg_eq_add, ← mul_two,
    mul_div_cancel_right₀ (min d (Real.sin _ * l)), ENNReal.toReal_ofReal hn]

include hd hBₘ hB hl in
/--
Buffon's Needle, the short case (`l ≤ d`). The probability of the needle crossing a line
equals `(2 * l) / (d * π)`.
-/
theorem buffon_short (h : l ≤ d) :
    MeasureTheory.integral ℙ (N l B) (buffon_integral d l hd B hBₘ hB).bochnerIntegralExists =
      (2 * l) * (d * π)⁻¹ := by
  have he : Set.EqOn (fun θ : ℝ ↦ min d (θ.sin * l)) (fun θ ↦ θ.sin * l) (Set.uIcc 0 π) :=
    fun θ _ ↦ min_eq_right ((mul_le_of_le_one_left hl.le θ.sin_le_one).trans h)
  rw [buffon_integral_min d l hd hl B hBₘ hB, intervalIntegral.integral_congr he,
    intervalIntegral.integral_mul_const l Real.sin, integral_sin, Real.cos_zero, Real.cos_pi]
  ring

/--
The integrand in the long case is `min d (θ.sin * l)` and its integrability is necessary for
the integral lemmas below.
-/
lemma intervalIntegrable_min_const_sin_mul (a b : ℝ) :
    IntervalIntegrable (fun (θ : ℝ) => min d (θ.sin * l)) ℙ a b := by
  apply Continuous.intervalIntegrable (by fun_prop)

/--
This equality is useful since `θ.sin` is increasing in `0..π / 2` (but not in `0..π`).
Then, `∫ θ in 0..π / 2, min d (θ.sin * l)` can be split into two adjacent integrals, at the
point where `d = θ.sin * l`, which is `θ = (d / l).arcsin`.
-/
lemma integral_min_eq_two_mul :
    ∫ θ in 0..π, min d (θ.sin * l) = 2 * ∫ θ in 0..π / 2, min d (θ.sin * l) := by
  obtain ⟨u, hu⟩ := (intervalIntegrable_min_const_sin_mul d l 0 (π / 2)).intervalIntegralExists
  have hu' : MeasureTheory.HasIntervalIntegral (fun θ ↦ min d (θ.sin * l)) u ℙ
      (π - π) (π - π / 2) := by
    rwa [sub_self, show π - π / 2 = π / 2 by ring]
  have hv : MeasureTheory.HasIntervalIntegral (fun θ ↦ min d (θ.sin * l)) u ℙ (π / 2) π := by
    simpa only [Real.sin_pi_sub] using hu'.comp_sub_left (d := π)
  rw [(hu.trans hv).intervalIntegral_eq, hu.intervalIntegral_eq, two_mul]

include hd hl in
/--
The first of two adjacent integrals in the long case. In the range `0..(d / l).arcsin`, we
have that `θ.sin * l ≤ d`, and thus the integral is `∫ θ in 0..(d / l).arcsin, θ.sin * l`.
-/
lemma integral_zero_to_arcsin_min :
    ∫ θ in 0..(d / l).arcsin, min d (θ.sin * l) = (1 - √(1 - (d / l) ^ 2)) * l := by
  have : Set.EqOn (fun θ => min d (θ.sin * l)) (Real.sin · * l) (Set.uIcc 0 (d / l).arcsin) := by
    intro θ ⟨hθ₁, hθ₂⟩
    have : 0 ≤ (d / l).arcsin := Real.arcsin_nonneg.mpr (div_nonneg hd.le hl.le)
    simp only [min_eq_left this, max_eq_right this] at hθ₁ hθ₂
    have hθ_mem : θ ∈ Set.Ioc (-(π / 2)) (π / 2) := by
      exact ⟨lt_of_lt_of_le (neg_lt_zero.mpr (div_pos Real.pi_pos two_pos)) hθ₁,
        le_trans hθ₂ (d / l).arcsin_mem_Icc.right⟩
    simp_rw [min_eq_right ((le_div_iff₀ hl).mp ((Real.le_arcsin_iff_sin_le' hθ_mem).mp hθ₂))]
  rw [intervalIntegral.integral_congr this,
    intervalIntegral.integral_mul_const l Real.sin, integral_sin,
    Real.cos_zero, Real.cos_arcsin]

include hl in
/--
The second of two adjacent integrals in the long case. In the range `(d / l).arcsin..(π / 2)`, we
have that `d ≤ θ.sin * l`, and thus the integral is `∫ θ in (d / l).arcsin..(π / 2), d`.
-/
lemma integral_arcsin_to_pi_div_two_min (h : d ≤ l) :
    ∫ θ in (d / l).arcsin..(π / 2), min d (θ.sin * l) = (π / 2 - (d / l).arcsin) * d := by
  have : Set.EqOn (fun θ => min d (θ.sin * l)) (fun _ => d) (Set.uIcc (d / l).arcsin (π / 2)) := by
    intro θ ⟨hθ₁, hθ₂⟩
    wlog hθ_ne_pi_div_two : θ ≠ π / 2
    · simp only [ne_eq, not_not] at hθ_ne_pi_div_two
      simp only [hθ_ne_pi_div_two, Real.sin_pi_div_two, one_mul, min_eq_left h]
    simp only [min_eq_left (d / l).arcsin_le_pi_div_two,
      max_eq_right (d / l).arcsin_le_pi_div_two] at hθ₁ hθ₂
    have hθ_mem : θ ∈ Set.Ico (-(π / 2)) (π / 2) := by
      exact ⟨le_trans (Real.arcsin_mem_Icc (d / l)).left hθ₁, lt_of_le_of_ne hθ₂ hθ_ne_pi_div_two⟩
    simp_rw [min_eq_left ((div_le_iff₀ hl).mp ((Real.arcsin_le_iff_le_sin' hθ_mem).mp hθ₁))]
  rw [intervalIntegral.integral_congr this, intervalIntegral.integral_const, smul_eq_mul]

include hd hBₘ hB hl in
/-- Buffon's Needle, the long case (`d ≤ l`) -/
theorem buffon_long (h : d ≤ l) :
    MeasureTheory.integral ℙ (N l B) (buffon_integral d l hd B hBₘ hB).bochnerIntegralExists =
      (2 * l) / (d * π) - 2 / (d * π) * (√(l ^ 2 - d ^ 2) + d * (d / l).arcsin) + 1 := by
  rw [buffon_integral_min d l hd hl B hBₘ hB, integral_min_eq_two_mul,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_min_const_sin_mul d l 0 (d / l).arcsin).intervalIntegralExists
      (intervalIntegrable_min_const_sin_mul d l (d / l).arcsin (π / 2)).intervalIntegralExists,
    integral_zero_to_arcsin_min d l hd hl, integral_arcsin_to_pi_div_two_min d l hl h]
  let q := d / l
  let n := (d * π)⁻¹
  have hql : q * l = d := div_mul_cancel₀ d
  have hn : n * (d * π) = 1 := inv_mul_cancel₀
  have hrad : l ^ 2 * (1 - q ^ 2) = l ^ 2 - d ^ 2 := calc
    _ = l ^ 2 - (q * l) ^ 2 := by ring
    _ = _ := by rw [hql]
  have hs : √(1 - q ^ 2) * l = √(l ^ 2 - d ^ 2) := calc
    _ = √(l ^ 2) * √(1 - q ^ 2) := by rw [Real.sqrt_sq hl.le, mul_comm]
    _ = √(l ^ 2 * (1 - q ^ 2)) := (Real.sqrt_mul (sq_nonneg l) _).symm
    _ = _ := congrArg Real.sqrt hrad
  change n * (2 * ((1 - √(1 - q ^ 2)) * l + (π / 2 - q.arcsin) * d)) =
    (2 * l) * n - (2 * n) * (√(l ^ 2 - d ^ 2) + d * q.arcsin) + 1
  calc
    _ = (2 * l) * n - (2 * n) * (√(1 - q ^ 2) * l + d * q.arcsin) +
        n * (d * (π / 2 + π / 2)) := by ring
    _ = _ := by rw [add_halves, hs, hn]

end BuffonsNeedle
