/-
Copyright (c) 2022 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Kexing Ying
-/
module

public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Notation
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.Probability.Independence.Integrable

/-!
# Variance of random variables

The extended variance integrates the squared norm of the centered variable after the
mean has been supplied. It may be infinite. The real variance requires integrability
of the centered square. On a finite measure space this is equivalent to membership in L².
Use `VarianceExists` for the exact domain under a general measure.

## Main results

* `ProbabilityTheory.variance_le_expectation_sq`: the inequality `Var[X] ≤ 𝔼[X^2]`.
* `ProbabilityTheory.meas_ge_le_variance_div_sq`: Chebyshev's inequality, i.e.,
      `ℙ {ω | c ≤ |X ω - 𝔼[X]|} ≤ ENNReal.ofReal (Var[X] / c ^ 2)`.
* `ProbabilityTheory.meas_ge_le_evariance_div_sq`: Chebyshev's inequality formulated with
  `evariance` without requiring the random variables to be L².
* `ProbabilityTheory.IndepFun.variance_add`: the variance of the sum of two independent
  random variables is the sum of the variances.
* `ProbabilityTheory.IndepFun.variance_sum`: the variance of a finite sum of pairwise
  independent random variables is the sum of the variances.
* `ProbabilityTheory.variance_le_sub_mul_sub`: the variance of a random variable `X` satisfying
  `a ≤ X ≤ b` almost everywhere is at most `(b - 𝔼 X) * (𝔼 X - a)`.
* `ProbabilityTheory.variance_le_sq_of_bounded`: the variance of a random variable `X` satisfying
  `a ≤ X ≤ b` almost everywhere is at most `((b - a) / 2) ^ 2`.
-/

@[expose] public section

open MeasureTheory Filter Finset

noncomputable section

open scoped MeasureTheory ProbabilityTheory ENNReal NNReal

namespace ProbabilityTheory
variable {Ω : Type*} {mΩ : SigmaAlgebra Ω} {X Y : Ω → ℝ} {μ : Measure Ω}

/-- The extended variance allows infinite second moments, with an integrable center. -/
def evariance (X : Ω → ℝ) (μ : Measure Ω) (h : Integrable X μ := by fun_prop) : ℝ≥0∞ :=
  ∫⁻ ω, ‖centered X μ h ω‖ₑ ^ 2 ∂μ

/-- Existence of both integrals defining the real variance. -/
structure VarianceExists (X : Ω → ℝ) (μ : Measure Ω) : Prop where
  integrable : Integrable X μ
  integrable_sq : Integrable (fun ω ↦ centered X μ integrable ω ^ 2) μ

namespace VarianceExists

theorem of_memLp [IsFiniteMeasure μ] (hX : MemLp X 2 μ) : VarianceExists X μ :=
  ⟨hX.integrable one_le_two, hX.centered.integrable_sq⟩

theorem memLp [IsFiniteMeasure μ] (h : VarianceExists X μ) : MemLp X 2 μ := by
  have hcen : MemLp (centered X μ h.integrable) 2 μ :=
    (memLp_two_iff_integrable_sq (h.integrable.aestronglyMeasurable.sub
      aestronglyMeasurable_const)).mpr h.integrable_sq
  simpa [centered, Pi.sub_def, Pi.add_def] using
    hcen.add (memLp_const (integral μ X h.integrable.bochnerIntegralExists))

theorem zero_measure : VarianceExists X (0 : Measure Ω) :=
  ⟨integrable_zero_measure, integrable_zero_measure⟩

theorem zero : VarianceExists 0 μ := by
  refine ⟨integrable_zero _ _ _, ?_⟩
  simp [centered, integral_zero']

theorem congr (h : VarianceExists X μ) (he : X =ᵐ[μ] Y) : VarianceExists Y μ :=
  ⟨h.integrable.congr he, h.integrable_sq.congr
    ((centered_congr he h.integrable).mono fun _ hx ↦ congrArg (· ^ 2) hx)⟩

theorem covariance_self (h : VarianceExists X μ) : CovarianceExists X X μ :=
  ⟨h.integrable, h.integrable, by
    simpa only [pow_two, Pi.mul_def] using h.integrable_sq⟩

theorem const_mul (h : VarianceExists X μ) (c : ℝ) : VarianceExists (fun ω ↦ c * X ω) μ := by
  refine ⟨h.integrable.const_mul c, ?_⟩
  rw [centered_const_mul c h.integrable]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  exact h.integrable_sq.const_mul _

theorem neg (h : VarianceExists X μ) : VarianceExists (-X) μ := by
  simpa [Pi.neg_def] using h.const_mul (-1)

end VarianceExists

theorem varianceExists_iff_memLp [IsFiniteMeasure μ] :
    VarianceExists X μ ↔ MemLp X 2 μ :=
  ⟨VarianceExists.memLp, VarianceExists.of_memLp⟩

/-- Supply a variance domain proof from local evidence or square integrability. -/
syntax (name := varianceExistsTac) "variance_exists" : tactic

macro_rules
  | `(tactic| variance_exists) => `(tactic| first
    | assumption
    | exact ProbabilityTheory.VarianceExists.zero
    | exact ProbabilityTheory.VarianceExists.zero_measure
    | exact ProbabilityTheory.VarianceExists.of_memLp (by assumption)
    | exact ProbabilityTheory.VarianceExists.of_memLp (by fun_prop)
    | fail "expected a mean and an integrable centered square")

/-- The integral of the squared centered variable. -/
@[wikidata Q175199]
def variance (X : Ω → ℝ) (μ : Measure Ω) (h : VarianceExists X μ := by variance_exists) : ℝ :=
  integral μ _ h.integrable_sq.bochnerIntegralExists

@[inherit_doc] scoped notation "eVar[" X "; " μ "]" => ProbabilityTheory.evariance X μ

/-- Extended variance with respect to the default measure. -/
scoped notation "eVar[" X "]" => eVar[X; MeasureTheory.MeasureSpace.volume]

@[inherit_doc] scoped notation "Var[" X "; " μ "]" => ProbabilityTheory.variance X μ

/-- Real variance with respect to the default measure. -/
scoped notation "Var[" X "]" => Var[X; MeasureTheory.MeasureSpace.volume]

lemma variance_eq_integral (h : VarianceExists X μ) :
    Var[X; μ] = integral μ
      (fun ω ↦ (X ω - integral μ X h.integrable.bochnerIntegralExists) ^ 2)
      h.integrable_sq.bochnerIntegralExists := rfl

theorem evariance_congr (h : X =ᵐ[μ] Y) (hX : Integrable X μ) :
    evariance X μ hX = evariance Y μ (hX.congr h) :=
  lintegral_congr_ae ((centered_congr h hX).mono fun _ he ↦ by simp [he])

theorem variance_congr (h : X =ᵐ[μ] Y) (hX : VarianceExists X μ := by variance_exists) :
    variance X μ hX = variance Y μ (hX.congr h) := by
  unfold variance
  exact integral_congr_ae ((centered_congr h hX.integrable).mono
    fun _ he ↦ congrArg (· ^ 2) he) hX.integrable_sq.bochnerIntegralExists

@[simp]
lemma evariance_zero_measure : evariance X (0 : Measure Ω) integrable_zero_measure = 0 := by
  simp [evariance]

@[simp]
lemma variance_zero_measure : variance X (0 : Measure Ω) .zero_measure = 0 :=
  integral_zero_measure _

theorem evariance_eq_lintegral_ofReal (hX : Integrable X μ) :
    evariance X μ hX = ∫⁻ ω, ENNReal.ofReal (centered X μ hX ω ^ 2) ∂μ := by
  simp [evariance, ← enorm_pow, Real.enorm_of_nonneg (sq_nonneg _)]

theorem VarianceExists.ofReal_variance (hX : VarianceExists X μ) :
    ENNReal.ofReal (variance X μ hX) = evariance X μ hX.integrable := by
  rw [evariance_eq_lintegral_ofReal]
  exact ofReal_integral_eq_lintegral_ofReal hX.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)

theorem evariance_lt_top [IsFiniteMeasure μ] (hX : MemLp X 2 μ) :
    evariance X μ (hX.integrable one_le_two) < ∞ := by
  rw [← (VarianceExists.of_memLp hX).ofReal_variance]
  exact ENNReal.ofReal_lt_top

lemma evariance_ne_top [IsFiniteMeasure μ] (hX : MemLp X 2 μ) :
    evariance X μ (hX.integrable one_le_two) ≠ ∞ := (evariance_lt_top hX).ne

theorem varianceExists_iff_evariance_lt_top (hX : Integrable X μ) :
    VarianceExists X μ ↔ evariance X μ hX < ∞ := by
  constructor
  · intro h
    rw [← h.ofReal_variance]
    exact ENNReal.ofReal_lt_top
  · rw [evariance_eq_lintegral_ofReal, lt_top_iff_ne_top]
    have hm : AEMeasurable (centered X μ hX) μ := hX.aemeasurable.sub_const _
    exact fun h ↦ ⟨hX, (lintegral_ofReal_ne_top_iff_integrable
      (hm.pow_const 2).aestronglyMeasurable (.of_forall fun _ ↦ sq_nonneg _)).mp h⟩

theorem evariance_lt_top_iff_memLp [IsFiniteMeasure μ] (hX : Integrable X μ) :
    evariance X μ hX < ∞ ↔ MemLp X 2 μ :=
  (varianceExists_iff_evariance_lt_top hX).symm.trans varianceExists_iff_memLp

lemma evariance_eq_top_iff [IsFiniteMeasure μ] (hX : Integrable X μ) :
    evariance X μ hX = ∞ ↔ ¬ MemLp X 2 μ := by simp [← evariance_lt_top_iff_memLp hX]

theorem evariance_eq_top [IsFiniteMeasure μ] (hX : Integrable X μ) (h : ¬MemLp X 2 μ) :
    evariance X μ hX = ∞ := (evariance_eq_top_iff hX).mpr h

theorem ofReal_variance [IsFiniteMeasure μ] (hX : MemLp X 2 μ) :
    ENNReal.ofReal (variance X μ (.of_memLp hX)) = evariance X μ (hX.integrable one_le_two) :=
  (VarianceExists.of_memLp hX).ofReal_variance

protected alias _root_.MeasureTheory.MemLp.evariance_lt_top := evariance_lt_top
protected alias _root_.MeasureTheory.MemLp.evariance_ne_top := evariance_ne_top
protected alias _root_.MeasureTheory.MemLp.ofReal_variance_eq := ofReal_variance

@[simp]
theorem evariance_zero : evariance 0 μ (integrable_zero _ _ _) = 0 := by
  simp [evariance, centered, integral_zero']

@[simp]
theorem variance_zero (μ : Measure Ω) : variance 0 μ .zero = 0 := by
  unfold variance
  apply integral_eq_zero_of_ae
  exact Eventually.of_forall fun _ ↦ by simp [centered, integral_zero']

theorem evariance_eq_zero_iff (hX : Integrable X μ) :
    evariance X μ hX = 0 ↔ X =ᵐ[μ] fun _ ↦ ∫ ω, X ω ∂μ := by
  simp [evariance, centered,
    lintegral_eq_zero_iff' ((hX.aemeasurable.sub_const _).enorm.pow_const _),
    EventuallyEq, sub_eq_zero]

/-- A random variable with zero variance is almost surely equal to its integral. -/
lemma ae_eq_integral_of_variance_eq_zero (hX : VarianceExists X μ) (h : variance X μ hX = 0) :
    ∀ᵐ ω ∂μ, X ω = integral μ X hX.integrable.bochnerIntegralExists := by
  apply (evariance_eq_zero_iff hX.integrable).mp
  rw [← hX.ofReal_variance, h, ENNReal.ofReal_zero]

lemma variance_of_integral_eq_zero (hX : VarianceExists X μ)
    (h : integral μ X hX.integrable.bochnerIntegralExists = 0) :
    variance X μ hX = integral μ (fun ω ↦ X ω ^ 2)
      (by simpa [centered, h] using hX.integrable_sq.bochnerIntegralExists) := by
  unfold variance
  exact integral_congr_ae (.of_forall fun _ ↦ by simp [centered, h])
    hX.integrable_sq.bochnerIntegralExists

theorem evariance_mul (c : ℝ) (X : Ω → ℝ) (μ : Measure Ω) (h : Integrable X μ) :
    evariance (fun ω ↦ c * X ω) μ (h.const_mul c) =
      ENNReal.ofReal (c ^ 2) * evariance X μ h := by
  rw [evariance, evariance, ← lintegral_const_mul' _ _ ENNReal.ofReal_lt_top.ne,
    centered_const_mul c h]
  congr with ω
  rw [Pi.smul_apply, smul_eq_mul, enorm_mul, mul_pow, ← enorm_pow,
    Real.enorm_of_nonneg (sq_nonneg _)]

lemma covariance_self (hX : VarianceExists X μ := by variance_exists) :
    covariance X X μ hX.covariance_self = variance X μ hX := by
  unfold covariance variance
  refine integral_congr_ae (.of_forall fun _ ↦ ?_)
    hX.covariance_self.integrable_mul.bochnerIntegralExists
  simp [sq]

@[simp]
theorem variance_nonneg (X : Ω → ℝ) (μ : Measure Ω)
    (hX : VarianceExists X μ := by variance_exists) : 0 ≤ variance X μ hX :=
  integral_nonneg (fun _ ↦ sq_nonneg _) hX.integrable_sq.bochnerIntegralExists

theorem VarianceExists.variance_eq_toReal (hX : VarianceExists X μ) :
    variance X μ hX = (evariance X μ hX.integrable).toReal := by
  rw [← hX.ofReal_variance, ENNReal.toReal_ofReal (variance_nonneg X μ hX)]

theorem variance_const_mul (c : ℝ) (X : Ω → ℝ) (μ : Measure Ω)
    (hX : VarianceExists X μ := by variance_exists) :
    variance (fun ω ↦ c * X ω) μ (hX.const_mul c) = c ^ 2 * variance X μ hX := by
  rw [(hX.const_mul c).variance_eq_toReal, evariance_mul c X μ hX.integrable,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ← hX.variance_eq_toReal]

theorem variance_mul_const (c : ℝ) (X : Ω → ℝ) (μ : Measure Ω)
    (hX : VarianceExists X μ := by variance_exists) :
    variance (fun ω ↦ X ω * c) μ (by simpa only [mul_comm c] using hX.const_mul c) =
      variance X μ hX * c ^ 2 := by
  simpa only [mul_comm c, mul_comm (c ^ 2)] using variance_const_mul c X μ hX

theorem variance_smul (c : ℝ) (X : Ω → ℝ) (μ : Measure Ω)
    (hX : VarianceExists X μ := by variance_exists) :
    variance (c • X) μ (hX.const_mul c) = c ^ 2 * variance X μ hX :=
  variance_const_mul c X μ hX

theorem variance_smul' {A : Type*} [CommSemiring A] [Algebra A ℝ] (c : A) (X : Ω → ℝ)
    (μ : Measure Ω) (hX : VarianceExists X μ := by variance_exists) :
    variance (c • X) μ (by
      rw [Pi.smul_def]
      simp only [Algebra.smul_def]
      exact hX.const_mul _) =
      c ^ 2 • variance X μ hX := by
  simpa only [Algebra.smul_def, map_pow, Pi.mul_def, Pi.algebraMap_apply] using
    variance_const_mul (algebraMap A ℝ c) X μ hX

theorem variance_eq_sub [IsProbabilityMeasure μ] (hX : MemLp X 2 μ) :
    variance X μ (.of_memLp hX) =
      integral μ (fun ω ↦ X ω ^ 2) hX.integrable_sq.bochnerIntegralExists -
      (integral μ X (hX.integrable one_le_two).bochnerIntegralExists) ^ 2 := by
  rw [← covariance_self (.of_memLp hX), covariance_eq_sub hX hX]
  simp [sq, Pi.mul_def]

lemma variance_add_const [IsProbabilityMeasure μ] (hX : VarianceExists X μ) (c : ℝ) :
    variance (fun ω ↦ X ω + c) μ (.of_memLp (hX.memLp.add (memLp_const c))) =
      variance X μ hX := by
  unfold variance
  refine integral_congr_ae ?_ (VarianceExists.of_memLp (hX.memLp.add
    (memLp_const c))).integrable_sq.bochnerIntegralExists
  simp [centered, integral_add hX.integrable.bochnerIntegralExists
    (integrable_const c).bochnerIntegralExists]

lemma variance_const_add [IsProbabilityMeasure μ] (hX : VarianceExists X μ) (c : ℝ) :
    variance (fun ω ↦ c + X ω) μ (.of_memLp ((memLp_const c).add hX.memLp)) =
      variance X μ hX := by
  simpa only [add_comm c] using variance_add_const hX c

lemma variance_fun_neg (hX : VarianceExists X μ := by variance_exists) :
    variance (fun ω ↦ -X ω) μ hX.neg = variance X μ hX := by
  simpa using variance_const_mul (-1) X μ hX

lemma variance_neg (hX : VarianceExists X μ := by variance_exists) :
    variance (-X) μ hX.neg = variance X μ hX := variance_fun_neg hX

lemma variance_sub_const [IsProbabilityMeasure μ] (hX : VarianceExists X μ) (c : ℝ) :
    variance (fun ω ↦ X ω - c) μ (.of_memLp (hX.memLp.sub (memLp_const c))) = variance X μ hX := by
  simpa only [sub_eq_add_neg] using variance_add_const hX (-c)

lemma variance_const_sub [IsProbabilityMeasure μ] (hX : VarianceExists X μ) (c : ℝ) :
    variance (fun ω ↦ c - X ω) μ (.of_memLp ((memLp_const c).sub hX.memLp)) = variance X μ hX := by
  simpa only [sub_eq_add_neg, Pi.neg_apply] using
    (variance_const_add hX.neg c).trans (variance_neg hX)

theorem VarianceExists.centered_memLp (h : VarianceExists X μ) :
    MemLp (centered X μ h.integrable) 2 μ :=
  (memLp_two_iff_integrable_sq (h.integrable.aestronglyMeasurable.sub
    aestronglyMeasurable_const)).mpr h.integrable_sq

theorem VarianceExists.covariance (hx : VarianceExists X μ) (hy : VarianceExists Y μ) :
    CovarianceExists X Y μ :=
  ⟨hx.integrable, hy.integrable, hx.centered_memLp.integrable_mul hy.centered_memLp⟩

theorem VarianceExists.add (hx : VarianceExists X μ) (hy : VarianceExists Y μ) :
    VarianceExists (X + Y) μ := by
  refine ⟨hx.integrable.add hy.integrable, ?_⟩
  rw [centered_add hx.integrable hy.integrable]
  exact (hx.centered_memLp.add hy.centered_memLp).integrable_sq

theorem VarianceExists.sub (hx : VarianceExists X μ) (hy : VarianceExists Y μ) :
    VarianceExists (X - Y) μ := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma variance_add_of_exists (hx : VarianceExists X μ) (hy : VarianceExists Y μ) :
    variance (X + Y) μ (hx.add hy) =
      variance X μ hx + 2 * covariance X Y μ (hx.covariance hy) + variance Y μ hy := by
  rw [← covariance_self (hx.add hy), covariance_add_left_of_exists
    (hx.covariance (hx.add hy)) (hy.covariance (hx.add hy)),
    covariance_comm X (X + Y) (hx.covariance (hx.add hy)),
    covariance_comm Y (X + Y) (hy.covariance (hx.add hy)),
    covariance_add_left_of_exists hx.covariance_self (hy.covariance hx),
    covariance_add_left_of_exists (hx.covariance hy) hy.covariance_self,
    covariance_self hx, covariance_self hy, covariance_comm Y X (hy.covariance hx)]
  ring

lemma variance_add [IsFiniteMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    variance (X + Y) μ (.of_memLp (hX.add hY)) = Var[X; μ] + 2 * cov[X, Y; μ] + Var[Y; μ] :=
  variance_add_of_exists (.of_memLp hX) (.of_memLp hY)

lemma variance_fun_add [IsFiniteMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    variance (fun ω ↦ X ω + Y ω) μ (.of_memLp (hX.add hY)) =
      Var[X; μ] + 2 * cov[X, Y; μ] + Var[Y; μ] := variance_add hX hY

lemma variance_sub [IsFiniteMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    variance (X - Y) μ (.of_memLp (hX.sub hY)) = Var[X; μ] - 2 * cov[X, Y; μ] + Var[Y; μ] := by
  have h := variance_add hX hY.neg
  rw [variance_neg (.of_memLp hY), covariance_neg_right (.of_memLp hX hY)] at h
  simpa only [sub_eq_add_neg, mul_neg] using h

lemma variance_fun_sub [IsFiniteMeasure μ] (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    variance (fun ω ↦ X ω - Y ω) μ (.of_memLp (hX.sub hY)) =
      Var[X; μ] - 2 * cov[X, Y; μ] + Var[Y; μ] := variance_sub hX hY

section Sum

variable {ι : Type*} {s : Finset ι} {X : ι → Ω → ℝ}

theorem VarianceExists.sum (h : ∀ i ∈ s, VarianceExists (X i) μ) :
    VarianceExists (∑ i ∈ s, X i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

lemma variance_sum' [IsFiniteMeasure μ] (hX : ∀ i ∈ s, MemLp (X i) 2 μ) :
    variance (∑ i ∈ s, X i) μ (.of_memLp (memLp_finsetSum' s hX)) =
      ∑ i ∈ s.attach, ∑ j ∈ s.attach,
        covariance (X i) (X j) μ (.of_memLp (hX _ i.property) (hX _ j.property)) :=
  (covariance_self (.of_memLp (memLp_finsetSum' s hX))).symm.trans (covariance_sum_sum' hX hX)

lemma variance_sum [IsFiniteMeasure μ] [Fintype ι] (hX : ∀ i, MemLp (X i) 2 μ) :
    variance (∑ i, X i) μ (.of_memLp (memLp_finsetSum' _ (fun _ _ ↦ hX _))) =
      ∑ i, ∑ j, covariance (X i) (X j) μ (.of_memLp (hX i) (hX j)) :=
  (covariance_self (.of_memLp (memLp_finsetSum' _ (fun _ _ ↦ hX _)))).symm.trans
    (covariance_sum_sum hX hX)

lemma variance_fun_sum' [IsFiniteMeasure μ] (hX : ∀ i ∈ s, MemLp (X i) 2 μ) :
    variance (fun ω ↦ ∑ i ∈ s, X i ω) μ (.of_memLp (memLp_finsetSum s hX)) =
      ∑ i ∈ s.attach, ∑ j ∈ s.attach,
        covariance (X i) (X j) μ (.of_memLp (hX _ i.property) (hX _ j.property)) := by
  refine Eq.trans ?_ (variance_sum' hX)
  exact variance_congr (.of_forall fun ω ↦ (Finset.sum_apply ω s X).symm)
    (.of_memLp (memLp_finsetSum s hX))

lemma variance_fun_sum [IsFiniteMeasure μ] [Fintype ι] (hX : ∀ i, MemLp (X i) 2 μ) :
    variance (fun ω ↦ ∑ i, X i ω) μ (.of_memLp (memLp_finsetSum _ (fun _ _ ↦ hX _))) =
      ∑ i, ∑ j, covariance (X i) (X j) μ (.of_memLp (hX i) (hX j)) := by
  refine Eq.trans ?_ (variance_sum hX)
  exact variance_congr (.of_forall fun ω ↦ (Finset.sum_apply ω Finset.univ X).symm)
    (.of_memLp (memLp_finsetSum _ (fun _ _ ↦ hX _)))

end Sum

theorem VarianceExists.of_covariance_self (h : CovarianceExists X X μ) :
    VarianceExists X μ :=
  ⟨h.integrable_left, by simpa only [Pi.mul_def, pow_two] using h.integrable_mul⟩

lemma VarianceExists.comp {Ω' : Type*} {m' : SigmaAlgebra Ω'} {ν : Measure Ω'}
    {Z : Ω' → Ω} (hZ : AEMeasurable Z ν) (h : VarianceExists X (ν.map Z hZ)) :
    VarianceExists (X ∘ Z) ν :=
  .of_covariance_self (h.covariance_self.comp hZ)

lemma variance_map {Ω' : Type*} {m' : SigmaAlgebra Ω'} {ν : Measure Ω'}
    {Z : Ω' → Ω} (hZ : AEMeasurable Z ν) (h : VarianceExists X (ν.map Z hZ)) :
    variance X (ν.map Z hZ) h = variance (X ∘ Z) ν (h.comp hZ) := by
  rw [← covariance_self h, ← covariance_self (h.comp hZ)]
  exact covariance_map hZ h.covariance_self

lemma variance_map_equiv {Ω' : Type*} {m' : SigmaAlgebra Ω'} {ν : Measure Ω'}
    (X : Ω → ℝ) (Z : Ω' ≃ᵐ Ω) (h : VarianceExists X (ν.map Z)) :
    variance X (ν.map Z) h = variance (X ∘ Z) ν (h.comp Z.measurable.aemeasurable) :=
  variance_map Z.measurable.aemeasurable h

theorem VarianceExists.map_id (hX : VarianceExists X μ) :
    VarianceExists id (μ.map X hX.integrable.aemeasurable) := by
  have hm := hX.integrable.aemeasurable
  have hi : Integrable id (μ.map X hm) :=
    (integrable_map_measure hm aestronglyMeasurable_id).mpr hX.integrable
  refine ⟨hi, (integrable_map_measure hm ?_).mpr ?_⟩
  · unfold centered
    fun_prop
  · change Integrable (fun ω ↦ (centered id (μ.map X hm) hi ∘ X) ω ^ 2) μ
    rw [← centered_comp hm hi]
    exact hX.integrable_sq

lemma variance_id_map (hX : VarianceExists X μ) :
    variance id (μ.map X hX.integrable.aemeasurable) hX.map_id = variance X μ hX :=
  variance_map hX.integrable.aemeasurable hX.map_id

theorem variance_le_expectation_sq [IsProbabilityMeasure μ] (hX : MemLp X 2 μ) :
    variance X μ (.of_memLp hX) ≤
      integral μ (fun ω ↦ X ω ^ 2) hX.integrable_sq.bochnerIntegralExists :=
  (variance_eq_sub hX).trans_le (sub_le_self _ (sq_nonneg _))


@[simp]
lemma variance_dirac [MeasurableSingletonClass Ω] (x : Ω) :
    variance X (Measure.dirac x) ⟨integrable_dirac (by finiteness),
      integrable_dirac (by finiteness)⟩ = 0 := by
  unfold variance
  rw [integral_dirac]
  simp [centered, integral_dirac]

theorem _root_.MeasureTheory.MeasurePreserving.varianceExists_comp {Ω' : Type*}
    {mΩ' : SigmaAlgebra Ω'} {ν : Measure Ω'} {X : Ω → Ω'}
    (hX : MeasurePreserving X μ ν) {f : Ω' → ℝ} (hf : VarianceExists f ν) :
    VarianceExists (f ∘ X) μ :=
  VarianceExists.comp hX.aemeasurable (by rwa [hX.map_eq])

lemma _root_.MeasureTheory.MeasurePreserving.variance_fun_comp {Ω' : Type*}
    {mΩ' : SigmaAlgebra Ω'} {ν : Measure Ω'} {X : Ω → Ω'}
    (hX : MeasurePreserving X μ ν) {f : Ω' → ℝ} (hf : VarianceExists f ν) :
    variance (fun ω ↦ f (X ω)) μ (hX.varianceExists_comp hf) = variance f ν hf := by
  have he := variance_map hX.aemeasurable (X := f) (by rwa [hX.map_eq])
  simpa only [hX.map_eq, Function.comp_def] using he.symm

theorem evariance_def' [IsProbabilityMeasure μ] (hX : Integrable X μ) :
    evariance X μ hX =
      ENNReal.monus (∫⁻ ω, ‖X ω‖ₑ ^ 2 ∂μ) (ENNReal.ofReal ((∫ ω, X ω ∂μ) ^ 2)) := by
  by_cases hℒ : MemLp X 2 μ
  · rw [← ofReal_variance hℒ, variance_eq_sub hℒ, ENNReal.ofReal_monus _ (sq_nonneg _)]
    congr 1
    rw [ofReal_integral_eq_lintegral_ofReal hℒ.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
    simp [← enorm_pow, Real.enorm_of_nonneg (sq_nonneg _)]
  · symm
    rw [evariance_eq_top hX hℒ, ENNReal.monus_eq_top_iff]
    refine ⟨?_, ENNReal.ofReal_ne_top⟩
    rw [MemLp, not_and] at hℒ
    specialize hℒ hX.1
    simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top, not_lt,
      top_le_iff, ENNReal.toReal_ofNat, ENNReal.rpow_eq_top_iff, or_iff_not_imp_left,
      not_and_or] at hℒ
    simpa only [ENNReal.rpow_two] using (hℒ (fun _ ↦ by positivity)).1

/-- **Chebyshev's inequality** for extended variance, including the infinite case. -/
theorem meas_ge_le_evariance_div_sq (hX : Integrable X μ) {c : ℝ≥0}
    (hc : c ≠ 0) : μ {ω | ↑c ≤ |X ω - ∫ x, X x ∂μ|} ≤
      ENNReal.div (evariance X μ hX) ((c : ℝ≥0∞) ^ 2)
        ⟨pow_ne_zero _ (ENNReal.coe_ne_zero.2 hc), Or.inr (by finiteness)⟩ := by
  have A : (c : ℝ≥0∞) ≠ 0 := by rwa [Ne, ENNReal.coe_eq_zero]
  have B : AEStronglyMeasurable (fun _ : Ω => ∫ ω, X ω ∂μ) μ := aestronglyMeasurable_const
  convert!
      meas_ge_le_mul_pow_eLpNorm_enorm μ two_ne_zero ENNReal.ofNat_ne_top (hX.1.sub B) A (by simp)
    using 1
  · norm_cast
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, Pi.sub_apply]
  rw [ENNReal.div_eq_mul_inv, ENNReal.inv_pow, mul_comm, ENNReal.rpow_two]
  congr
  simp_rw [← ENNReal.rpow_mul,
    div_mul_cancel₀ (1 : ℝ) (hb := (two_ne_zero : (2 : ℝ) ≠ 0).isUnit),
    ENNReal.rpow_two, ENNReal.rpow_one, evariance, centered]

/-- **Chebyshev's inequality** for a variable with finite variance. -/
theorem meas_ge_le_variance_div_sq (hX : VarianceExists X μ) {c : ℝ}
    (hc : 0 < c) :
    μ {ω | c ≤ |X ω - integral μ X hX.integrable.bochnerIntegralExists|} ≤
      ENNReal.ofReal (variance X μ hX / c ^ 2) := by
  rw [ENNReal.ofReal_div_of_pos (sq_pos_of_ne_zero hc.ne.symm), hX.ofReal_variance,
    ENNReal.div_eq_mul_inv]
  have h := meas_ge_le_evariance_div_sq hX.integrable (c := c.toNNReal) (by simp [hc])
  rw [ENNReal.div_eq_mul_inv] at h
  convert! h using 1
  · simp
  · rw [ENNReal.ofReal_pow hc.le]
    rfl

/-- Independent variables add their variances. -/
theorem IndepFun.variance_add (hX : VarianceExists X μ) (hY : VarianceExists Y μ)
    (h : X ⟂ᵢ[μ] Y) : variance (X + Y) μ (hX.add hY) = variance X μ hX + variance Y μ hY := by
  rw [variance_add_of_exists hX hY, h.covariance_eq_zero (hX.covariance hY), mul_zero, add_zero]

lemma IndepFun.variance_fun_add (hX : VarianceExists X μ) (hY : VarianceExists Y μ)
    (h : X ⟂ᵢ[μ] Y) :
    variance (fun ω ↦ X ω + Y ω) μ (hX.add hY) = variance X μ hX + variance Y μ hY :=
  h.variance_add hX hY

/-- Pairwise independent variables add their variances over a finite set of indices. -/
theorem IndepFun.variance_sum {ι : Type*} {X : ι → Ω → ℝ} {s : Finset ι}
    (hs : ∀ i ∈ s, VarianceExists (X i) μ)
    (h : Set.Pairwise ↑s fun i j ↦ X i ⟂ᵢ[μ] X j) :
    variance (∑ i ∈ s, X i) μ (.sum hs) =
      ∑ i ∈ s.attach, variance (X i) μ (hs _ i.property) := by
  classical
  let Y (i : s) := centered (X i) μ (hs _ i.property).integrable
  let C (i j : s) := covariance (X i) (X j) μ ((hs _ i.property).covariance (hs _ j.property))
  have hrow (i : s) : HasBochnerIntegral (Y i * ∑ j ∈ s.attach, Y j)
      (variance (X i) μ (hs _ i.property)) μ := by
    have hsum := HasBochnerIntegral.sum (s := s.attach) (u := fun j ↦ Y i * Y j) (z := C i)
      (fun j _ ↦ hasBochnerIntegral_integral
        ((hs _ i.property).covariance (hs _ j.property)).integrable_mul.bochnerIntegralExists)
    rw [← Finset.mul_sum, Finset.sum_eq_single_of_mem (f := C i) i
      (Finset.mem_attach _ i)] at hsum
    · rw [show C i i = _ from covariance_self (hs _ i.property)] at hsum
      exact hsum
    · intro j _ hji
      exact (h i.property j.property (fun hij ↦ hji (Subtype.ext hij.symm))).covariance_eq_zero
        ((hs _ i.property).covariance (hs _ j.property))
  have hsum := HasBochnerIntegral.sum (s := s.attach)
    (u := fun i ↦ Y i * ∑ j ∈ s.attach, Y j)
    (z := fun i ↦ variance (X i) μ (hs _ i.property)) (fun i _ ↦ hrow i)
  rw [← Finset.sum_mul] at hsum
  unfold variance
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  refine hsum.congr (.of_forall fun ω ↦ ?_)
  rw [centered_sum (fun i hi ↦ (hs i hi).integrable), Pi.mul_apply]
  simp only [Y, sq]

lemma variance_sum_pi {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    {mΩ : ∀ i, SigmaAlgebra (Ω i)} {μ : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (μ i)] {X : Π i, Ω i → ℝ}
    (h : ∀ i, MemLp (X i) 2 (μ i)) :
    variance (∑ i, fun ω : ∀ j, Ω j ↦ X i (ω i)) (Measure.pi μ)
      (VarianceExists.sum (X := fun i (ω : ∀ j, Ω j) ↦ X i (ω i)) (s := Finset.univ)
        fun i _ ↦ .of_memLp ((h i).comp_measurePreserving (measurePreserving_eval μ i))) =
        ∑ i, variance (X i) (μ i) (.of_memLp (h i)) := by
  have hs (i : ι) : VarianceExists (fun ω ↦ X i (ω i)) (Measure.pi μ) :=
    .of_memLp ((h i).comp_measurePreserving (measurePreserving_eval μ i))
  refine (IndepFun.variance_sum (X := fun i (ω : ∀ j, Ω j) ↦ X i (ω i))
    (s := Finset.univ) (fun i _ ↦ hs i)
    (fun i _ j _ hij ↦ (iIndepFun_pi fun i ↦ (h i).aemeasurable).indepFun hij)).trans ?_
  rw [Finset.sum_attach (f := fun i ↦ variance _ _ (hs i))]
  exact Finset.sum_congr rfl fun i _ ↦
    (measurePreserving_eval μ i).variance_fun_comp (.of_memLp (h i))

/-- **The Bhatia–Davis inequality on variance**. -/
lemma variance_le_sub_mul_sub [IsProbabilityMeasure μ] {a b : ℝ}
    (h : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) (hX : AEMeasurable X μ) :
    let hi := Integrable.of_mem_Icc a b hX h
    variance X μ (.of_memLp (memLp_of_bounded h hX.aestronglyMeasurable 2)) ≤
      (b - integral μ X hi.bochnerIntegralExists) *
        (integral μ X hi.bochnerIntegralExists - a) := by
  intro hi
  have h₂ := memLp_of_bounded h hX.aestronglyMeasurable 2
  rw [variance_eq_sub h₂]
  have hlin := ((hasBochnerIntegral_integral hi.bochnerIntegralExists).smul (a + b)).sub
    (hasBochnerIntegral_const (μ := μ) (a * b))
  rw [probReal_univ, one_smul, smul_eq_mul] at hlin
  have hle := (hasBochnerIntegral_integral h₂.integrable_sq.bochnerIntegralExists).mono hlin
    (h.mono fun ω hω ↦ by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [mul_nonneg (sub_nonneg.mpr hω.1) (sub_nonneg.mpr hω.2)])
  linarith

/-- **Popoviciu's inequality on variances**. -/
lemma variance_le_sq_of_bounded [IsProbabilityMeasure μ] {a b : ℝ}
    (h : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) (hX : AEMeasurable X μ) :
    variance X μ (.of_memLp (memLp_of_bounded h hX.aestronglyMeasurable 2)) ≤
      ((b - a) / 2) ^ 2 := by
  have hi := Integrable.of_mem_Icc a b hX h
  refine (variance_le_sub_mul_sub h hX).trans ?_
  nlinarith [sq_nonneg (integral μ X hi.bochnerIntegralExists - (b + a) / 2)]

section Prod

variable {Ω' : Type*} {mΩ' : SigmaAlgebra Ω'} {ν : Measure Ω'}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {Y : Ω' → ℝ}

lemma variance_add_prod (hfμ : MemLp X 2 μ) (hgν : MemLp Y 2 ν) :
    variance (fun p ↦ X p.1 + Y p.2) (μ.prod ν) (.add
      (.of_memLp (by simpa only [Measure.prod_eq_productBySections μ ν] using hfμ.comp_fst ν))
      (.of_memLp (by simpa only [Measure.prod_eq_productBySections μ ν] using hgν.comp_snd μ))) =
      Var[X; μ] + Var[Y; ν] := by
  have hfst : VarianceExists (fun p ↦ X p.1) (μ.prod ν) :=
    .of_memLp (by simpa only [Measure.prod_eq_productBySections μ ν] using hfμ.comp_fst ν)
  have hsnd : VarianceExists (fun p ↦ Y p.2) (μ.prod ν) :=
    .of_memLp (by simpa only [Measure.prod_eq_productBySections μ ν] using hgν.comp_snd μ)
  refine ((indepFun_prod₀ hfμ.aemeasurable hgν.aemeasurable).variance_fun_add
    hfst hsnd).trans (congrArg₂ (· + ·) ?_ ?_)
  · simpa only [Measure.prod_eq_productBySections μ ν] using
      (measurePreserving_fst (μ := μ) (ν := ν)).variance_fun_comp (.of_memLp hfμ)
  · simpa only [Measure.prod_eq_productBySections μ ν] using
      (measurePreserving_snd (μ := μ) (ν := ν)).variance_fun_comp (.of_memLp hgν)

end Prod

section NormedSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {mE : SigmaAlgebra E}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {mF : SigmaAlgebra F}
  {μ : Measure E} [IsProbabilityMeasure μ] {ν : Measure F} [IsProbabilityMeasure ν]

theorem VarianceExists.dual_prod {L : StrongDual ℝ (E × F)}
    (hLμ : MemLp (L.comp (.inl ℝ E F)) 2 μ) (hLν : MemLp (L.comp (.inr ℝ E F)) 2 ν) :
    VarianceExists L (μ.prod ν) := by
  have h₁ : MemLp (fun p ↦ L.comp (.inl ℝ E F) p.1) 2 (μ.prod ν) := by
    simpa only [Measure.prod_eq_productBySections μ ν] using hLμ.comp_fst ν
  have h₂ : MemLp (fun p ↦ L.comp (.inr ℝ E F) p.2) 2 (μ.prod ν) := by
    simpa only [Measure.prod_eq_productBySections μ ν] using hLν.comp_snd μ
  exact (VarianceExists.of_memLp (h₁.add h₂)).congr
    (Eventually.of_forall fun x ↦ L.comp_inl_add_comp_inr x)

lemma variance_dual_prod' {L : StrongDual ℝ (E × F)}
    (hLμ : MemLp (L.comp (.inl ℝ E F)) 2 μ) (hLν : MemLp (L.comp (.inr ℝ E F)) 2 ν) :
    variance L (μ.prod ν) (.dual_prod hLμ hLν) =
      Var[L.comp (.inl ℝ E F); μ] + Var[L.comp (.inr ℝ E F); ν] := by
  refine Eq.trans ?_ (variance_add_prod hLμ hLν)
  exact variance_congr (Eventually.of_forall fun x ↦ (L.comp_inl_add_comp_inr x).symm)
    (.dual_prod hLμ hLν)

lemma variance_dual_prod {L : StrongDual ℝ (E × F)} (hLμ : MemLp id 2 μ) (hLν : MemLp id 2 ν) :
    let h₁ := (L.comp (.inl ℝ E F)).comp_memLp' hLμ
    let h₂ := (L.comp (.inr ℝ E F)).comp_memLp' hLν
    variance L (μ.prod ν) (.dual_prod h₁ h₂) =
      variance (L.comp (.inl ℝ E F)) μ (.of_memLp h₁) +
        variance (L.comp (.inr ℝ E F)) ν (.of_memLp h₂) :=
  variance_dual_prod' (ContinuousLinearMap.comp_memLp' _ hLμ)
    (ContinuousLinearMap.comp_memLp' _ hLν)

end NormedSpace

end ProbabilityTheory
