/-
Copyright (c) 2022 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Probability.IdentDistrib
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Holder
import Mathlib.Probability.Independence.Integration

/-!
# Moments and moment-generating functions

* `moment X p μ h` integrates the power `X ^ p`, with `h` proving its integrability.
* `centralMoment X p μ h` integrates the corresponding centered power for positive orders.
  `CentralMomentExists` requires a mean only at positive orders. At order zero both moments
  equal the total mass of the finite measure even if the mean does not exist.
* `mgf X μ t h` integrates the exponential at the parameter `t`. The proof `h` establishes
  integrability of this exponential. `MgfEq` compares both the domains and the values.
* `cgf X μ t h hpos` is the logarithm of the MGF at a parameter where it is positive.
  The zero measure has an identically zero MGF and has no real-valued CGF.

## Main results

* `IndepFun.mgf_add` and `IndepFun.cgf_add` give the product and sum laws for independent
  random variables. Integrability of the two exponentials implies integrability for the sum.
* `measure_ge_le_exp_cgf` and `measure_le_le_exp_cgf` give Chernoff bounds on the upper and
  lower tails. The corresponding `measure_ge_le_exp_mul_mgf` and `measure_le_le_exp_mul_mgf`
  bounds apply even when the MGF vanishes.
-/

@[expose] public section


open MeasureTheory Filter Finset Real

noncomputable section

open scoped MeasureTheory ProbabilityTheory ENNReal NNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} {m : SigmaAlgebra Ω} {X : Ω → ℝ} {p : ℕ} {μ : Measure Ω}

/-- The integral of the pointwise power, on its exact integrability domain. -/
def moment (X : Ω → ℝ) (p : ℕ) (μ : Measure Ω) (h : Integrable (X ^ p) μ) : ℝ :=
  integral μ _ h.bochnerIntegralExists

lemma moment_def (X : Ω → ℝ) (p : ℕ) (μ : Measure Ω) (h : Integrable (X ^ p) μ) :
    moment X p μ h = ∫ x, (X ^ p) x ∂μ :=
  rfl

/-- At order zero only the mass is needed. At each positive order the mean must exist
and the corresponding centered power must be integrable. -/
def CentralMomentExists (X : Ω → ℝ) (p : ℕ) (μ : Measure Ω) : Prop :=
  match p with
  | 0 => IsFiniteMeasure μ
  | n + 1 => ∃ h : Integrable X μ,
      Integrable (fun ω ↦ (X ω - integral μ X h.bochnerIntegralExists) ^ (n + 1)) μ

/-- The central moment of order `p`, using the integral of `X` as the center at positive order. -/
def centralMoment (X : Ω → ℝ) (p : ℕ) (μ : Measure Ω) (h : CentralMomentExists X p μ) : ℝ :=
  match p with
  | 0 => μ.real Set.univ
  | _ + 1 => integral μ _ h.choose_spec.bochnerIntegralExists

lemma centralMoment_succ (n : ℕ) (h : CentralMomentExists X (n + 1) μ) :
    centralMoment X (n + 1) μ h = integral μ
      (fun ω ↦ (X ω - integral μ X h.choose.bochnerIntegralExists) ^ (n + 1))
      h.choose_spec.bochnerIntegralExists := rfl

@[simp]
lemma moment_order_zero (X : Ω → ℝ) (μ : Measure Ω) [IsFiniteMeasure μ] :
    moment X 0 μ (by rw [pow_zero]; exact integrable_const (1 : ℝ)) = μ.real Set.univ := by
  simp [moment_def]

@[simp]
lemma centralMoment_order_zero (X : Ω → ℝ) (μ : Measure Ω) [IsFiniteMeasure μ] :
    centralMoment X 0 μ (show IsFiniteMeasure μ from inferInstance) = μ.real Set.univ := rfl

@[simp]
theorem moment_zero (hp : p ≠ 0) :
    moment 0 p μ (by simp [zero_pow hp]) = 0 := by simp [moment_def, zero_pow hp]

@[simp]
lemma moment_zero_measure : moment X p (0 : Measure Ω) integrable_zero_measure = 0 := by
  simp [moment_def]

theorem CentralMomentExists.zero_fun (hp : p ≠ 0) :
    CentralMomentExists (0 : Ω → ℝ) p μ := by
  cases p with
  | zero => exact (hp rfl).elim
  | succ n =>
    refine ⟨integrable_zero _ _ _, ?_⟩
    simp [integral_zero']

@[simp]
theorem centralMoment_zero (hp : p ≠ 0) :
    centralMoment 0 p μ (.zero_fun hp) = 0 := by
  cases p with
  | zero => exact (hp rfl).elim
  | succ n => simp [centralMoment_succ, integral_zero']

lemma moment_one (h : Integrable X μ) :
    moment X 1 μ (by simpa using h) = ∫ x, X x ∂μ := by simp [moment_def]

theorem CentralMomentExists.zero_measure : CentralMomentExists X p (0 : Measure Ω) := by
  cases p with
  | zero => exact (inferInstance : IsFiniteMeasure (0 : Measure Ω))
  | succ n => exact ⟨integrable_zero_measure, integrable_zero_measure⟩

@[simp]
lemma centralMoment_zero_measure : centralMoment X p (0 : Measure Ω) .zero_measure = 0 := by
  cases p with
  | zero => simp [centralMoment, measureReal_def]
  | succ n => simp [centralMoment_succ]

theorem CentralMomentExists.one [IsFiniteMeasure μ] (h : Integrable X μ) :
    CentralMomentExists X 1 μ :=
  ⟨h, by simp only [zero_add, pow_one]; exact h.sub (integrable_const _)⟩

theorem centralMoment_one' [IsFiniteMeasure μ] (h_int : Integrable X μ) :
    centralMoment X 1 μ (.one h_int) = (1 - μ.real Set.univ) * ∫ x, X x ∂μ := by
  rw [centralMoment_succ]
  simp only [zero_add, pow_one]
  have he := integral_sub h_int.bochnerIntegralExists
    (integrable_const (μ := μ) (integral μ X h_int.bochnerIntegralExists)).bochnerIntegralExists
  simp only [Pi.sub_def] at he
  rw [he]
  simp only [sub_mul, integral_const, smul_eq_mul, one_mul]

@[simp]
theorem centralMoment_one [IsZeroOrProbabilityMeasure μ] (h_int : Integrable X μ) :
    centralMoment X 1 μ (.one h_int) = 0 := by
  rw [centralMoment_one' h_int]
  rcases eq_zero_or_isProbabilityMeasure μ with rfl | h <;> simp

lemma centralMoment_two_eq_variance (h : CentralMomentExists X 2 μ) :
    centralMoment X 2 μ h = variance X μ ⟨h.choose, h.choose_spec⟩ := rfl

/-- A.e. equality preserves the exact domain of the central moment. -/
lemma CentralMomentExists.congr {Y : Ω → ℝ} (h : CentralMomentExists X p μ) (hXY : X =ᵐ[μ] Y) :
    CentralMomentExists Y p μ := by
  cases p with
  | zero => exact h
  | succ n =>
    obtain ⟨hx, hp⟩ := h
    refine ⟨hx.congr hXY, ?_⟩
    rw [← integral_congr_ae hXY hx.bochnerIntegralExists]
    exact hp.congr (hXY.mono fun _ h ↦ by simp [h])

lemma centralMoment_congr_ae {Y : Ω → ℝ} (hXY : X =ᵐ[μ] Y) (h : CentralMomentExists X p μ) :
    centralMoment X p μ h = centralMoment Y p μ (h.congr hXY) := by
  cases p with
  | zero => rfl
  | succ n =>
    rw [centralMoment_succ, centralMoment_succ]
    refine integral_congr_ae ?_ h.choose_spec.bochnerIntegralExists
    filter_upwards [hXY] with ω he
    simp only [he, integral_congr_ae hXY h.choose.bochnerIntegralExists]

section MomentGeneratingFunction

variable {t : ℝ}

/-- The moment-generating function evaluated at a parameter of exponential integrability. -/
def mgf (X : Ω → ℝ) (μ : Measure Ω) (t : ℝ)
    (h : Integrable (fun ω ↦ exp (t * X ω)) μ) : ℝ :=
  integral μ _ h.bochnerIntegralExists

lemma mgf_eq_integral (h : Integrable (fun ω ↦ exp (t * X ω)) μ) :
    mgf X μ t h = ∫ ω, exp (t * X ω) ∂μ :=
  rfl

/-- The real cumulant-generating function is the logarithm of the positive MGF. -/
def cgf (X : Ω → ℝ) (μ : Measure Ω) (t : ℝ)
    (h : Integrable (fun ω ↦ exp (t * X ω)) μ) (hpos : 0 < mgf X μ t h) : ℝ :=
  log (⟨mgf X μ t h, hpos⟩ : Set.Ioi (0 : ℝ)).val

lemma cgf_eq_log_mgf (h : Integrable (fun ω ↦ exp (t * X ω)) μ)
    (hpos : 0 < mgf X μ t h) : cgf X μ t h hpos = log (mgf X μ t h) := rfl

@[simp]
theorem mgf_zero_measure : mgf X (0 : Measure Ω) t integrable_zero_measure = 0 := by
  simp [mgf_eq_integral]

lemma mgf_eq_lintegral (h : Integrable (fun ω ↦ exp (t * X ω)) μ) :
    mgf X μ t h = (∫⁻ ω, ENNReal.ofReal (exp (t * X ω)) ∂μ).toReal :=
  integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ (exp_pos _).le) h

theorem mgf_nonneg (h : Integrable (fun ω ↦ exp (t * X ω)) μ) : 0 ≤ mgf X μ t h := by
  rw [mgf_eq_integral]
  exact integral_nonneg (fun _ ↦ (exp_pos _).le)

theorem mgf_pos' (hμ : μ ≠ 0) (h_int_X : Integrable (fun ω => exp (t * X ω)) μ) :
    0 < mgf X μ t h_int_X := by
  rw [mgf_eq_integral]
  have : NeZero μ := ⟨hμ⟩
  exact integral_exp_pos h_int_X

theorem mgf_pos [IsProbabilityMeasure μ] (h_int_X : Integrable (fun ω => exp (t * X ω)) μ) :
    0 < mgf X μ t h_int_X :=
  mgf_pos' (IsProbabilityMeasure.ne_zero μ) h_int_X

lemma mgf_pos_iff (h : Integrable (fun ω ↦ exp (t * X ω)) μ) :
    0 < mgf X μ t h ↔ μ ≠ 0 := by
  refine ⟨fun hp hμ ↦ ?_, fun hμ ↦ mgf_pos' hμ h⟩
  subst μ
  simp at hp

lemma exp_cgf (h : Integrable (fun ω ↦ exp (t * X ω)) μ)
    (hpos : 0 < mgf X μ t h) : exp (cgf X μ t h hpos) = mgf X μ t h :=
  exp_log hpos

theorem integrable_exp_mul_zero [IsFiniteMeasure μ] (X : Ω → ℝ) :
    Integrable (fun ω ↦ exp (0 * X ω)) μ := by simp

theorem integrable_exp_mul_const [IsFiniteMeasure μ] (t c : ℝ) :
    Integrable (fun _ : Ω ↦ exp (t * c)) μ := integrable_const _

@[simp]
theorem mgf_const' [IsFiniteMeasure μ] (c : ℝ) :
    mgf (fun _ => c) μ t (integrable_const _) = μ.real Set.univ * exp (t * c) := by
  simp only [mgf_eq_integral, integral_const, smul_eq_mul]

@[simp]
theorem mgf_zero_fun [IsFiniteMeasure μ] :
    mgf 0 μ t (integrable_exp_mul_const t 0) = μ.real Set.univ := by
  simp [mgf_eq_integral]

theorem mgf_const (c : ℝ) [IsProbabilityMeasure μ] :
    mgf (fun _ => c) μ t (integrable_const _) = exp (t * c) := by simp

@[simp]
theorem cgf_const' [IsFiniteMeasure μ] (hμ : μ ≠ 0) (c : ℝ) :
    cgf (fun _ => c) μ t (integrable_const _) (mgf_pos' hμ (integrable_const _)) =
      log (μ.real Set.univ) + t * c := by
  simp only [cgf_eq_log_mgf, mgf_const']
  rw [log_mul _ (exp_pos _).ne']
  · rw [log_exp _]
  · rw [Ne, measureReal_eq_zero_iff, Measure.measure_univ_eq_zero]
    simp only [hμ, not_false_iff]

@[simp]
theorem cgf_const [IsProbabilityMeasure μ] (c : ℝ) :
    cgf (fun _ => c) μ t (integrable_const _) (mgf_pos (integrable_const _)) = t * c := by
  rw [cgf_eq_log_mgf, mgf_const, log_exp]

@[simp]
theorem cgf_zero_fun [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    cgf 0 μ t (integrable_exp_mul_const t 0) (mgf_pos' hμ (integrable_exp_mul_const t 0)) =
      log (μ.real Set.univ) := by
  rw [cgf_eq_log_mgf, mgf_zero_fun]

@[simp]
theorem mgf_zero' [IsFiniteMeasure μ] :
    mgf X μ 0 (integrable_exp_mul_zero X) = μ.real Set.univ := by
  simp [mgf_eq_integral]

theorem mgf_zero [IsProbabilityMeasure μ] : mgf X μ 0 (integrable_exp_mul_zero X) = 1 := by
  simp

theorem cgf_zero' [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    cgf X μ 0 (integrable_exp_mul_zero X) (mgf_pos' hμ (integrable_exp_mul_zero X)) =
      log (μ.real Set.univ) := by
  rw [cgf_eq_log_mgf, mgf_zero']

@[simp]
theorem cgf_zero [IsProbabilityMeasure μ] :
    cgf X μ 0 (integrable_exp_mul_zero X) (mgf_pos (integrable_exp_mul_zero X)) = 0 := by
  rw [cgf_eq_log_mgf, mgf_zero, log_one]

lemma mgf_map {Ω' : Type*} {mΩ' : SigmaAlgebra Ω'} {ν : Measure Ω'} {Y : Ω' → Ω}
    (hY : AEMeasurable Y ν) (hX : Integrable (fun ω ↦ exp (t * X ω)) (ν.map Y)) :
    mgf X (ν.map Y) t hX = mgf (X ∘ Y) ν t
      (Integrable.comp_aemeasurable (g := fun ω ↦ exp (t * X ω)) hY hX) := by
  rw [mgf_eq_integral, mgf_eq_integral, integral_map hY hX.aestronglyMeasurable
    (hX.comp_aemeasurable hY).bochnerIntegralExists]
  rfl

lemma mgf_id_map (hX : AEMeasurable X μ)
    (h : Integrable (fun ω ↦ exp (t * X ω)) μ) :
    mgf id (μ.map X) t ((integrable_map_measure hX
      (measurable_const_mul t).exp.aestronglyMeasurable).mpr h) = mgf X μ t h := by
  exact mgf_map hX ((integrable_map_measure hX
    (measurable_const_mul t).exp.aestronglyMeasurable).mpr h)

lemma mgf_congr {Y : Ω → ℝ} (h : X =ᵐ[μ] Y) (hx : Integrable (fun ω ↦ exp (t * X ω)) μ) :
    mgf X μ t hx = mgf Y μ t (hx.congr (h.mono fun _ he ↦ by simp [he])) := by
  rw [mgf_eq_integral, mgf_eq_integral]
  exact integral_congr_ae (h.mono fun _ he ↦ by simp [he])

lemma mgf_congr_identDistrib {Ω' : Type*} {mΩ' : SigmaAlgebra Ω'} {μ' : Measure Ω'}
    {Y : Ω' → ℝ} (h : IdentDistrib X Y μ μ') (hx : Integrable (fun ω ↦ exp (t * X ω)) μ) :
    mgf X μ t hx =
      mgf Y μ' t ((h.comp (measurable_const_mul t).exp).integrable_snd hx) := by
  have he := h.comp (measurable_const_mul t).exp
  have hi : HasBochnerIntegral id (mgf X μ t hx)
      (μ.map (fun ω ↦ exp (t * X ω)) hx.aemeasurable) :=
    (hasBochnerIntegral_integral hx.bochnerIntegralExists).map
      (g := id) hx.aemeasurable aestronglyMeasurable_id
  change HasBochnerIntegral id _ (μ.map _ he.aemeasurable_fst) at hi
  rw [he.map_eq] at hi
  exact (hi.comp_aemeasurable he.aemeasurable_snd).integral_eq.symm

/-- Equality of moment-generating functions includes equality of their domains and agreement
at every parameter in the common domain. -/
structure MgfEq {Ω' : Type*} {m' : SigmaAlgebra Ω'} (X : Ω → ℝ) (μ : Measure Ω)
    (Y : Ω' → ℝ) (ν : Measure Ω') : Prop where
  /-- Both exponential integrals exist at the same parameters. -/
  integrable_iff (t : ℝ) :
    Integrable (fun ω ↦ exp (t * X ω)) μ ↔ Integrable (fun ω ↦ exp (t * Y ω)) ν
  /-- The values agree wherever they exist. -/
  eq {t : ℝ} (hx : Integrable (fun ω ↦ exp (t * X ω)) μ)
    (hy : Integrable (fun ω ↦ exp (t * Y ω)) ν) : mgf X μ t hx = mgf Y ν t hy

namespace MgfEq

variable {Ω' Ω'' : Type*} {m' : SigmaAlgebra Ω'} {m'' : SigmaAlgebra Ω''}
  {ν : Measure Ω'} {ρ : Measure Ω''} {Y : Ω' → ℝ} {Z : Ω'' → ℝ}

lemma refl (X : Ω → ℝ) (μ : Measure Ω) : MgfEq X μ X μ := ⟨fun _ ↦ Iff.rfl, fun _ _ ↦ rfl⟩

lemma symm (h : MgfEq X μ Y ν) : MgfEq Y ν X μ :=
  ⟨fun t ↦ (h.integrable_iff t).symm, fun hy hx ↦ (h.eq hx hy).symm⟩

lemma trans (h : MgfEq X μ Y ν) (h' : MgfEq Y ν Z ρ) : MgfEq X μ Z ρ :=
  ⟨fun t ↦ (h.integrable_iff t).trans (h'.integrable_iff t), fun hx hz ↦
    (h.eq hx ((h.integrable_iff _).mp hx)).trans (h'.eq ((h.integrable_iff _).mp hx) hz)⟩

end MgfEq

lemma IdentDistrib.mgfEq {Ω' : Type*} {m' : SigmaAlgebra Ω'} {ν : Measure Ω'}
    {Y : Ω' → ℝ} (h : IdentDistrib X Y μ ν) : MgfEq X μ Y ν where
  integrable_iff t := (h.comp (measurable_const_mul t).exp).integrable_iff
  eq hx _ := mgf_congr_identDistrib h hx

lemma integrable_exp_mul_neg (h : Integrable (fun ω ↦ exp (-t * X ω)) μ) :
    Integrable (fun ω ↦ exp (t * (-X) ω)) μ := by
  simpa only [Pi.neg_apply, mul_neg, neg_mul] using h

theorem mgf_neg (h : Integrable (fun ω ↦ exp (-t * X ω)) μ) :
    mgf (-X) μ t (integrable_exp_mul_neg h) = mgf X μ (-t) h := by
  simp_rw [mgf_eq_lintegral, Pi.neg_apply, mul_neg, neg_mul]

theorem cgf_neg (h : Integrable (fun ω ↦ exp (-t * X ω)) μ) (hpos : 0 < mgf X μ (-t) h) :
    cgf (-X) μ t (integrable_exp_mul_neg h) (by rwa [mgf_neg]) = cgf X μ (-t) h hpos := by
  rw [cgf_eq_log_mgf, mgf_neg, cgf_eq_log_mgf]

lemma integrable_exp_mul_smul (a : ℝ) (h : Integrable (fun ω ↦ exp (a * t * X ω)) μ) :
    Integrable (fun ω ↦ exp (t * (a • X) ω)) μ := by
  simpa only [Pi.smul_apply, smul_eq_mul, mul_comm a t, mul_assoc] using h

theorem mgf_smul_left (a : ℝ) (h : Integrable (fun ω ↦ exp (a * t * X ω)) μ) :
    mgf (a • X) μ t (integrable_exp_mul_smul a h) = mgf X μ (a * t) h := by
  simp_rw [mgf_eq_lintegral, Pi.smul_apply, smul_eq_mul, mul_comm a t, mul_assoc]

theorem mgf_const_mul (a : ℝ) (h : Integrable (fun ω ↦ exp (a * t * X ω)) μ) :
    mgf (fun ω ↦ a * X ω) μ t (integrable_exp_mul_smul a h) = mgf X μ (a * t) h :=
  mgf_smul_left a h

lemma integrable_exp_mul_const_add (a : ℝ) (h : Integrable (fun ω ↦ exp (t * X ω)) μ) :
    Integrable (fun ω ↦ exp (t * (a + X ω))) μ := by
  simp_rw [mul_add, exp_add]
  exact h.const_mul _

theorem mgf_const_add (a : ℝ) (h : Integrable (fun ω ↦ exp (t * X ω)) μ) :
    mgf (fun ω ↦ a + X ω) μ t (integrable_exp_mul_const_add a h) = exp (t * a) * mgf X μ t h := by
  have he := (hasBochnerIntegral_integral h.bochnerIntegralExists).smul (exp (t * a))
  refine (he.congr (g := fun ω ↦ exp (t * (a + X ω))) ?_).integral_eq
  exact .of_forall fun ω ↦ by simp [mul_add, exp_add]

theorem mgf_add_const (a : ℝ) (h : Integrable (fun ω ↦ exp (t * X ω)) μ) :
    mgf (fun ω ↦ X ω + a) μ t (by simpa [add_comm] using integrable_exp_mul_const_add a h) =
      mgf X μ t h * exp (t * a) := by
  rw [mul_comm]
  exact (mgf_congr (Y := fun ω ↦ a + X ω) (.of_forall fun _ ↦ add_comm _ _) _).trans
    (mgf_const_add a h)

lemma mgf_add_measure {ν : Measure Ω}
    (hμ : Integrable (fun ω ↦ exp (t * X ω)) μ) (hν : Integrable (fun ω ↦ exp (t * X ω)) ν) :
    mgf X (μ + ν) t (hμ.add_measure hν) = mgf X μ t hμ + mgf X ν t hν := by
  rw [mgf_eq_integral, integral_add_measure hμ.bochnerIntegralExists hν.bochnerIntegralExists]
  rfl

lemma hasSum_mgf_measure {ι : Type*} {μ : ι → Measure Ω}
    (hμ : Integrable (fun ω ↦ exp (t * X ω)) (Measure.sum μ)) :
    HasSum (fun i ↦ mgf X (μ i) t (hμ.mono_measure (Measure.le_sum μ i)))
      (mgf X (Measure.sum μ) t hμ) := by
  simp only [mgf_eq_integral]
  exact hasSum_integral_measure hμ.bochnerIntegralExists
    (fun i ↦ (hμ.mono_measure (Measure.le_sum μ i)).bochnerIntegralExists)

lemma mgf_sum_measure {ι : Type*} {μ : ι → Measure Ω}
    (hμ : Integrable (fun ω ↦ exp (t * X ω)) (Measure.sum μ)) :
    mgf X (Measure.sum μ) t hμ =
      tsum (fun i ↦ mgf X (μ i) t (hμ.mono_measure (Measure.le_sum μ i))) _
        (hasSum_mgf_measure hμ).hasUniqueSum :=
  (hasSum_mgf_measure hμ).tsum_eq.symm

lemma mgf_smul_measure {c : ℝ≥0∞} (hc : c ≠ ∞) (h : Integrable (fun ω ↦ exp (t * X ω)) μ) :
    mgf X (c • μ) t (h.smul_measure hc) = c.toReal * mgf X μ t h := by
  rw [mgf_eq_integral, integral_smul_measure _ _ hc h.bochnerIntegralExists,
    mgf_eq_integral, smul_eq_mul]

/-- The MGF is monotone in the random variable at nonnegative parameters. -/
lemma mgf_mono_of_nonneg {Y : Ω → ℝ} (hXY : X ≤ᵐ[μ] Y) (ht : 0 ≤ t)
    (htX : Integrable (fun ω ↦ exp (t * X ω)) μ) (htY : Integrable (fun ω ↦ exp (t * Y ω)) μ) :
    mgf X μ t htX ≤ mgf Y μ t htY := by
  rw [mgf_eq_integral, mgf_eq_integral]
  refine integral_mono_ae htX.bochnerIntegralExists htY.bochnerIntegralExists ?_
  filter_upwards [hXY] with ω hω using exp_monotone <| mul_le_mul_of_nonneg_left hω ht

/-- The MGF is antitone in the random variable at nonpositive parameters. -/
lemma mgf_anti_of_nonpos {Y : Ω → ℝ} (hXY : X ≤ᵐ[μ] Y) (ht : t ≤ 0)
    (htX : Integrable (fun ω ↦ exp (t * X ω)) μ) (htY : Integrable (fun ω ↦ exp (t * Y ω)) μ) :
    mgf Y μ t htY ≤ mgf X μ t htX := by
  rw [mgf_eq_integral, mgf_eq_integral]
  refine integral_mono_ae htY.bochnerIntegralExists htX.bochnerIntegralExists ?_
  filter_upwards [hXY] with ω hω using exp_monotone <| mul_le_mul_of_nonpos_left hω ht

section IndepFun

/-- This is a trivial application of `IndepFun.comp` but it will come up frequently. -/
theorem IndepFun.exp_mul {X Y : Ω → ℝ} (h_indep : X ⟂ᵢ[μ] Y) (s t : ℝ) :
    (fun ω => exp (s * X ω)) ⟂ᵢ[μ] (fun ω => exp (t * Y ω)) := by
  have h_meas : ∀ t, Measurable fun x => exp (t * x) := fun t => (measurable_id'.const_mul t).exp
  change IndepFun ((fun x => exp (s * x)) ∘ X) ((fun x => exp (t * x)) ∘ Y) μ
  exact IndepFun.comp h_indep (h_meas s) (h_meas t)

theorem aestronglyMeasurable_exp_mul_add {X Y : Ω → ℝ}
    (h_int_X : AEStronglyMeasurable (fun ω => exp (t * X ω)) μ)
    (h_int_Y : AEStronglyMeasurable (fun ω => exp (t * Y ω)) μ) :
    AEStronglyMeasurable (fun ω => exp (t * (X + Y) ω)) μ := by
  simp_rw [Pi.add_apply, mul_add, exp_add]
  exact AEStronglyMeasurable.mul h_int_X h_int_Y

theorem aestronglyMeasurable_exp_mul_sum {X : ι → Ω → ℝ} {s : Finset ι}
    (h_int : ∀ i ∈ s, AEStronglyMeasurable (fun ω => exp (t * X i ω)) μ) :
    AEStronglyMeasurable (fun ω => exp (t * (∑ i ∈ s, X i) ω)) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_apply, sum_empty, mul_zero, exp_zero]
    exact aestronglyMeasurable_const
  | insert i s hi_notin_s h_rec =>
    have : ∀ i : ι, i ∈ s → AEStronglyMeasurable (fun ω : Ω => exp (t * X i ω)) μ := fun i hi =>
      h_int i (mem_insert_of_mem hi)
    specialize h_rec this
    rw [sum_insert hi_notin_s]
    apply aestronglyMeasurable_exp_mul_add (h_int i (mem_insert_self _ _)) h_rec

theorem IndepFun.integrable_exp_mul_add {X Y : Ω → ℝ} (h_indep : X ⟂ᵢ[μ] Y)
    (h_int_X : Integrable (fun ω => exp (t * X ω)) μ)
    (h_int_Y : Integrable (fun ω => exp (t * Y ω)) μ) :
    Integrable (fun ω => exp (t * (X + Y) ω)) μ := by
  simp_rw [Pi.add_apply, mul_add, exp_add]
  exact (h_indep.exp_mul t t).integrable_mul h_int_X h_int_Y

theorem IndepFun.mgf_add {X Y : Ω → ℝ} (h_indep : X ⟂ᵢ[μ] Y)
    (hX : Integrable (fun ω => exp (t * X ω)) μ)
    (hY : Integrable (fun ω => exp (t * Y ω)) μ) :
    mgf (X + Y) μ t (h_indep.integrable_exp_mul_add hX hY) = mgf X μ t hX * mgf Y μ t hY := by
  have he := (h_indep.exp_mul t t).hasBochnerIntegral_mul
    (hasBochnerIntegral_integral hX.bochnerIntegralExists)
    (hasBochnerIntegral_integral hY.bochnerIntegralExists)
  refine (he.congr (g := fun ω ↦ exp (t * (X + Y) ω)) ?_).integral_eq
  exact .of_forall fun _ ↦ by simp [mul_add, exp_add]

theorem IndepFun.cgf_add {X Y : Ω → ℝ} (h_indep : X ⟂ᵢ[μ] Y)
    (hX : Integrable (fun ω => exp (t * X ω)) μ)
    (hY : Integrable (fun ω => exp (t * Y ω)) μ) (hμ : μ ≠ 0) :
    cgf (X + Y) μ t (h_indep.integrable_exp_mul_add hX hY)
      (mgf_pos' hμ (h_indep.integrable_exp_mul_add hX hY)) =
    cgf X μ t hX (mgf_pos' hμ hX) + cgf Y μ t hY (mgf_pos' hμ hY) := by
  simp only [cgf_eq_log_mgf, h_indep.mgf_add hX hY]
  exact log_mul (mgf_pos' hμ hX).ne' (mgf_pos' hμ hY).ne'

theorem iIndepFun.integrable_exp_mul_sum₀ {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, AEMeasurable (X i) μ)
    {s : Finset ι} (h_int : ∀ i ∈ s, Integrable (fun ω => exp (t * X i ω)) μ) :
    Integrable (fun ω => exp (t * (∑ i ∈ s, X i) ω)) μ := by
  have := h_indep.isProbabilityMeasure
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_apply, sum_empty, mul_zero, exp_zero]
    exact integrable_const _
  | insert i s hi_notin_s h_rec =>
    have : ∀ i : ι, i ∈ s → Integrable (fun ω : Ω => exp (t * X i ω)) μ := fun i hi =>
      h_int i (mem_insert_of_mem hi)
    specialize h_rec this
    rw [sum_insert hi_notin_s]
    refine IndepFun.integrable_exp_mul_add ?_ (h_int i (mem_insert_self _ _)) h_rec
    exact (h_indep.indepFun_finsetSum_of_notMem₀ h_meas hi_notin_s).symm

theorem iIndepFun.integrable_exp_mul_sum {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, Measurable (X i))
    {s : Finset ι} (h_int : ∀ i ∈ s, Integrable (fun ω => exp (t * X i ω)) μ) :
    Integrable (fun ω => exp (t * (∑ i ∈ s, X i) ω)) μ :=
  h_indep.integrable_exp_mul_sum₀ (fun i ↦ (h_meas i).aemeasurable) h_int

theorem iIndepFun.mgf_sum₀ {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, AEMeasurable (X i) μ)
    (s : Finset ι) (h_int : ∀ i ∈ s, Integrable (fun ω => exp (t * X i ω)) μ) :
    mgf (∑ i ∈ s, X i) μ t (h_indep.integrable_exp_mul_sum₀ h_meas h_int) =
      ∏ i ∈ s.attach, mgf (X i) μ t (h_int _ i.property) := by
  have := h_indep.isProbabilityMeasure
  classical
  simp only [mgf_eq_lintegral]
  rw [Finset.prod_attach (f := fun i ↦ (∫⁻ ω, ENNReal.ofReal (exp (t * X i ω)) ∂μ).toReal)]
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hi' := h_int i (mem_insert_self i s)
    have hs := fun j (hj : j ∈ s) ↦ h_int j (mem_insert_of_mem hj)
    have hind := (h_indep.indepFun_finsetSum_of_notMem₀ h_meas hi).symm
    have he := hind.mgf_add hi' (h_indep.integrable_exp_mul_sum₀ h_meas hs)
    simp only [mgf_eq_lintegral] at he
    rw [sum_insert hi, he, ih hs, prod_insert hi]

theorem iIndepFun.mgf_sum {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, Measurable (X i))
    (s : Finset ι) (h_int : ∀ i ∈ s, Integrable (fun ω => exp (t * X i ω)) μ) :
    mgf (∑ i ∈ s, X i) μ t (h_indep.integrable_exp_mul_sum h_meas h_int) =
      ∏ i ∈ s.attach, mgf (X i) μ t (h_int _ i.property) :=
  h_indep.mgf_sum₀ (fun i ↦ (h_meas i).aemeasurable) s h_int

theorem iIndepFun.cgf_sum₀ {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, AEMeasurable (X i) μ)
    {s : Finset ι} (h_int : ∀ i ∈ s, Integrable (fun ω => exp (t * X i ω)) μ) :
    letI := h_indep.isProbabilityMeasure
    cgf (∑ i ∈ s, X i) μ t (h_indep.integrable_exp_mul_sum₀ h_meas h_int)
      (mgf_pos (h_indep.integrable_exp_mul_sum₀ h_meas h_int)) =
      ∑ i ∈ s.attach, cgf (X i) μ t (h_int _ i.property) (mgf_pos (h_int _ i.property)) := by
  have := h_indep.isProbabilityMeasure
  simp only [cgf_eq_log_mgf, h_indep.mgf_sum₀ h_meas s h_int]
  exact log_prod fun j _ ↦ (mgf_pos (h_int _ j.property)).ne'

theorem iIndepFun.cgf_sum {X : ι → Ω → ℝ}
    (h_indep : iIndepFun X μ) (h_meas : ∀ i, Measurable (X i))
    {s : Finset ι} (h_int : ∀ i ∈ s, Integrable (fun ω => exp (t * X i ω)) μ) :
    letI := h_indep.isProbabilityMeasure
    cgf (∑ i ∈ s, X i) μ t (h_indep.integrable_exp_mul_sum h_meas h_int)
      (mgf_pos (h_indep.integrable_exp_mul_sum h_meas h_int)) =
      ∑ i ∈ s.attach, cgf (X i) μ t (h_int _ i.property) (mgf_pos (h_int _ i.property)) :=
  h_indep.cgf_sum₀ (fun i ↦ (h_meas i).aemeasurable) h_int

end IndepFun

theorem mgf_sum_of_identDistrib₀
    {X : ι → Ω → ℝ} {s : Finset ι} {j : ι}
    (h_meas : ∀ i, AEMeasurable (X i) μ)
    (h_indep : iIndepFun X μ)
    (hident : ∀ i ∈ s, ∀ j ∈ s, IdentDistrib (X i) (X j) μ μ)
    (hj : j ∈ s) (t : ℝ) (h : Integrable (fun ω ↦ exp (t * X j ω)) μ) :
    mgf (∑ i ∈ s, X i) μ t (h_indep.integrable_exp_mul_sum₀ h_meas
      (fun i hi ↦ ((hident j hj i hi).comp (measurable_const_mul t).exp).integrable_snd h)) =
    mgf (X j) μ t h ^ #s := by
  have hs := fun i hi ↦
    ((hident j hj i hi).comp (measurable_const_mul t).exp).integrable_snd h
  rw [h_indep.mgf_sum₀ h_meas s hs, ← card_attach (s := s)]
  exact Finset.prod_eq_pow_card fun i _ ↦ (mgf_congr_identDistrib (hident j hj _ i.property) h).symm

theorem mgf_sum_of_identDistrib
    {X : ι → Ω → ℝ} {s : Finset ι} {j : ι}
    (h_meas : ∀ i, Measurable (X i))
    (h_indep : iIndepFun X μ)
    (hident : ∀ i ∈ s, ∀ j ∈ s, IdentDistrib (X i) (X j) μ μ)
    (hj : j ∈ s) (t : ℝ) (h : Integrable (fun ω ↦ exp (t * X j ω)) μ) :
    mgf (∑ i ∈ s, X i) μ t (h_indep.integrable_exp_mul_sum h_meas
      (fun i hi ↦ ((hident j hj i hi).comp (measurable_const_mul t).exp).integrable_snd h)) =
    mgf (X j) μ t h ^ #s :=
  mgf_sum_of_identDistrib₀ (fun i ↦ (h_meas i).aemeasurable) h_indep hident hj t h

section Chernoff

/-- **Chernoff bound** on the upper tail of a real random variable. -/
theorem measure_ge_le_exp_mul_mgf [IsFiniteMeasure μ] (ε : ℝ) (ht : 0 ≤ t)
    (h_int : Integrable (fun ω => exp (t * X ω)) μ) :
    μ.real {ω | ε ≤ X ω} ≤ exp (-t * ε) * mgf X μ t h_int := by
  rcases ht.eq_or_lt with ht_zero_eq | ht_pos
  · subst t
    simp only [neg_zero, zero_mul, exp_zero, mgf_zero', one_mul]
    gcongr
    exacts [measure_ne_top _ _, Set.subset_univ _]
  calc
    μ.real {ω | ε ≤ X ω} = μ.real {ω | exp (t * ε) ≤ exp (t * X ω)} := by
      congr 1 with ω
      simp only [Set.mem_ofPred_eq, exp_le_exp]
      exact ⟨fun h => mul_le_mul_of_nonneg_left h ht_pos.le,
        fun h => le_of_mul_le_mul_left h ht_pos⟩
    _ ≤ (exp (t * ε))⁻¹ * ∫ ω, exp (t * X ω) ∂μ := by
      have : exp (t * ε) * μ.real {ω | exp (t * ε) ≤ exp (t * X ω)} ≤
          ∫ ω, exp (t * X ω) ∂μ :=
        mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => (exp_pos _).le) h_int _
      rwa [mul_comm (exp (t * ε))⁻¹, ← div_eq_mul_inv₀, le_div_iff₀' (exp_pos _)]
    _ = exp (-t * ε) * mgf X μ t h_int := by rw [neg_mul, exp_neg, mgf_eq_integral]

/-- **Chernoff bound** on the lower tail of a real random variable. -/
theorem measure_le_le_exp_mul_mgf [IsFiniteMeasure μ] (ε : ℝ) (ht : t ≤ 0)
    (h_int : Integrable (fun ω => exp (t * X ω)) μ) :
    μ.real {ω | X ω ≤ ε} ≤ exp (-t * ε) * mgf X μ t h_int := by
  have hneg : Integrable (fun ω ↦ exp (-t * (-X) ω)) μ := by
    simpa only [Pi.neg_apply, neg_mul_neg] using h_int
  simpa only [mgf_eq_lintegral, Pi.neg_apply, neg_le_neg_iff, neg_neg, mul_neg,
    neg_mul_neg, neg_mul] using measure_ge_le_exp_mul_mgf (-ε) (neg_nonneg.mpr ht) hneg

/-- **Chernoff bound** on the upper tail of a real random variable. -/
theorem measure_ge_le_exp_cgf [IsFiniteMeasure μ] (ε : ℝ) (ht : 0 ≤ t)
    (h_int : Integrable (fun ω => exp (t * X ω)) μ) (hpos : 0 < mgf X μ t h_int) :
    μ.real {ω | ε ≤ X ω} ≤ exp (-t * ε + cgf X μ t h_int hpos) := by
  rw [exp_add, exp_cgf]
  exact measure_ge_le_exp_mul_mgf ε ht h_int

/-- **Chernoff bound** on the lower tail of a real random variable. -/
theorem measure_le_le_exp_cgf [IsFiniteMeasure μ] (ε : ℝ) (ht : t ≤ 0)
    (h_int : Integrable (fun ω => exp (t * X ω)) μ) (hpos : 0 < mgf X μ t h_int) :
    μ.real {ω | X ω ≤ ε} ≤ exp (-t * ε + cgf X μ t h_int hpos) := by
  rw [exp_add, exp_cgf]
  exact measure_le_le_exp_mul_mgf ε ht h_int

end Chernoff

lemma mgf_dirac {x : ℝ} (hX : HasLaw X (.dirac x) μ) (t : ℝ) :
    mgf X μ t (hX.integrable_comp (f := fun y ↦ exp (t * y)) (integrable_dirac (by finiteness))) =
      exp (x * t) := by
  have he : HasBochnerIntegral (fun y ↦ exp (t * y)) (exp (x * t)) (μ.map X hX.aemeasurable) := by
    rw [hX.map_eq, mul_comm x t]
    exact (integral_eq_iff_hasBochnerIntegral _).mp (integral_dirac _ _)
  exact (he.comp_aemeasurable hX.aemeasurable).integral_eq

lemma mgf_dirac' [MeasurableSingletonClass Ω] {ω : Ω} :
    mgf X (Measure.dirac ω) t (integrable_dirac (by finiteness)) = exp (t * X ω) := by
  rw [mgf_eq_integral, integral_dirac]

end MomentGeneratingFunction

lemma aemeasurable_exp_mul {X : Ω → ℝ} (t : ℝ) (hX : AEMeasurable X μ) :
    AEStronglyMeasurable (fun ω ↦ rexp (t * X ω)) μ :=
  (measurable_exp.comp_aemeasurable (hX.const_mul t)).aestronglyMeasurable

lemma integrable_exp_mul_of_le [IsFiniteMeasure μ] {X : Ω → ℝ} (t b : ℝ) (ht : 0 ≤ t)
    (hX : AEMeasurable X μ) (hb : ∀ᵐ ω ∂μ, X ω ≤ b) :
    Integrable (fun ω ↦ exp (t * X ω)) μ := by
  refine .of_mem_Icc 0 (rexp (t * b)) (measurable_exp.comp_aemeasurable (hX.const_mul t)) ?_
  filter_upwards [hb] with ω hb
  exact ⟨by positivity, by gcongr⟩

lemma integrable_exp_mul_of_mem_Icc [IsFiniteMeasure μ] {X : Ω → ℝ} {a b t : ℝ}
    (hm : AEMeasurable X μ) (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) :
    Integrable (fun ω ↦ exp (t * X ω)) μ := by
  apply Integrable.of_mem_Icc (exp (min (a * t) (b * t))) (exp (max (a * t) (b * t)))
  · exact (measurable_exp.comp_aemeasurable (hm.const_mul t))
  filter_upwards [hb] with ω ⟨hl, hr⟩
  simp only [Set.mem_Icc, exp_le_exp, inf_le_iff, le_sup_iff]
  by_cases ht : 0 ≤ t
  · exact ⟨Or.inl (by nlinarith), Or.inr (by nlinarith)⟩
  · exact ⟨Or.inr (by nlinarith), Or.inl (by nlinarith)⟩

end ProbabilityTheory

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace ℝ E] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
    [SigmaAlgebra E] {μ : Measure E}

lemma integral_comp_id_comm (h : BochnerIntegralExists id μ) (L : E →L[𝕜] F) :
    integral μ L (h.continuousSemilinearMap L) = L (∫ x, x ∂μ) :=
  L.integral_comp_comm h

variable [OpensSigmaAlgebra E] [SigmaAlgebra F] [BorelSpace F] [SecondCountableTopology F]

lemma integral_id_map (h : BochnerIntegralExists id μ) (L : E →L[𝕜] F) :
    integral (μ.map L) id ((bochnerIntegralExists_map_iff L.continuous.measurable.aemeasurable
      aestronglyMeasurable_id).mpr (h.continuousSemilinearMap L)) = L (∫ x, x ∂μ) :=
  (integral_map L.continuous.measurable.aemeasurable aestronglyMeasurable_id
    (h.continuousSemilinearMap L)).trans (L.integral_comp_id_comm h)

end ContinuousLinearMap

namespace ContinuousLinearEquiv

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace ℝ E] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
    [SigmaAlgebra E] {μ : Measure E}

lemma integral_comp_id_comm (h : BochnerIntegralExists id μ) (L : E ≃L[𝕜] F) :
    integral μ L (h.continuousSemilinearMap L.toContinuousLinearMap) = L (∫ x, x ∂μ) :=
  ContinuousLinearMap.integral_comp_id_comm h L.toContinuousLinearMap

variable [BorelSpace E] [SigmaAlgebra F] [BorelSpace F]

lemma integral_id_map (h : BochnerIntegralExists id μ) (L : E ≃L[𝕜] F) :
    integral (μ.map L) id
      (L.toHomeomorph.toMeasurableEquiv.measurableEmbedding.bochnerIntegralExists_map_iff.mpr
        (h.continuousSemilinearMap L.toContinuousLinearMap)) = L (∫ x, x ∂μ) :=
  (integral_map_equiv L.toHomeomorph.toMeasurableEquiv id
    (h.continuousSemilinearMap L.toContinuousLinearMap)).trans (L.integral_comp_id_comm h)

end ContinuousLinearEquiv
