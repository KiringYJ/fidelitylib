/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.Calculus.Taylor

/-!
# The moment-generating function is analytic

The moment-generating function `mgf X μ` of a random variable `X` with respect to a measure `μ`
is analytic on the interior of `integrableExpSet X μ`, the interval on which it is defined.

The calculus statements hold for any ambient functions that agree with the checked values
on the interior. Their germs there are unique. For the cumulant-generating function we
also require a nonzero measure, since the real logarithm needs a positive argument.

## Main results

* `analyticOn_mgf`: the moment-generating function is analytic on the interior of the interval
  on which it is defined.
* `iteratedDeriv_mgf`: the n-th derivative of the mgf at `t` is
  `∫ ω, X ω ^ n * exp (t * X ω) ∂μ`.

* `analyticOn_cgf`: the cumulant-generating function is analytic on the interior of the interval
  `integrableExpSet X μ`.

-/

public section


open MeasureTheory Filter Real

open scoped MeasureTheory ProbabilityTheory ENNReal NNReal Topology Nat

namespace ProbabilityTheory

variable {Ω : Type*} {m : SigmaAlgebra Ω} {X : Ω → ℝ} {μ : Measure Ω} {t u v : ℝ}
variable {M N K L : ℝ → ℝ}

lemma integrable_exp_mul_of_mem_interior_integrableExpSet
    (ht : t ∈ interior (integrableExpSet X μ)) :
    Integrable (fun ω ↦ exp (t * X ω)) μ :=
  interior_subset (s := integrableExpSet X μ) ht

/-- An ambient representative of the MGF on its open interval of exponential integrability. -/
@[expose] def IsMGFOnInterior (X : Ω → ℝ) (μ : Measure Ω) (M : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, ∀ ht : t ∈ interior (integrableExpSet X μ),
    M t = mgf X μ t (integrable_exp_mul_of_mem_interior_integrableExpSet ht)

lemma exists_isMGFOnInterior (X : Ω → ℝ) (μ : Measure Ω) : ∃ M, IsMGFOnInterior X μ M := by
  obtain ⟨F, hF⟩ := exists_isComplexMGFOnStrip X μ
  exact ⟨fun u ↦ (F u).re, fun u hu ↦ by simp [hF.ofReal hu]⟩

lemma IsMGFOnInterior.eventuallyEq (hM : IsMGFOnInterior X μ M) (hN : IsMGFOnInterior X μ N)
    (ht : t ∈ interior (integrableExpSet X μ)) : M =ᶠ[𝓝 t] N := by
  filter_upwards [isOpen_interior.eventually_mem ht] with u hu using (hM u hu).trans (hN u hu).symm

lemma integrable_mul_exp_of_mem_interior_integrableExpSet
    (h : t ∈ interior (integrableExpSet X μ)) :
    Integrable (fun ω ↦ X ω * exp (t * X ω)) μ := by
  simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet h 1

/-- Differentiation of the exponentially weighted real moments on the interior. -/
lemma hasDerivAt_integral_pow_mul_exp_real (ht : t ∈ interior (integrableExpSet X μ)) (n : ℕ)
    (hM : ∀ u, ∀ hu : u ∈ interior (integrableExpSet X μ),
      M u = integral μ (fun ω ↦ X ω ^ n * exp (u * X ω))
        (integrable_pow_mul_exp_of_mem_interior_integrableExpSet hu n).bochnerIntegralExists) :
    HasDerivAt M (integral μ (fun ω ↦ X ω ^ (n + 1) * exp (t * X ω))
      (integrable_pow_mul_exp_of_mem_interior_integrableExpSet ht (n + 1)).bochnerIntegralExists)
      t := by
  have h_re_of_mem n t (ht' : t ∈ interior (integrableExpSet X μ)) :
      (integral μ (fun ω ↦ X ω ^ n * Complex.exp (t * X ω))
        (integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet (z := t)
          (by simpa using ht') n).bochnerIntegralExists).re =
        integral μ (fun ω ↦ X ω ^ n * exp (t * X ω))
          (integrable_pow_mul_exp_of_mem_interior_integrableExpSet
            ht' n).bochnerIntegralExists := by
    have hi := integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet (z := t)
      (X := X) (μ := μ) (by simpa using ht') n
    refine (integral_re hi).symm.trans ?_
    refine integral_congr_ae (.of_forall fun ω ↦ ?_) hi.re.bochnerIntegralExists
    simp only [RCLike.re_eq_complex_re, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  obtain ⟨F, hF⟩ := exists_isComplexMGFOnStrip X μ
  have he : (fun u : ℝ ↦ (iteratedDeriv n F u).re) =ᶠ[𝓝 t] M := by
    filter_upwards [isOpen_interior.eventually_mem ht] with u hu
    rw [iteratedDeriv_complexMGF hF (by simpa using hu), hM u hu, h_re_of_mem n u hu]
  rw [← EventuallyEq.hasDerivAt_iff he, ← h_re_of_mem _ t ht]
  exact (hasDerivAt_iteratedDeriv_complexMGF hF (by simpa using ht) n).real_of_complex

section DerivMGF

lemma hasDerivAt_mgf (hM : IsMGFOnInterior X μ M) (h : t ∈ interior (integrableExpSet X μ)) :
    HasDerivAt M (integral μ (fun ω ↦ X ω * exp (t * X ω))
      (integrable_mul_exp_of_mem_interior_integrableExpSet h).bochnerIntegralExists) t := by
  simpa using hasDerivAt_integral_pow_mul_exp_real (M := M) h 0
    (fun u hu ↦ by simp [hM u hu, mgf_eq_integral])

lemma hasDerivAt_iteratedDeriv_mgf (hM : IsMGFOnInterior X μ M)
    (ht : t ∈ interior (integrableExpSet X μ)) (n : ℕ) :
    HasDerivAt (iteratedDeriv n M) (integral μ (fun ω ↦ X ω ^ (n + 1) * exp (t * X ω))
      (integrable_pow_mul_exp_of_mem_interior_integrableExpSet ht (n + 1)).bochnerIntegralExists)
      t := by
  induction n generalizing t with
  | zero => simp [hasDerivAt_mgf hM ht]
  | succ n hn =>
    rw [iteratedDeriv_succ]
    exact hasDerivAt_integral_pow_mul_exp_real ht (n + 1) fun _ hu ↦ (hn hu).deriv

lemma iteratedDeriv_mgf (hM : IsMGFOnInterior X μ M)
    (ht : t ∈ interior (integrableExpSet X μ)) (n : ℕ) :
    iteratedDeriv n M t = integral μ (fun ω ↦ X ω ^ n * exp (t * X ω))
      (integrable_pow_mul_exp_of_mem_interior_integrableExpSet ht n).bochnerIntegralExists := by
  cases n with
  | zero => simp [hM t ht, mgf_eq_integral]
  | succ n =>
    rw [iteratedDeriv_succ]
    exact (hasDerivAt_iteratedDeriv_mgf hM ht n).deriv

/-- The derivatives at zero give the moments. -/
lemma iteratedDeriv_mgf_zero (hM : IsMGFOnInterior X μ M)
    (h : 0 ∈ interior (integrableExpSet X μ)) (n : ℕ) :
    iteratedDeriv n M 0 = integral μ (fun ω ↦ X ω ^ n)
      (integrable_pow_of_mem_interior_integrableExpSet h n).bochnerIntegralExists := by
  simp [iteratedDeriv_mgf hM h n]

lemma deriv_mgf (hM : IsMGFOnInterior X μ M) (h : t ∈ interior (integrableExpSet X μ)) :
    deriv M t = integral μ (fun ω ↦ X ω * exp (t * X ω))
      (integrable_mul_exp_of_mem_interior_integrableExpSet h).bochnerIntegralExists :=
  (hasDerivAt_mgf hM h).deriv

lemma deriv_mgf_zero (hM : IsMGFOnInterior X μ M) (h : 0 ∈ interior (integrableExpSet X μ)) :
    deriv M 0 =
      integral μ X (integrable_of_mem_interior_integrableExpSet h).bochnerIntegralExists := by
  simp [deriv_mgf hM h]

end DerivMGF

section AnalyticMGF

lemma analyticAt_mgf (hM : IsMGFOnInterior X μ M) (ht : t ∈ interior (integrableExpSet X μ)) :
    AnalyticAt ℝ M t := by
  obtain ⟨F, hF⟩ := exists_isComplexMGFOnStrip X μ
  have he : (fun x : ℝ ↦ (F x).re) =ᶠ[𝓝 t] M := by
    filter_upwards [isOpen_interior.eventually_mem ht] with x hx
    rw [hF.ofReal hx, hM x hx, Complex.ofReal_re]
  exact (analyticAt_complexMGF hF (z := t) (by simpa using ht)).re_ofReal.congr he

lemma analyticOnNhd_mgf (hM : IsMGFOnInterior X μ M) :
    AnalyticOnNhd ℝ M (interior (integrableExpSet X μ)) :=
  fun _ hx ↦ analyticAt_mgf hM hx

lemma analyticOn_mgf (hM : IsMGFOnInterior X μ M) :
    AnalyticOn ℝ M (interior (integrableExpSet X μ)) :=
  (analyticOnNhd_mgf hM).analyticOn

lemma hasFPowerSeriesAt_mgf (hM : IsMGFOnInterior X μ M)
    (hv : v ∈ interior (integrableExpSet X μ)) :
    HasFPowerSeriesAt M
      (FormalMultilinearSeries.ofScalars ℝ
        (fun n ↦ integral μ (fun ω ↦ X ω ^ n * exp (v * X ω))
          (integrable_pow_mul_exp_of_mem_interior_integrableExpSet hv n).bochnerIntegralExists /
            (n ! : ℝ))) v := by
  convert! (analyticAt_mgf hM hv).hasFPowerSeriesAt
  rw [iteratedDeriv_mgf hM hv]

lemma differentiableAt_mgf (hM : IsMGFOnInterior X μ M)
    (ht : t ∈ interior (integrableExpSet X μ)) : DifferentiableAt ℝ M t :=
  (analyticAt_mgf hM ht).differentiableAt

lemma differentiableOn_mgf (hM : IsMGFOnInterior X μ M) :
    DifferentiableOn ℝ M (interior (integrableExpSet X μ)) :=
  fun _ hx ↦ (differentiableAt_mgf hM hx).differentiableWithinAt

lemma continuousOn_mgf (hM : IsMGFOnInterior X μ M) :
    ContinuousOn M (interior (integrableExpSet X μ)) :=
  (differentiableOn_mgf hM).continuousOn

lemma continuous_mgf (h : ∀ t, Integrable (fun ω ↦ exp (t * X ω)) μ) :
    Continuous (fun t ↦ mgf X μ t (h t)) := by
  have hM : IsMGFOnInterior X μ (fun t ↦ mgf X μ t (h t)) := fun _ _ ↦ rfl
  have he : integrableExpSet X μ = Set.univ := Set.eq_univ_of_forall h
  simpa [he] using continuousOn_mgf hM

lemma analyticOnNhd_iteratedDeriv_mgf (hM : IsMGFOnInterior X μ M) (n : ℕ) :
    AnalyticOnNhd ℝ (iteratedDeriv n M) (interior (integrableExpSet X μ)) := by
  rw [iteratedDeriv_eq_iterate]
  exact (analyticOnNhd_mgf hM).iterated_deriv n

lemma analyticOn_iteratedDeriv_mgf (hM : IsMGFOnInterior X μ M) (n : ℕ) :
    AnalyticOn ℝ (iteratedDeriv n M) (interior (integrableExpSet X μ)) :=
  (analyticOnNhd_iteratedDeriv_mgf hM n).analyticOn

lemma analyticAt_iteratedDeriv_mgf (hM : IsMGFOnInterior X μ M)
    (hv : v ∈ interior (integrableExpSet X μ)) (n : ℕ) :
    AnalyticAt ℝ (iteratedDeriv n M) v :=
  analyticOnNhd_iteratedDeriv_mgf hM n v hv

lemma differentiableAt_iteratedDeriv_mgf (hM : IsMGFOnInterior X μ M)
    (hv : v ∈ interior (integrableExpSet X μ)) (n : ℕ) :
    DifferentiableAt ℝ (iteratedDeriv n M) v :=
  (analyticAt_iteratedDeriv_mgf hM hv n).differentiableAt

end AnalyticMGF

section CGF

variable [NeZero μ]

/-- A representative of the real CGF on the interior of its domain. -/
@[expose] def IsCGFOnInterior (X : Ω → ℝ) (μ : Measure Ω) [NeZero μ] (K : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, ∀ ht : t ∈ interior (integrableExpSet X μ),
    K t = cgf X μ t (integrable_exp_mul_of_mem_interior_integrableExpSet ht)
      (mgf_pos' (NeZero.ne _) _)

lemma exists_isCGFOnInterior (X : Ω → ℝ) (μ : Measure Ω) [NeZero μ] :
    ∃ K, IsCGFOnInterior X μ K := by
  let s := interior (integrableExpSet X μ)
  let g : s → ℝ := fun u ↦ cgf X μ u
    (integrable_exp_mul_of_mem_interior_integrableExpSet u.property) (mgf_pos' (NeZero.ne _) _)
  obtain ⟨K, hK⟩ := Subtype.val_injective.surjective_comp_right g
  exact ⟨K, fun u hu ↦ congrFun hK ⟨u, hu⟩⟩

lemma IsCGFOnInterior.eventuallyEq (hK : IsCGFOnInterior X μ K) (hL : IsCGFOnInterior X μ L)
    (ht : t ∈ interior (integrableExpSet X μ)) : K =ᶠ[𝓝 t] L := by
  filter_upwards [isOpen_interior.eventually_mem ht] with u hu using (hK u hu).trans (hL u hu).symm

lemma IsCGFOnInterior.eventuallyEq_log (hK : IsCGFOnInterior X μ K)
    (hM : IsMGFOnInterior X μ M) (ht : t ∈ interior (integrableExpSet X μ)) :
    K =ᶠ[𝓝 t] fun u ↦ log (M u) := by
  filter_upwards [isOpen_interior.eventually_mem ht] with u hu
  rw [hK u hu, hM u hu, cgf_eq_log_mgf]

lemma isUnit_mgf_of_mem_interior (h : v ∈ interior (integrableExpSet X μ)) :
    IsUnit (mgf X μ v (integrable_exp_mul_of_mem_interior_integrableExpSet h)) :=
  (mgf_pos' (NeZero.ne _) _).ne'.isUnit

lemma IsMGFOnInterior.isUnit (hM : IsMGFOnInterior X μ M)
    (h : v ∈ interior (integrableExpSet X μ)) : IsUnit (M v) := by
  rw [hM v h]
  exact isUnit_mgf_of_mem_interior h

lemma analyticAt_cgf (hK : IsCGFOnInterior X μ K) (h : v ∈ interior (integrableExpSet X μ)) :
    AnalyticAt ℝ K v := by
  obtain ⟨M, hM⟩ := exists_isMGFOnInterior X μ
  have hp : 0 < M v := by rw [hM v h]; exact mgf_pos' (NeZero.ne _) _
  exact ((analyticAt_mgf hM h).log hp).congr (hK.eventuallyEq_log hM h).symm

lemma analyticOnNhd_cgf (hK : IsCGFOnInterior X μ K) :
    AnalyticOnNhd ℝ K (interior (integrableExpSet X μ)) :=
  fun _ hx ↦ analyticAt_cgf hK hx

lemma analyticOn_cgf (hK : IsCGFOnInterior X μ K) :
    AnalyticOn ℝ K (interior (integrableExpSet X μ)) :=
  (analyticOnNhd_cgf hK).analyticOn

private lemma deriv_cgf_eq (hK : IsCGFOnInterior X μ K) (hM : IsMGFOnInterior X μ M)
    (h : v ∈ interior (integrableExpSet X μ)) :
    deriv K v = Checked.div (deriv M v) (M v) (hM.isUnit h) := by
  rw [(hK.eventuallyEq_log hM h).deriv_eq]
  exact deriv.log (differentiableAt_mgf hM h) (hx := (hM.isUnit h).ne_zero)

lemma deriv_cgf (hK : IsCGFOnInterior X μ K) (h : v ∈ interior (integrableExpSet X μ)) :
    deriv K v = Checked.div (integral μ (fun ω ↦ X ω * exp (v * X ω))
      (integrable_mul_exp_of_mem_interior_integrableExpSet h).bochnerIntegralExists)
      (mgf X μ v (integrable_exp_mul_of_mem_interior_integrableExpSet h))
      (isUnit_mgf_of_mem_interior h) := by
  obtain ⟨M, hM⟩ := exists_isMGFOnInterior X μ
  apply eq_div_iff.2
  have he := eq_div_iff.1 (deriv_cgf_eq hK hM h)
  rwa [hM v h, deriv_mgf hM h] at he

lemma isUnit_measureReal_univ_of_zero_mem_interior
    (h : 0 ∈ interior (integrableExpSet X μ)) : IsUnit (μ.real Set.univ) := by
  have : IsFiniteMeasure μ := by
    simpa [integrable_const_iff] using integrable_exp_mul_of_mem_interior_integrableExpSet h
  simpa [mgf_eq_integral] using isUnit_mgf_of_mem_interior h

lemma deriv_cgf_zero (hK : IsCGFOnInterior X μ K) (h : 0 ∈ interior (integrableExpSet X μ)) :
    deriv K 0 = Checked.div (integral μ X
      (integrable_of_mem_interior_integrableExpSet h).bochnerIntegralExists) (μ.real Set.univ)
      (isUnit_measureReal_univ_of_zero_mem_interior h) := by
  apply eq_div_iff.2
  have : IsFiniteMeasure μ := by
    simpa [integrable_const_iff] using integrable_exp_mul_of_mem_interior_integrableExpSet h
  simpa [mgf_eq_integral] using eq_div_iff.1 (deriv_cgf hK h)

private lemma iteratedDeriv_two_cgf_eq (hK : IsCGFOnInterior X μ K) (hM : IsMGFOnInterior X μ M)
    (h : v ∈ interior (integrableExpSet X μ)) :
    iteratedDeriv 2 K v = Checked.div (integral μ (fun ω ↦ X ω ^ 2 * exp (v * X ω))
      (integrable_pow_mul_exp_of_mem_interior_integrableExpSet h 2).bochnerIntegralExists) (M v)
      (hM.isUnit h) - deriv K v ^ 2 := by
  let A := deriv M
  let B := integral μ (fun ω ↦ X ω ^ 2 * exp (v * X ω))
    (integrable_pow_mul_exp_of_mem_interior_integrableExpSet h 2).bochnerIntegralExists
  let D := {u : ℝ | IsUnit (M u)}
  have hA : HasDerivAt A B v := by
    simpa only [A, B, iteratedDeriv_one] using hasDerivAt_iteratedDeriv_mgf hM h 1
  have hv := hM.isUnit h
  let w : D := ⟨v, hv⟩
  have h_mem := isOpen_interior.eventually_mem h
  have hD : D ∈ 𝓝 v := h_mem.mono fun _ hu ↦ hM.isUnit hu
  have h_eq : (fun u : D ↦ deriv K u) =ᶠ[𝓝 w] (fun u ↦ A u /ₚ u.property.unit) := by
    filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually h_mem] with u hu
    exact deriv_cgf_eq hK hM hu
  have h_quot := hA.div (differentiableAt_mgf hM h).hasDerivAt hv
  have h_deriv : HasDerivAt (deriv K)
      (Checked.div (B * M v - A v * A v) (M v ^ 2) (hv.pow 2)) v := by
    rw [hasDerivAt_iff_hasFDerivAt, Checked.div, hv.unit_pow 2]
    refine HasFDerivAt.of_restrict (s := D) (x := w) ?_ hD
    apply HasFDerivAt.of_isLittleOTVS
    refine h_quot.hasFDerivAt.isLittleOTVS.congr' ?_ .rfl
    filter_upwards [h_eq] with u hu
    rw [hu, h_eq.eq_of_nhds]
    rfl
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  change deriv (deriv K) v = B / M v - deriv K v ^ 2
  rw [h_deriv.deriv, deriv_cgf_eq hK hM h, sub_div, div_pow₀, ← pow_two (A v)]
  congr 1
  rw [div_eq_div_iff]
  ring

lemma iteratedDeriv_two_cgf (hK : IsCGFOnInterior X μ K)
    (h : v ∈ interior (integrableExpSet X μ)) :
    iteratedDeriv 2 K v = Checked.div (integral μ (fun ω ↦ X ω ^ 2 * exp (v * X ω))
      (integrable_pow_mul_exp_of_mem_interior_integrableExpSet h 2).bochnerIntegralExists)
      (mgf X μ v (integrable_exp_mul_of_mem_interior_integrableExpSet h))
      (isUnit_mgf_of_mem_interior h) - deriv K v ^ 2 := by
  obtain ⟨M, hM⟩ := exists_isMGFOnInterior X μ
  rw [eq_sub_iff_add_eq, eq_div_iff]
  rw [← hM v h]
  exact eq_div_iff.mp (eq_sub_iff_add_eq.mp (iteratedDeriv_two_cgf_eq hK hM h))

omit [NeZero μ] in
lemma hasBochnerIntegral_centered_sq_mul_exp (h : v ∈ interior (integrableExpSet X μ)) (a : ℝ) :
    HasBochnerIntegral (fun ω ↦ (X ω - a) ^ 2 * exp (v * X ω))
      (integral μ (fun ω ↦ X ω ^ 2 * exp (v * X ω))
        (integrable_pow_mul_exp_of_mem_interior_integrableExpSet h 2).bochnerIntegralExists -
        2 * integral μ (fun ω ↦ X ω * exp (v * X ω))
          (integrable_mul_exp_of_mem_interior_integrableExpSet h).bochnerIntegralExists * a +
        a ^ 2 * mgf X μ v (integrable_exp_mul_of_mem_interior_integrableExpSet h)) μ := by
  have h₂ := hasBochnerIntegral_integral
    (integrable_pow_mul_exp_of_mem_interior_integrableExpSet h 2).bochnerIntegralExists
  have h₁ := hasBochnerIntegral_integral
    (integrable_mul_exp_of_mem_interior_integrableExpSet h).bochnerIntegralExists
  have h₀ := hasBochnerIntegral_integral
    (integrable_exp_mul_of_mem_interior_integrableExpSet h).bochnerIntegralExists
  rw [mul_right_comm (2 : ℝ)]
  refine ((h₂.sub (h₁.smul (2 * a))).add (h₀.smul (a ^ 2))).congr (.of_forall fun ω ↦ ?_)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma second_deriv_cgf_algebra (A B d m y : ℝ) (hd : IsUnit d)
    (hm : m * d = A) (hy : (y + m ^ 2) * d = B) :
    y = Checked.div (B - 2 * A * m + m ^ 2 * d) d hd := by
  rw [eq_div_iff, ← hm, ← hy]
  ring

lemma hasBochnerIntegral_centered_sq_deriv_mul_exp (hK : IsCGFOnInterior X μ K)
    (h : v ∈ interior (integrableExpSet X μ)) :
    HasBochnerIntegral (fun ω ↦ (X ω - deriv K v) ^ 2 * exp (v * X ω))
      (iteratedDeriv 2 K v * mgf X μ v
        (integrable_exp_mul_of_mem_interior_integrableExpSet h)) μ := by
  let A := integral μ _
    (integrable_mul_exp_of_mem_interior_integrableExpSet h).bochnerIntegralExists
  let B := integral μ _
    (integrable_pow_mul_exp_of_mem_interior_integrableExpSet h 2).bochnerIntegralExists
  let d := mgf X μ v (integrable_exp_mul_of_mem_interior_integrableExpSet h)
  have hm : deriv K v * d = A := eq_div_iff.mp (deriv_cgf hK h)
  have hy : (iteratedDeriv 2 K v + deriv K v ^ 2) * d = B :=
    eq_div_iff.mp (eq_sub_iff_add_eq.mp (iteratedDeriv_two_cgf hK h))
  have he := eq_div_iff.mp (second_deriv_cgf_algebra A B d (deriv K v) (iteratedDeriv 2 K v)
    (isUnit_mgf_of_mem_interior h) hm hy)
  rw [he]
  exact hasBochnerIntegral_centered_sq_mul_exp h (deriv K v)

lemma iteratedDeriv_two_cgf_eq_integral (hK : IsCGFOnInterior X μ K)
    (h : v ∈ interior (integrableExpSet X μ)) :
    iteratedDeriv 2 K v =
      Checked.div (integral μ _
        (hasBochnerIntegral_centered_sq_deriv_mul_exp hK h).bochnerIntegralExists)
        (mgf X μ v (integrable_exp_mul_of_mem_interior_integrableExpSet h))
        (isUnit_mgf_of_mem_interior h) :=
  eq_div_iff.mpr (hasBochnerIntegral_centered_sq_deriv_mul_exp hK h).integral_eq.symm

end CGF

lemma exists_cgf_eq_iteratedDeriv_two_cgf_mul [IsProbabilityMeasure μ]
    (hK : IsCGFOnInterior X μ K) (ht : 0 < t)
    (hs : Set.Icc 0 t ⊆ interior (integrableExpSet X μ))
    (hc : integral μ X (integrable_of_mem_interior_integrableExpSet
      (hs ⟨le_rfl, ht.le⟩)).bochnerIntegralExists = 0) :
    ∃ u ∈ Set.Ioo 0 t, K t = (iteratedDeriv 2 K u) * t ^ 2 / 2 := by
  have hu : UniqueDiffOn ℝ (Set.Icc 0 t) := uniqueDiffOn_Icc ht
  have h0 := hs (show (0 : ℝ) ∈ Set.Icc 0 t from ⟨le_rfl, ht.le⟩)
  have hK0 : K 0 = 0 := by rw [hK 0 h0, cgf_zero]
  rw [← sub_zero (K t)]
  nth_rw 3 [← sub_zero t]
  rw [← Set.uIoo_of_lt ht]
  convert! taylor_mean_remainder_lagrange_iteratedDeriv ht.ne ?_
  · have hd : derivWithin K (Set.Icc 0 t) 0 = 0 := by
      rw [(analyticAt_cgf hK h0).differentiableAt.derivWithin (hu 0 ⟨le_rfl, ht.le⟩),
        deriv_cgf_zero hK h0, hc, zero_div]
    simp [hd, hK0, Set.uIcc_of_lt ht]
  · rw [Set.uIcc_of_lt ht]
    exact ((analyticOn_cgf hK).mono hs).contDiffOn hu

end ProbabilityTheory
