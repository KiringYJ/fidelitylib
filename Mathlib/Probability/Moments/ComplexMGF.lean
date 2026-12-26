/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# The complex moment-generating function

The value at `z` requires integrability of `ω ↦ cexp (z * X ω)`. For a measurable random
variable, taking norms identifies this domain with the vertical strip above
`integrableExpSet X μ`, including any endpoints where the exponential is integrable.

The calculus API works with any `F : ℂ → ℂ` satisfying `IsComplexMGFOnStrip X μ F`.
All such functions have the same germ at every point of the open strip. In particular,
the derivatives and analytic continuation statements are independent of their values elsewhere.

* `complexMGF_ofReal` and `complexMGF_mul_I` give the real MGF and the characteristic function.
* `iteratedDeriv_complexMGF` computes all derivatives on the open strip.
* `eqOn_complexMGF_of_mgf` transports equality of real MGFs to the common open strip.
* `MeasureTheory.Measure.ext_of_complexMGF_eq` separates distributions of measurable
  random variables under finite measures.
-/

@[expose] public section

open MeasureTheory Filter Real Complex

open scoped MeasureTheory ProbabilityTheory ENNReal NNReal Topology

namespace ProbabilityTheory

variable {Ω : Type*} {m : SigmaAlgebra Ω} {X : Ω → ℝ} {μ : Measure Ω} {t : ℝ} {z : ℂ}

/-- The complex moment-generating function at a parameter of exponential integrability. -/
noncomputable def complexMGF (X : Ω → ℝ) (μ : Measure Ω) (z : ℂ)
    (h : Integrable (fun ω ↦ cexp (z * X ω)) μ) : ℂ :=
  L1.integral (h.toL1 _)

lemma complexMGF_eq_integral (h : Integrable (fun ω ↦ cexp (z * X ω)) μ) :
    complexMGF X μ z h = ∫ ω, cexp (z * X ω) ∂μ :=
  (MeasureTheory.integral_eq _ h).symm

lemma integrable_exp_mul_re_of_integrable_cexp
    (h : Integrable (fun ω ↦ cexp (z * X ω)) μ) :
    Integrable (fun ω ↦ rexp (z.re * X ω)) μ := by
  simpa [Complex.norm_exp] using h.norm

lemma integrable_cexp_mul_iff (hX : AEMeasurable X μ) :
    Integrable (fun ω ↦ cexp (z * X ω)) μ ↔ z.re ∈ integrableExpSet X μ :=
  ⟨integrable_exp_mul_re_of_integrable_cexp, integrable_cexp_mul_of_re_mem_integrableExpSet hX⟩

lemma integrable_cexp_mul_ofReal (h : Integrable (fun ω ↦ rexp (t * X ω)) μ) :
    Integrable (fun ω ↦ cexp (t * X ω)) μ := by
  have h' : Integrable (fun ω ↦ (rexp (t * X ω) : ℂ)) μ := h.ofReal
  simpa only [Complex.ofReal_exp, Complex.ofReal_mul] using h'

lemma complexMGF_id_map (hX : AEMeasurable X μ)
    (h : Integrable (fun ω ↦ cexp (z * X ω)) μ) :
    complexMGF id (μ.map X) z ((integrable_map_measure (g := fun x : ℝ ↦ cexp (z * x))
      hX (by fun_prop)).mpr h) = complexMGF X μ z h := by
  rw [complexMGF_eq_integral, complexMGF_eq_integral, integral_map hX (by fun_prop)]
  rfl

lemma complexMGF_congr_identDistrib {Ω' : Type*} {mΩ' : SigmaAlgebra Ω'} {μ' : Measure Ω'}
    {Y : Ω' → ℝ} (h : IdentDistrib X Y μ μ') (hx : Integrable (fun ω ↦ cexp (z * X ω)) μ) :
    complexMGF X μ z hx = complexMGF Y μ' z
      ((h.comp (show Measurable (fun x : ℝ ↦ cexp (z * x)) by fun_prop)).integrable_snd hx) := by
  rw [complexMGF_eq_integral, complexMGF_eq_integral]
  exact (h.comp (show Measurable (fun x : ℝ ↦ cexp (z * x)) by fun_prop)).integral_eq

lemma norm_complexMGF_le_mgf (h : Integrable (fun ω ↦ cexp (z * X ω)) μ) :
    ‖complexMGF X μ z h‖ ≤ mgf X μ z.re (integrable_exp_mul_re_of_integrable_cexp h) := by
  rw [complexMGF_eq_integral, mgf_eq_integral]
  simpa only [Complex.norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] using
    norm_integral_le_integral_norm (μ := μ) (fun ω ↦ cexp (z * X ω))

lemma complexMGF_ofReal (x : ℝ) (h : Integrable (fun ω ↦ rexp (x * X ω)) μ) :
    complexMGF X μ x (integrable_cexp_mul_ofReal h) = mgf X μ x h := by
  rw [complexMGF_eq_integral, mgf_eq_integral]
  norm_cast

lemma re_complexMGF_ofReal (x : ℝ) (h : Integrable (fun ω ↦ rexp (x * X ω)) μ) :
    (complexMGF X μ x (integrable_cexp_mul_ofReal h)).re = mgf X μ x h := by
  exact congrArg Complex.re (complexMGF_ofReal x h)

lemma integrable_cexp_mul_I [IsFiniteMeasure μ] (hX : AEMeasurable X μ) (t : ℝ) :
    Integrable (fun ω ↦ cexp (t * I * X ω)) μ :=
  integrable_cexp_mul_of_re_mem_integrableExpSet hX (by
    simpa using (show (0 : ℝ) ∈ integrableExpSet X μ from integrable_exp_mul_zero X))

lemma complexMGF_id_mul_I {μ : Measure ℝ} [IsFiniteMeasure μ] (t : ℝ) :
    complexMGF id μ (t * I) (integrable_cexp_mul_I aemeasurable_id t) = charFun μ t := by
  simp only [complexMGF_eq_integral, id_eq, charFun, RCLike.inner_apply, conj_trivial, ofReal_mul]
  congr with x
  ring_nf

lemma complexMGF_mul_I [IsFiniteMeasure μ] (hX : AEMeasurable X μ) (t : ℝ) :
    complexMGF X μ (t * I) (integrable_cexp_mul_I hX t) = charFun (μ.map X) t := by
  rw [← complexMGF_id_map hX, complexMGF_id_mul_I]

/-- Agreement with the complex MGF on the open strip, for calculus on open neighborhoods. -/
def IsComplexMGFOnStrip (X : Ω → ℝ) (μ : Measure Ω) (F : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, ∀ hz : z.re ∈ interior (integrableExpSet X μ),
    F z = complexMGF X μ z (integrable_cexp_mul_of_re_mem_interior_integrableExpSet hz)

theorem exists_isComplexMGFOnStrip (X : Ω → ℝ) (μ : Measure Ω) :
    ∃ F, IsComplexMGFOnStrip X μ F := by
  let s := {z : ℂ | z.re ∈ interior (integrableExpSet X μ)}
  let g : s → ℂ := fun z ↦ complexMGF X μ z
    (integrable_cexp_mul_of_re_mem_interior_integrableExpSet z.property)
  obtain ⟨F, hF⟩ := Subtype.val_injective.surjective_comp_right g
  exact ⟨F, fun z hz ↦ congrFun hF ⟨z, hz⟩⟩

variable {F G : ℂ → ℂ}

theorem IsComplexMGFOnStrip.eventuallyEq (hF : IsComplexMGFOnStrip X μ F)
    (hG : IsComplexMGFOnStrip X μ G) (hz : z.re ∈ interior (integrableExpSet X μ)) :
    F =ᶠ[𝓝 z] G := by
  filter_upwards [(isOpen_interior.preimage Complex.continuous_re).eventually_mem hz]
    with w hw using (hF w hw).trans (hG w hw).symm

lemma IsComplexMGFOnStrip.ofReal (hF : IsComplexMGFOnStrip X μ F)
    (ht : t ∈ interior (integrableExpSet X μ)) :
    F t = mgf X μ t (interior_subset (s := integrableExpSet X μ) ht) :=
  (hF t (by simpa using ht)).trans (complexMGF_ofReal t _)

section Analytic

/-- Differentiation under the integral on the interior strip only uses the local values
of the weighted integral. -/
lemma hasDerivAt_integral_pow_mul_exp (hz : z.re ∈ interior (integrableExpSet X μ)) (n : ℕ)
    (hF : ∀ w : ℂ, w.re ∈ interior (integrableExpSet X μ) →
      F w = ∫ ω, X ω ^ n * cexp (w * X ω) ∂μ) :
    HasDerivAt F (∫ ω, X ω ^ (n + 1) * cexp (z * X ω) ∂μ) z := by
  have he : F =ᶠ[𝓝 z] fun w ↦ ∫ ω, X ω ^ n * cexp (w * X ω) ∂μ := by
    filter_upwards [(isOpen_interior.preimage Complex.continuous_re).eventually_mem hz]
      with w hw using hF w hw
  rw [EventuallyEq.hasDerivAt_iff he]
  have hX : AEMeasurable X μ := aemeasurable_of_mem_interior_integrableExpSet hz
  have hz' := hz
  rw [mem_interior_iff_mem_nhds, mem_nhds_iff_exists_Ioo_subset] at hz'
  obtain ⟨l, u, hlu, h_subset⟩ := hz'
  let t := ((z.re - l) ⊓ (u - z.re)) / 2
  have h_pos : 0 < (z.re - l) ⊓ (u - z.re) := by simp [hlu.1, hlu.2]
  have ht : 0 < t := half_pos h_pos
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun ω ↦ |X ω| ^ (n + 1) * rexp (z.re * X ω + t / 2 * |X ω|))
    (F := fun z ω ↦ X ω ^ n * cexp (z * X ω))
    (F' := fun z ω ↦ X ω ^ (n + 1) * cexp (z * X ω)) (Metric.ball_mem_nhds _ (half_pos ht))
    ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact .of_forall fun z ↦ by fun_prop
  · exact integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet hz n
  · fun_prop
  · refine ae_of_all _ fun ω ε hε ↦ ?_
    simp only [norm_mul, norm_pow, norm_real, Real.norm_eq_abs]
    rw [Complex.norm_exp]
    simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    gcongr
    have : ε = z + (ε - z) := by simp
    rw [this, add_re, add_mul]
    gcongr _ + ?_
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    gcongr
    refine (abs_re_le_norm _).trans ?_
    simp only [Metric.mem_ball, dist_eq_norm] at hε
    exact hε.le
  · refine integrable_pow_abs_mul_exp_add_of_integrable_exp_mul ?_ ?_ ?_ ?_ (t := t) (n + 1)
    · exact h_subset (add_half_inf_sub_mem_Ioo hlu)
    · exact h_subset (sub_half_inf_sub_mem_Ioo hlu)
    · positivity
    · exact lt_of_lt_of_le (by simp [ht]) (le_abs_self _)
  · refine ae_of_all _ fun ω ε hε ↦ ?_
    simp_rw [pow_succ, mul_assoc]
    refine HasDerivAt.const_mul _ ?_
    simp_rw [← smul_eq_mul, Complex.exp_eq_exp_ℂ]
    convert! hasDerivAt_exp_smul_const (X ω : ℂ) ε using 1
    rw [smul_eq_mul, mul_comm]

theorem hasDerivAt_complexMGF (hF : IsComplexMGFOnStrip X μ F)
    (hz : z.re ∈ interior (integrableExpSet X μ)) :
    HasDerivAt F (∫ ω, X ω * cexp (z * X ω) ∂μ) z := by
  simpa using hasDerivAt_integral_pow_mul_exp (F := F) hz 0
    (fun w hw ↦ by simp [hF w hw, complexMGF_eq_integral])

theorem differentiableOn_complexMGF (hF : IsComplexMGFOnStrip X μ F) :
    DifferentiableOn ℂ F {z | z.re ∈ interior (integrableExpSet X μ)} :=
  fun _ hz ↦ (hasDerivAt_complexMGF hF hz).differentiableAt.differentiableWithinAt

theorem analyticOnNhd_complexMGF (hF : IsComplexMGFOnStrip X μ F) :
    AnalyticOnNhd ℂ F {z | z.re ∈ interior (integrableExpSet X μ)} :=
  (differentiableOn_complexMGF hF).analyticOnNhd (isOpen_interior.preimage Complex.continuous_re)

theorem analyticOn_complexMGF (hF : IsComplexMGFOnStrip X μ F) :
    AnalyticOn ℂ F {z | z.re ∈ interior (integrableExpSet X μ)} :=
  (analyticOnNhd_complexMGF hF).analyticOn

lemma analyticAt_complexMGF (hF : IsComplexMGFOnStrip X μ F)
    (hz : z.re ∈ interior (integrableExpSet X μ)) : AnalyticAt ℂ F z :=
  analyticOnNhd_complexMGF hF z hz

lemma hasDerivAt_iteratedDeriv_complexMGF (hF : IsComplexMGFOnStrip X μ F)
    (hz : z.re ∈ interior (integrableExpSet X μ)) (n : ℕ) :
    HasDerivAt (iteratedDeriv n F) (∫ ω, X ω ^ (n + 1) * cexp (z * X ω) ∂μ) z := by
  induction n generalizing z with
  | zero => simp [hasDerivAt_complexMGF hF hz]
  | succ n hn =>
    rw [iteratedDeriv_succ]
    exact hasDerivAt_integral_pow_mul_exp hz (n + 1) fun _ hw ↦ (hn hw).deriv

/-- Every extension has the same derivatives on the open strip. -/
lemma iteratedDeriv_complexMGF (hF : IsComplexMGFOnStrip X μ F)
    (hz : z.re ∈ interior (integrableExpSet X μ)) (n : ℕ) :
    iteratedDeriv n F z = ∫ ω, X ω ^ n * cexp (z * X ω) ∂μ := by
  cases n with
  | zero => simp [hF z hz, complexMGF_eq_integral]
  | succ n =>
    rw [iteratedDeriv_succ]
    exact (hasDerivAt_iteratedDeriv_complexMGF hF hz n).deriv

end Analytic

variable {Ω' : Type*} {mΩ' : SigmaAlgebra Ω'} {Y : Ω' → ℝ} {μ' : Measure Ω'}

lemma integrableExpSet_eq_of_mgf (hXY : MgfEq X μ Y μ') :
    integrableExpSet X μ = integrableExpSet Y μ' :=
  Set.ext fun t ↦ hXY.integrable_iff t

/-- Equality of the real MGFs gives equality throughout the interior strip. -/
lemma eqOn_complexMGF_of_mgf (hXY : MgfEq X μ Y μ')
    (hF : IsComplexMGFOnStrip X μ F) (hG : IsComplexMGFOnStrip Y μ' G) :
    Set.EqOn F G {z | z.re ∈ interior (integrableExpSet X μ)} := by
  by_cases h_empty : interior (integrableExpSet X μ) = ∅
  · simp [h_empty]
  obtain ⟨t, ht⟩ := Set.nonempty_iff_ne_empty.mpr h_empty
  have hY := analyticOnNhd_complexMGF hG
  rw [← integrableExpSet_eq_of_mgf hXY] at hY
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (analyticOnNhd_complexMGF hF) hY
    (convex_integrableExpSet.interior.linear_preimage reLm).isPreconnected
    (z₀ := (t : ℂ)) (by simp [ht]) ?_
  have h_real : ∃ᶠ (x : ℝ) in 𝓝[≠] t, F x = G x := by
    apply Eventually.frequently
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds ht)] with x hx
    have hy : x ∈ interior (integrableExpSet Y μ') := by
      rwa [← integrableExpSet_eq_of_mgf hXY]
    rw [hF.ofReal hx, hG.ofReal hy, hXY.eq (t := x)
      (interior_subset (s := integrableExpSet X μ) hx)
      (interior_subset (s := integrableExpSet Y μ') hy)]
  rw [frequently_iff_seq_forall] at h_real ⊢
  obtain ⟨xs, hx_tendsto, hx_eq⟩ := h_real
  refine ⟨fun n ↦ xs n, ?_, hx_eq⟩
  rw [tendsto_nhdsWithin_iff] at hx_tendsto ⊢
  exact ⟨tendsto_ofReal_iff.mpr hx_tendsto.1, by simpa using hx_tendsto.2⟩

theorem complexMGF_eq_of_mgf (hXY : MgfEq X μ Y μ')
    (hz : z.re ∈ interior (integrableExpSet X μ)) :
    complexMGF X μ z (integrable_cexp_mul_of_re_mem_interior_integrableExpSet hz) =
      complexMGF Y μ' z (integrable_cexp_mul_of_re_mem_interior_integrableExpSet
        (by rwa [← integrableExpSet_eq_of_mgf hXY])) := by
  obtain ⟨F, hF⟩ := exists_isComplexMGFOnStrip X μ
  obtain ⟨G, hG⟩ := exists_isComplexMGFOnStrip Y μ'
  exact (hF z hz).symm.trans ((eqOn_complexMGF_of_mgf hXY hF hG hz).trans
    (hG z (by rwa [← integrableExpSet_eq_of_mgf hXY])))

/-- Agreement at the common parameters of the complex MGFs determines the distributions.
In fact the imaginary axis suffices. -/
theorem _root_.MeasureTheory.Measure.ext_of_complexMGF_eq [IsFiniteMeasure μ]
    [IsFiniteMeasure μ'] (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ')
    (h : ∀ z hx hy, complexMGF X μ z hx = complexMGF Y μ' z hy) :
    μ.map X = μ'.map Y := by
  apply Measure.ext_of_charFun
  funext t
  rw [← complexMGF_mul_I hX, ← complexMGF_mul_I hY]
  exact h _ _ _

lemma _root_.MeasureTheory.Measure.ext_of_complexMGF_id_eq
    {μ μ' : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    (h : ∀ z hx hy, complexMGF id μ z hx = complexMGF id μ' z hy) :
    μ = μ' := by
  simpa using Measure.ext_of_complexMGF_eq aemeasurable_id aemeasurable_id h

end ProbabilityTheory
