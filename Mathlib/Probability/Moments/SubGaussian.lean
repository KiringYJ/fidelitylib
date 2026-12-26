/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/
module

public import Mathlib.Data.Nat.Monus
public import Mathlib.Probability.Kernel.Condexp
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Moments.Tilted

/-!
# Sub-Gaussian random variables

This presentation of sub-Gaussian random variables is inspired by section 2.5 of
[vershynin2018high]. Let `X` be a random variable. Consider the following five properties, in which
`Kᵢ` are positive reals,
* (i) for all `t ≥ 0`, `ℙ(|X| ≥ t) ≤ 2 * exp(-t^2 / K₁^2)`,
* (ii) for all `p : ℕ` with `1 ≤ p`, `𝔼[|X|^p]^(1/p) ≤ K₂ sqrt(p)`,
* (iii) for all `|t| ≤ 1/K₃`, `𝔼[exp (t^2 * X^2)] ≤ exp (K₃^2 * t^2)`,
* (iv) `𝔼[exp(X^2 / K₄)] ≤ 2`,
* (v) for all `t : ℝ`, `𝔼[exp (t * X)] ≤ exp (K₅ * t^2 / 2)`.

Properties (i) to (iv) are equivalent, in the sense that there exists a constant `C` such that
if `X` satisfies one of those properties with constant `K`, then it satisfies any other one with
constant at most `CK`.

If `𝔼[X] = 0` then properties (i)-(iv) are equivalent to (v) in that same sense.
Property (v) implies that `X` has expectation zero.

The name sub-Gaussian is used by various authors to refer to any one of (i)-(v). We will say that a
random variable has sub-Gaussian moment-generating function (mgf) with constant `K₅` to mean that
property (v) holds with that constant. The function `exp (K₅ * t^2 / 2)` which appears in
property (v) is the mgf of a Gaussian with variance `K₅`.
That property (v) is the most convenient one to work with if one wants to prove concentration
inequalities using Chernoff's method.

TODO: implement definitions for (i)-(iv) when it makes sense. For example the maximal constant `K₄`
such that (iv) is true is an Orlicz norm. Prove relations between those properties.

### Conditionally sub-Gaussian random variables and kernels

A related notion to sub-Gaussian random variables is that of conditionally sub-Gaussian random
variables. A random variable `X` is conditionally sub-Gaussian in the sense of (v) with respect to
a sigma-algebra `m` and a measure `μ` if for all `t : ℝ`, `exp (t * X)` is `μ`-integrable and
the conditional expectation of `exp (t * X)` given `m` is almost surely bounded by
`exp (c * t^2 / 2)` for some constant `c`.

The sub-Gaussian property is a special case of a notion of sub-Gaussianity with respect to a kernel
and a measure, with a constant kernel. The conditionally sub-Gaussian property is stated with
conditional expectations, which exist on every measurable space; when the joint law of `(ω, ω)` has
a unique conditional kernel, for example on a standard Borel space, it is sub-Gaussianity with
respect to any representative of the conditional expectation kernel.

## Main definitions

* `Kernel.HasSubgaussianMGF`: a random variable `X` has a sub-Gaussian moment-generating function
  with parameter `c` with respect to a kernel `κ` and a measure `ν` if for `ν`-almost all `ω'`,
  for all `t : ℝ`, the moment-generating function of `X` with respect to `κ ω'` is bounded by
  `exp (c * t ^ 2 / 2)`.
* `HasCondSubgaussianMGF`: a random variable `X` has a conditionally sub-Gaussian moment-generating
  function with parameter `c` with respect to a sigma-algebra `m` and a measure `μ` if for all
  `t : ℝ`, `exp (t * X)` is `μ`-integrable and the conditional expectation of `exp (t * X)` given
  `m` is almost surely bounded by `exp (c * t ^ 2 / 2)`. When the joint law of `(ω, ω)` has a
  unique conditional kernel, this is `Kernel.HasSubgaussianMGF` with respect to any representative
  of the conditional expectation kernel `condExpKernel μ hm` and the restriction of `μ` to the
  sigma-algebra `m` (`hasCondSubgaussianMGF_iff_of_mem`).
* `HasSubgaussianMGF`: a random variable `X` has a sub-Gaussian moment-generating function
  with parameter `c` with respect to a measure `μ` if for all `t : ℝ`, `exp (t * X)`
  is `μ`-integrable and the moment-generating function of `X` is bounded by `exp (c * t ^ 2 / 2)`
  for all `t : ℝ`.
  This is equivalent to `Kernel.HasSubgaussianMGF` with a constant kernel.
  See `HasSubgaussianMGF_iff_kernel`.

## Main statements

* `measure_sum_ge_le_of_iIndepFun`: Hoeffding's inequality for sums of independent sub-Gaussian
  random variables.
* `hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`: Hoeffding's lemma for random variables with
  expectation zero.
* `measure_sum_ge_le_of_hasCondSubgaussianMGF`: the Azuma-Hoeffding inequality for sub-Gaussian
  random variables.

## Implementation notes

### Definition of `Kernel.HasSubgaussianMGF`

The field `integrable_exp_mul` requires integrability under `κ ∘ₘ ν` for every parameter.
By first taking the countably many integer parameters and then using the intervening
integrability intervals, `ae_forall_integrable_exp_mul` gives a common full-measure set
on which every pointwise MGF exists. The bound `mgf_le` applies to those values.
A zero kernel has a genuine zero MGF. The corresponding CGF estimate requires a positive MGF.

For a representative of the conditional expectation kernel, that integrability condition is
integrability of `exp (t * X)` with respect to `μ`.

### Definition of `HasCondSubgaussianMGF`

`HasCondSubgaussianMGF` asks, for all `t`, that `exp (t * X)` be `μ`-integrable and that its
conditional expectation given `m` be at most `exp (c * t ^ 2 / 2)` `μ`-almost everywhere, where
`hm` states that `m` is a sub-sigma-algebra. The integrability at `t = 0` makes `μ` finite, so these
conditional expectations exist and are unique almost everywhere on every measurable space.

When the joint law of `(ω, ω)` has a unique conditional kernel, for example on a standard Borel
space, the mgf `mgf X (η ·) t` of `X` with respect to an s-finite representative `η` of the
conditional expectation kernel `condExpKernel μ hm` is a conditional expectation of `exp (t * X)`,
and `η ∘ₘ μ.trim hm = μ`.
The bounds for rational `t` then hold for `μ.trim hm`-almost all `ω` at once and extend to all `t`
by continuity of the mgf, so the property is `Kernel.HasSubgaussianMGF X c η (μ.trim hm)`
(`hasCondSubgaussianMGF_iff_of_mem`). Since `Kernel.HasSubgaussianMGF` only depends on the
almost-everywhere class of the kernel, this holds for every representative.

## References

* [R. Vershynin, *High-dimensional probability: An introduction with applications in data
  science*][vershynin2018high]

-/

@[expose] public section

open MeasureTheory Real

open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section Kernel

variable {Ω Ω' : Type*} {mΩ : SigmaAlgebra Ω} {mΩ' : SigmaAlgebra Ω'}
  {ν : Measure Ω'} {κ : Kernel Ω' Ω} {X : Ω → ℝ} {c : ℝ≥0}

/-! ### Sub-Gaussian with respect to a kernel and a measure -/

/-- A random variable `X` has a sub-Gaussian moment-generating function with parameter `c`
with respect to a kernel `κ` and a measure `ν` if for `ν`-almost all `ω'`, for all `t : ℝ`,
the moment-generating function of `X` with respect to `κ ω'` is bounded by `exp (c * t ^ 2 / 2)`.
If `κ` is a Markov kernel, this implies in particular that `X` has expectation 0 with respect to
`κ ω'` for `ν`-almost all `ω'`. -/
structure Kernel.HasSubgaussianMGF (X : Ω → ℝ) (c : ℝ≥0)
    (κ : Kernel Ω' Ω) (ν : Measure Ω' := by volume_tac) : Prop where
  integrable_exp_mul : ∀ t, Integrable (fun ω ↦ exp (t * X ω)) (κ ∘ₘ ν)
  mgf_le : ∀ᵐ ω' ∂ν, ∀ t (ht : Integrable (fun ω ↦ exp (t * X ω)) (κ ω')),
    mgf X (κ ω') t ht ≤ exp (c * t ^ 2 / 2)

namespace Kernel.HasSubgaussianMGF

section BasicProperties

lemma aestronglyMeasurable (h : HasSubgaussianMGF X c κ ν) :
    AEStronglyMeasurable X (κ ∘ₘ ν) := by
  have h_int := h.integrable_exp_mul 1
  simpa using (aemeasurable_of_aemeasurable_exp h_int.1.aemeasurable).aestronglyMeasurable

lemma ae_integrable_exp_mul (h : HasSubgaussianMGF X c κ ν) (t : ℝ) :
    ∀ᵐ ω' ∂ν, Integrable (fun y ↦ exp (t * X y)) (κ ω') :=
  Measure.ae_integrable_of_integrable_comp (h.integrable_exp_mul t)

lemma ae_aestronglyMeasurable (h : HasSubgaussianMGF X c κ ν) :
    ∀ᵐ ω' ∂ν, AEStronglyMeasurable X (κ ω') := by
  have h_int := h.ae_integrable_exp_mul 1
  filter_upwards [h_int] with ω h_int
  simpa using (aemeasurable_of_aemeasurable_exp h_int.1.aemeasurable).aestronglyMeasurable

lemma ae_forall_integrable_exp_mul (h : HasSubgaussianMGF X c κ ν) :
    ∀ᵐ ω' ∂ν, ∀ t, Integrable (fun ω ↦ exp (t * X ω)) (κ ω') := by
  have h_int (n : ℤ) : ∀ᵐ ω' ∂ν, Integrable (fun ω ↦ exp (n * X ω)) (κ ω') :=
    h.ae_integrable_exp_mul _
  rw [← ae_all_iff] at h_int
  filter_upwards [h_int] with ω' h_int t
  exact integrable_exp_mul_of_le_of_le (h_int _) (h_int _) (Int.floor_le t) (Int.le_ceil t)

lemma ae_forall_memLp_exp_mul (h : HasSubgaussianMGF X c κ ν) (p : ℝ≥0) :
    ∀ᵐ ω' ∂ν, ∀ t, MemLp (fun ω ↦ exp (t * X ω)) p (κ ω') := by
  filter_upwards [h.ae_forall_integrable_exp_mul] with ω' hi t
  constructor
  · exact (hi t).1
  · by_cases hp : p = 0
    · simp [hp]
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (mod_cast hp) (by simp),
      ENNReal.coe_toReal]
    have hf := (hi (p * t)).lintegral_lt_top
    convert! hf using 3 with ω
    rw [enorm_eq_ofReal (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity),
      ← exp_mul, mul_comm, ← mul_assoc]
    positivity

lemma memLp_exp_mul (h : HasSubgaussianMGF X c κ ν) (t : ℝ) (p : ℝ≥0) :
    MemLp (fun ω ↦ exp (t * X ω)) p (κ ∘ₘ ν) := by
  by_cases hp0 : p = 0
  · simpa [hp0] using (h.integrable_exp_mul t).1
  constructor
  · exact (h.integrable_exp_mul t).1
  · rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (mod_cast hp0) (by simp)]
    simp only [ENNReal.coe_toReal]
    have h' := (h.integrable_exp_mul (p * t)).2
    rw [hasFiniteIntegral_def] at h'
    convert! h' using 3 with ω
    rw [enorm_eq_ofReal (by positivity), enorm_eq_ofReal (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity), ← exp_mul, mul_comm, ← mul_assoc]
    positivity

lemma cgf_le (h : HasSubgaussianMGF X c κ ν) :
    ∀ᵐ ω' ∂ν, ∀ t (ht : Integrable (fun ω ↦ exp (t * X ω)) (κ ω'))
      (hpos : 0 < mgf X (κ ω') t ht), cgf X (κ ω') t ht hpos ≤ c * t ^ 2 / 2 := by
  filter_upwards [h.mgf_le] with ω' h t ht hpos
  exact (log_le_log hpos (h t ht)).trans_eq (log_exp _)

lemma isFiniteMeasure (h : HasSubgaussianMGF X c κ ν) :
    ∀ᵐ ω' ∂ν, IsFiniteMeasure (κ ω') := by
  filter_upwards [h.ae_integrable_exp_mul 0, h.mgf_le] with ω' h h_mgf
  simpa [integrable_const_iff] using h

lemma measure_univ_le_one (h : HasSubgaussianMGF X c κ ν) :
    ∀ᵐ ω' ∂ν, κ ω' Set.univ ≤ 1 := by
  filter_upwards [h.isFiniteMeasure, h.mgf_le] with ω' h h_mgf
  suffices (κ ω').real Set.univ ≤ 1 by
    rwa [← ENNReal.ofReal_one, ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) zero_le_one]
  simpa using h_mgf 0 (integrable_exp_mul_zero X)

end BasicProperties

protected lemma of_rat (h_int : ∀ t : ℝ, Integrable (fun ω ↦ exp (t * X ω)) (κ ∘ₘ ν))
    (h_mgf : ∀ q : ℚ, ∀ᵐ ω' ∂ν, ∀ hq : Integrable (fun ω ↦ exp (q * X ω)) (κ ω'),
      mgf X (κ ω') q hq ≤ exp ((c : ℝ) * (q : ℝ) ^ 2 / 2)) :
    Kernel.HasSubgaussianMGF X c κ ν where
  integrable_exp_mul := h_int
  mgf_le := by
    rw [← ae_all_iff] at h_mgf
    have h_int : ∀ᵐ ω' ∂ν, ∀ t, Integrable (fun ω ↦ exp (t * X ω)) (κ ω') := by
      have h_int' (n : ℤ) := Measure.ae_integrable_of_integrable_comp (h_int n)
      rw [← ae_all_iff] at h_int'
      filter_upwards [h_int'] with ω' h_int t
      exact integrable_exp_mul_of_le_of_le (h_int _) (h_int _) (Int.floor_le t) (Int.le_ceil t)
    filter_upwards [h_mgf, h_int] with ω' h_mgf h_int t ht
    change mgf X (κ ω') t (h_int t) ≤ _
    have closed := isClosed_le (continuous_mgf h_int)
      (show Continuous (fun s : ℝ ↦ exp ((c : ℝ) * s ^ 2 / 2)) by fun_prop)
    exact Rat.denseRange_cast.induction_on t closed (fun q ↦ h_mgf q (h_int q))

@[simp]
lemma fun_zero [IsFiniteMeasure ν] [IsZeroOrMarkovKernel κ] :
    HasSubgaussianMGF (fun _ ↦ 0) 0 κ ν where
  integrable_exp_mul := by simp
  mgf_le := by simp

@[simp]
lemma zero [IsFiniteMeasure ν] [IsZeroOrMarkovKernel κ] : HasSubgaussianMGF 0 0 κ ν := fun_zero

@[simp]
lemma zero_kernel : HasSubgaussianMGF X c (0 : Kernel Ω' Ω) ν := by
  constructor
  · simp [FunLike.coe_zero]
  · simp [exp_nonneg]

@[simp]
lemma zero_measure : HasSubgaussianMGF X c κ (0 : Measure Ω') := ⟨by simp, by simp⟩

lemma neg {c : ℝ≥0} (h : HasSubgaussianMGF X c κ ν) : HasSubgaussianMGF (-X) c κ ν where
  integrable_exp_mul t := by simpa using h.integrable_exp_mul (-t)
  mgf_le := by
    filter_upwards [h.mgf_le, h.ae_forall_integrable_exp_mul] with ω' hm hi t ht
    simpa [mgf_eq_lintegral] using hm (-t) (hi (-t))

lemma congr {Y : Ω → ℝ} (h : HasSubgaussianMGF X c κ ν) (h' : X =ᵐ[κ ∘ₘ ν] Y) :
    HasSubgaussianMGF Y c κ ν where
  integrable_exp_mul t := by
    refine (integrable_congr ?_).mpr (h.integrable_exp_mul t)
    filter_upwards [h'] with ω hω using by rw [hω]
  mgf_le := by
    have h'' := Measure.ae_ae_of_ae_comp h'
    filter_upwards [h.mgf_le, h'', h.ae_forall_integrable_exp_mul] with ω' hm he hi t ht
    exact (mgf_congr he (hi t)).symm.trans_le (hm t (hi t))

lemma _root_.ProbabilityTheory.Kernel.HasSubgaussianMGF_congr {Y : Ω → ℝ} (h : X =ᵐ[κ ∘ₘ ν] Y) :
    HasSubgaussianMGF X c κ ν ↔ HasSubgaussianMGF Y c κ ν :=
  ⟨fun hX ↦ congr hX h, fun hY ↦ congr hY (ae_eq_symm h)⟩

/-- The sub-Gaussian property only depends on the `ν`-almost-everywhere class of the kernel. -/
lemma congr_kernel {η : Kernel Ω' Ω} (h : HasSubgaussianMGF X c κ ν) (h' : ⇑κ =ᵐ[ν] ⇑η) :
    HasSubgaussianMGF X c η ν where
  integrable_exp_mul t := Measure.comp_congr h' ▸ h.integrable_exp_mul t
  mgf_le := by
    filter_upwards [h.mgf_le, h'] with ω' h_mgf hω'
    rwa [← hω']

lemma of_map {Ω'' : Type*} {mΩ'' : SigmaAlgebra Ω''} {κ : Kernel Ω' Ω''}
    {Y : Ω'' → Ω} {X : Ω → ℝ} (hY : Measurable Y) (h : HasSubgaussianMGF X c (κ.map Y) ν) :
    HasSubgaussianMGF (X ∘ Y) c κ ν where
  integrable_exp_mul t := by
    have h1 := h.integrable_exp_mul t
    rwa [← Measure.map_comp _ _ hY, integrable_map_measure (by fun_prop) h1.aestronglyMeasurable]
      at h1
  mgf_le := by
    filter_upwards [h.ae_forall_integrable_exp_mul, h.mgf_le] with ω' hi hm t ht
    have h' := hm t (hi t)
    rw [Kernel.map_apply _ _ hY] at hi
    simp only [mgf_eq_integral, Kernel.map_apply _ _ hY] at h'
    rw [integral_map hY.aemeasurable (hi t).aestronglyMeasurable
      (Integrable.comp_aemeasurable (g := fun y ↦ exp (t * X y))
        hY.aemeasurable (hi t)).bochnerIntegralExists] at h'
    exact (mgf_eq_integral ht).trans_le h'

lemma id_map_iff (hX : Measurable X) :
    HasSubgaussianMGF id c (κ.map X) ν ↔ HasSubgaussianMGF X c κ ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun t ↦ ?_, ?_⟩⟩
  · change HasSubgaussianMGF (id ∘ X) c κ ν
    exact .of_map hX h
  · rw [← Kernel.deterministic_comp_eq_map hX, ← Measure.comp_assoc,
      Measure.deterministic_comp_eq_map, integrable_map_measure hX.aemeasurable (by fun_prop)]
    exact h.integrable_exp_mul t
  · filter_upwards [h.mgf_le, h.ae_forall_integrable_exp_mul] with ω' hm hi t ht
    simp only [mgf_eq_lintegral, Kernel.map_apply _ _ hX]
    rw [MeasureTheory.lintegral_map (by fun_prop) hX]
    simpa [mgf_eq_lintegral] using hm t (hi t)

protected lemma const_mul (h : HasSubgaussianMGF X c κ ν) (r : ℝ) :
    HasSubgaussianMGF (fun ω ↦ r * X ω) (.mk (r ^ 2) (sq_nonneg r) * c) κ ν where
  integrable_exp_mul t := by
    simp_rw [← mul_assoc]
    exact h.integrable_exp_mul (t * r)
  mgf_le := by
    filter_upwards [h.mgf_le, h.ae_forall_integrable_exp_mul] with ω hω hi t ht
    rw [mgf_const_mul r (hi (r * t))]
    refine (hω (r * t) (hi _)).trans_eq ?_
    congr 1
    simp only [NNReal.coe_mul, NNReal.coe_mk]
    ring

section ChernoffBound

lemma measure_ge_le_exp_add (h : HasSubgaussianMGF X c κ ν) (ε : ℝ) :
    ∀ᵐ ω' ∂ν, ∀ t, 0 ≤ t → (κ ω').real {ω | ε ≤ X ω} ≤ exp (-t * ε + c * t ^ 2 / 2) := by
  filter_upwards [h.mgf_le, h.ae_forall_integrable_exp_mul, h.isFiniteMeasure] with ω' h1 h2 _ t ht
  calc (κ ω').real {ω | ε ≤ X ω}
  _ ≤ exp (-t * ε) * mgf X (κ ω') t (h2 t) := measure_ge_le_exp_mul_mgf ε ht (h2 t)
  _ ≤ exp (-t * ε + c * t ^ 2 / 2) := by
    rw [exp_add]
    gcongr
    exact h1 t (h2 t)

/-- Chernoff bound on the right tail of a sub-Gaussian random variable. -/
lemma measure_ge_le (h : HasSubgaussianMGF X c κ ν) {ε : ℝ} (hε : 0 ≤ ε)
    {hc : IsUnit (2 * (c : ℝ))} :
    ∀ᵐ ω' ∂ν, (κ ω').real {ω | ε ≤ X ω} ≤ exp (-ε ^ 2 / (2 * (c : ℝ))) := by
  have hc' : IsUnit (c : ℝ) := isUnit_of_mul_isUnit_right hc
  let r := Checked.div ε (c : ℝ) hc'
  have hrc : r * c = ε := div_mul_cancel₀ ε
  filter_upwards [measure_ge_le_exp_add h ε] with ω' h
  calc (κ ω').real {ω | ε ≤ X ω}
  _ ≤ exp (-r * ε + c * r ^ 2 / 2) := h r (div_nonneg hε c.coe_nonneg)
  _ = exp (-ε ^ 2 / (2 * (c : ℝ))) := by
    apply congrArg exp
    apply eq_div_iff.2
    calc
      _ = -(r * c) * ε * 2 + (c * r ^ 2 / 2 * 2) * c := by ring
      _ = -ε * ε * 2 + (c * r ^ 2) * c := by rw [hrc, div_mul_cancel₀]
      _ = -ε * ε * 2 + (r * c) ^ 2 := by ring
      _ = _ := by rw [hrc]; ring

end ChernoffBound

section Zero

lemma measure_pos_eq_zero_of_hasSubGaussianMGF_zero (h : HasSubgaussianMGF X 0 κ ν) :
    ∀ᵐ ω' ∂ν, (κ ω') {ω | 0 < X ω} = 0 := by
  have hs : {ω | 0 < X ω} = ⋃ ε : {ε : ℚ // 0 < ε}, {ω | ε ≤ X ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, exists_prop]
    constructor
    · intro hp
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn hp
      exact ⟨q, (q.cast_pos.1 h1), h2.le⟩
    · intro ⟨q, h1, h2⟩
      exact lt_of_lt_of_le (q.cast_pos.2 h1) h2
  have hb (ε : ℚ) : ∀ᵐ ω' ∂ν, 0 < ε → (κ ω') {ω | ε ≤ X ω} = 0 := by
    filter_upwards [h.measure_ge_le_exp_add ε, h.isFiniteMeasure] with ω' hm _ hε
    simp only [neg_mul, NNReal.coe_zero, zero_mul, zero_div, add_zero] at hm
    suffices (κ ω').real {ω | ε ≤ X ω} = 0 by simpa [Measure.real, ENNReal.toReal_eq_zero_iff]
    have hl : Filter.Tendsto (fun t ↦ rexp (-(t * ε))) Filter.atTop (𝓝 0) := by
      apply tendsto_exp_neg_atTop_nhds_zero.comp
      exact Filter.Tendsto.atTop_mul_const (ε.cast_pos.2 hε) (fun _ a ↦ a)
    apply le_antisymm
    · exact ge_of_tendsto hl (Filter.eventually_atTop.2 ⟨0, hm⟩)
    · exact measureReal_nonneg
  /- `ν`-almost everywhere, `{ω | 0 < X ω}` is a countable union of `κ ω'`-null sets. -/
  filter_upwards [ae_all_iff.2 hb] with ω' hn
  simp only [hs, measure_iUnion_null_iff, Subtype.forall]
  exact fun _ ↦ hn _

lemma ae_eq_zero_of_hasSubgaussianMGF_zero (h : HasSubgaussianMGF X 0 κ ν) :
    ∀ᵐ ω' ∂ν, X =ᵐ[κ ω'] 0 := by
  filter_upwards [(h.neg).measure_pos_eq_zero_of_hasSubGaussianMGF_zero,
    h.measure_pos_eq_zero_of_hasSubGaussianMGF_zero]
  intro ω' h1 h2
  simp_rw [Pi.neg_apply, Left.neg_pos_iff] at h1
  apply nonpos_iff_eq_zero.1
  calc (κ ω') {ω | X ω ≠ 0}
  _ = (κ ω') {ω | X ω < 0 ∨ 0 < X ω} := by simp_rw [ne_iff_lt_or_gt]
  _ ≤ (κ ω') {ω | X ω < 0} + (κ ω') {ω | 0 < X ω} := measure_union_le _ _
  _ = 0 := by simp [h1, h2]

/-- Auxiliary lemma for `ae_eq_zero_of_hasSubgaussianMGF_zero'`. -/
lemma ae_eq_zero_of_hasSubgaussianMGF_zero_of_measurable
    (hX : Measurable X) (h : HasSubgaussianMGF X 0 κ ν) :
    X =ᵐ[κ ∘ₘ ν] 0 := by
  rw [Filter.EventuallyEq, Measure.ae_comp_iff (measurableSet_eq_fun hX (by fun_prop))]
  exact h.ae_eq_zero_of_hasSubgaussianMGF_zero

lemma ae_eq_zero_of_hasSubgaussianMGF_zero' (h : HasSubgaussianMGF X 0 κ ν) :
    X =ᵐ[κ ∘ₘ ν] 0 := by
  have hX := h.aestronglyMeasurable
  have h' : HasSubgaussianMGF (hX.mk X) 0 κ ν := h.congr hX.ae_eq_mk
  exact hX.ae_eq_mk.trans (ae_eq_zero_of_hasSubgaussianMGF_zero_of_measurable hX.measurable_mk h')

end Zero

section Add

lemma add {Y : Ω → ℝ} {cX cY : ℝ≥0} (hX : HasSubgaussianMGF X cX κ ν)
    (hY : HasSubgaussianMGF Y cY κ ν) :
    HasSubgaussianMGF (fun ω ↦ X ω + Y ω) ((cX.sqrt + cY.sqrt) ^ 2) κ ν := by
  by_cases hX0 : cX = 0
  · simp only [hX0, NNReal.sqrt_zero, zero_add, NNReal.sq_sqrt] at hX ⊢
    refine hY.congr ?_
    filter_upwards [ae_eq_zero_of_hasSubgaussianMGF_zero' hX] with ω hX0 using by simp [hX0]
  by_cases hY0 : cY = 0
  · simp only [hY0, NNReal.sqrt_zero, add_zero, NNReal.sq_sqrt] at hY ⊢
    refine hX.congr ?_
    filter_upwards [ae_eq_zero_of_hasSubgaussianMGF_zero' hY] with ω hY0 using by simp [hY0]
  exact
  { integrable_exp_mul t := by
      simp_rw [mul_add, exp_add]
      convert! MemLp.integrable_mul (hX.memLp_exp_mul t 2) (hY.memLp_exp_mul t 2)
      norm_cast
      infer_instance
    mgf_le := by
      let x := cX.sqrt
      let y := cY.sqrt
      let s := x + y
      have hx : 0 < x := pos_iff_ne_zero.2 (NNReal.sqrt_eq_zero.not.2 hX0)
      have hy : 0 < y := pos_iff_ne_zero.2 (NNReal.sqrt_eq_zero.not.2 hY0)
      have hs : 0 < s := add_pos hx hy
      have hx' : 0 < (x : ℝ) := NNReal.coe_pos.2 hx
      have hy' : 0 < (y : ℝ) := NNReal.coe_pos.2 hy
      have hs' : 0 < (s : ℝ) := NNReal.coe_pos.2 hs
      let p := Checked.div s x hx.ne'.isUnit
      let q := Checked.div s y hy.ne'.isUnit
      have hp_def : (p : ℝ) = (s : ℝ) / (x : ℝ) := NNReal.coe_div s x
      have hq_def : (q : ℝ) = (s : ℝ) / (y : ℝ) := NNReal.coe_div s y
      have hp : 0 < (p : ℝ) := hp_def.symm ▸ div_pos hs' hx'
      have hq : 0 < (q : ℝ) := hq_def.symm ▸ div_pos hs' hy'
      have hp_mul : (p : ℝ) * x = s := by rw [hp_def, div_mul_cancel₀]
      have hq_mul : (q : ℝ) * y = s := by rw [hq_def, div_mul_cancel₀]
      have hp_inv : 1 / (p : ℝ) = (x : ℝ) / (s : ℝ) := by
        apply div_eq_div_iff.2
        simpa only [one_mul, mul_one, mul_comm] using hp_mul.symm
      have hq_inv : 1 / (q : ℝ) = (y : ℝ) / (s : ℝ) := by
        apply div_eq_div_iff.2
        simpa only [one_mul, mul_one, mul_comm] using hq_mul.symm
      have hpq : (p : ℝ).HolderConjugate q := by
        refine ⟨hp, hq, one_ne_zero, ?_⟩
        have hsum : 1 / (p : ℝ) + 1 / (q : ℝ) = 1 := by
          rw [hp_inv, hq_inv, ← add_div]
          exact div_self
        simpa only [one_div₀, inv_one₀] using hsum
      filter_upwards [hX.mgf_le, hY.mgf_le, hX.ae_forall_memLp_exp_mul p,
        hY.ae_forall_memLp_exp_mul q, hX.ae_forall_integrable_exp_mul,
        hY.ae_forall_integrable_exp_mul] with ω' hmX hmY hlX hlY hiX hiY t ht
      have hxmem : MemLp (fun ω ↦ exp (t * X ω)) (ENNReal.ofReal p) (κ ω') := by
        simpa using hlX t
      have hymem : MemLp (fun ω ↦ exp (t * Y ω)) (ENNReal.ofReal q) (κ ω') := by
        simpa using hlY t
      have hmul := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
        (ae_of_all _ fun _ ↦ exp_nonneg _) (ae_of_all _ fun _ ↦ exp_nonneg _) hxmem hymem
      refine le_trans (le_of_eq ?_) (hmul.trans ?_)
      · rw [mgf_eq_integral]
        exact integral_congr_ae (.of_forall fun _ ↦ by simp [mul_add, exp_add])
          ht.bochnerIntegralExists
      simp_rw [← exp_mul _ p, ← exp_mul _ q, mul_right_comm t _ p, mul_right_comm t _ q]
      refine le_trans ?_ (show exp (cX * (t * p) ^ 2 / 2) ^ (1 / (p : ℝ)) *
          exp (cY * (t * q) ^ 2 / 2) ^ (1 / (q : ℝ)) = _ from ?_).le
      · gcongr
        · simpa only [mgf_eq_integral] using hmX (t * p) (hiX _)
        · simpa only [mgf_eq_integral] using hmY (t * q) (hiY _)
      · simp only [← exp_mul, ← exp_add, exp_eq_exp]
        have hexponent (d r : ℝ) (hr : IsUnit r) :
            d * (t * r) ^ 2 / 2 * (1 / r) = d * r * t ^ 2 / 2 := by
          rw [← mul_div_right_comm₀]
          congr 1
          calc
            _ = d * r * t ^ 2 * (r * (1 / r)) := by ring
            _ = _ := by rw [mul_one_div_cancel, mul_one]
        have hweight (u d r : ℝ) (hu : u ^ 2 = d) (hr : r * u = s) :
            d * r = u * s := by rw [← hu, ← hr]; ring
        have hx_sq : (x : ℝ) ^ 2 = cX := by exact_mod_cast NNReal.sq_sqrt cX
        have hy_sq : (y : ℝ) ^ 2 = cY := by exact_mod_cast NNReal.sq_sqrt cY
        rw [hexponent _ _ hp.ne'.isUnit, hexponent _ _ hq.ne'.isUnit,
          hweight _ _ _ hx_sq hp_mul, hweight _ _ _ hy_sq hq_mul, ← add_div]
        congr 1
        change (x : ℝ) * s * t ^ 2 + (y : ℝ) * s * t ^ 2 = (s : ℝ) ^ 2 * t ^ 2
        rw [pow_two (s : ℝ)]
        change _ = ((x : ℝ) + (y : ℝ)) * s * t ^ 2
        ring }

variable {Ω'' : Type*} {mΩ'' : SigmaAlgebra Ω''} {Y : Ω'' → ℝ} {cY : ℝ≥0}

lemma prodMkLeft_compProd [IsSFiniteKernel κ] {η : Kernel Ω Ω''}
    (h : HasSubgaussianMGF Y cY η (κ ∘ₘ ν)) :
    HasSubgaussianMGF Y cY (prodMkLeft Ω' η) (ν ⊗ₘ κ) := by
  constructor
  · simpa using h.integrable_exp_mul
  · have h2 := h.mgf_le
    rw [← Measure.snd_compProd, Measure.snd] at h2
    exact ae_of_ae_map (by fun_prop) h2

variable [IsSFiniteKernel κ]

lemma integrable_exp_add_compProd {η : Kernel (Ω' × Ω) Ω''} [IsZeroOrMarkovKernel η]
    (hX : HasSubgaussianMGF X c κ ν) (hY : HasSubgaussianMGF Y cY η (ν ⊗ₘ κ)) (t : ℝ) :
    Integrable (fun ω ↦ exp (t * (X ω.1 + Y ω.2))) ((κ ⊗ₖ η) ∘ₘ ν) := by
  rcases eq_zero_or_isMarkovKernel η with rfl | hη
  · simp [FunLike.coe_zero]
  simp_rw [mul_add, exp_add]
  refine MemLp.integrable_mul (p := 2) (q := 2) ?_ ?_
  · have h := hX.memLp_exp_mul t 2
    simp only [ENNReal.coe_ofNat] at h
    have : κ ∘ₘ ν = ((κ ⊗ₖ η) ∘ₘ ν).map Prod.fst measurable_fst.aemeasurable := by
      symm
      calc
        ((κ ⊗ₖ η) ∘ₘ ν).map Prod.fst = ((κ ⊗ₖ η).map Prod.fst) ∘ₘ ν :=
          Measure.map_comp _ _ measurable_fst
        _ = (κ ⊗ₖ η).fst ∘ₘ ν := congrArg (fun ξ : Kernel Ω' Ω ↦ ξ ∘ₘ ν)
          (Kernel.fst_eq (κ ⊗ₖ η)).symm
        _ = κ ∘ₘ ν := congrArg (fun ξ : Kernel Ω' Ω ↦ ξ ∘ₘ ν)
          (Kernel.fst_compProd κ η)
    rwa [this, memLp_map_measure_iff measurable_fst.aemeasurable h.1] at h
  · have h := hY.memLp_exp_mul t 2
    rwa [ENNReal.coe_ofNat, Measure.comp_compProd_comm, Measure.snd,
      memLp_map_measure_iff measurable_snd.aemeasurable h.1] at h

/-- For `ν : Measure Ω'`, `κ : Kernel Ω' Ω` and `η : (Ω' × Ω) Ω''`, if a random variable `X : Ω → ℝ`
has a sub-Gaussian mgf with respect to `κ` and `ν` and another random variable `Y : Ω'' → ℝ` has
a sub-Gaussian mgf with respect to `η` and `ν ⊗ₘ κ : Measure (Ω' × Ω)`, then `X + Y` (random
variable on the measurable space `Ω × Ω''`) has a sub-Gaussian mgf with respect to
`κ ⊗ₖ η : Kernel Ω' (Ω × Ω'')` and `ν`. -/
lemma add_compProd {η : Kernel (Ω' × Ω) Ω''} [IsZeroOrMarkovKernel η]
    (hX : HasSubgaussianMGF X c κ ν) (hY : HasSubgaussianMGF Y cY η (ν ⊗ₘ κ)) :
    HasSubgaussianMGF (fun p ↦ X p.1 + Y p.2) (c + cY) (κ ⊗ₖ η) ν := by
  refine .of_rat (integrable_exp_add_compProd hX hY) fun q ↦ ?_
  filter_upwards [hX.mgf_le, hX.ae_integrable_exp_mul q, Measure.ae_ae_of_ae_compProd hY.mgf_le,
    Measure.ae_ae_of_ae_compProd (hY.ae_integrable_exp_mul q),
    Measure.ae_integrable_of_integrable_comp <| integrable_exp_add_compProd hX hY q]
    with ω' hX_mgf hX_int hY_mgf hY_int h_int_mul hq
  choose! B hB using fun x (hx : Integrable (fun y ↦ exp (q * Y y)) (η (ω', x))) ↦
    (show ∃ v, HasBochnerIntegral (fun y ↦ exp (q * Y y)) v (η (ω', x)) from
      hx.bochnerIntegralExists)
  have hs : ∀ᵐ x ∂κ ω', HasBochnerIntegral (fun y ↦ exp (q * (X x + Y y)))
      (exp (q * X x) * B x) (η (ω', x)) := by
    filter_upwards [hY_int] with x hx
    refine ((hB x hx).smul (exp (q * X x))).congr ?_
    exact ae_of_all _ fun _ ↦ by simp [mul_add, exp_add]
  have hi := h_int_mul.integral_compProd hs
  refine (integral_compProd h_int_mul hs hq.bochnerIntegralExists).trans_le ?_
  refine (integral_mono_ae hi.bochnerIntegralExists
    (hX_int.mul_const (exp ((cY : ℝ) * (q : ℝ) ^ 2 / 2))).bochnerIntegralExists ?_).trans ?_
  · filter_upwards [hY_mgf, hY_int] with x hle hx
    exact mul_le_mul_of_nonneg_left ((hB x hx).integral_eq.symm.trans_le (hle q hx)) (exp_nonneg _)
  rw [integral_mul_const _ _ hX_int.bochnerIntegralExists, NNReal.coe_add, add_mul,
    add_div, exp_add]
  exact mul_le_mul_of_nonneg_right (hX_mgf q hX_int) (exp_nonneg _)

/-- For `ν : Measure Ω'`, `κ : Kernel Ω' Ω` and `η : Ω Ω''`, if a random variable `X : Ω → ℝ`
has a sub-Gaussian mgf with respect to `κ` and `ν` and another random variable `Y : Ω'' → ℝ` has
a sub-Gaussian mgf with respect to `η` and `κ ∘ₘ ν : Measure Ω`, then `X + Y` (random
variable on the measurable space `Ω × Ω''`) has a sub-Gaussian mgf with respect to
`κ ⊗ₖ prodMkLeft Ω' η : Kernel Ω' (Ω × Ω'')` and `ν`. -/
lemma add_comp {η : Kernel Ω Ω''} [IsZeroOrMarkovKernel η]
    (hX : HasSubgaussianMGF X c κ ν) (hY : HasSubgaussianMGF Y cY η (κ ∘ₘ ν)) :
    HasSubgaussianMGF (fun p ↦ X p.1 + Y p.2) (c + cY) (κ ⊗ₖ prodMkLeft Ω' η) ν :=
  hX.add_compProd hY.prodMkLeft_compProd

end Add

end Kernel.HasSubgaussianMGF

end Kernel

section Conditional

/-! ### Conditionally sub-Gaussian moment-generating function -/

/-- A random variable `X` has a conditionally sub-Gaussian moment-generating function
with parameter `c` with respect to a sigma-algebra `m` and a measure `μ` if for all `t : ℝ`,
`exp (t * X)` is `μ`-integrable and the conditional expectation of `exp (t * X)` given `m` is
almost surely bounded by `exp (c * t ^ 2 / 2)`.
This implies in particular that `X` has expectation 0.

The integrability of `exp (0 * X) = 1` makes `μ` finite, so the conditional expectations exist on
every measurable space. When the joint law of `(ω, ω)` has a unique conditional kernel, for
example on a standard Borel space, the property is sub-Gaussianity with respect to any
representative of the conditional expectation kernel `condExpKernel μ hm` and the restriction of
`μ` to `m` (`ProbabilityTheory.hasCondSubgaussianMGF_iff_of_mem`), whose bound then holds almost
surely for all `t` at once. -/
structure HasCondSubgaussianMGF {Ω : Type*} (m : SigmaAlgebra Ω) {mΩ : SigmaAlgebra Ω}
    (hm : m ≤ mΩ) (X : Ω → ℝ) (c : ℝ≥0) (μ : Measure Ω := by volume_tac) : Prop where
  /-- The exponential moments are integrable. -/
  integrable_exp_mul : ∀ t : ℝ, Integrable (fun ω ↦ exp (t * X ω)) μ
  /-- A conditional moment-generating function is bounded by `exp (c * t ^ 2 / 2)`. -/
  exists_isCondExp_le : ∀ t : ℝ, ∃ g, IsCondExp m μ (fun ω ↦ exp (t * X ω)) g ∧
    ∀ᵐ ω' ∂μ, g ω' ≤ exp (c * t ^ 2 / 2)

variable {Ω : Type*} {m mΩ : SigmaAlgebra Ω} {hm : m ≤ mΩ} {μ : Measure Ω} {X : Ω → ℝ} {c : ℝ≥0}

/-- The integrability of `exp (0 * X) = 1` makes the measure finite. -/
private lemma isFiniteMeasure_of_integrable_exp_mul
    (h : ∀ t : ℝ, Integrable (fun ω ↦ exp (t * X ω)) μ) : IsFiniteMeasure μ := by
  have h0 := h 0
  simp only [zero_mul, exp_zero] at h0
  exact (integrable_const_iff.1 h0).resolve_left one_ne_zero

namespace HasCondSubgaussianMGF

/-- The integrability of `exp (0 * X) = 1` makes the measure finite. -/
lemma isFiniteMeasure (h : HasCondSubgaussianMGF m hm X c μ) : IsFiniteMeasure μ :=
  isFiniteMeasure_of_integrable_exp_mul h.integrable_exp_mul

/-- Every conditional expectation of `exp (t * X)` given `m` is bounded by `exp (c * t ^ 2 / 2)`
almost everywhere. -/
lemma ae_le_of_isCondExp (h : HasCondSubgaussianMGF m hm X c μ) (t : ℝ) {g : Ω → ℝ}
    (hg : IsCondExp m μ (fun ω ↦ exp (t * X ω)) g) : ∀ᵐ ω' ∂μ, g ω' ≤ exp (c * t ^ 2 / 2) := by
  obtain ⟨g', hg', hle⟩ := h.exists_isCondExp_le t
  filter_upwards [hg.ae_eq hm (h.integrable_exp_mul t) hg', hle] with ω' h₁ h₂
  rw [h₁]
  exact h₂

lemma ae_trim_le_of_isCondExp (h : HasCondSubgaussianMGF m hm X c μ) (t : ℝ) {g : Ω → ℝ}
    (hg : IsCondExp m μ (fun ω ↦ exp (t * X ω)) g) (hgm : StronglyMeasurable[m] g) :
    ∀ᵐ ω' ∂(μ.trim hm), g ω' ≤ exp (c * t ^ 2 / 2) :=
  StronglyMeasurable.ae_le_trim_of_stronglyMeasurable hm hgm stronglyMeasurable_const
    (h.ae_le_of_isCondExp t hg)

@[simp]
lemma fun_zero [IsFiniteMeasure μ] : HasCondSubgaussianMGF m hm (fun _ ↦ 0) 0 μ where
  integrable_exp_mul t := by simp
  exists_isCondExp_le t := ⟨fun _ ↦ 1, by simpa using isCondExp_const (m := m) (μ := μ) (1 : ℝ),
    by simp⟩

@[simp]
lemma zero [IsFiniteMeasure μ] : HasCondSubgaussianMGF m hm 0 0 μ := fun_zero

lemma memLp_exp_mul (h : HasCondSubgaussianMGF m hm X c μ) (t : ℝ) (p : ℝ≥0) :
    MemLp (fun ω ↦ exp (t * X ω)) p μ := by
  by_cases hp0 : p = 0
  · simpa [hp0] using (h.integrable_exp_mul t).1
  constructor
  · exact (h.integrable_exp_mul t).1
  · rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (mod_cast hp0) (by simp)]
    simp only [ENNReal.coe_toReal]
    have h' := (h.integrable_exp_mul (p * t)).2
    rw [hasFiniteIntegral_def] at h'
    convert! h' using 3 with ω
    rw [enorm_eq_ofReal (by positivity), enorm_eq_ofReal (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity), ← exp_mul, mul_comm, ← mul_assoc]
    positivity

end HasCondSubgaussianMGF

/-- When the joint law of `(ω, ω)` has a unique conditional kernel, the conditionally sub-Gaussian
property is sub-Gaussianity with respect to any representative of `condExpKernel μ hm`: for a
Markov representative, the integrals of `exp (t * X)` are versions of its conditional
expectations, and the bound for rational `t` extends to every `t` by continuity of the
moment-generating function. -/
lemma hasCondSubgaussianMGF_iff_of_mem [(condExpJointLaw μ hm).HasUniqueCondKernel]
    {η : @Kernel Ω Ω m mΩ} (hη : η ∈ condExpKernel μ hm) :
    HasCondSubgaussianMGF m hm X c μ ↔ Kernel.HasSubgaussianMGF X c η (μ.trim hm) := by
  obtain ⟨η₀, _, hη₀⟩ := exists_isMarkovKernel_mem_condExpKernel μ hm
  have h_eq : η =ᵐ[μ.trim hm] η₀ := Kernel.AEClass.eventuallyEq_of_mem hη hη₀
  suffices HasCondSubgaussianMGF m hm X c μ ↔ Kernel.HasSubgaussianMGF X c η₀ (μ.trim hm) from
    this.trans ⟨fun h ↦ h.congr_kernel h_eq.symm, fun h ↦ h.congr_kernel h_eq⟩
  constructor
  · intro h
    have := h.isFiniteMeasure
    refine .of_rat (by rw [condExpKernel_comp_trim hη₀]; exact h.integrable_exp_mul) fun q ↦ ?_
    obtain ⟨g, hgm, hg⟩ := exists_stronglyMeasurable_isCondExp hm (h.integrable_exp_mul q)
    filter_upwards [h.ae_trim_le_of_isCondExp q hg hgm,
      hg.ae_hasBochnerIntegral_condExpKernel hgm hη₀ (h.integrable_exp_mul q)] with ω' h₁ h₂ hq
    exact h₂.integral_eq.trans_le h₁
  · intro h
    have h_int : ∀ t, Integrable (fun ω ↦ exp (t * X ω)) μ := by
      rw [← condExpKernel_comp_trim hη₀]
      exact h.integrable_exp_mul
    have := isFiniteMeasure_of_integrable_exp_mul h_int
    refine ⟨h_int, fun t ↦ ?_⟩
    obtain ⟨g, hgm, hg⟩ := exists_stronglyMeasurable_isCondExp hm (h_int t)
    refine ⟨g, hg, ae_of_ae_trim hm ?_⟩
    filter_upwards [h.mgf_le, hg.ae_hasBochnerIntegral_condExpKernel hgm hη₀ (h_int t)]
      with ω' h_mgf hi
    exact hi.integral_eq.symm.trans_le (h_mgf t hi.integrable)

namespace HasCondSubgaussianMGF

variable [(condExpJointLaw μ hm).HasUniqueCondKernel]

lemma mgf_le (h : HasCondSubgaussianMGF m hm X c μ) {η : @Kernel Ω Ω m mΩ}
    (hη : η ∈ condExpKernel μ hm) :
    ∀ᵐ ω' ∂(μ.trim hm), ∀ t (ht : Integrable (fun ω ↦ exp (t * X ω)) (η ω')),
      mgf X (η ω') t ht ≤ exp (c * t ^ 2 / 2) :=
  ((hasCondSubgaussianMGF_iff_of_mem hη).1 h).mgf_le

lemma cgf_le (h : HasCondSubgaussianMGF m hm X c μ) {η : @Kernel Ω Ω m mΩ}
    (hη : η ∈ condExpKernel μ hm) :
    ∀ᵐ ω' ∂(μ.trim hm), ∀ t (ht : Integrable (fun ω ↦ exp (t * X ω)) (η ω'))
      (hpos : 0 < mgf X (η ω') t ht), cgf X (η ω') t ht hpos ≤ c * t ^ 2 / 2 :=
  ((hasCondSubgaussianMGF_iff_of_mem hη).1 h).cgf_le

end HasCondSubgaussianMGF

end Conditional

/-! ### Sub-Gaussian moment-generating function -/

variable {Ω : Type*} {m mΩ : SigmaAlgebra Ω} {μ : Measure Ω} {X : Ω → ℝ} {c : ℝ≥0}

/-- A random variable `X` has a sub-Gaussian moment-generating function with parameter `c`
with respect to a measure `μ` if for all `t : ℝ`, `exp (t * X)` is `μ`-integrable and
the moment-generating function of `X` is bounded by `exp (c * t ^ 2 / 2)` for all `t : ℝ`.
For a probability measure, this implies in particular that `X` has expectation 0.

This is equivalent to `Kernel.HasSubgaussianMGF X c (Kernel.const Unit μ) (Measure.dirac ())`,
as proved in `HasSubgaussianMGF_iff_kernel`.
Properties about sub-Gaussian moment-generating functions should be proved first for
`Kernel.HasSubgaussianMGF` when possible. -/
structure HasSubgaussianMGF (X : Ω → ℝ) (c : ℝ≥0) (μ : Measure Ω := by volume_tac) : Prop where
  integrable_exp_mul : ∀ t : ℝ, Integrable (fun ω ↦ exp (t * X ω)) μ
  mgf_le : ∀ t : ℝ, mgf X μ t (integrable_exp_mul t) ≤ exp (c * t ^ 2 / 2)

lemma HasSubgaussianMGF_iff_kernel :
    HasSubgaussianMGF X c μ
      ↔ Kernel.HasSubgaussianMGF X c (Kernel.const Unit μ) (Measure.dirac ()) := by
  constructor
  · intro h
    refine ⟨by simpa using h.integrable_exp_mul, ?_⟩
    filter_upwards with ω' t ht
    exact h.mgf_le t
  · intro h
    have hi : ∀ t, Integrable (fun ω ↦ exp (t * X ω)) μ := by simpa using h.integrable_exp_mul
    refine ⟨hi, fun t ↦ ?_⟩
    have he : ∀ t (ht : Integrable (fun ω ↦ exp (t * X ω)) μ),
        mgf X μ t ht ≤ exp (c * t ^ 2 / 2) := by simpa using h.mgf_le
    exact he t (hi t)

namespace HasSubgaussianMGF

lemma aestronglyMeasurable (h : HasSubgaussianMGF X c μ) : AEStronglyMeasurable X μ := by
  have h_int := h.integrable_exp_mul 1
  simpa using (aemeasurable_of_aemeasurable_exp h_int.1.aemeasurable).aestronglyMeasurable

lemma aemeasurable (h : HasSubgaussianMGF X c μ) : AEMeasurable X μ :=
  h.aestronglyMeasurable.aemeasurable

lemma congr (h : HasSubgaussianMGF X c μ) {Y : Ω → ℝ} (h' : X =ᵐ[μ] Y) :
    HasSubgaussianMGF Y c μ := by
  rw [HasSubgaussianMGF_iff_kernel] at h ⊢
  apply h.congr
  simpa

lemma memLp_exp_mul (h : HasSubgaussianMGF X c μ) (t : ℝ) (p : ℝ≥0) :
    MemLp (fun ω ↦ exp (t * X ω)) p μ := by
  rw [HasSubgaussianMGF_iff_kernel] at h
  simpa using h.memLp_exp_mul t p

lemma cgf_le (h : HasSubgaussianMGF X c μ) (t : ℝ)
    (hpos : 0 < mgf X μ t (h.integrable_exp_mul t)) :
    cgf X μ t (h.integrable_exp_mul t) hpos ≤ c * t ^ 2 / 2 :=
  (log_le_log hpos (h.mgf_le t)).trans_eq (log_exp _)

@[simp]
lemma fun_zero [IsZeroOrProbabilityMeasure μ] : HasSubgaussianMGF (fun _ ↦ 0) 0 μ := by
  simp [HasSubgaussianMGF_iff_kernel]

@[simp]
lemma zero [IsZeroOrProbabilityMeasure μ] : HasSubgaussianMGF 0 0 μ := fun_zero

lemma neg {c : ℝ≥0} (h : HasSubgaussianMGF X c μ) : HasSubgaussianMGF (-X) c μ := by
  simpa [HasSubgaussianMGF_iff_kernel] using (HasSubgaussianMGF_iff_kernel.1 h).neg

lemma of_map {Ω' : Type*} {mΩ' : SigmaAlgebra Ω'} {μ : Measure Ω'}
    {Y : Ω' → Ω} {X : Ω → ℝ} (hY : AEMeasurable Y μ)
    (h : HasSubgaussianMGF X c (μ.map Y hY)) :
    HasSubgaussianMGF (X ∘ Y) c μ where
  integrable_exp_mul t := by
    have h1 := h.integrable_exp_mul t
    rwa [integrable_map_measure (by fun_prop) h1.aestronglyMeasurable] at h1
  mgf_le t := by
    exact (mgf_map hY (h.integrable_exp_mul t)).symm.trans_le (h.mgf_le t)

lemma id_map_iff (hX : AEMeasurable X μ) :
    HasSubgaussianMGF id c (μ.map X hX) ↔ HasSubgaussianMGF X c μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun t ↦ ?_, fun t ↦ ?_⟩⟩
  · rw [← Function.id_comp X]
    exact .of_map hX h
  · rw [integrable_map_measure hX (by fun_prop)]
    exact h.integrable_exp_mul t
  · exact (mgf_id_map hX (h.integrable_exp_mul t)).trans_le (h.mgf_le t)

lemma congr_identDistrib {Ω' : Type*} {mΩ' : SigmaAlgebra Ω'} {μ' : Measure Ω'}
    {Y : Ω' → ℝ} (hX : HasSubgaussianMGF X c μ) (hXY : IdentDistrib X Y μ μ') :
    HasSubgaussianMGF Y c μ' := by
  rw [← id_map_iff hXY.aemeasurable_fst] at hX
  rwa [← id_map_iff hXY.aemeasurable_snd, ← hXY.map_eq]

lemma trim (hm : m ≤ mΩ) (hXm : Measurable[m] X) (hX : HasSubgaussianMGF X c μ) :
    HasSubgaussianMGF X c (μ.trim hm) where
  integrable_exp_mul t := by
    refine (hX.integrable_exp_mul t).trim hm ?_
    exact Measurable.stronglyMeasurable <| by fun_prop
  mgf_le t := by
    have hi := hX.integrable_exp_mul t
    rw [mgf_eq_integral, ← integral_trim hm _ hi.bochnerIntegralExists]
    · simpa only [mgf_eq_integral] using hX.mgf_le t
    · exact Measurable.stronglyMeasurable <| by fun_prop

protected lemma const_mul (h : HasSubgaussianMGF X c μ) (r : ℝ) :
    HasSubgaussianMGF (fun ω ↦ r * X ω) (⟨r ^ 2, sq_nonneg r⟩ * c) μ := by
  rw [HasSubgaussianMGF_iff_kernel] at h ⊢
  exact Kernel.HasSubgaussianMGF.const_mul h r

lemma integrableExpSet_eq_univ (hX : HasSubgaussianMGF X c μ) :
    integrableExpSet X μ = Set.univ := by
  ext t
  simpa using! hX.integrable_exp_mul t

lemma memLp (hX : HasSubgaussianMGF X c μ) (p : ℝ≥0) : MemLp X p μ :=
  memLp_of_mem_interior_integrableExpSet (by simp [integrableExpSet_eq_univ hX]) p

lemma integrable (hX : HasSubgaussianMGF X c μ) : Integrable X μ :=
  integrable_of_mem_interior_integrableExpSet (by simp [integrableExpSet_eq_univ hX])

section ChernoffBound

/-- Chernoff bound on the right tail of a sub-Gaussian random variable. -/
lemma measure_ge_le (h : HasSubgaussianMGF X c μ) {ε : ℝ} (hε : 0 ≤ ε)
    {hc : IsUnit (2 * (c : ℝ))} :
    μ.real {ω | ε ≤ X ω} ≤ exp (-ε ^ 2 / (2 * (c : ℝ))) := by
  rw [HasSubgaussianMGF_iff_kernel] at h
  simpa using h.measure_ge_le hε (hc := hc)

end ChernoffBound

section Zero

lemma ae_eq_zero_of_hasSubgaussianMGF_zero (h : HasSubgaussianMGF X 0 μ) : X =ᵐ[μ] 0 := by
  simpa using (HasSubgaussianMGF_iff_kernel.1 h).ae_eq_zero_of_hasSubgaussianMGF_zero

end Zero

section Add

lemma add {Y : Ω → ℝ} {cX cY : ℝ≥0} (hX : HasSubgaussianMGF X cX μ)
    (hY : HasSubgaussianMGF Y cY μ) :
    HasSubgaussianMGF (fun ω ↦ X ω + Y ω) ((cX.sqrt + cY.sqrt) ^ 2) μ := by
  have := (HasSubgaussianMGF_iff_kernel.1 hX).add (HasSubgaussianMGF_iff_kernel.1 hY)
  simpa [HasSubgaussianMGF_iff_kernel] using this

lemma add_of_indepFun {Y : Ω → ℝ} {cX cY : ℝ≥0} (hX : HasSubgaussianMGF X cX μ)
    (hY : HasSubgaussianMGF Y cY μ) (hindep : X ⟂ᵢ[μ] Y) :
    HasSubgaussianMGF (fun ω ↦ X ω + Y ω) (cX + cY) μ where
  integrable_exp_mul t := hindep.integrable_exp_mul_add
    (hX.integrable_exp_mul t) (hY.integrable_exp_mul t)
  mgf_le t := by
    refine (hindep.mgf_add (hX.integrable_exp_mul t) (hY.integrable_exp_mul t)).trans_le ?_
    calc mgf X μ t (hX.integrable_exp_mul t) * mgf Y μ t (hY.integrable_exp_mul t)
    _ ≤ exp (cX * t ^ 2 / 2) * exp (cY * t ^ 2 / 2) := by
      gcongr
      · exact mgf_nonneg _
      · exact hX.mgf_le t
      · exact hY.mgf_le t
    _ = exp ((cX + cY) * t ^ 2 / 2) := by rw [← exp_add]; congr; ring

lemma sub_of_indepFun {Y : Ω → ℝ} {cX cY : ℝ≥0} (hX : HasSubgaussianMGF X cX μ)
    (hY : HasSubgaussianMGF Y cY μ) (hindep : X ⟂ᵢ[μ] Y) :
    HasSubgaussianMGF (fun ω ↦ X ω - Y ω) (cX + cY) μ := by
  simp_rw [sub_eq_add_neg]
  exact hX.add_of_indepFun hY.neg hindep.neg_right

private lemma sum_of_iIndepFun_of_forall_aemeasurable
    {ι : Type*} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {c : ι → ℝ≥0}
    (h_meas : ∀ i, AEMeasurable (X i) μ)
    {s : Finset ι} (h_subG : ∀ i ∈ s, HasSubgaussianMGF (X i) (c i) μ) :
    HasSubgaussianMGF (fun ω ↦ ∑ i ∈ s, X i ω) (∑ i ∈ s, c i) μ := by
  have : IsProbabilityMeasure μ := h_indep.isProbabilityMeasure
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his h =>
    simp_rw [← Finset.sum_apply, Finset.sum_insert his, Pi.add_apply, Finset.sum_apply]
    have h_indep' := (h_indep.indepFun_finsetSum_of_notMem₀ h_meas his).symm
    refine add_of_indepFun (h_subG _ (Finset.mem_insert_self _ _)) (h ?_) ?_
    · exact fun i hi ↦ h_subG _ (Finset.mem_insert_of_mem hi)
    · convert! h_indep'
      rw [Finset.sum_apply]

lemma sum_of_iIndepFun {ι : Type*} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {c : ι → ℝ≥0}
    {s : Finset ι} (h_subG : ∀ i ∈ s, HasSubgaussianMGF (X i) (c i) μ) :
    HasSubgaussianMGF (fun ω ↦ ∑ i ∈ s, X i ω) (∑ i ∈ s, c i) μ := by
  have : HasSubgaussianMGF (fun ω ↦ ∑ (i : s), X i ω) (∑ (i : s), c i) μ := by
    apply sum_of_iIndepFun_of_forall_aemeasurable
    · exact h_indep.precomp Subtype.val_injective
    · exact fun i ↦ (h_subG i i.2).aemeasurable
    · exact fun i _ ↦ h_subG i i.2
  rw [Finset.sum_coe_sort] at this
  exact this.congr (ae_of_all _ fun ω ↦ Finset.sum_attach s (fun i ↦ X i ω))

/-- **Hoeffding inequality** for sub-Gaussian random variables. -/
lemma measure_sum_ge_le_of_iIndepFun {ι : Type*} {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ)
    {c : ι → ℝ≥0} {s : Finset ι} (h_subG : ∀ i ∈ s, HasSubgaussianMGF (X i) (c i) μ)
    {ε : ℝ} (hε : 0 ≤ ε) {hc : IsUnit (2 * ((∑ i ∈ s, c i : ℝ≥0) : ℝ))} :
    μ.real {ω | ε ≤ ∑ i ∈ s, X i ω} ≤ exp (-ε ^ 2 / (2 * ((∑ i ∈ s, c i : ℝ≥0) : ℝ))) :=
  (sum_of_iIndepFun h_indep h_subG).measure_ge_le hε (hc := hc)

/-- **Hoeffding inequality** for sub-Gaussian random variables. -/
lemma measure_sum_range_ge_le_of_iIndepFun {X : ℕ → Ω → ℝ} (h_indep : iIndepFun X μ) {c : ℝ≥0}
    {n : ℕ} (h_subG : ∀ i < n, HasSubgaussianMGF (X i) c μ) {ε : ℝ} (hε : 0 ≤ ε)
    {hc : IsUnit (2 * (n : ℝ) * c)} :
    μ.real {ω | ε ≤ ∑ i ∈ Finset.range n, X i ω} ≤ exp (-ε ^ 2 / (2 * (n : ℝ) * (c : ℝ))) := by
  have hden : 2 * ((∑ _i ∈ Finset.range n, c : ℝ≥0) : ℝ) = 2 * (n : ℝ) * c := by
    simp [nsmul_eq_mul, mul_assoc]
  have hunit : IsUnit (2 * ((∑ _i ∈ Finset.range n, c : ℝ≥0) : ℝ)) := hden.symm ▸ hc
  refine (measure_sum_ge_le_of_iIndepFun h_indep (c := fun _ ↦ c) (s := Finset.range n)
    (by simpa) hε (hc := hunit)).trans_eq (congrArg exp ?_)
  apply div_eq_div_iff.2
  rw [hden]

/-- For `X, Y` two independent sub-Gaussian random variables such that `∫ ω, X ω ∂μ ≥ ∫ ω, Y ω ∂μ`,
the probability that `X ≤ Y` is bounded by an exponential decay term. -/
lemma measureReal_le_le_exp {Y : Ω → ℝ} {cX cY : ℝ≥0}
    (hiX : Integrable X μ) (hiY : Integrable Y μ)
    (hX : HasSubgaussianMGF (fun ω ↦ X ω - ∫ x, X x ∂μ) cX μ)
    (hY : HasSubgaussianMGF (fun ω ↦ Y ω - ∫ x, Y x ∂μ) cY μ)
    (hindep : IndepFun X Y μ) (h_le : ∫ x, Y x ∂μ ≤ ∫ x, X x ∂μ)
    {hc : IsUnit (2 * ((cX + cY : ℝ≥0) : ℝ))} :
    μ.real {ω | X ω ≤ Y ω} ≤
      Real.exp (- (∫ x, Y x ∂μ - ∫ x, X x ∂μ) ^ 2 / (2 * ((cX + cY : ℝ≥0) : ℝ))) := by
  calc μ.real {ω | X ω ≤ Y ω}
  _ = μ.real {ω | (∫ x, X x ∂μ - ∫ x, Y x ∂μ) ≤ (Y ω - ∫ x, Y x ∂μ) - (X ω - ∫ x, X x ∂μ)} := by
    grind
  _ ≤ Real.exp (- (∫ x, Y x ∂μ - ∫ x, X x ∂μ) ^ 2 / (2 * ((cX + cY : ℝ≥0) : ℝ))) := by
    refine (measure_ge_le (X := fun ω ↦ (Y ω - ∫ x, Y x ∂μ) - (X ω - ∫ x, X x ∂μ))
      (c := cX + cY) ?_ ?_ (hc := hc)).trans_eq ?_
    · rw [add_comm cX]
      refine sub_of_indepFun hY hX ?_
      exact hindep.symm.comp (φ := fun x ↦ x - ∫ ω, Y ω ∂μ) (ψ := fun x ↦ x - ∫ ω, X ω ∂μ)
        (by fun_prop) (by fun_prop)
    · grind
    · congr 2
      grind

end Add

end HasSubgaussianMGF

section HoeffdingLemma

protected lemma mgf_le_of_mem_Icc_of_integral_eq_zero [IsProbabilityMeasure μ] {a b t : ℝ}
    (hm : AEMeasurable X μ) (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b)
    (hc : integral μ X (Integrable.of_mem_Icc a b hm hb).bochnerIntegralExists = 0) (ht : 0 < t) :
    mgf X μ t (integrable_exp_mul_of_mem_Icc hm hb) ≤ exp ((‖b - a‖₊ / 2) ^ 2 * t ^ 2 / 2) := by
  have hi (u : ℝ) : Integrable (fun ω ↦ exp (u * X ω)) μ := integrable_exp_mul_of_mem_Icc hm hb
  have hs : Set.Icc 0 t ⊆ interior (integrableExpSet X μ) := by simp [hi, integrableExpSet]
  obtain ⟨K, hK⟩ := exists_isCGFOnInterior X μ
  obtain ⟨u, h1, h2⟩ := exists_cgf_eq_iteratedDeriv_two_cgf_mul hK ht hs hc
  have hTilt := exponentialTiltExists_of_mgf (mgf_pos (hi u)).ne'.isUnit
  rw [← exp_cgf (hi t) (mgf_pos (hi t)), exp_le_exp, ← hK t (hs ⟨ht.le, le_rfl⟩), h2]
  gcongr
  calc
  _ = variance X (μ.tilted (u * X ·) hTilt) (varianceExists_tilted_mul
      (hs (Set.mem_Icc_of_Ioo h1))) :=
    (variance_tilted_mul hK (hs (Set.mem_Icc_of_Ioo h1))).symm
  _ ≤ ((b - a) / 2) ^ 2 := by
    have : IsProbabilityMeasure (μ.tilted (u * X ·) hTilt) :=
      isProbabilityMeasure_tilted (μ := μ) (f := fun ω ↦ u * X ω) (h := hTilt)
    have hAC := tilted_absolutelyContinuous μ (u * X ·) (h := hTilt)
    exact variance_le_sq_of_bounded (hAC hb) (hm.mono_ac hAC)
  _ = (‖b - a‖₊ / 2) ^ 2 := by simp [field]

/-- **Hoeffding's lemma**: with respect to a probability measure `μ`, if `X` is a random variable
that has expectation zero and is almost surely in `Set.Icc a b` for some `a ≤ b`, then `X` has a
sub-Gaussian moment-generating function with parameter `((b - a) / 2) ^ 2`. -/
lemma hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero [IsProbabilityMeasure μ] {a b : ℝ}
    (hm : AEMeasurable X μ) (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b)
    (hc : integral μ X (Integrable.of_mem_Icc a b hm hb).bochnerIntegralExists = 0) :
    HasSubgaussianMGF X ((‖b - a‖₊ / 2) ^ 2) μ where
  integrable_exp_mul t := integrable_exp_mul_of_mem_Icc hm hb
  mgf_le t := by
    obtain ht | ht | ht := lt_trichotomy 0 t
    · exact ProbabilityTheory.mgf_le_of_mem_Icc_of_integral_eq_zero hm hb hc ht
    · subst t
      simp
    have hneg : ∀ᵐ ω ∂μ, -X ω ∈ Set.Icc (-b) (-a) := by
      filter_upwards [hb] with ω ⟨hl, hr⟩ using ⟨neg_le_neg_iff.2 hr, neg_le_neg_iff.2 hl⟩
    calc
    _ = mgf (-X) μ (-t) (integrable_exp_mul_of_mem_Icc hm.neg hneg) := by
      simp [mgf_eq_lintegral]
    _ ≤ exp ((‖-a - -b‖₊ / 2) ^ 2 * (-t) ^ 2 / 2) := by
      apply ProbabilityTheory.mgf_le_of_mem_Icc_of_integral_eq_zero hm.neg hneg
      · exact (integral_neg (Integrable.of_mem_Icc a b hm hb).bochnerIntegralExists).trans
          (by rw [hc, neg_zero])
      · rwa [Left.neg_pos_iff]
    _ = exp (((‖b - a‖₊ / 2) ^ 2) * t ^ 2 / 2) := by ring_nf

/-- A corollary of Hoeffding's lemma for bounded random variables. -/
lemma hasSubgaussianMGF_of_mem_Icc [IsProbabilityMeasure μ] {a b : ℝ} (hm : AEMeasurable X μ)
    (hb : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) :
    HasSubgaussianMGF (centered X μ (Integrable.of_mem_Icc a b hm hb))
      ((‖b - a‖₊ / 2) ^ 2) μ := by
  have hi := Integrable.of_mem_Icc a b hm hb
  let m := integral μ X hi.bochnerIntegralExists
  have h' : ∀ᵐ ω ∂μ, centered X μ hi ω ∈ Set.Icc (a - m) (b - m) := by
    filter_upwards [hb] with ω hω using by simpa [centered, m] using hω
  rw [← sub_sub_sub_cancel_right b a m]
  apply hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hm.sub_const m) h'
  have h := (hasBochnerIntegral_integral hi.bochnerIntegralExists).sub
    (hasBochnerIntegral_const (μ := μ) m)
  rw [probReal_univ, one_smul] at h
  exact h.integral_eq.trans (sub_self _)

end HoeffdingLemma

section Martingale

/-- If `X` is sub-Gaussian with parameter `cX` with respect to the restriction of `μ` to
a sub-sigma-algebra `m` and `Y` is conditionally sub-Gaussian with parameter `cY` with respect to
`m` and `μ` then `X + Y` is sub-Gaussian with parameter `cX + cY` with respect to `μ`.

The proof pulls the `m`-measurable factor `exp (t * X)` out of the conditional expectation of
`exp (t * (X + Y))`, whose integrability follows from `exp (t * X) * exp (t * Y) ≤
(exp (2 * t * X) + exp (2 * t * Y)) / 2`.

`HasSubgaussianMGF X cX (μ.trim hm)` can be obtained from `HasSubgaussianMGF X cX μ` if `X` is
`m`-measurable. See `HasSubgaussianMGF.trim`. -/
lemma HasSubgaussianMGF.add_of_hasCondSubgaussianMGF
    {Y : Ω → ℝ} {cX cY : ℝ≥0} (hm : m ≤ mΩ)
    (hX : HasSubgaussianMGF X cX (μ.trim hm)) (hY : HasCondSubgaussianMGF m hm Y cY μ) :
    HasSubgaussianMGF (X + Y) (cX + cY) μ := by
  have := hY.isFiniteMeasure
  -- `exp (s * X)` is integrable and almost everywhere equal to an `m`-strongly measurable function
  have hX_int (s : ℝ) : Integrable (fun ω ↦ exp (s * X ω)) μ :=
    integrable_of_integrable_trim hm (hX.integrable_exp_mul s)
  have hX_meas (s : ℝ) : AEStronglyMeasurable[m] (fun ω ↦ exp (s * X ω)) μ :=
    let h := (hX.integrable_exp_mul s).aestronglyMeasurable
    ⟨h.mk _, h.stronglyMeasurable_mk, ae_eq_of_ae_eq_trim h.ae_eq_mk⟩
  have h_eq (t : ℝ) : (fun ω ↦ exp (t * (X + Y) ω))
      = (fun ω ↦ exp (t * X ω)) * fun ω ↦ exp (t * Y ω) := by
    ext ω
    simp [mul_add, exp_add]
  have h_int (t : ℝ) : Integrable (fun ω ↦ exp (t * (X + Y) ω)) μ := by
    have h_dom : Integrable (fun ω ↦ (exp (2 * t * X ω) + exp (2 * t * Y ω)) / 2) μ :=
      ((hX_int (2 * t)).add (hY.integrable_exp_mul (2 * t))).div_const 2
        (hc := (two_ne_zero : (2 : ℝ) ≠ 0).isUnit)
    refine h_dom.mono' ?_ (ae_of_all _ fun ω ↦ ?_)
    · rw [h_eq]
      exact (hX_int t).1.mul (hY.integrable_exp_mul t).1
    · rw [Real.norm_of_nonneg (exp_nonneg _)]
      have h1 : exp (t * (X ω + Y ω)) = exp (t * X ω) * exp (t * Y ω) := by
        rw [mul_add, exp_add]
      have h2 : exp (2 * t * X ω) = exp (t * X ω) ^ 2 := by
        rw [sq, ← exp_add]
        ring_nf
      have h3 : exp (2 * t * Y ω) = exp (t * Y ω) ^ 2 := by
        rw [sq, ← exp_add]
        ring_nf
      simp only [Pi.add_apply]
      rw [h1, h2, h3]
      nlinarith [sq_nonneg (exp (t * X ω) - exp (t * Y ω))]
  refine ⟨h_int, fun t ↦ ?_⟩
  obtain ⟨gY, hgY, hgY_le⟩ := hY.exists_isCondExp_le t
  -- pull the `m`-measurable factor `exp (t * X)` out of the conditional expectation
  have h_pull : IsCondExp m μ (fun ω ↦ exp (t * (X + Y) ω)) ((fun ω ↦ exp (t * X ω)) * gY) := by
    rw [h_eq]
    exact hgY.mul_left hm (hX_meas t) (by rw [← h_eq]; exact h_int t) (hY.integrable_exp_mul t)
  have hgoal : HasBochnerIntegral ((fun ω ↦ exp (t * X ω)) * gY)
      (mgf (X + Y) μ t (h_int t)) μ := by
    have he := h_pull.hasBochnerIntegral_iff m.univ_mem (h_int t).integrableOn
      (v := mgf (X + Y) μ t (h_int t))
    rw [Measure.restrict_univ] at he
    exact he.mpr (hasBochnerIntegral_integral (h_int t).bochnerIntegralExists)
  have hmean : HasBochnerIntegral (fun ω ↦ exp (t * X ω))
      (mgf X (μ.trim hm) t (hX.integrable_exp_mul t)) μ :=
    (hasBochnerIntegral_trim_iff_of_aestronglyMeasurable hm (hX.integrable_exp_mul t).1).mp
      (hasBochnerIntegral_integral (hX.integrable_exp_mul t).bochnerIntegralExists)
  refine (hgoal.mono (hmean.smul (exp (cY * t ^ 2 / 2))) ?_).trans ?_
  · filter_upwards [hgY_le] with ω hω
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm (exp (cY * t ^ 2 / 2))]
    exact mul_le_mul_of_nonneg_left hω (exp_nonneg _)
  rw [smul_eq_mul, mul_comm]
  calc
  _ ≤ exp (cX * t ^ 2 / 2) * exp (cY * t ^ 2 / 2) :=
    mul_le_mul_of_nonneg_right (hX.mgf_le t) (exp_nonneg _)
  _ = exp ((cX + cY : ℝ≥0) * t ^ 2 / 2) := by
    rw [← exp_add]
    congr 1
    push_cast
    ring

variable {Y : ℕ → Ω → ℝ} {cY : ℕ → ℝ≥0} {ℱ : Filtration ℕ mΩ}

/-- Let `Y` be a random process strongly adapted to a filtration `ℱ`, such that for all `i : ℕ`,
`Y i` is conditionally sub-Gaussian with parameter `cY i` with respect to `ℱ (i - 1)`.
In particular, `n ↦ ∑ i ∈ range n, Y i` is a martingale.
Then the sum `∑ i ∈ range n, Y i` is sub-Gaussian with parameter `∑ i ∈ range n, cY i`. -/
lemma HasSubgaussianMGF.sum_of_hasCondSubgaussianMGF
    (h_adapted : StronglyAdapted ℱ Y) (h0 : HasSubgaussianMGF (Y 0) (cY 0) μ) (n : ℕ)
    (h_subG : ∀ i < n ∸ 1, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (Y (i + 1)) (cY (i + 1)) μ) :
    HasSubgaussianMGF (fun ω ↦ ∑ i ∈ Finset.range n, Y i ω) (∑ i ∈ Finset.range n, cY i) μ := by
  induction n with
  | zero =>
    -- `h0` at `t = 0` gives a finite measure of total mass at most `1`.
    have : IsFiniteMeasure μ := by simpa [integrable_const_iff] using h0.integrable_exp_mul 0
    have h_univ : μ.real Set.univ ≤ 1 := by simpa using h0.mgf_le 0
    exact ⟨fun t ↦ by simp, fun t ↦ by simpa [mgf_eq_integral] using h_univ⟩
  | succ n hn =>
    induction n with
    | zero => simp [h0]
    | succ n =>
      specialize hn fun i hi ↦ h_subG i (by lia)
      simp_rw [Finset.sum_range_succ _ (n + 1)]
      refine HasSubgaussianMGF.add_of_hasCondSubgaussianMGF (ℱ.le n) ?_ (h_subG n (by lia))
      refine HasSubgaussianMGF.trim (ℱ.le n) ?_ hn
      refine Finset.measurable_fun_sum (Finset.range (n + 1)) fun m hm ↦
        ((h_adapted m).mono (ℱ.mono ?_)).measurable
      simp only [Finset.mem_range] at hm
      lia

/-- **Azuma-Hoeffding inequality** for sub-Gaussian random variables. -/
lemma measure_sum_ge_le_of_hasCondSubgaussianMGF
    (h_adapted : StronglyAdapted ℱ Y) (h0 : HasSubgaussianMGF (Y 0) (cY 0) μ) (n : ℕ)
    (h_subG : ∀ i < n ∸ 1, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (Y (i + 1)) (cY (i + 1)) μ)
    {ε : ℝ} (hε : 0 ≤ ε) {hc : IsUnit (2 * ((∑ i ∈ Finset.range n, cY i : ℝ≥0) : ℝ))} :
    μ.real {ω | ε ≤ ∑ i ∈ Finset.range n, Y i ω}
      ≤ exp (-ε ^ 2 / (2 * ((∑ i ∈ Finset.range n, cY i : ℝ≥0) : ℝ))) :=
  (HasSubgaussianMGF.sum_of_hasCondSubgaussianMGF h_adapted h0 n h_subG).measure_ge_le hε
    (hc := hc)

end Martingale

end ProbabilityTheory
