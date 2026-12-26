/-
Copyright (c) 2021 Heather Macbeth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heather Macbeth, David Loeffler, Yi-Jing Tseng
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!

# Fourier analysis on the additive circle

This file contains basic results on Fourier series for functions on the additive circle
`AddCircle T = ℝ / ℤ • T`.

## Main definitions

* `haarAddCircle`, Haar measure on `AddCircle T`, normalized to have total measure `1`.
  Note that this is not the same normalisation
  as the standard measure defined in `IntervalIntegral.Periodic`,
  so we do not declare it as a `MeasureSpace` instance, to avoid confusion.
* for `n : ℤ`, `fourier n` is the monomial `fun x => exp (2 π i n x / T)`,
  bundled as a continuous map from `AddCircle T` to `ℂ`.
* `fourierBasis` is the Hilbert basis of `Lp ℂ 2 haarAddCircle` given by the images of the
  monomials `fourier n`.
* `fourierCoeff f n`, for `f : AddCircle T → E` (with `E` a normed `ℂ`-vector space), is
  the `n`-th Fourier coefficient of `f`, defined as an integral over `AddCircle T`. The lemma
  `fourierCoeff_eq_intervalIntegral` expresses this as an integral over `[a, a + T]` for any real
  `a`.
* `fourierCoeffOn`, for `f : ℝ → E` and `a < b` reals, is the `n`-th Fourier
  coefficient of the unique periodic function of period `b - a` which agrees with `f` on `(a, b]`.
  The lemma `fourierCoeffOn_eq_integral` expresses this as an integral over `[a, b]`.

## Main statements

The theorem `span_fourier_closure_eq_top` states that the span of the monomials `fourier n` is
dense in `C(AddCircle T, ℂ)`, i.e. that its `Submodule.topologicalClosure` is `⊤`.  This follows
from the Stone-Weierstrass theorem after checking that the span is a subalgebra, is closed under
conjugation, and separates points.

Using this and general theory on approximation of Lᵖ functions by continuous functions, we deduce
(`span_fourierLp_closure_eq_top`) that for any `1 ≤ p < ∞`, the span of the Fourier monomials is
dense in the Lᵖ space of `AddCircle T`. For `p = 2` we show (`orthonormal_fourier`) that the
monomials are also orthonormal, so they form a Hilbert basis for L², which is named as
`fourierBasis`; in particular, for `L²` functions `f`, the Fourier series of `f` converges to `f`
in the `L²` topology (`hasSum_fourier_series_L2`). Parseval's identity, `hasSum_sq_fourierCoeff`, is
a direct consequence.

For continuous maps `f : AddCircle T → ℂ`, the theorem
`hasSum_fourier_series_of_summable` states that if the sequence of Fourier
coefficients of `f` is summable, then the Fourier series `∑ (i : ℤ), fourierCoeff f i * fourier i`
converges to `f` in the uniform-convergence topology of `C(AddCircle T, ℂ)`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal ComplexConjugate Real

open TopologicalSpace ContinuousMap MeasureTheory MeasureTheory.Measure Algebra Submodule Set

variable {T : ℝ}

namespace AddCircle

/-! ### Measure on `AddCircle T`

In this file we use the Haar measure on `AddCircle T` normalised to have total measure 1 (which is
**not** the same as the standard measure defined in `Topology.Instances.AddCircle`). -/

variable [hT : Fact (0 < T)]

/-- Haar measure on the additive circle, normalised to have total measure 1. -/
def haarAddCircle : Measure (AddCircle T) :=
  addHaarMeasure ⊤
deriving IsAddHaarMeasure

instance : IsProbabilityMeasure (@haarAddCircle T _) :=
  IsProbabilityMeasure.mk addHaarMeasure_self

theorem volume_eq_smul_haarAddCircle :
    (volume : Measure (AddCircle T)) = ENNReal.ofReal T • (@haarAddCircle T _) :=
  rfl

theorem hasBochnerIntegral_volume {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : AddCircle T → E} {v : E} (h : HasBochnerIntegral f v haarAddCircle) :
    HasBochnerIntegral f (T • v) volume := by
  have hs := h.smul_measure (c := ENNReal.ofReal T) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hT.out.le] at hs
  exact hs

theorem hasBochnerIntegral_haarAddCircle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : AddCircle T → E} {v : E} (h : HasBochnerIntegral f v volume) :
    HasBochnerIntegral f (T⁻¹ • v) haarAddCircle := by
  have ht : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.mpr hT.out).ne'
  have hs := h.smul_measure (c := (ENNReal.ofReal T)⁻¹) (ENNReal.inv_ne_top.mpr ht)
  rw [volume_eq_smul_haarAddCircle, smul_smul, ENNReal.inv_mul_cancel ht ENNReal.ofReal_ne_top,
    one_smul] at hs
  have he := (hasBochnerIntegral_volume hs).unique h
  rw [← he, inv_smul_smul₀ (ha := hT.out.ne'.isUnit)]
  exact hs

lemma integral_haarAddCircle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : AddCircle T → E} (h : BochnerIntegralExists f volume) :
    integral haarAddCircle f
      (hasBochnerIntegral_haarAddCircle h.choose_spec).bochnerIntegralExists =
      T⁻¹ • integral volume f h :=
  (hasBochnerIntegral_haarAddCircle (hasBochnerIntegral_integral h)).integral_eq

end AddCircle

namespace MeasureTheory

lemma memLp_haarAddCircle_iff [hT : Fact (0 < T)] {f : AddCircle T → ℂ} {p : ℝ≥0∞} :
    MemLp f p AddCircle.haarAddCircle ↔ MemLp f p volume := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  have hT' := hT.out
  refine ⟨fun h ↦ h.smul_measure (by finiteness), fun h ↦ ?_⟩
  have := h.smul_measure (c := (ENNReal.ofReal T)⁻¹) (by finiteness)
  rwa [smul_smul, ENNReal.inv_mul_cancel (by positivity) (by finiteness), one_smul] at this

alias ⟨MemLp.of_haarAddCircle, MemLp.haarAddCircle⟩ := memLp_haarAddCircle_iff

end MeasureTheory

open AddCircle

instance (priority := low) _root_.Real.instNeZeroOfFactPos (r : ℝ) [Fact (0 < r)] : NeZero r :=
  ⟨(Fact.out : 0 < r).ne'⟩

section Monomials

section NonzeroPeriod

variable [NeZero T]

/-- The family of exponential monomials `fun x => exp (2 π i n x / T)`, parametrized by `n : ℤ` and
considered as bundled continuous maps from `ℝ / ℤ • T` to `ℂ`. -/
def fourier (n : ℤ) : C(AddCircle T, ℂ) where
  toFun x := toCircle (n • x) (NeZero.ne T).isUnit
  continuous_toFun := continuous_induced_dom.comp <|
    (continuous_toCircle (hT := (NeZero.ne T).isUnit)).comp (continuous_zsmul n)

@[simp]
theorem fourier_apply {n : ℤ} {x : AddCircle T} :
    fourier n x = toCircle (n • x) (NeZero.ne T).isUnit :=
  rfl

-- simp normal form is `fourier_coe_apply'`
theorem fourier_coe_apply {n : ℤ} {x : ℝ} :
    fourier n (x : AddCircle T) = Complex.exp (2 * π * Complex.I * n * x / (T : ℂ)) := by
  rw [fourier_apply, ← QuotientAddGroup.mk_zsmul, toCircle, Function.Periodic.lift_coe,
    Circle.coe_exp, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul, zsmul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_intCast]
  norm_num
  congr 1; ring

@[simp]
theorem fourier_coe_apply' {n : ℤ} {x : ℝ} :
    toCircle (n • (x : AddCircle T) :) = Complex.exp (2 * π * Complex.I * n * x / (T : ℂ)) := by
  rw [← fourier_apply]; exact fourier_coe_apply

-- simp normal form is `fourier_zero'`
theorem fourier_zero {x : AddCircle T} : fourier 0 x = 1 := by
  simp

theorem fourier_zero' : toCircle (0 : AddCircle T) = (1 : ℂ) := by
  simp

-- simp normal form is *also* `fourier_zero'`
theorem fourier_eval_zero (n : ℤ) : fourier n (0 : AddCircle T) = 1 := by
  rw [← QuotientAddGroup.mk_zero, fourier_coe_apply, Complex.ofReal_zero, mul_zero,
    zero_div, Complex.exp_zero]

theorem fourier_one {x : AddCircle T} : fourier 1 x = toCircle x := by rw [fourier_apply, one_zsmul]

-- simp normal form is `fourier_neg'`
theorem fourier_neg {n : ℤ} {x : AddCircle T} : fourier (-n) x = conj (fourier n x) := by
  induction x using QuotientAddGroup.induction_on
  simp_rw [fourier_apply, toCircle]
  rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zsmul]
  simp_rw [Function.Periodic.lift_coe, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg,
    neg_smul, mul_neg]

@[simp]
theorem fourier_neg' {n : ℤ} {x : AddCircle T} :
    toCircle (-(n • x) : AddCircle T) = conj (fourier n x) := by
  rw [← neg_smul, ← fourier_apply]; exact fourier_neg

-- simp normal form is `fourier_add'`
theorem fourier_add {m n : ℤ} {x : AddCircle T} :
    fourier (m + n) x = fourier m x * fourier n x := by
  simp_rw [fourier_apply, add_zsmul, toCircle_add, Circle.coe_mul]

@[simp]
theorem fourier_add' {m n : ℤ} {x : AddCircle T} :
    toCircle ((m + n) • x :) = fourier m x * fourier n x := by
  rw [← fourier_apply]; exact fourier_add

theorem fourier_norm [Fact (0 < T)] (n : ℤ) : ‖fourier (T := T) n‖ = 1 := by
  rw [ContinuousMap.norm_eq_iSup_norm]
  have : ∀ x : AddCircle T, ‖fourier n x‖ = 1 := fun x => by
    simp only [fourier_apply, Circle.norm_coe]
  simp_rw [this]
  exact ciSup_const

set_option backward.isDefEq.respectTransparency false in
/-- For `n ≠ 0`, a translation by `T / 2 / n` negates the function `fourier n`. -/
theorem fourier_add_half_inv_index {n : ℤ} (hn : n ≠ 0) (x : AddCircle T) :
    fourier (T := T) n (x + ↑(T / 2 / (n : ℝ))) = -fourier n x := by
  rw [fourier_apply, zsmul_add, ← QuotientAddGroup.mk_zsmul, toCircle_add,
    Metric.unitSphere.coe_mul]
  have : (toCircle ((n • (T / 2 / (n : ℝ)) : ℝ) : AddCircle T) : ℂ) = -1 := by
    rw [zsmul_eq_mul, toCircle, Function.Periodic.lift_coe, Circle.coe_exp]
    convert Complex.exp_pi_mul_I
    field_simp
  rw [this]; simp

/-- The star subalgebra of `C(AddCircle T, ℂ)` generated by `fourier n` for `n ∈ ℤ` . -/
def fourierSubalgebra : StarSubalgebra ℂ C(AddCircle T, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range fourier)
  star_mem' := by
    change Algebra.adjoin ℂ (range (fourier (T := T))) ≤
      star (Algebra.adjoin ℂ (range (fourier (T := T))))
    refine adjoin_le ?_
    rintro - ⟨n, rfl⟩
    exact subset_adjoin ⟨-n, ext fun _ => fourier_neg⟩

/-- The star subalgebra of `C(AddCircle T, ℂ)` generated by `fourier n` for `n ∈ ℤ` is in fact the
linear span of these functions. -/
theorem fourierSubalgebra_coe :
    Subalgebra.toSubmodule (fourierSubalgebra (T := T)).toSubalgebra =
      span ℂ (range (fourier (T := T))) := by
  apply adjoin_eq_span_of_subset
  refine Subset.trans ?_ Submodule.subset_span
  intro x hx
  refine Submonoid.closure_induction (fun _ => id) ⟨0, ?_⟩ ?_ hx
  · ext1 z; exact fourier_zero
  · rintro - - - - ⟨m, rfl⟩ ⟨n, rfl⟩
    refine ⟨m + n, ?_⟩
    ext1 z
    exact fourier_add

/- a post-port refactor made `fourierSubalgebra` into a `StarSubalgebra`, and eliminated
`conjInvariantSubalgebra` entirely, making this lemma irrelevant. -/

end NonzeroPeriod

variable [hT : Fact (0 < T)]

set_option backward.isDefEq.respectTransparency.types false in
/-- The subalgebra of `C(AddCircle T, ℂ)` generated by `fourier n` for `n ∈ ℤ`
separates points. -/
theorem fourierSubalgebra_separatesPoints : (fourierSubalgebra (T := T)).SeparatesPoints := by
  intro x y hxy
  refine ⟨_, ⟨fourier 1, subset_adjoin ⟨1, rfl⟩, rfl⟩, ?_⟩
  dsimp only; rw [fourier_one, fourier_one]
  contrapose hxy
  rw [Subtype.coe_inj] at hxy
  exact injective_toCircle (hT := hT.elim.ne'.isUnit) hxy

/-- The subalgebra of `C(AddCircle T, ℂ)` generated by `fourier n` for `n ∈ ℤ` is dense. -/
theorem fourierSubalgebra_closure_eq_top : (fourierSubalgebra (T := T)).topologicalClosure = ⊤ :=
  ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints fourierSubalgebra
    fourierSubalgebra_separatesPoints

/-- The linear span of the monomials `fourier n` is dense in `C(AddCircle T, ℂ)`. -/
theorem span_fourier_closure_eq_top :
    (span ℂ (range <| fourier (T := T))).topologicalClosure = ⊤ := by
  rw [← fourierSubalgebra_coe]
  exact congr_arg (Subalgebra.toSubmodule <| StarSubalgebra.toSubalgebra ·)
    fourierSubalgebra_closure_eq_top

/-- The family of monomials `fourier n`, parametrized by `n : ℤ` and considered as
elements of the `Lp` space of functions `AddCircle T → ℂ`. -/
abbrev fourierLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℤ) : Lp ℂ p (@haarAddCircle T hT) :=
  toLp (E := ℂ) p haarAddCircle ℂ (fourier n)

theorem coeFn_fourierLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℤ) :
    @fourierLp T hT p _ n =ᵐ[haarAddCircle] fourier n :=
  coeFn_toLp haarAddCircle (fourier n)

/-- For each `1 ≤ p < ∞`, the linear span of the monomials `fourier n` is dense in
`Lp ℂ p haarAddCircle`. -/
theorem span_fourierLp_closure_eq_top {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    (span ℂ (range (@fourierLp T _ p _))).topologicalClosure = ⊤ := by
  convert!
    (ContinuousMap.toLp_denseRange ℂ (@haarAddCircle T hT) ℂ hp).topologicalClosure_map_submodule
      span_fourier_closure_eq_top
  rw [map_span]
  unfold fourierLp
  rw [range_comp']
  simp only [ContinuousLinearMap.coe_coe]

/-- The monomials `fourier n` are an orthonormal set with respect to normalised Haar measure. -/
theorem orthonormal_fourier : Orthonormal ℂ (@fourierLp T _ 2 _) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [ContinuousMap.inner_toLp (@haarAddCircle T hT) (fourier i) (fourier j)]
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  have h : HasBochnerIntegral (fourier (j + -i) : C(AddCircle T, ℂ))
      (if i = j then 1 else 0) haarAddCircle := by
    split_ifs with hij
    · subst j
      have hc := hasBochnerIntegral_const (μ := @haarAddCircle T hT) (1 : ℂ)
      rw [probReal_univ, one_smul] at hc
      exact hc.congr (ae_of_all _ fun x ↦ by simp)
    · have hne : j + -i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
      have hi := (fourier (T := T) (j + -i)).continuous.integrable_of_hasCompactSupport
        (μ := haarAddCircle) (HasCompactSupport.of_compactSpace _)
      exact (integral_eq_iff_hasBochnerIntegral hi.bochnerIntegralExists).mp
        (integral_eq_zero_of_add_right_eq_neg (fourier_add_half_inv_index hne) hi)
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  rw [fourier_add, fourier_neg]

end Monomials

section ScopeHT

-- everything from here on needs `0 < T`
variable [hT : Fact (0 < T)]

section fourierCoeff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Existence of the `n`-th Fourier coefficient in the original codomain. -/
abbrev FourierCoeffExists (f : AddCircle T → E) (n : ℤ) : Prop :=
  BochnerIntegralExists (fun t ↦ fourier (-n) t • f t) haarAddCircle

/-- A vector has the requested coefficient when it integrates the weighted function. -/
abbrev HasFourierCoeff (f : AddCircle T → E) (n : ℤ) (v : E) : Prop :=
  HasBochnerIntegral (fun t ↦ fourier (-n) t • f t) v haarAddCircle

theorem MeasureTheory.Integrable.fourier_smul {f : AddCircle T → E}
    (hf : Integrable f haarAddCircle) (n : ℤ) :
    Integrable (fun t ↦ fourier n t • f t) haarAddCircle := by
  apply hf.bdd_smul 1
  · exact (map_continuous (fourier n)).aestronglyMeasurable
  · apply ae_of_all; intro t
    rw [fourier_apply, Circle.norm_coe]

theorem MeasureTheory.Integrable.fourierCoeffExists [CompleteSpace E] {f : AddCircle T → E}
    (hf : Integrable f haarAddCircle) (n : ℤ) : FourierCoeffExists f n :=
  (hf.fourier_smul (-n)).bochnerIntegralExists

theorem fourierCoeffExists_continuous [CompleteSpace E] (u : C(AddCircle T, E)) (n : ℤ) :
    FourierCoeffExists u n :=
  Integrable.fourierCoeffExists (u.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) n

theorem fourierCoeffExists_L2 [CompleteSpace E] (u : Lp E 2 <| @haarAddCircle T hT) (n : ℤ) :
    FourierCoeffExists u n :=
  Integrable.fourierCoeffExists ((Lp.memLp u).integrable (by norm_num)) n

/-- Prove existence of a Fourier coefficient from a witness or standard integrability criteria. -/
syntax (name := fourierCoeffExistsTac) "fourier_coeff_exists" : tactic

macro_rules
  | `(tactic| fourier_coeff_exists) => `(tactic| first
    | assumption
    | exact Integrable.fourierCoeffExists (by assumption) _
    | exact fourierCoeffExists_continuous _ _
    | exact fourierCoeffExists_L2 _ _
    | fail "expected FourierCoeffExists for the requested coefficient")

/-- The `n`-th Fourier coefficient against the Haar probability measure. -/
def fourierCoeff (f : AddCircle T → E) (n : ℤ)
    (h : FourierCoeffExists f n := by fourier_coeff_exists) : E :=
  integral haarAddCircle _ h

theorem hasFourierCoeff_fourierCoeff {f : AddCircle T → E} {n : ℤ}
    (h : FourierCoeffExists f n) : HasFourierCoeff f n (fourierCoeff f n h) :=
  hasBochnerIntegral_integral h

theorem HasFourierCoeff.intervalIntegral {f : AddCircle T → E} {n : ℤ} {v : E}
    (h : HasFourierCoeff f n v) (a : ℝ) :
    HasIntervalIntegral (fun x : ℝ ↦ fourier (T := T) (-n) x • f x) (T • v)
      volume a (a + T) :=
  AddCircle.hasIntervalIntegral_preimage T a (AddCircle.hasBochnerIntegral_volume h)

theorem fourierCoeff_eq_intervalIntegral (f : AddCircle T → E) (n : ℤ) (a : ℝ)
    (h : FourierCoeffExists f n := by fourier_coeff_exists) :
    fourierCoeff f n h = (1 / T) • intervalIntegral
      (fun x : ℝ ↦ fourier (T := T) (-n) x • f x) a (a + T) volume
      (HasFourierCoeff.intervalIntegral h.choose_spec a).intervalIntegralExists := by
  rw [(HasFourierCoeff.intervalIntegral (hasFourierCoeff_fourierCoeff h) a).intervalIntegral_eq,
    ← smul_assoc, smul_eq_mul, one_div_mul_cancel, one_smul]

theorem HasFourierCoeff.add {f g : AddCircle T → E} {n : ℤ} {u v : E}
    (hf : HasFourierCoeff f n u) (hg : HasFourierCoeff g n v) :
    HasFourierCoeff (f + g) n (u + v) :=
  (HasBochnerIntegral.add hf hg).congr (ae_of_all _ fun t ↦ by simp only [Pi.add_apply, smul_add])

theorem fourierCoeff.add {f g : AddCircle T → E} {n : ℤ}
    (hf : FourierCoeffExists f n) (hg : FourierCoeffExists g n) :
    fourierCoeff (f + g) n
      (HasFourierCoeff.add hf.choose_spec hg.choose_spec).bochnerIntegralExists =
      fourierCoeff f n hf + fourierCoeff g n hg :=
  (HasFourierCoeff.add (hasFourierCoeff_fourierCoeff hf)
    (hasFourierCoeff_fourierCoeff hg)).integral_eq

theorem HasFourierCoeff.sum {ι : Type*} {s : Finset ι} {f : ι → AddCircle T → E} {n : ℤ}
    {v : ι → E} (h : ∀ i ∈ s, HasFourierCoeff (f i) n (v i)) :
    HasFourierCoeff (∑ i ∈ s, f i) n (∑ i ∈ s, v i) := by
  refine (HasBochnerIntegral.sum (u := fun i t ↦ fourier (-n) t • f i t) h).congr ?_
  filter_upwards with t
  simp only [Finset.sum_apply, Finset.smul_sum]

theorem fourierCoeff.sum {ι : Type*} (s : Finset ι) (f : ι → AddCircle T → E) (n : ℤ)
    (hf : ∀ i, FourierCoeffExists (f i) n) :
    fourierCoeff (∑ i ∈ s, f i) n
      (HasFourierCoeff.sum (s := s) (f := f) (fun i _ ↦ (hf i).choose_spec)).bochnerIntegralExists =
      ∑ i ∈ s, fourierCoeff (f i) n (hf i) :=
  (HasFourierCoeff.sum (s := s) (f := f)
    (fun i _ ↦ hasFourierCoeff_fourierCoeff (hf i))).integral_eq

theorem HasFourierCoeff.const_smul {f : AddCircle T → E} {n : ℤ} {v : E}
    (h : HasFourierCoeff f n v) (c : ℂ) : HasFourierCoeff (c • f) n (c • v) :=
  (h.smul_of_comm c).congr (ae_of_all _ fun t ↦ smul_comm c (fourier (-n) t) _)

theorem fourierCoeff.const_smul (f : AddCircle T → E) (c : ℂ) (n : ℤ)
    (h : FourierCoeffExists f n := by fourier_coeff_exists) :
    fourierCoeff (c • f) n (HasFourierCoeff.const_smul h.choose_spec c).bochnerIntegralExists =
      c • fourierCoeff f n h :=
  (HasFourierCoeff.const_smul (hasFourierCoeff_fourierCoeff h) c).integral_eq

theorem fourierCoeff.const_mul (f : AddCircle T → ℂ) (c : ℂ) (n : ℤ)
    (h : FourierCoeffExists f n := by fourier_coeff_exists) :
    fourierCoeff (fun x ↦ c * f x) n
      (HasFourierCoeff.const_smul h.choose_spec c).bochnerIntegralExists = c * fourierCoeff f n h :=
  fourierCoeff.const_smul f c n h

lemma fourierCoeff_congr_ae {f g : AddCircle T → E} {n : ℤ}
    (h : f =ᵐ[haarAddCircle] g) (hf : FourierCoeffExists f n) (hg : FourierCoeffExists g n) :
    fourierCoeff f n hf = fourierCoeff g n hg :=
  integral_congr_ae (Filter.EventuallyEq.smul (.refl _ _) h) hf

/-- Weighted integrand for the Fourier coefficient on a fundamental interval. -/
def fourierOnIntegrand {a b : ℝ} (hab : a < b) (f : ℝ → E) (n : ℤ) (x : ℝ) : E :=
  haveI : Fact (0 < b - a) := ⟨sub_pos.mpr hab⟩
  fourier (-n) (x : AddCircle (b - a)) • f x

/-- Exact existence condition for a Fourier coefficient on `(a,b]`. -/
abbrev FourierCoeffOnExists {a b : ℝ} (hab : a < b) (f : ℝ → E) (n : ℤ) : Prop :=
  IntervalIntegralExists (fourierOnIntegrand hab f n) volume a b

theorem IntervalIntegrable.fourierCoeffOnExists [CompleteSpace E] {a b : ℝ} {f : ℝ → E}
    (h : IntervalIntegrable f volume a b) (hab : a < b) (n : ℤ) : FourierCoeffOnExists hab f n := by
  have : Fact (0 < b - a) := ⟨sub_pos.mpr hab⟩
  exact (h.continuousOn_smul
    (((fourier (-n) : C(AddCircle (b - a), ℂ)).continuous.comp
      (AddCircle.continuous_mk' _)).continuousOn)).intervalIntegralExists

/-- The `n`-th Fourier coefficient on the interval `(a,b]`, normalized by the period. -/
def fourierCoeffOn {a b : ℝ} (hab : a < b) (f : ℝ → E) (n : ℤ)
    (h : FourierCoeffOnExists hab f n) : E :=
  haveI : Fact (0 < b - a) := ⟨sub_pos.mpr hab⟩
  (1 / (b - a)) • intervalIntegral (fourierOnIntegrand hab f n) a b volume h

theorem fourierCoeffOn_eq_integral {a b : ℝ} (f : ℝ → E) (n : ℤ) (hab : a < b)
    (h : FourierCoeffOnExists hab f n) :
    haveI : Fact (0 < b - a) := ⟨sub_pos.mpr hab⟩
    fourierCoeffOn hab f n h = (1 / (b - a)) • intervalIntegral
      (fun x ↦ fourier (-n) (x : AddCircle (b - a)) • f x) a b volume h := rfl

theorem fourierCoeffOn.const_smul {a b : ℝ} (f : ℝ → E) (c : ℂ) (n : ℤ) (hab : a < b)
    (h : FourierCoeffOnExists hab f n) (hc : FourierCoeffOnExists hab (c • f) n) :
    fourierCoeffOn hab (c • f) n hc = c • fourierCoeffOn hab f n h := by
  have h' : HasIntervalIntegral (fourierOnIntegrand hab (c • f) n)
      (c • intervalIntegral _ _ _ _ h) volume a b :=
    ((hasIntervalIntegral_intervalIntegral h).smul c).congr_ae
      (ae_of_all _ fun t ↦ smul_comm c _ _)
  rw [fourierCoeffOn, fourierCoeffOn, h'.intervalIntegral_eq, smul_comm]

theorem fourierCoeffOn.const_mul {a b : ℝ} (f : ℝ → ℂ) (c : ℂ) (n : ℤ) (hab : a < b)
    (h : FourierCoeffOnExists hab f n) (hc : FourierCoeffOnExists hab (fun x ↦ c * f x) n) :
    fourierCoeffOn hab (fun x ↦ c * f x) n hc = c * fourierCoeffOn hab f n h :=
  fourierCoeffOn.const_smul _ _ _ _ h hc

lemma fourierCoeffOn_congr_ae {a b : ℝ} (hab : a < b) {f g : ℝ → E}
    (h : f =ᵐ[volume.restrict (Ioc a b)] g) {n : ℤ} (hf : FourierCoeffOnExists hab f n)
    (hg : FourierCoeffOnExists hab g n) :
    fourierCoeffOn hab f n hf = fourierCoeffOn hab g n hg := by
  have he : fourierOnIntegrand hab f n =ᵐ[volume.restrict (uIoc a b)]
      fourierOnIntegrand hab g n := by
    rw [uIoc_of_le hab.le]
    filter_upwards [h] with x hx
    simp only [fourierOnIntegrand, hx]
  rw [fourierCoeffOn, fourierCoeffOn,
    ((hasIntervalIntegral_intervalIntegral hf).congr_ae he).intervalIntegral_eq]

private theorem fourierCoeff_lift_eq {a : ℝ} (f : ℝ → E) (g : AddCircle T → E) (n : ℤ)
    (hfg : ∀ x ∈ Ioo a (a + T), g x = f x)
    (h : FourierCoeffExists g n)
    (hf : FourierCoeffOnExists (lt_add_of_pos_right a hT.out) f n) :
    fourierCoeff g n h = fourierCoeffOn (lt_add_of_pos_right a hT.out) f n hf := by
  let hab := lt_add_of_pos_right a hT.out
  have hi := HasFourierCoeff.intervalIntegral (hasFourierCoeff_fourierCoeff h) a
  have hi' : HasIntervalIntegral (fourierOnIntegrand hab f n) (T • fourierCoeff g n h)
      volume a (a + T) := by
    refine hi.congr_ae ?_
    rw [uIoc_of_le hab.le, ← restrict_Ioo_eq_restrict_Ioc]
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
    simp only [fourierOnIntegrand, hfg x hx, fourier_coe_apply, add_sub_cancel_left]
  rw [fourierCoeffOn, hi'.intervalIntegral_eq, ← smul_assoc, smul_eq_mul]
  have : Fact (0 < a + T - a) := ⟨sub_pos.mpr hab⟩
  have hc : (1 / (a + T - a)) * T = (1 : ℝ) := by
    conv_lhs => rhs; rw [show T = a + T - a by abel]
    rw [one_div_mul_cancel]
  rw [hc, one_smul]

theorem fourierCoeff_liftIoc_eq {a : ℝ} (f : ℝ → E) (n : ℤ)
    (h : FourierCoeffExists (AddCircle.liftIoc T a f) n)
    (hf : FourierCoeffOnExists (lt_add_of_pos_right a hT.out) f n) :
    fourierCoeff (AddCircle.liftIoc T a f) n h =
    fourierCoeffOn (lt_add_of_pos_right a hT.out) f n hf :=
  fourierCoeff_lift_eq f _ n (fun _ hx ↦ liftIoc_coe_apply (Ioo_subset_Ioc_self hx)) h hf

theorem fourierCoeff_liftIco_eq {a : ℝ} (f : ℝ → E) (n : ℤ)
    (h : FourierCoeffExists (AddCircle.liftIco T a f) n)
    (hf : FourierCoeffOnExists (lt_add_of_pos_right a hT.out) f n) :
    fourierCoeff (AddCircle.liftIco T a f) n h =
    fourierCoeffOn (lt_add_of_pos_right a hT.out) f n hf :=
  fourierCoeff_lift_eq f _ n (fun _ hx ↦ liftIco_coe_apply (Ioo_subset_Ico_self hx)) h hf

end fourierCoeff

section FourierL2

/-- We define `fourierBasis` to be a `ℤ`-indexed Hilbert basis for `Lp ℂ 2 haarAddCircle`,
which by definition is an isometric isomorphism from `Lp ℂ 2 haarAddCircle` to `ℓ²(ℤ, ℂ)`. -/
def fourierBasis : HilbertBasis ℤ ℂ (Lp ℂ 2 <| @haarAddCircle T hT) :=
  HilbertBasis.mk orthonormal_fourier (span_fourierLp_closure_eq_top (by simp)).ge

/-- The elements of the Hilbert basis `fourierBasis` are the functions `fourierLp 2`, i.e. the
monomials `fourier n` on the circle considered as elements of `L²`. -/
@[simp]
theorem coe_fourierBasis : ⇑(@fourierBasis T hT) = @fourierLp T hT 2 _ :=
  HilbertBasis.coe_mk _ _

/-- Under the isometric isomorphism `fourierBasis` from `Lp ℂ 2 haarAddCircle` to `ℓ²(ℤ, ℂ)`, the
`i`-th coefficient is `fourierCoeff f i`, i.e., the integral over `AddCircle T` of
`fun t => fourier (-i) t * f t` with respect to the Haar measure of total mass 1. -/
theorem fourierBasis_repr (f : Lp ℂ 2 <| @haarAddCircle T hT) (i : ℤ) :
    fourierBasis.repr f i = fourierCoeff f i (fourierCoeffExists_L2 f i) := by
  rw [fourierBasis.repr_apply_apply f i, coe_fourierBasis]
  symm
  apply (integral_eq_iff_hasBochnerIntegral _).mpr
  refine (L2.hasBochnerIntegral_inner (𝕜 := ℂ) (fourierLp 2 i) f).congr ?_
  filter_upwards [coeFn_fourierLp 2 i] with x hx
  simp only [RCLike.inner_apply', hx, ← fourier_neg, smul_eq_mul]

/-- The Fourier series of an `L²` function converges to it in `L²`. -/
theorem hasSum_fourier_series_L2 (f : Lp ℂ 2 <| @haarAddCircle T hT) :
    HasSum (fun i ↦ fourierCoeff f i (fourierCoeffExists_L2 f i) • fourierLp 2 i) f := by
  simp_rw [← fourierBasis_repr]
  rw [← coe_fourierBasis]
  exact HilbertBasis.hasSum_repr fourierBasis f

theorem hasBochnerIntegral_sq_fourier (f : Lp ℂ 2 <| @haarAddCircle T hT) :
    HasBochnerIntegral (fun t ↦ ‖f t‖ ^ 2) (‖f‖ ^ 2) haarAddCircle := by
  have h := (L2.hasBochnerIntegral_inner (𝕜 := ℂ) f f).continuousLinearMap (@RCLike.reCLM ℂ _)
  change HasBochnerIntegral (fun t ↦ RCLike.re (inner ℂ (f t) (f t)))
    (RCLike.re (inner ℂ f f)) haarAddCircle at h
  simpa only [← norm_sq_eq_re_inner] using h

/-- Parseval's identity on the additive circle. -/
theorem hasSum_sq_fourierCoeff (f : Lp ℂ 2 <| @haarAddCircle T hT) :
    HasSum (fun i ↦ ‖fourierCoeff f i (fourierCoeffExists_L2 f i)‖ ^ 2)
      (integral haarAddCircle (fun t ↦ ‖f t‖ ^ 2) (hasBochnerIntegral_sq_fourier f
        |>.bochnerIntegralExists)) := by
  simp_rw [← fourierBasis_repr]
  rw [(hasBochnerIntegral_sq_fourier f).integral_eq, ← fourierBasis.repr.norm_map f]
  apply_mod_cast lp.hasSum_norm ?_ (fourierBasis.repr f)
  simp

theorem tsum_sq_fourierCoeff (f : Lp ℂ 2 <| @haarAddCircle T hT) :
    tsum (fun i : ℤ ↦ ‖fourierCoeff f i (fourierCoeffExists_L2 f i)‖ ^ 2) _
      (hasSum_sq_fourierCoeff f).hasUniqueSum = integral haarAddCircle (fun t ↦ ‖f t‖ ^ 2)
        (hasBochnerIntegral_sq_fourier f).bochnerIntegralExists :=
  (hasSum_sq_fourierCoeff _).tsum_eq

theorem MeasureTheory.MemLp.fourierCoeffOnExists {a b : ℝ} {f : ℝ → ℂ}
    (h : MemLp f 2 (volume.restrict (Ioc a b))) (hab : a < b) (n : ℤ) :
    FourierCoeffOnExists hab f n :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
    (h.integrable (by norm_num))).fourierCoeffOnExists hab n

theorem MeasureTheory.MemLp.sq_norm_intervalIntegralExists {a b : ℝ} {f : ℝ → ℂ}
    (h : MemLp f 2 (volume.restrict (Ioc a b))) (hab : a < b) :
    IntervalIntegralExists (fun t ↦ ‖f t‖ ^ 2) volume a b :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
    h.norm.integrable_sq).intervalIntegralExists

/-- Parseval's identity for a square integrable function on the interval. -/
theorem hasSum_sq_fourierCoeffOn {a b : ℝ} {f : ℝ → ℂ}
    (hab : a < b) (hL2 : MemLp f 2 (volume.restrict (Ioc a b))) :
    HasSum (fun i ↦ ‖fourierCoeffOn hab f i (hL2.fourierCoeffOnExists hab i)‖ ^ 2)
      ((b - a)⁻¹ • intervalIntegral (fun t ↦ ‖f t‖ ^ 2) a b volume
        (hL2.sq_norm_intervalIntegralExists hab)) := by
  have ht : Fact (0 < b - a) := ⟨sub_pos.mpr hab⟩
  have h' : MemLp f 2 (volume.restrict (Ioc a (a + (b - a)))) := by
    rwa [add_sub_cancel a b]
  have h := h'.memLp_liftIoc.haarAddCircle
  let u := h.toLp
  have hu := (hasBochnerIntegral_sq_fourier u).congr (g := fun t ↦ ‖liftIoc (b - a) a f t‖ ^ 2)
    (h.coeFn_toLp.fun_comp (fun z ↦ ‖z‖ ^ 2))
  have he := AddCircle.hasIntervalIntegral_preimage (b - a) a
    (AddCircle.hasBochnerIntegral_volume hu)
  rw [add_sub_cancel a b] at he
  have hi : HasIntervalIntegral (fun t ↦ ‖f t‖ ^ 2) ((b - a) • ‖u‖ ^ 2) volume a b := by
    refine he.congr_ae ?_
    rw [uIoc_of_le hab.le]
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
    have hx' : x ∈ Ioc a (a + (b - a)) := by rwa [add_sub_cancel a b]
    simp only [liftIoc_coe_apply hx']
  rw [hi.intervalIntegral_eq, inv_smul_smul₀ (ha := ht.out.ne'.isUnit)]
  have hsum := hasSum_sq_fourierCoeff u
  rw [(hasBochnerIntegral_sq_fourier u).integral_eq] at hsum
  refine hsum.congr_fun fun i ↦ congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) ?_
  have hc := (hasFourierCoeff_fourierCoeff (fourierCoeffExists_L2 u i)).congr
    (g := fun t ↦ fourier (-i) t • liftIoc (b - a) a f t) (by
      filter_upwards [h.coeFn_toLp] with t ht
      simp only [u, ht])
  have hp := HasFourierCoeff.intervalIntegral hc a
  rw [add_sub_cancel a b] at hp
  have hp' : HasIntervalIntegral (fourierOnIntegrand hab f i)
      ((b - a) • fourierCoeff u i (fourierCoeffExists_L2 u i)) volume a b := by
    refine hp.congr_ae ?_
    rw [uIoc_of_le hab.le]
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
    have hx' : x ∈ Ioc a (a + (b - a)) := by rwa [add_sub_cancel a b]
    simp only [fourierOnIntegrand, liftIoc_coe_apply hx']
  rw [fourierCoeffOn, hp'.intervalIntegral_eq, ← smul_assoc, smul_eq_mul,
    one_div_mul_cancel, one_smul]

theorem tsum_sq_fourierCoeffOn {a b : ℝ} {f : ℝ → ℂ}
    (hab : a < b) (hL2 : MemLp f 2 (volume.restrict (Ioc a b))) :
    tsum (fun i ↦ ‖fourierCoeffOn hab f i (hL2.fourierCoeffOnExists hab i)‖ ^ 2) _
      (hasSum_sq_fourierCoeffOn hab hL2).hasUniqueSum =
        (b - a)⁻¹ • intervalIntegral (fun t ↦ ‖f t‖ ^ 2) a b volume
          (hL2.sq_norm_intervalIntegralExists hab) :=
  (hasSum_sq_fourierCoeffOn hab hL2).tsum_eq

end FourierL2

section Convergence

variable (f : C(AddCircle T, ℂ))

theorem fourierCoeff_toLp (n : ℤ) :
    fourierCoeff (toLp (E := ℂ) 2 haarAddCircle ℂ f) n
      (fourierCoeffExists_L2 _ _) = fourierCoeff f n (fourierCoeffExists_continuous f n) :=
  fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) haarAddCircle f)
    (fourierCoeffExists_L2 _ _) (fourierCoeffExists_continuous f n)

variable {f}

/-- If the sequence of Fourier coefficients of `f` is summable, then the Fourier series converges
uniformly to `f`. -/
theorem hasSum_fourier_series_of_summable (h : Summable (fun n ↦ fourierCoeff f n)) :
    HasSum (fun i => fourierCoeff f i • fourier i) f := by
  have sum_L2 := hasSum_fourier_series_L2 (toLp (E := ℂ) 2 haarAddCircle ℂ f)
  simp_rw [fourierCoeff_toLp] at sum_L2
  refine ContinuousMap.hasSum_of_hasSum_Lp (.of_norm ?_) sum_L2
  simp_rw [norm_smul, fourier_norm, mul_one]
  exact h.norm

/-- If the sequence of Fourier coefficients of `f` is summable, then the Fourier series of `f`
converges everywhere pointwise to `f`. -/
theorem has_pointwise_sum_fourier_series_of_summable (h : Summable (fun n ↦ fourierCoeff f n))
    (x : AddCircle T) : HasSum (fun i => fourierCoeff f i • fourier i x) (f x) := by
  convert! (ContinuousMap.evalCLM ℂ x).hasSum (hasSum_fourier_series_of_summable h)

end Convergence

end ScopeHT

section computations

theorem fourierCoeff_fourier {T : ℝ} [hT : Fact (0 < T)] (n : ℤ) :
    (fun i ↦ fourierCoeff (T := T) (fourier n) i) = Pi.single n 1 := by
  ext m
  rw [← fourierCoeff_congr_ae (n := m) (coeFn_fourierLp 2 n)
    (fourierCoeffExists_L2 _ _) (fourierCoeffExists_continuous _ _), ← fourierBasis_repr,
    HilbertBasis.repr_apply_apply, coe_fourierBasis]
  obtain (rfl | hmn) := eq_or_ne m n
  · rw [inner_self_eq_norm_sq_to_K, (orthonormal_fourier (hT := hT)).1 m]; simp
  · rw [(orthonormal_fourier (hT := hT)).2 hmn]; simp [hmn]

end computations

section deriv

open Complex intervalIntegral

open scoped Interval

section NonzeroPeriod

variable (T) [NeZero T]

theorem hasDerivAt_fourier (n : ℤ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => fourier n (y : AddCircle T))
      (2 * π * I * n / (T : ℂ) * fourier n (x : AddCircle T)) x := by
  simp_rw [fourier_coe_apply]
  refine (?_ : HasDerivAt (fun y => exp (2 * π * I * n * y / (T : ℂ))) _ _).comp_ofReal
  rw [(fun α β => by ring : ∀ α β : ℂ, α * exp β = exp β * α)]
  refine (hasDerivAt_exp _).comp (x : ℂ) ?_
  convert! hasDerivAt_mul_const (2 * ↑π * I * ↑n / (T : ℂ)) using 1
  ext1 y
  simp only [Function.comp_apply, id_eq]
  ring

theorem hasDerivAt_fourier_neg (n : ℤ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => fourier (-n) (y : AddCircle T))
      (-2 * π * I * n / (T : ℂ) * fourier (-n) (x : AddCircle T)) x := by
  simpa using hasDerivAt_fourier T (-n) x

end NonzeroPeriod

theorem has_antideriv_at_fourier_neg (hT : Fact (0 < T)) {n : ℤ} (hn : n ≠ 0) (x : ℝ) :
    haveI : Fact (0 < T) := hT
    HasDerivAt (fun y : ℝ => (T : ℂ) / (-2 * π * I * n) * fourier (-n) (y : AddCircle T))
      (fourier (-n) (x : AddCircle T)) x := by
  have : Fact (0 < T) := hT
  apply ((hasDerivAt_fourier_neg T n x).const_mul _).congr_deriv
  field_simp [hn, hT.out.ne', Real.pi_pos.ne']

theorem fourierCoeffOn_of_hasDeriv_right {a b : ℝ} (hab : a < b) {f f' : ℝ → ℂ}
    {n : ℤ} (hn : n ≠ 0)
    (hf : ContinuousOn f [[a, b]])
    (hff' : ∀ x, x ∈ Ioo (min a b) (max a b) → HasDerivWithinAt f (f' x) (Ioi x) x)
    (hf' : IntervalIntegrable f' volume a b) :
    haveI : Fact (0 < b - a) := ⟨sub_pos.mpr hab⟩
    fourierCoeffOn hab f n (hf.intervalIntegrable.fourierCoeffOnExists hab n) =
      1 / (-2 * π * I * n) * (fourier (-n) (a : AddCircle (b - a)) * (f b - f a) -
        (b - a) * fourierCoeffOn hab f' n (hf'.fourierCoeffOnExists hab n)) := by
  have hT : Fact (0 < b - a) := ⟨sub_pos.mpr hab⟩
  let P : ℝ → ℂ := fun x ↦ fourier (-n) (x : AddCircle (b - a))
  let A : ℂ := (↑(b - a) : ℂ) / (-2 * π * I * n)
  let w := intervalIntegral (fourierOnIntegrand hab f' n) a b volume
    (hf'.fourierCoeffOnExists hab n)
  have hi : HasIntervalIntegral (fun x ↦ f' x * (A * P x)) (A * w) volume a b := by
    refine ((hasIntervalIntegral_intervalIntegral (hf'.fourierCoeffOnExists hab n)).smul A
      ).congr_ae (ae_of_all _ fun x ↦ ?_)
    change A * (P x * f' x) = f' x * (A * P x)
    ring
  have hP : Continuous P := (map_continuous (fourier _)).comp (AddCircle.continuous_mk' _)
  have h := hasIntervalIntegral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    (u := f) (v := fun x ↦ A * P x) (v' := P) hf (continuous_const.mul hP).continuousOn
    hff' (fun x _ ↦ (has_antideriv_at_fourier_neg hT hn x).hasDerivWithinAt)
    hf' (hP.intervalIntegrable _ _) hi
  have h' : HasIntervalIntegral (fourierOnIntegrand hab f n)
      (f b * (A * P b) - f a * (A * P a) - A * w) volume a b :=
    h.congr_ae (ae_of_all _ fun x ↦ mul_comm (f x) (P x))
  have hperiod : P b = P a := by
    have hs : (b : AddCircle (b - a)) = (a : AddCircle (b - a)) := by
      simpa using coe_add_period (b - a) a
    exact congrArg (fourier (-n)) hs
  rw [fourierCoeffOn, fourierCoeffOn, h'.intervalIntegral_eq, hperiod]
  change (1 / (b - a)) • (f b * (A * P a) - f a * (A * P a) - A * w) =
    1 / (-2 * π * I * n) * (P a * (f b - f a) - (b - a) * ((1 / (b - a)) • w))
  rw [← ofReal_sub]
  simp only [real_smul, ofReal_div, ofReal_one, A]
  field_simp [ofReal_ne_zero.mpr hT.out.ne', hn, Real.pi_pos.ne']

/-- Express Fourier coefficients of `f` on an interval in terms of those of its derivative. -/
theorem fourierCoeffOn_of_hasDerivAt_Ioo {a b : ℝ} (hab : a < b) {f f' : ℝ → ℂ}
    {n : ℤ} (hn : n ≠ 0)
    (hf : ContinuousOn f [[a, b]])
    (hff' : ∀ x, x ∈ Ioo (min a b) (max a b) → HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' volume a b) :
    haveI : Fact (0 < b - a) := ⟨sub_pos.mpr hab⟩
    fourierCoeffOn hab f n (hf.intervalIntegrable.fourierCoeffOnExists hab n) =
      1 / (-2 * π * I * n) *
      (fourier (-n) (a : AddCircle (b - a)) * (f b - f a) -
        (b - a) * fourierCoeffOn hab f' n (hf'.fourierCoeffOnExists hab n)) :=
  fourierCoeffOn_of_hasDeriv_right hab hn hf (fun x hx ↦ hff' x hx |>.hasDerivWithinAt) hf'

/-- Express Fourier coefficients of `f` on an interval in terms of those of its derivative. -/
theorem fourierCoeffOn_of_hasDerivAt {a b : ℝ} (hab : a < b) {f f' : ℝ → ℂ} {n : ℤ} (hn : n ≠ 0)
    (hf : ∀ x, x ∈ [[a, b]] → HasDerivAt f (f' x) x) (hf' : IntervalIntegrable f' volume a b) :
    haveI : Fact (0 < b - a) := ⟨sub_pos.mpr hab⟩
    fourierCoeffOn hab f n
        ((show ContinuousOn f [[a, b]] from fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
          ).intervalIntegrable.fourierCoeffOnExists hab n) =
      1 / (-2 * π * I * n) *
      (fourier (-n) (a : AddCircle (b - a)) * (f b - f a) -
        (b - a) * fourierCoeffOn hab f' n (hf'.fourierCoeffOnExists hab n)) :=
  fourierCoeffOn_of_hasDerivAt_Ioo hab hn
    (fun x hx ↦ hf x hx |>.continuousAt.continuousWithinAt)
    (fun x hx ↦ hf x <| mem_Icc_of_Ioo hx)
    hf'

end deriv
