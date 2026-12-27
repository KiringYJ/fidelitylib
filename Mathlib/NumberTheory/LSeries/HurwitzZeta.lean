/-
Copyright (c) 2024 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Loeffler
-/
module

public import Mathlib.Analysis.Complex.AnalyticContinuation
public import Mathlib.NumberTheory.LSeries.HurwitzZeta.Shift
public import Mathlib.Topology.Sets.Opens
public import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
public import Mathlib.NumberTheory.LSeries.HurwitzZetaOdd
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The Hurwitz zeta function

For a fixed shift `a : UnitAddCircle`, `IsHurwitzZeta` characterizes the unique holomorphic
function of `s` on `ℂ ∖ {1}` with the prescribed series for `1 < re s`. Use a representative
`0 < b ≤ 1` in the classical series. For the zero class, `b = 0` with index zero omitted
also works. The classical series for arbitrary positive real shifts is not periodic.

See `Mathlib.NumberTheory.LSeries.HurwitzZeta.Meromorphic` for the whole-plane section,
its pole and cancellation in differences, and `Mathlib.NumberTheory.LSeries.HurwitzZeta.Half`
for the comparison at the half shift.

The related **exponential zeta function** has series
`∑' n : ℕ+, exp (2 * π * I * n * a) / n ^ s`.

## Main definitions and results

* `hurwitzZeta`: the Hurwitz zeta function (defined to be periodic in `a` with period 1)
* `expZeta`: the exponential zeta function
* `hasSum_hurwitzZeta_of_one_lt_re` and `hasSum_expZeta_of_one_lt_re`:
  relation to Dirichlet series for `1 < re s`
* `hurwitzZeta_residue_one` shows that the residue at `s = 1` equals `1`
* `differentiableAt_hurwitzZeta` and `differentiableAt_expZeta`: analyticity away from `s = 1`
* `hurwitzZeta_one_sub` and `expZeta_one_sub`: functional equations `s ↔ 1 - s`.
-/

@[expose] public section

open Set Real Complex Filter

open scoped Topology

open TopologicalSpace

/-- The open domain of scalar evaluation shared by Riemann and Hurwitz zeta. -/
def riemannZetaDomain : Opens ℂ := ⟨{s | s ≠ 1}, isClosed_singleton.isOpen_compl⟩

/-- The half-plane of absolute convergence of the defining Dirichlet series of ζ. -/
def riemannZetaSeriesDomain : Opens ℂ :=
  ⟨{s | 1 < s.re}, isOpen_lt continuous_const continuous_re⟩

/-- The half-plane of absolute convergence avoids the pole. -/
theorem riemannZetaSeriesDomain_le : riemannZetaSeriesDomain ≤ riemannZetaDomain := by
  intro s hs
  change 1 < s.re at hs
  change s ≠ 1
  rintro rfl
  simp at hs

/-- The initial half-plane contains 2. -/
theorem riemannZetaSeriesDomain_nonempty : (riemannZetaSeriesDomain : Set ℂ).Nonempty :=
  ⟨2, by change 1 < (2 : ℂ).re; norm_num⟩

/-- The punctured plane is preconnected, so agreement on the initial half-plane suffices. -/
theorem isPreconnected_riemannZetaDomain : IsPreconnected (riemannZetaDomain : Set ℂ) := by
  have hr : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  exact (isConnected_compl_singleton_of_one_lt_rank hr 1).isPreconnected

namespace HurwitzZeta

/-!
## The Hurwitz zeta function
-/

/-- The holomorphic continuation for the fixed class `a`, evaluated away from the pole.
See `IsHurwitzZeta` for its characterization by normalized source series. -/
noncomputable def hurwitzZeta (a : UnitAddCircle) (s : ℂ)
    (hs : s ≠ 1 := by checked_nonzero) :=
  hurwitzZetaEven a s (hs := hs) + hurwitzZetaOdd a s

/-- Scalar evaluation of the Hurwitz zeta function on its regular domain. -/
noncomputable abbrev hurwitzZetaOn (a : UnitAddCircle) (z : {s : ℂ // s ≠ 1}) : ℂ :=
  hurwitzZeta a z z.property

/-- Holomorphic characterization for a fixed circle shift. Every representative in `[0,1]`
gives the same sums. At zero the nonzero-denominator index omits precisely the first term. -/
def IsHurwitzZeta (a : UnitAddCircle) (F : {s : ℂ // s ≠ 1} → ℂ) : Prop :=
  AnalyticOnNhd ℂ F univ Subtype.val ∧
    ∀ b : ℝ, b ∈ Icc 0 1 → (b : UnitAddCircle) = a →
      ∀ z : {s : ℂ // s ≠ 1}, 1 < z.val.re → HasSum (hurwitzZetaTerm b z.val) (F z)

lemma hurwitzZetaEven_eq (a : UnitAddCircle) (s : ℂ)
    {hs : s ≠ 1} :
    hurwitzZetaEven a s = (hurwitzZeta a s + hurwitzZeta (-a) s) / 2 := by
  simp only [hurwitzZeta, hurwitzZetaEven_neg, hurwitzZetaOdd_neg]
  ring_nf

lemma hurwitzZetaOdd_eq (a : UnitAddCircle) (s : ℂ)
    {hs : s ≠ 1} :
    hurwitzZetaOdd a s = (hurwitzZeta a s - hurwitzZeta (-a) s) / 2 := by
  simp only [hurwitzZeta, hurwitzZetaEven_neg, hurwitzZetaOdd_neg]
  ring_nf

/-- The Hurwitz zeta function is differentiable away from `s = 1`. -/
lemma differentiableAt_hurwitzZeta (a : UnitAddCircle) {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ
      (fun z : {z : ℂ // z ≠ 1} ↦ hurwitzZeta a z (hs := z.2))
      ⟨s, hs⟩ (fun z ↦ (z : ℂ)) := by
  apply (differentiableAt_hurwitzZetaEven a hs).add
  obtain ⟨d, hd⟩ := differentiable_hurwitzZetaOdd a s
  exact ⟨d, HasFDerivAtFilter.comp_tendsto hd Subtype.val
    ((continuous_subtype_val.tendsto ⟨s, hs⟩).prodMap (tendsto_pure_pure ..))⟩

/-- The Hurwitz zeta Dirichlet series for `a ∈ Icc 0 1`, indexed by the nonzero denominators. -/
lemma hasSum_hurwitzZeta_of_one_lt_re {a : ℝ} (ha : a ∈ Icc 0 1) {s : ℂ} (hs : 1 < re s) :
    HasSum (fun n : {n : ℕ // (n : ℝ) + a ≠ 0} ↦
      Checked.div 1 ((((n : ℕ) : ℂ) + a) ^ s)
        (cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast n.2))).isUnit)
      (hurwitzZeta a s (by rintro rfl; simp at hs)) := by
  let j : {n : ℕ // (n : ℝ) + a ≠ 0} →
      {n : ℕ // (n : ℝ) + a ≠ 0} ⊕ {n : ℕ // (n : ℝ) + 1 - a ≠ 0} := Sum.inl
  have hj : Function.Injective j := Sum.inl_injective
  rw [← hasSum_extend_zero hj]
  apply ((hasSum_nat_hurwitzZetaEven_of_mem_Icc ha hs).add
    (hasSum_nat_hurwitzZetaOdd_of_mem_Icc ha hs)).congr_fun
  rintro (n | n)
  · rw [show Sum.inl n = j n from rfl, hj.extend_apply]
    simp only [j, Sum.elim_inl]
    ring
  · rw [Function.extend_apply' _ _ _ (by simp [j])]
    simp only [Pi.zero_apply, Sum.elim_inr, add_neg_cancel]

/-- The residue of the Hurwitz zeta function at `s = 1` is `1`. -/
lemma hurwitzZeta_residue_one (a : UnitAddCircle) :
    Tendsto (fun s : {s : ℂ // s ≠ 1} ↦
      ((s : ℂ) - 1) * hurwitzZeta a s (hs := s.2))
      (comap Subtype.val (𝓝 1)) (𝓝 1) := by
  have hz : Tendsto (Subtype.val : {s : ℂ // s ≠ 1} → ℂ) (comap Subtype.val (𝓝 1)) (𝓝 1) :=
    tendsto_comap
  have hodd := ((continuous_id.sub (continuous_const (y := (1 : ℂ)))).mul
    (differentiable_hurwitzZetaOdd a).continuous).continuousAt.tendsto.comp hz
  simpa only [hurwitzZeta, Function.comp_apply, Pi.mul_apply, Pi.sub_apply, id_eq, mul_add,
    sub_self, zero_mul, add_zero] using
    (hurwitzZetaEven_residue_one a).add hodd

/-- The entire regular part of Hurwitz zeta after removing its Gamma-weighted principal part. -/
noncomputable def hurwitzZetaRegularPart (a : UnitAddCircle) (s : ℂ) : ℂ :=
  hurwitzZetaEvenRegularPart a s + hurwitzZetaOdd a s

lemma differentiable_hurwitzZetaRegularPart (a : UnitAddCircle) :
    Differentiable ℂ (hurwitzZetaRegularPart a) :=
  (differentiable_hurwitzZetaEvenRegularPart a).add (differentiable_hurwitzZetaOdd a)

lemma hurwitzZeta_eq_regularPart_add {a : UnitAddCircle} {s : ℂ} (hs : s ≠ 1) :
    hurwitzZeta a s = hurwitzZetaRegularPart a s + reciprocalGammaℝ s / (s - 1) := by
  rw [hurwitzZeta, hurwitzZetaEven_eq_regularPart_add hs, hurwitzZetaRegularPart]
  abel

/-- Removing the principal part has the finite value of the entire regular part as its limit. -/
lemma tendsto_hurwitzZeta_sub_principalPart_nhds_one (a : UnitAddCircle) :
    Tendsto (fun s : {s : ℂ // s ≠ 1} ↦
      hurwitzZeta a s (hs := s.2) - reciprocalGammaℝ s / ((s : ℂ) - 1))
      (comap Subtype.val (𝓝 1)) (𝓝 (hurwitzZetaRegularPart a 1)) := by
  apply (((differentiable_hurwitzZetaRegularPart a).continuous.tendsto 1).comp
    tendsto_comap).congr
  intro s
  simp only [Function.comp_def, hurwitzZeta_eq_regularPart_add s.2, add_sub_cancel_right]

/-- The difference of regular parts is the entire continuation of a Hurwitz-zeta difference. -/
lemma hurwitzZeta_sub_eq_regularPart_sub {a b : UnitAddCircle} {s : ℂ} (hs : s ≠ 1) :
    hurwitzZeta a s - hurwitzZeta b s =
      hurwitzZetaRegularPart a s - hurwitzZetaRegularPart b s := by
  rw [hurwitzZeta_eq_regularPart_add hs, hurwitzZeta_eq_regularPart_add hs]
  abel

lemma differentiable_hurwitzZetaRegularPart_sub (a b : UnitAddCircle) :
    Differentiable ℂ (fun s ↦ hurwitzZetaRegularPart a s - hurwitzZetaRegularPart b s) :=
  (differentiable_hurwitzZetaRegularPart a).sub (differentiable_hurwitzZetaRegularPart b)

/-!
## Characterization by analytic continuation in the exponent
-/

/-- Each fixed shift gives a holomorphic function on the punctured plane. -/
theorem analyticOnNhd_hurwitzZeta (a : UnitAddCircle) :
    AnalyticOnNhd ℂ (hurwitzZetaOn a) univ Subtype.val := by
  intro z _
  have hR := ((differentiable_hurwitzZetaEvenRegularPart a).analyticAt (z : ℂ)).comp_domain
    (g := (Subtype.val : {z : ℂ // z ≠ 1} → ℂ)) (x := z)
  have hq := (differentiable_reciprocalGammaℝ.analyticAt (z : ℂ)).div
    (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr z.2).isUnit
  let φ : {z : ℂ // z ≠ 1} → {z : ℂ // IsUnit (z - 1)} :=
    fun z ↦ ⟨z, (sub_ne_zero.mpr z.2).isUnit⟩
  exact (hR.add (hq.comp_domain (g := φ) (x := z))).add
    (((differentiable_hurwitzZetaOdd a).analyticAt (z : ℂ)).comp_domain
      (g := (Subtype.val : {z : ℂ // z ≠ 1} → ℂ)) (x := z))

/-- The even and odd construction realizes the series characterization. -/
theorem isHurwitzZeta_hurwitzZeta (a : UnitAddCircle) : IsHurwitzZeta a (hurwitzZetaOn a) := by
  refine ⟨analyticOnNhd_hurwitzZeta a, ?_⟩
  rintro b hb rfl z hz
  exact hasSum_hurwitzZeta_of_one_lt_re hb hz

section

variable {a : UnitAddCircle} {b : ℝ} {F G : {s : ℂ // s ≠ 1} → ℂ}

/-- The candidate is holomorphic in the exponent throughout its domain. -/
theorem IsHurwitzZeta.analyticOnNhd (h : IsHurwitzZeta a F) :
    AnalyticOnNhd ℂ F univ Subtype.val := h.1

/-- Use any normalized representative to obtain the sum on the initial half-plane. -/
theorem IsHurwitzZeta.hasSum (h : IsHurwitzZeta a F) (hb : b ∈ Icc 0 1)
    (ha : (b : UnitAddCircle) = a) (z : {s : ℂ // s ≠ 1}) (hz : 1 < z.val.re) :
    HasSum (hurwitzZetaTerm b z.val) (F z) := h.2 b hb ha z hz

/-- Testing the series for one normalized representative suffices, including either
representation of the zero class. -/
theorem isHurwitzZeta_iff_of_mem_Icc (hb : b ∈ Icc 0 1) (ha : (b : UnitAddCircle) = a) :
    IsHurwitzZeta a F ↔ AnalyticOnNhd ℂ F univ Subtype.val ∧
      ∀ z : {s : ℂ // s ≠ 1}, 1 < z.val.re → HasSum (hurwitzZetaTerm b z.val) (F z) := by
  refine ⟨fun h ↦ ⟨h.1, h.hasSum hb ha⟩, fun h ↦ ⟨h.1, ?_⟩⟩
  intro c hc hca z hz
  exact (hasSum_hurwitzZetaTerm_congr hb hc (ha.trans hca.symm)).mp (h.2 z hz)

/-- The initial series determines the analytic function for every circle shift. -/
theorem IsHurwitzZeta.unique (h : IsHurwitzZeta a F) (g : IsHurwitzZeta a G) : F = G := by
  obtain ⟨b, hb, ha⟩ := exists_representative_Ioc a
  have hb' : b ∈ Icc 0 1 := ⟨hb.1.le, hb.2⟩
  exact h.analyticOnNhd.eq_of_preconnected_subtype g.analyticOnNhd riemannZetaSeriesDomain_le
    riemannZetaSeriesDomain.isOpen riemannZetaDomain.isOpen isPreconnected_riemannZetaDomain
    riemannZetaSeriesDomain_nonempty (fun z ↦
      (h.hasSum hb' ha (inclusion riemannZetaSeriesDomain_le z) z.property).unique
        (g.hasSum hb' ha (inclusion riemannZetaSeriesDomain_le z) z.property))

/-- Identify a solution with the checked Hurwitz zeta function. -/
theorem IsHurwitzZeta.eq_hurwitzZeta (h : IsHurwitzZeta a F) : F = hurwitzZetaOn a :=
  h.unique (isHurwitzZeta_hurwitzZeta a)

/-- Existence and uniqueness do not require choosing a representative of the shift. -/
theorem existsUnique_hurwitzZeta (a : UnitAddCircle) : ∃! F, IsHurwitzZeta a F :=
  ⟨_, isHurwitzZeta_hurwitzZeta a, fun _ h ↦ h.eq_hurwitzZeta⟩

/-- The restriction of Hurwitz zeta supplies the initial sum witnesses. -/
theorem hasSum_hurwitzZetaOn (hb : b ∈ Icc 0 1) (ha : (b : UnitAddCircle) = a)
    (z : riemannZetaSeriesDomain) :
    HasSum (hurwitzZetaTerm b z.val) (hurwitzZetaOn a (inclusion riemannZetaSeriesDomain_le z)) :=
  (isHurwitzZeta_hurwitzZeta a).hasSum hb ha (inclusion riemannZetaSeriesDomain_le z) z.property

variable {f : riemannZetaSeriesDomain → ℂ} (hb : b ∈ Icc 0 1)
  (ha : (b : UnitAddCircle) = a)
  (hf : ∀ z : riemannZetaSeriesDomain, HasSum (hurwitzZetaTerm b z.val) (f z))

include hb ha hf in
/-- The source is independent of the representative and the choice of sum witnesses. -/
theorem eq_hurwitzZetaOn_of_hasSum :
    f = hurwitzZetaOn a ∘ inclusion riemannZetaSeriesDomain_le :=
  funext fun z ↦ (hf z).unique (hasSum_hurwitzZetaOn hb ha z)

include hb ha hf in
/-- The sum specification is equivalent to holomorphic continuation of the witnessed source. -/
theorem isHurwitzZeta_iff_isAnalyticContinuation :
    IsHurwitzZeta a F ↔ IsAnalyticContinuation riemannZetaSeriesDomain_le f F := by
  rw [isHurwitzZeta_iff_of_mem_Icc hb ha]
  constructor
  · intro h
    exact ⟨riemannZetaSeriesDomain.isOpen, riemannZetaDomain.isOpen, h.1,
      fun z ↦ (h.2 (inclusion riemannZetaSeriesDomain_le z) z.property).unique (hf z)⟩
  · intro h
    refine ⟨h.analyticOnNhd, fun z hz ↦ ?_⟩
    have hs := hf ⟨z.val, hz⟩
    rw [← h.eqOn] at hs
    exact hs

include hb hf in
/-- The sum witnesses alone imply analyticity on the initial half-plane. -/
theorem analyticOnNhd_of_hasSum_hurwitzZeta : AnalyticOnNhd ℂ f univ Subtype.val :=
  ((isHurwitzZeta_iff_isAnalyticContinuation hb rfl hf).mp
    (isHurwitzZeta_hurwitzZeta b)).analyticOnNhd_source

end

/-!
## The exponential zeta function
-/

/-- Meromorphic continuation of `∑' n : ℕ+, exp (2 * π * I * a * n) / n ^ s`, evaluated
on its regular domain. For `a = 0` the point `s = 1` is a pole. -/
noncomputable def expZeta (a : UnitAddCircle) (s : ℂ)
    (hs : s ≠ 1 ∨ a ≠ 0 := by assumption) : ℂ :=
  cosZeta a s hs + I * sinZeta a s

lemma cosZeta_eq (a : UnitAddCircle) (s : ℂ) {hs : s ≠ 1 ∨ a ≠ 0} :
    cosZeta a s hs = (expZeta a s hs +
      expZeta (-a) s (hs.imp_right (fun h ↦ by simpa only [neg_ne_zero] using h))) / 2 := by
  simp only [expZeta, cosZeta_neg (hs := hs), sinZeta_neg]
  ring_nf

lemma sinZeta_eq (a : UnitAddCircle) (s : ℂ) (hs : s ≠ 1 ∨ a ≠ 0) :
    sinZeta a s = (expZeta a s hs -
      expZeta (-a) s (hs.imp_right (fun h ↦ by simpa only [neg_ne_zero] using h))) / (2 * I) := by
  simp only [expZeta, cosZeta_neg (hs := hs), sinZeta_neg]
  field

lemma hasSum_expZeta_of_one_lt_re (a : ℝ) {s : ℂ} (hs : 1 < re s) :
    HasSum (fun n : ℕ+ ↦ cexp (2 * π * I * a * (n : ℕ)) / (n : ℂ) ^ s)
      (expZeta a s (Or.inl (by rintro rfl; simp at hs))) := by
  apply ((hasSum_nat_cosZeta a hs).add ((hasSum_nat_sinZeta a hs).mul_left I)).congr_fun
  intro n
  symm
  change (Real.cos (2 * π * a * (n : ℕ)) : ℂ) / (n : ℂ) ^ s +
      I * ((Real.sin (2 * π * a * (n : ℕ)) : ℂ) / (n : ℂ) ^ s) = _
  rw [← mul_div_assoc₀, ← add_div, mul_comm I, ofReal_cos, ofReal_sin, cos_add_sin_I]
  congr 2
  push_cast
  ring

lemma differentiableAt_expZeta (a : UnitAddCircle) (s : ℂ) (hs : s ≠ 1 ∨ a ≠ 0) :
    DifferentiableAt ℂ
      (fun z : {z : ℂ // z ≠ 1 ∨ a ≠ 0} ↦ expZeta a z z.2)
      ⟨s, hs⟩ (fun z ↦ (z : ℂ)) := by
  apply (differentiableAt_cosZeta a hs).add
  obtain ⟨d, hd⟩ := (differentiableAt_sinZeta a s).const_mul I
  exact ⟨d, HasFDerivAtFilter.comp_tendsto hd Subtype.val
    ((continuous_subtype_val.tendsto ⟨s, hs⟩).prodMap (tendsto_pure_pure ..))⟩

/-- If `a ≠ 0` then the exponential zeta function is analytic everywhere. -/
lemma differentiable_expZeta_of_ne_zero {a : UnitAddCircle} (ha : a ≠ 0) :
    Differentiable ℂ (fun s ↦ expZeta a s (Or.inr ha)) :=
  (differentiable_cosZeta_of_ne_zero ha).add ((differentiableAt_sinZeta a).const_mul I)

/-- Reformulation of `hasSum_expZeta_of_one_lt_re` using `LSeriesHasSum`. -/
lemma LSeriesHasSum_exp (a : ℝ) {s : ℂ} (hs : 1 < re s) :
    LSeriesHasSum (cexp <| 2 * π * I * a * ·) s
      (expZeta a s (Or.inl (by rintro rfl; simp at hs))) :=
  LSeriesHasSum_iff_hasSum_pnat.mpr (hasSum_expZeta_of_one_lt_re a hs)

/-!
## The functional equation
-/

lemma hurwitzZeta_one_sub (a : UnitAddCircle) {s : ℂ}
    (hs : ∀ (n : ℕ), s ≠ -n) (hs' : a ≠ 0 ∨ s ≠ 1) :
    hurwitzZeta a (1 - s) (hs := by intro h; apply hs 0; push_cast; linear_combination -h) =
      (2 * π) ^ (-s) * Gamma s hs *
        (exp (-π * I * s / 2) * expZeta a s hs'.symm +
          exp (π * I * s / 2) *
            expZeta (-a) s (hs'.symm.imp_right (fun h ↦ by simpa only [neg_ne_zero] using h))) := by
  rw [hurwitzZeta, hurwitzZetaEven_one_sub a hs hs', hurwitzZetaOdd_one_sub a hs,
    expZeta, expZeta, Complex.cos, Complex.sin, sinZeta_neg, cosZeta_neg (hs := hs'.symm)]
  rw [show ↑π * I * s / 2 = ↑π * s / 2 * I by ring,
    show -↑π * I * s / 2 = -(↑π * s / 2) * I by ring]
  -- these `generalize` commands are not strictly needed for the `ring_nf` call to succeed, but
  -- make it run faster:
  generalize (2 * π : ℂ) ^ (-s) = x
  generalize (↑π * s / 2 * I).exp = y
  generalize (-(↑π * s / 2) * I).exp = z
  ring_nf

/-- Functional equation for the exponential zeta function. -/
lemma expZeta_one_sub (a : UnitAddCircle) {s : ℂ} (hs : ∀ (n : ℕ), s ≠ 1 - (n : _root_.Complex)) :
    expZeta a (1 - s) (Or.inl (by intro h; apply hs 1; norm_num; linear_combination -h)) =
      (2 * π) ^ (-s) * Gamma s (fun n ↦ by simpa using hs (n + 1)) *
        (exp (π * I * s / 2) * hurwitzZeta a s (by simpa using hs 0) +
          exp (-π * I * s / 2) * hurwitzZeta (-a) s (by simpa using hs 0)) := by
  have hs' (n : ℕ) : s ≠ -↑n := by
    convert! hs (n + 1) using 1
    push_cast
    ring
  rw [expZeta, cosZeta_one_sub a hs, sinZeta_one_sub a hs', hurwitzZeta, hurwitzZeta,
    hurwitzZetaEven_neg, hurwitzZetaOdd_neg, Complex.cos, Complex.sin]
  rw [show ↑π * I * s / 2 = ↑π * s / 2 * I by ring,
    show -↑π * I * s / 2 = -(↑π * s / 2) * I by ring]
  -- these `generalize` commands are not strictly needed for the `ring_nf` call to succeed, but
  -- make it run faster:
  generalize (2 * π : ℂ) ^ (-s) = x
  generalize (↑π * s / 2 * I).exp = y
  generalize (-(↑π * s / 2) * I).exp = z
  ring_nf
  rw [I_sq]
  ring_nf

end HurwitzZeta
