/-
Copyright (c) 2024 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Loeffler
-/
module

public import Mathlib.Analysis.MellinTransform

/-!
# Abstract functional equations for Mellin transforms

This file formalises a general version of an argument used to prove functional equations for
zeta and L-functions.

### FE-pairs

We define a *weak FE-pair* to be a pair of functions `f, g` on the reals which are locally
integrable on `(0, ∞)`, have the form "constant" + "rapidly decaying term" at `∞`, and satisfy a
functional equation of the form

`f (1 / x) = ε * x ^ k * g x`

for some constants `k ∈ ℝ` and `ε ∈ ℂ`. (Modular forms give rise to natural examples
with `k` being the weight and `ε` the global root number; hence the notation.) We could arrange
`ε = 1` by scaling `g`; but this is inconvenient in applications so we set things up more generally.

A *strong FE-pair* is a weak FE-pair where the constant terms of `f` and `g` at `∞` are both 0.

In a complete target, if `f`, `g` are a weak FE-pair, with constant terms `f₀` and `g₀` at `∞`,
then the Mellin transforms `Λ` and `Λ'` of `f - f₀` and `g - g₀` respectively both have meromorphic
continuation and satisfy a functional equation of the form

`Λ (k - s) = ε * Λ' s`.

The poles (and their residues) are explicitly given in terms of `f₀` and `g₀`; in particular, if
`(f, g)` are a strong FE-pair, then the Mellin transforms of `f` and `g` are entire functions.

For an arbitrary target, `WeakFEPair.HasMellinValue` records the pointwise evaluation domain.
The growth bounds give integrability of the modified kernel at every exponent, but the
completion integral may fail to lie in the original space. Analytic statements require
additional hypotheses, even when all pointwise values exist.

### Main definitions and results

See the sections *Main theorems on weak FE-pairs* and
*Main theorems on strong FE-pairs* below.

* Weak FE pairs:
  - `WeakFEPair.Λ₀`: the modified transform, entire in a complete target
  - `WeakFEPair.Λ`: the continued transform on its exact regular domain
  - `WeakFEPair.differentiable_Λ₀`: `Λ₀` is entire
  - `WeakFEPair.differentiableAt_Λ`: `Λ` is differentiable on its regular domain
  - `WeakFEPair.hasMellin`: for `k < re s`, `Λ s` equals the Mellin transform of `f - f₀`
  - `WeakFEPair.functional_equation₀`: the functional equation for `Λ₀`
  - `WeakFEPair.functional_equation`: the functional equation for `Λ`
  - `WeakFEPair.Λ_residue_k`: computation of the residue at `k`
  - `WeakFEPair.Λ_residue_zero`: computation of the residue at `0`.

* Strong FE pairs:
  - `IsStrongFEPair.differentiable_Λ`: `Λ` is entire
  - `IsStrongFEPair.hasMellin`: `Λ` equals the Mellin integral of `f` at each admissible point
-/

@[expose] public section


/- TODO: Consider extending the results to allow functional equations of the form
`f (N / x) = (const) • x ^ k • g x` for a real parameter `0 < N`. This could be done either by
generalising the existing proofs in situ, or by a separate wrapper `FEPairWithLevel` which just
applies a scaling factor to `f` and `g` to reduce to the `N = 1` case.
-/

noncomputable section

open Real Complex Filter Asymptotics Set MeasureTheory

open scoped Topology

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]

/-!
## Definitions and symmetry
-/

/-- A structure designed to hold the hypotheses for the Mellin-functional-equation argument
(most general version: rapid decay at `∞` up to constant terms) -/
structure WeakFEPair where
  /-- The functions whose Mellin transform we study -/
  (f g : ℝ → E)
  /-- Weight (exponent in the functional equation) -/
  (k : ℝ)
  /-- Root number -/
  (ε : ℂ)
  /-- Constant terms at `∞` -/
  (f₀ g₀ : E)
  (hf_int : LocallyIntegrableOn f (Ioi 0))
  (hg_int : LocallyIntegrableOn g (Ioi 0))
  (hk : 0 < k)
  (hε : ε ≠ 0)
  (h_feq : ∀ (x : ℝ) (hx : 0 < x),
    f (Checked.div 1 x hx.ne'.isUnit) = (ε * ↑(x ^ k)) • g x)
  (hf_top (r : ℝ) : (f · - f₀) =O[atTop] (· ^ r))
  (hg_top (r : ℝ) : (g · - g₀) =O[atTop] (· ^ r))

variable {E}

/-- A *strong FE-pair* is a weak FE-pair in which `f₀` and `g₀` are zero. -/
structure IsStrongFEPair (P : WeakFEPair E) : Prop where
  hf₀ : P.f₀ = 0
  hg₀ : P.g₀ = 0

section symmetry

/-- Reformulated functional equation with `f` and `g` interchanged. -/
lemma WeakFEPair.h_feq' (P : WeakFEPair E) (x : ℝ) (hx : 0 < x) :
    P.g (1 / x) = ((Checked.inv P.ε P.hε.isUnit) * ↑(x ^ P.k)) • P.f x := by
  have hpos : 0 < 1 / x := one_div_pos.mpr hx
  have h := P.h_feq (1 / x) hpos
  rw [one_div_one_div₀ (ha := hx.ne'.isUnit)] at h
  rw [h, ← mul_smul]
  have hcoef : (Checked.inv P.ε P.hε.isUnit * ↑(x ^ P.k)) *
      (P.ε * ↑((1 / x) ^ P.k)) = 1 := by
    rw [one_div₀, inv_rpow hx.le, ofReal_inv]
    field_simp [P.hε, (rpow_pos_of_pos hx _).ne']
  rw [hcoef, one_smul]

/-- The hypotheses are symmetric in `f` and `g`, with the constant `ε` replaced by `ε⁻¹`. -/
@[simps]
def WeakFEPair.symm (P : WeakFEPair E) : WeakFEPair E where
  f := P.g
  g := P.f
  k := P.k
  ε := (Checked.inv P.ε P.hε.isUnit)
  f₀ := P.g₀
  g₀ := P.f₀
  hf_int := P.hg_int
  hg_int := P.hf_int
  hf_top := P.hg_top
  hg_top := P.hf_top
  hε := inv_ne_zero (ha := P.hε.isUnit)
  hk := P.hk
  h_feq  := P.h_feq'

@[simp] lemma isStrongFEPair_symm {P : WeakFEPair E} :
    IsStrongFEPair P.symm ↔ IsStrongFEPair P where
  mp h := ⟨h.hg₀, h.hf₀⟩
  mpr h := ⟨h.hg₀, h.hf₀⟩

lemma IsStrongFEPair.symm {P : WeakFEPair E} (hP : IsStrongFEPair P) :
    IsStrongFEPair P.symm := isStrongFEPair_symm.2 hP

end symmetry

namespace WeakFEPair

variable (P : WeakFEPair E)

/-!
## Auxiliary results I: lemmas on asymptotics
-/

/-- As `x → 0`, we have `f x = x ^ (-P.k) • constant` up to a rapidly decaying error. -/
lemma hf_zero (r : ℝ) :
    (fun x ↦ P.f x - (P.ε * ↑(x ^ (-P.k))) • P.g₀) =O[𝓝[>] 0] (· ^ r) := by
  have := (P.hg_top (-(r + P.k))).comp_tendsto tendsto_inv_nhdsGT_zero
  simp_rw [IsBigO, IsBigOWith, eventually_comap, eventually_nhdsWithin_iff] at this
  simp_rw [IsBigO, IsBigOWith, eventually_nhdsWithin_iff]
  obtain ⟨C, hC⟩ := this
  use ‖P.ε‖ * C
  filter_upwards [hC] with x hC' (hx : 0 < x)
  have h_nv2 : ↑(x ^ P.k) ≠ (0 : ℂ) := ofReal_ne_zero.mpr (rpow_pos_of_pos hx _).ne'
  have h_nv : (Checked.inv P.ε P.hε.isUnit) * ↑(x ^ P.k) ≠ 0 := mul_ne_zero P.symm.hε h_nv2
  specialize hC' hx ⟨x, hx.ne'.isUnit⟩ rfl
  simp_rw [Function.comp_apply, ← one_div₀, P.h_feq' _ hx] at hC'
  rw [← ((mul_inv_cancel₀ (ha := h_nv.isUnit)).symm ▸ one_smul ℂ P.g₀ :),
    mul_smul _ _ P.g₀, ← smul_sub, norm_smul] at hC'
  have hpow : IsUnit (x ^ P.k) := (rpow_pos_of_pos hx _).ne'.isUnit
  have hcoef : Checked.inv ((Checked.inv P.ε P.hε.isUnit) * ↑(x ^ P.k)) h_nv.isUnit =
      P.ε * ↑(x ^ (-P.k)) := by
    simp only [mul_inv_rev₀, inv_inv₀, rpow_neg hx.le P.k (hxy := hpow), ofReal_inv, mul_comm]
  have hscale : (1 / x) ^ (-(r + P.k)) = x ^ (r + P.k) := by
    rw [one_div₀, ← rpow_neg_eq_inv_rpow x _ (hx := hx.ne'.isUnit), neg_neg]
  have hε : ‖P.ε‖ ≠ 0 := norm_ne_zero_iff.mpr P.hε
  have hnorm : ‖(Checked.inv P.ε P.hε.isUnit) * ↑(x ^ P.k)‖ =
      Checked.inv ‖P.ε‖ hε.isUnit * x ^ P.k := by
    rw [norm_mul, norm_inv, norm_real, norm_of_nonneg (rpow_pos_of_pos hx _).le]
  rw [hcoef, hscale, hnorm, norm_of_nonneg (rpow_pos_of_pos hx (r + P.k)).le, rpow_add hx] at hC'
  rw [norm_of_nonneg (rpow_pos_of_pos hx r).le]
  have hden : 0 < Checked.inv ‖P.ε‖ hε.isUnit * x ^ P.k :=
    mul_pos (inv_pos.mpr (norm_pos_iff.mpr P.hε)) (rpow_pos_of_pos hx _)
  convert (le_div_iff₀' hden).mpr hC' using 1
  field_simp [hε, hpow.ne_zero]

/-- Power asymptotic for `f - f₀` as `x → 0`. -/
lemma hf_zero' : (fun x : ℝ ↦ P.f x - P.f₀) =O[𝓝[>] 0] (· ^ (-P.k)) := by
  simp_rw [← fun x ↦ sub_add_sub_cancel (P.f x) ((P.ε * ↑(x ^ (-P.k))) • P.g₀) P.f₀]
  refine (P.hf_zero _).add (IsBigO.sub ?_ ?_)
  · rw [← isBigO_norm_norm]
    simp_rw [mul_smul, norm_smul, mul_comm _ ‖P.g₀‖, ← mul_assoc, norm_real]
    apply (isBigO_refl _ _).const_mul_left
  · refine IsBigO.of_bound ‖P.f₀‖ (eventually_nhdsWithin_iff.mpr ?_)
    filter_upwards [eventually_le_nhds zero_lt_one] with x hx' (hx : 0 < x)
    apply le_mul_of_one_le_right (norm_nonneg _)
    rw [norm_of_nonneg (rpow_pos_of_pos hx _).le, rpow_neg hx.le]
    exact (one_le_inv₀ (rpow_pos_of_pos hx _)).2 (rpow_le_one hx.le hx' P.hk.le)

private theorem functional_equation_aux (s : ℂ) :
    mellin (fun t : Ioi (0 : ℝ) ↦ (P.f t.val : UniformSpace.Completion E)) (P.k - s) =
      P.ε • mellin (fun t : Ioi (0 : ℝ) ↦ (P.g t.val : UniformSpace.Completion E)) s := by
  -- Substitute inversion on the actual positive integration domain.
  have step1 := mellin_comp_inv
    (fun t : Ioi (0 : ℝ) ↦ (P.g t.val : UniformSpace.Completion E)) (-s)
  simp only [neg_neg] at step1
  -- introduce a power of `t` to match the hypothesis `P.h_feq`
  have step2 := mellin_cpow_smul
    (fun t : Ioi (0 : ℝ) ↦
      (P.g (Checked.inv t.val t.property.ne'.isUnit) : UniformSpace.Completion E))
    (P.k - s) (-P.k)
  rw [← sub_eq_add_neg, sub_right_comm, sub_self, zero_sub, step1] at step2
  -- put in the constant `P.ε`
  have step3 := mellin_const_smul (fun t : Ioi (0 : ℝ) ↦
    (t.val : ℂ) ^ (-P.k : ℂ) •
      (P.g (Checked.inv t.val t.property.ne'.isUnit) : UniformSpace.Completion E)) (P.k - s) P.ε
  rw [step2] at step3
  rw [← step3]
  -- now the integrand matches `P.h_feq'` on `Ioi 0`, so we can apply `setIntegral_congr_fun`
  apply integral_congr_ae
  filter_upwards [] with t
  have ht : 0 < t.val := t.property
  simp_rw [← one_div₀, P.h_feq' t.val ht, UniformSpace.Completion.coe_smul, ← mul_smul]
  -- some simple `cpow` arithmetic to finish
  have ht0 : (t.val : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  have hpow : (t.val : ℂ) ^ (P.k : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (.inl ht0)
  have hε : IsUnit P.ε := P.hε.isUnit
  have hunit : IsUnit ((t.val : ℂ) ^ (P.k : ℂ)) := hpow.isUnit
  rw [cpow_neg (t.val : ℂ) (P.k : ℂ) (hxy := hunit), ofReal_cpow (le_of_lt ht)]
  match_scalars
  symm
  calc
    _ = (t.val : ℂ) ^ ((P.k : ℂ) - s - 1) * (P.ε * P.ε⁻¹) *
        (((t.val : ℂ) ^ (P.k : ℂ))⁻¹ * (t.val : ℂ) ^ (P.k : ℂ)) := by ac_rfl
    _ = _ := by simp only [mul_inv_cancel₀, inv_mul_cancel₀, mul_one]

end WeakFEPair

namespace IsStrongFEPair

variable {P : WeakFEPair E} (hP : IsStrongFEPair P)
include hP

/-- As `x → ∞`, `f x` decays faster than any power of `x`. -/
lemma hf_top (r : ℝ) : P.f =O[atTop] (· ^ r) := by
  simpa [hP.hf₀] using P.hf_top r

/-- As `x → 0`, `f x` decays faster than any power of `x`. -/
lemma hf_zero (r : ℝ) : P.f =O[𝓝[>] 0] (· ^ r) := by
  simpa using (hP.hg₀ ▸ P.hf_zero r :)

/-- The weighted kernel is integrable at every exponent. -/
theorem mellinConvergent (s : ℂ) :
    MellinConvergent (fun t : Ioi (0 : ℝ) ↦ P.f t.val) s :=
  let ⟨_, ht⟩ := exists_gt s.re
  let ⟨_, hu⟩ := exists_lt s.re
  mellinConvergent_of_isBigO_rpow P.hf_int (hP.hf_top _) ht (hP.hf_zero _) hu

/-- The Mellin transform of `P.f` is globally convergent. Private since it is superseded by
`IsStrongFEPair.differentiable_Λ` below. -/
private theorem differentiable_mellin [CompleteSpace E] :
    Differentiable ℂ (mellin (fun t : Ioi (0 : ℝ) ↦ P.f t.val)) := fun s ↦
  let ⟨_, ht⟩ := exists_gt s.re
  let ⟨_, hu⟩ := exists_lt s.re
  mellin_differentiableAt_of_isBigO_rpow P.hf_int (hP.hf_top _) ht (hP.hf_zero _) hu

end IsStrongFEPair

namespace WeakFEPair

variable (P : WeakFEPair E)

/-!
## Auxiliary results II: building a strong FE-pair from a weak FE-pair
-/

/-- Piecewise modified version of `f` with optimal asymptotics. We deliberately choose intervals
which don't quite join up, so the function is `0` at `x = 1`, in order to maintain symmetry;
there is no "good" choice of value at `1`. -/
def f_modif : ℝ → E :=
  (Ioi 1).indicator (fun x ↦ P.f x - P.f₀) +
  (Ioo 0 1).indicator (fun x ↦ P.f x - (P.ε * ↑(x ^ (-P.k))) • P.g₀)

/-- Piecewise modified version of `g` with optimal asymptotics. -/
def g_modif : ℝ → E :=
  (Ioi 1).indicator (fun x ↦ P.g x - P.g₀) +
  (Ioo 0 1).indicator (fun x ↦ P.g x - ((Checked.inv P.ε P.hε.isUnit) * ↑(x ^ (-P.k))) • P.f₀)

lemma hf_modif_int :
    LocallyIntegrableOn P.f_modif (Ioi 0) := by
  have : LocallyIntegrableOn (fun x : ℝ ↦ (P.ε * ↑(x ^ (-P.k))) • P.g₀) (Ioi 0) := by
    refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ioi
    refine continuousOn_of_forall_continuousAt (fun x (hx : 0 < x) ↦ ?_)
    have : x ≠ 0 ∨ 0 ≤ -P.k := Or.inl hx.ne'
    fun_prop
  refine LocallyIntegrableOn.add (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨s, hs, hs'⟩ := P.hf_int.sub (locallyIntegrableOn_const _) x hx
    exact ⟨s, hs, hs'.indicator measurableSet_Ioi⟩
  · obtain ⟨s, hs, hs'⟩ := P.hf_int.sub this x hx
    exact ⟨s, hs, hs'.indicator measurableSet_Ioo⟩

lemma hf_modif_FE (x : ℝ) (hx : 0 < x) :
    P.f_modif (1 / x) = (P.ε * ↑(x ^ P.k)) • P.g_modif x := by
  rcases lt_trichotomy 1 x with hx' | rfl | hx'
  · have : 1 / x < 1 := by rwa [one_div_lt hx one_pos, div_one₀]
    rw [f_modif, Pi.add_apply, indicator_of_notMem (notMem_Ioi.mpr this.le),
      zero_add, indicator_of_mem (mem_Ioo.mpr ⟨div_pos one_pos hx, this⟩), g_modif, Pi.add_apply,
      indicator_of_mem (mem_Ioi.mpr hx'), indicator_of_notMem
      (notMem_Ioo_of_ge hx'.le), add_zero, P.h_feq _ hx, smul_sub]
    have hp : IsUnit (x ^ P.k) := (rpow_pos_of_pos hx P.k).ne'.isUnit
    simp only [one_div₀, inv_rpow hx.le, rpow_neg hx.le P.k (hxy := hp), inv_inv₀]
  · simp [f_modif, g_modif]
  · have : 1 < 1 / x := by rwa [lt_one_div one_pos hx, div_one₀]
    rw [f_modif, Pi.add_apply, indicator_of_mem (mem_Ioi.mpr this),
      indicator_of_notMem (notMem_Ioo_of_ge this.le), g_modif, Pi.add_apply,
      indicator_of_notMem (notMem_Ioi.mpr hx'.le),
      indicator_of_mem (mem_Ioo.mpr ⟨hx, hx'⟩), P.h_feq _ hx]
    have hε := P.hε.isUnit
    have hp : IsUnit (x ^ P.k) := (rpow_pos_of_pos hx P.k).ne'.isUnit
    have hpc : IsUnit ((x ^ P.k : ℝ) : ℂ) := (ofReal_ne_zero.mpr hp.ne_zero).isUnit
    have hfactor : (P.ε * ↑(x ^ P.k)) * (P.ε⁻¹ * (↑(x ^ P.k) : ℂ)⁻¹) = 1 := by
      calc
        _ = (P.ε * P.ε⁻¹) * ((↑(x ^ P.k) : ℂ) * (↑(x ^ P.k) : ℂ)⁻¹) := by ac_rfl
        _ = 1 := by simp only [mul_inv_cancel₀, mul_one]
    simp only [add_zero, zero_add, smul_sub, smul_smul, rpow_neg hx.le P.k (hxy := hp),
      ofReal_inv, hfactor, one_smul]

lemma hf_modif_top (r : ℝ) :
    (fun x ↦ P.f_modif x - 0) =O[atTop] fun x ↦ x ^ r := by
  refine (P.hf_top r).congr' ?_ .rfl
  filter_upwards [eventually_gt_atTop 1] with x hx
  simp [f_modif, mem_Ioi.mpr hx, notMem_Ioo_of_ge hx.le]

/-- Given a weak FE-pair `(f, g)`, modify it into a strong FE-pair by subtracting suitable
correction terms from `f` and `g`.

(See `WeakFEPair.isStrongFEPair_toStrongFEPair` for the proof that this is actually a strong
FE-pair.) -/
def toStrongFEPair : WeakFEPair E where
  f := P.f_modif
  g := P.symm.f_modif
  k := P.k
  ε := P.ε
  f₀ := 0
  g₀ := 0
  hf_int := P.hf_modif_int
  hg_int := P.symm.hf_modif_int
  h_feq := P.hf_modif_FE
  hε := P.hε
  hk := P.hk
  hf_top := P.hf_modif_top
  hg_top := P.symm.hf_modif_top

lemma isStrongFEPair_toStrongFEPair : IsStrongFEPair P.toStrongFEPair where
  hf₀ := rfl
  hg₀ := rfl

/-- Alternative form for the difference between `f - f₀` and its modified term. -/
lemma f_modif_aux1 : EqOn (fun x ↦ P.f_modif x - P.f x + P.f₀)
    ((Ioo 0 1).indicator (fun x : ℝ ↦ P.f₀ - (P.ε * ↑(x ^ (-P.k))) • P.g₀)
    + ({1} : Set ℝ).indicator (fun _ ↦ P.f₀ - P.f 1)) (Ioi 0) := by
  intro x (hx : 0 < x)
  simp_rw [f_modif, Pi.add_apply]
  rcases lt_trichotomy x 1 with hx' | rfl | hx'
  · simp_rw [indicator_of_notMem (notMem_Ioi.mpr hx'.le), indicator_of_mem (mem_Ioo.mpr ⟨hx, hx'⟩),
      indicator_of_notMem (mem_singleton_iff.not.mpr hx'.ne)]
    abel
  · simp [add_comm, sub_eq_add_neg]
  · simp_rw [indicator_of_mem (mem_Ioi.mpr hx'), indicator_of_notMem (notMem_Ioo_of_ge hx'.le),
      indicator_of_notMem (mem_singleton_iff.not.mpr hx'.ne')]
    abel

/-- The pointwise domain of the modified transform. The weighted kernel is always norm
integrable. Its Bochner integral must also belong to the target at the requested exponent. -/
def HasMellinValue (s : ℂ) : Prop :=
  ∃ v, HasMellin (fun t : Ioi (0 : ℝ) ↦ P.f_modif t.val) s v

theorem hasMellinValue [CompleteSpace E] (s : ℂ) : P.HasMellinValue s :=
  ⟨_, P.isStrongFEPair_toStrongFEPair.mellinConvergent s |>.hasMellin⟩

/-- Use a pointwise witness if available, or the global convergence theorem in a complete
target. -/
syntax (name := fePairMellinValue) "fe_pair_mellin_value" : tactic

macro_rules
  | `(tactic| fe_pair_mellin_value) => `(tactic| first
    | assumption
    | exact WeakFEPair.hasMellinValue _ _
    | fail "the modified Mellin integral needs a target-valued witness at this exponent")

/-- The Mellin transform of the modified kernel at an exponent where it takes values in `E`.
For complete targets this gives an entire function. -/
def Λ₀ (s : ℂ) (h : P.HasMellinValue s := by fe_pair_mellin_value) : E :=
  h.choose

theorem hasMellin_Λ₀ (s : ℂ) (h : P.HasMellinValue s := by fe_pair_mellin_value) :
    HasMellin (fun t : Ioi (0 : ℝ) ↦ P.f_modif t.val) s (P.Λ₀ s h) :=
  h.choose_spec

theorem Λ₀_eq_mellin [CompleteSpace E] (s : ℂ) :
    P.Λ₀ s = mellin (fun t : Ioi (0 : ℝ) ↦ P.f_modif t.val) s :=
  (P.hasMellin_Λ₀ s).mellin_eq.symm

open Classical in
/-- At a regular exponent, the modified transform determines the continued value. A zero
residue removes the corresponding pole without forming a reciprocal there. -/
def Λ (s : {s : ℂ // (s ≠ 0 ∨ P.f₀ = 0) ∧ (s ≠ P.k ∨ P.ε • P.g₀ = 0)})
    (h : P.HasMellinValue s.val := by fe_pair_mellin_value) : E :=
  P.Λ₀ s.val h -
    (if hf : P.f₀ = 0 then 0 else
      Checked.inv s.val (s.property.1.resolve_right hf).isUnit • P.f₀) +
    (if hg : P.ε • P.g₀ = 0 then 0 else
      Checked.inv (s.val - P.k)
        (sub_ne_zero.mpr (s.property.2.resolve_right hg)).isUnit • (P.ε • P.g₀))

/-- Replace ambient representatives of the two kernels without changing their values
on the positive half-line. The functional equation, local integrability and growth estimates
all depend only on these restrictions. -/
def withFunctions {F G : ℝ → E} (hf : EqOn P.f F (Ioi 0)) (hg : EqOn P.g G (Ioi 0)) :
    WeakFEPair E where
  f := F
  g := G
  k := P.k
  ε := P.ε
  f₀ := P.f₀
  g₀ := P.g₀
  hf_int := P.hf_int.congr ((ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall fun _ hx ↦ hf hx))
  hg_int := P.hg_int.congr ((ae_restrict_iff' measurableSet_Ioi).mpr
    (Eventually.of_forall fun _ hx ↦ hg hx))
  hk := P.hk
  hε := P.hε
  h_feq x hx := by
    rw [← hg hx, ← hf (one_div_pos.mpr hx)]
    exact P.h_feq x hx
  hf_top r := (P.hf_top r).congr'
    ((eventually_gt_atTop 0).mono fun _ hx ↦ congrArg (· - P.f₀) (hf hx)) .rfl
  hg_top r := (P.hg_top r).congr'
    ((eventually_gt_atTop 0).mono fun _ hx ↦ congrArg (· - P.g₀) (hg hx)) .rfl

/-- Replacing the kernels off the positive ray preserves the modified integrand. -/
theorem withFunctions_f_modif {F G : ℝ → E} (hf : EqOn P.f F (Ioi 0)) (hg : EqOn P.g G (Ioi 0)) :
    (fun t : Ioi (0 : ℝ) ↦ (P.withFunctions hf hg).f_modif t.val) =
      (fun t : Ioi (0 : ℝ) ↦ P.f_modif t.val) := by
  funext t
  simp only [f_modif, Pi.add_apply, indicator, withFunctions, ← hf t.2]

theorem withFunctions_hasMellinValue {F G : ℝ → E} (hf : EqOn P.f F (Ioi 0))
    (hg : EqOn P.g G (Ioi 0)) (s : ℂ) :
    (P.withFunctions hf hg).HasMellinValue s ↔ P.HasMellinValue s := by
  rw [HasMellinValue, HasMellinValue, P.withFunctions_f_modif hf hg]

/-- The modified Mellin value is independent of both kernels' nonpositive values. -/
theorem withFunctions_Λ₀ {F G : ℝ → E} (hf : EqOn P.f F (Ioi 0)) (hg : EqOn P.g G (Ioi 0))
    (s : ℂ) (h : P.HasMellinValue s := by fe_pair_mellin_value) :
    (P.withFunctions hf hg).Λ₀ s ((P.withFunctions_hasMellinValue hf hg s).mpr h) =
      P.Λ₀ s h := by
  have h' := (P.withFunctions hf hg).hasMellin_Λ₀ s
    ((P.withFunctions_hasMellinValue hf hg s).mpr h)
  rw [P.withFunctions_f_modif hf hg] at h'
  exact h'.unique (P.hasMellin_Λ₀ s h)

/-- The same independence holds for the continued transform, including removable points. -/
theorem withFunctions_Λ {F G : ℝ → E} (hf : EqOn P.f F (Ioi 0)) (hg : EqOn P.g G (Ioi 0))
    (s : {s : ℂ // (s ≠ 0 ∨ P.f₀ = 0) ∧ (s ≠ P.k ∨ P.ε • P.g₀ = 0)})
    (h : P.HasMellinValue s.val := by fe_pair_mellin_value) :
    (P.withFunctions hf hg).Λ s ((P.withFunctions_hasMellinValue hf hg s.val).mpr h) =
      P.Λ s h := by
  unfold Λ
  rw [P.withFunctions_Λ₀ hf hg s.val h]
  rfl

open Classical in
lemma Λ₀_eq (s : {s : ℂ // (s ≠ 0 ∨ P.f₀ = 0) ∧
    (s ≠ P.k ∨ P.ε • P.g₀ = 0)}) (h : P.HasMellinValue s.val := by fe_pair_mellin_value) :
    P.Λ₀ s.val h = P.Λ s h +
      (if hf : P.f₀ = 0 then 0 else
        Checked.inv s.val (s.property.1.resolve_right hf).isUnit • P.f₀) -
      (if hg : P.ε • P.g₀ = 0 then 0 else
        Checked.inv (s.val - P.k)
          (sub_ne_zero.mpr (s.property.2.resolve_right hg)).isUnit • (P.ε • P.g₀)) := by
  unfold Λ
  abel

open Classical in
lemma symm_Λ₀_eq (s : {s : ℂ // (s ≠ 0 ∨ P.symm.f₀ = 0) ∧
    (s ≠ P.symm.k ∨ P.symm.ε • P.symm.g₀ = 0)})
    (h : P.symm.HasMellinValue s.val := by fe_pair_mellin_value) :
    P.symm.Λ₀ s.val h = P.symm.Λ s h +
      (if hf : P.g₀ = 0 then 0 else
        Checked.inv s.val (s.property.1.resolve_right hf).isUnit • P.g₀) -
      (if hg : (Checked.inv P.ε P.hε.isUnit) • P.f₀ = 0 then 0 else
        Checked.inv (s.val - P.k)
          (sub_ne_zero.mpr (s.property.2.resolve_right hg)).isUnit •
            ((Checked.inv P.ε P.hε.isUnit) • P.f₀)) :=
  P.symm.Λ₀_eq s h

/-- Away from both distinguished points, the continued transform has its usual principal-part
formula, irrespective of which of the residues vanish. -/
lemma Λ_eq_of_ne (s : {s : ℂ // (s ≠ 0 ∨ P.f₀ = 0) ∧ (s ≠ P.k ∨ P.ε • P.g₀ = 0)})
    (hs : s.val ≠ 0) (hsk : s.val ≠ P.k) (h : P.HasMellinValue s.val := by fe_pair_mellin_value) :
    P.Λ s h = P.Λ₀ s.val h - Checked.inv s.val hs.isUnit • P.f₀ +
      Checked.inv (s.val - P.k) (sub_ne_zero.mpr hsk).isUnit • (P.ε • P.g₀) := by
  by_cases hf : P.f₀ = 0 <;> by_cases hg : P.ε • P.g₀ = 0 <;> simp [Λ, hf, hg]

private lemma ae_pos_ne_one :
    ∀ᵐ t : Ioi (0 : ℝ) ∂(volume.comap Subtype.val), t.val ≠ 1 := by
  refine (ae_restrict_iff_subtype measurableSet_Ioi (p := fun x : ℝ ↦ x ≠ 1)).mp ?_
  exact ae_restrict_of_ae (compl_mem_ae_iff.mpr
    (Subsingleton.measure_zero (s := {(1 : ℝ)}) (by simp) _))

/-- The correction kernel is a sum of two scalar Mellin integrands times fixed vectors.
It has a target-valued integral even when the target is incomplete. -/
lemma f_modif_aux2 {s : ℂ} (hs : P.k < s.re) :
    HasMellin (fun x : Ioi (0 : ℝ) ↦ P.f_modif x.val - P.f x.val + P.f₀) s
      (Checked.inv s (ne_zero_of_re_pos (P.hk.trans hs)).isUnit • P.f₀ -
       Checked.inv (s - P.k) (ne_zero_of_re_pos (by simpa using hs)).isUnit •
         (P.ε • P.g₀)) := by
  have h1 := (hasMellin_one_Ioc (P.hk.trans hs)).smul_const P.f₀
  have h2 := (hasMellin_cpow_Ioc (-(P.k : ℂ)) (s := s) (by simpa using hs)).smul_const
    (P.ε • P.g₀)
  have h := h1.sub h2
  simp only [← sub_eq_add_neg, one_div₀] at h
  refine h.congr ?_
  filter_upwards [ae_pos_ne_one] with x hx
  rcases lt_or_gt_of_ne hx with hx | hx
  · have hpow : (x.val : ℂ) ^ (-(P.k : ℂ)) = ↑(x.val ^ (-P.k)) := by
      rw [ofReal_cpow x.property.le, ofReal_neg]
    simp only [f_modif, Pi.add_apply, indicator_of_mem (mem_Ioc.mpr ⟨x.property, hx.le⟩),
      indicator_of_mem (mem_Ioo.mpr ⟨x.property, hx⟩),
      indicator_of_notMem (notMem_Ioi.mpr hx.le), zero_add, one_smul, hpow, ← mul_smul,
      mul_comm _ P.ε]
    abel
  · simp only [f_modif, Pi.add_apply, indicator_of_notMem (notMem_Ioc_of_gt hx),
      indicator_of_notMem (notMem_Ioo_of_ge hx.le), indicator_of_mem (mem_Ioi.mpr hx), zero_smul]
    abel

/-!
## Main theorems on weak FE-pairs
-/

theorem differentiable_Λ₀ [CompleteSpace E] : Differentiable ℂ (fun s ↦ P.Λ₀ s) := by
  simpa only [P.Λ₀_eq_mellin] using! P.isStrongFEPair_toStrongFEPair.differentiable_mellin

theorem differentiableAt_Λ [CompleteSpace E]
    (s : {s : ℂ // (s ≠ 0 ∨ P.f₀ = 0) ∧ (s ≠ P.k ∨ P.ε • P.g₀ = 0)}) :
    DifferentiableAt ℂ (fun t ↦ P.Λ t) s Subtype.val := by
  classical
  let D := {s : ℂ // (s ≠ 0 ∨ P.f₀ = 0) ∧ (s ≠ P.k ∨ P.ε • P.g₀ = 0)}
  have hprincipal (a : ℂ) (c : E) (h : ∀ t : D, t.val ≠ a ∨ c = 0) :
      DifferentiableAt ℂ (fun t : D ↦ if hc : c = 0 then 0 else
        Checked.inv (t.val - a) (sub_ne_zero.mpr ((h t).resolve_right hc)).isUnit • c)
        s Subtype.val := by
    by_cases hc : c = 0
    · simp only [dite_eq_left hc]
      exact ⟨0, .of_isLittleOTVS <| (Asymptotics.IsLittleOTVS.zero _ _).congr_left
        fun _ ↦ by simp⟩
    · simp only [dite_eq_right hc]
      let u : D → ℂˣ := fun t ↦
        (sub_ne_zero.mpr ((h t).resolve_right hc)).isUnit.unit
      have hcoord : HasFDerivAt (fun t : D ↦ t.val - a)
          (ContinuousLinearMap.id ℂ ℂ) s Subtype.val := by
        refine .of_isLittleOTVS <| (Asymptotics.IsLittleOTVS.zero _ _).congr_left ?_
        intro p
        simp only [ContinuousLinearMap.id_apply, Pi.zero_apply]
        abel
      have hinv := (hasFDerivAt_inv' (𝕜 := ℂ) (u s)).comp s
        (f := u) (by simpa only [u, Function.comp_def, IsUnit.unit_spec] using hcoord)
        continuousAt_subtype_val Units.isOpenEmbedding_val.isEmbedding
      have hterm := ((ContinuousLinearMap.id ℂ ℂ).smulRight c).hasFDerivAt.comp s hinv
        continuousAt_subtype_val Topology.IsEmbedding.id
      simpa only [u, Checked.inv, Function.comp_def, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply] using hterm.differentiableAt
  obtain ⟨f', hf'⟩ := P.differentiable_Λ₀ s.val
  have h0 : DifferentiableAt ℂ (fun t : D ↦ P.Λ₀ t.val) s Subtype.val := by
    refine ⟨f', ?_⟩
    change HasFDerivAtFilter (fun t : D ↦ P.Λ₀ t.val) f' (𝓝 s ×ˢ pure s) (fun t ↦ t.val)
    simpa only [Function.comp_def, id_eq] using
      hf'.comp_tendsto Subtype.val
        (continuousAt_subtype_val.tendsto.prodMap (tendsto_pure_pure ..))
  have hfirst : DifferentiableAt ℂ (fun t : D ↦ if hf : P.f₀ = 0 then 0 else
      Checked.inv t.val (t.property.1.resolve_right hf).isUnit • P.f₀) s Subtype.val := by
    simpa only [sub_zero] using hprincipal 0 P.f₀ (fun t ↦ t.property.1)
  exact (h0.sub hfirst).add (hprincipal P.k (P.ε • P.g₀) (fun t ↦ t.property.2))

/-- On the convergent half-plane the two kernels have the same evaluation domain.
The scalar principal parts account for the entire difference. -/
theorem hasMellinValue_iff {s : ℂ} (hs : P.k < s.re) :
    P.HasMellinValue s ↔ ∃ v, HasMellin (fun t : Ioi (0 : ℝ) ↦ P.f t.val - P.f₀) s v := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨_, (hv.sub (P.f_modif_aux2 hs)).congr ?_⟩
    exact .of_forall fun t ↦ by dsimp only; abel
  · rintro ⟨v, hv⟩
    refine ⟨_, (hv.add (P.f_modif_aux2 hs)).congr ?_⟩
    exact .of_forall fun t ↦ by dsimp only; abel

/-- On the convergent half-plane the continued value is the Mellin transform of `f - f₀`.
For a strong pair, `IsStrongFEPair.hasMellin` applies at every admissible exponent. -/
theorem hasMellin {s : {s : ℂ // (s ≠ 0 ∨ P.f₀ = 0) ∧ (s ≠ P.k ∨ P.ε • P.g₀ = 0)}}
    (hs : P.k < s.val.re) (h : P.HasMellinValue s.val := by fe_pair_mellin_value) :
    HasMellin (fun t : Ioi (0 : ℝ) ↦ P.f t.val - P.f₀) s.val (P.Λ s h) := by
  have hs0 := ne_zero_of_re_pos (P.hk.trans hs)
  have hsk : s.val ≠ P.k := by intro he; simp [he] at hs
  rw [P.Λ_eq_of_ne s hs0 hsk h, sub_add_eq_add_sub, ← sub_sub_eq_add_sub]
  refine ((P.hasMellin_Λ₀ s.val h).sub (P.f_modif_aux2 hs)).congr ?_
  exact .of_forall fun t ↦ by dsimp only; abel

/-- Reflection transports existence of the modified Mellin integral. The identity is proved
first in the completion, then the given value supplies a preimage of the reflected value. -/
theorem hasMellin_reflection (s : ℂ) (h : P.symm.HasMellinValue s) :
    HasMellin (fun t : Ioi (0 : ℝ) ↦ P.f_modif t.val) (P.k - s) (P.ε • P.symm.Λ₀ s h) := by
  have hf : MellinConvergent (fun t : Ioi (0 : ℝ) ↦ P.f_modif t.val) (P.k - s) :=
    P.isStrongFEPair_toStrongFEPair.mellinConvergent _
  have hg := P.symm.hasMellin_Λ₀ s h
  apply hf.hasMellin_iff_completion.mpr
  rw [UniformSpace.Completion.coe_smul, ← hg.mellinConvergent.hasMellin_iff_completion.mp hg]
  exact P.toStrongFEPair.functional_equation_aux s

theorem symm_hasMellinValue {s : ℂ} (h : P.symm.HasMellinValue s) :
    P.HasMellinValue (P.k - s) :=
  ⟨_, P.hasMellin_reflection s h⟩

/-- Functional equation for the modified transform at each admissible exponent. -/
theorem functional_equation₀ (s : ℂ) (h : P.symm.HasMellinValue s := by fe_pair_mellin_value) :
    P.Λ₀ (P.k - s) (P.symm_hasMellinValue h) = P.ε • P.symm.Λ₀ s h :=
  (P.hasMellin_Λ₀ _ (P.symm_hasMellinValue h)).unique (P.hasMellin_reflection s h)

/-- Reflection sends the symmetric transform's regular domain to the original regular domain. -/
lemma symm_domain {s : ℂ}
    (hs : (s ≠ 0 ∨ P.g₀ = 0) ∧
      (s ≠ P.k ∨ (Checked.inv P.ε P.hε.isUnit) • P.f₀ = 0)) :
    (P.k - s ≠ 0 ∨ P.f₀ = 0) ∧ (P.k - s ≠ P.k ∨ P.ε • P.g₀ = 0) := by
  constructor
  · rcases hs.2 with hs | hf
    · exact Or.inl (sub_ne_zero.mpr hs.symm)
    · exact Or.inr ((smul_eq_zero.mp hf).resolve_left (inv_ne_zero (ha := P.hε.isUnit)))
  · rcases hs.1 with hs | hg
    · left
      intro he
      apply hs
      linear_combination -he
    · exact Or.inr (by rw [hg, smul_zero])

/-- Reflection carries the exact regular domain of the symmetric transform to that of the
original transform, and the completed transforms satisfy the functional equation there. -/
theorem functional_equation
    (s : {s : ℂ // (s ≠ 0 ∨ P.symm.f₀ = 0) ∧
      (s ≠ P.symm.k ∨ P.symm.ε • P.symm.g₀ = 0)})
    (h : P.symm.HasMellinValue s.val := by fe_pair_mellin_value) :
    P.Λ ⟨P.k - s.val, P.symm_domain s.property⟩ (P.symm_hasMellinValue h) =
      P.ε • P.symm.Λ s h := by
  have hε : IsUnit P.ε := P.hε.isUnit
  have hεinv : Checked.inv P.ε hε ≠ 0 := inv_ne_zero
  have hinv_s : (P.k : ℂ) - s.val = -(s.val - P.k) := by ring
  have hfactor (z : ℂ) : P.ε * (z * Checked.inv P.ε hε) = z := by
    rw [mul_left_comm, mul_inv_cancel₀, mul_one]
  simp only [Λ]
  rw [P.functional_equation₀ s.val h]
  by_cases hf : P.f₀ = 0 <;> by_cases hg : P.g₀ = 0
  all_goals
    simp [symm, hf, hg, P.hε, hεinv, smul_add, smul_sub]
  all_goals
    simp only [hinv_s, inv_neg₀, neg_smul, ← mul_smul, hfactor]
    module

/-- The residue of `Λ` at `s = k` is equal to `ε • g₀`. The limit is taken on the actual
regular domain, which contains a punctured neighbourhood of `k`. -/
theorem Λ_residue_k [CompleteSpace E] :
    Tendsto (fun s : {s : ℂ // (s ≠ 0 ∨ P.f₀ = 0) ∧ (s ≠ P.k ∨ P.ε • P.g₀ = 0)} ↦
      (s.val - P.k) • P.Λ s) (comap Subtype.val (𝓝[≠] (P.k : ℂ)))
      (𝓝 (P.ε • P.g₀)) := by
  classical
  let D := {s : ℂ // (s ≠ 0 ∨ P.f₀ = 0) ∧ (s ≠ P.k ∨ P.ε • P.g₀ = 0)}
  let L : Filter D := comap Subtype.val (𝓝[≠] (P.k : ℂ))
  have hbase : Tendsto (Subtype.val : D → ℂ) L (𝓝 (P.k : ℂ)) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have hentire : Tendsto (fun s : D ↦ (s.val - P.k) • P.Λ₀ s.val) L (𝓝 (0 : E)) := by
    simpa only [sub_self, zero_smul, Function.comp_apply] using
      (hbase.sub_const (P.k : ℂ)).smul (P.differentiable_Λ₀.continuous.tendsto _ |>.comp hbase)
  have hfirst : Tendsto (fun s : D ↦ (s.val - P.k) •
      (if hf : P.f₀ = 0 then 0 else
        Checked.inv s.val (s.property.1.resolve_right hf).isUnit • P.f₀)) L (𝓝 (0 : E)) := by
    by_cases hf : P.f₀ = 0
    · simpa only [dite_eq_left hf, smul_zero] using (tendsto_const_nhds (x := (0 : E)) :
        Tendsto (fun _ : D ↦ (0 : E)) L (𝓝 0))
    · simp only [dite_eq_right hf]
      have hu (s : D) : IsUnit s.val := (s.property.1.resolve_right hf).isUnit
      have hi := hbase.inv₀ (h0 := hu) (ha := (ofReal_ne_zero.mpr P.hk.ne').isUnit)
      simpa only [sub_self, zero_smul] using
        (hbase.sub_const (P.k : ℂ)).smul (hi.smul_const P.f₀)
  have hsecond : Tendsto (fun s : D ↦ (s.val - P.k) •
      (if hg : P.ε • P.g₀ = 0 then 0 else
        Checked.inv (s.val - P.k)
          (sub_ne_zero.mpr (s.property.2.resolve_right hg)).isUnit • (P.ε • P.g₀)))
      L (𝓝 (P.ε • P.g₀)) := by
    by_cases hg : P.ε • P.g₀ = 0
    · simpa [hg] using (tendsto_const_nhds (x := (0 : E)) :
        Tendsto (fun _ : D ↦ (0 : E)) L (𝓝 0))
    · simp only [dite_eq_right hg]
      convert (tendsto_const_nhds (x := P.ε • P.g₀) :
        Tendsto (fun _ : D ↦ P.ε • P.g₀) L (𝓝 _)) using 1
      funext s
      simp only [smul_smul, mul_inv_cancel_left₀]
  simpa only [Λ, smul_add, smul_sub, sub_zero, zero_add] using (hentire.sub hfirst).add hsecond

/-- The residue of `Λ` at `s = 0` is equal to `-f₀`, with the limit taken on its actual
regular domain. -/
theorem Λ_residue_zero [CompleteSpace E] :
    Tendsto (fun s : {s : ℂ // (s ≠ 0 ∨ P.f₀ = 0) ∧ (s ≠ P.k ∨ P.ε • P.g₀ = 0)} ↦
      s.val • P.Λ s) (comap Subtype.val (𝓝[≠] (0 : ℂ))) (𝓝 (-P.f₀)) := by
  classical
  let D := {s : ℂ // (s ≠ 0 ∨ P.f₀ = 0) ∧ (s ≠ P.k ∨ P.ε • P.g₀ = 0)}
  let L : Filter D := comap Subtype.val (𝓝[≠] (0 : ℂ))
  have hbase : Tendsto (Subtype.val : D → ℂ) L (𝓝 (0 : ℂ)) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have hentire : Tendsto (fun s : D ↦ s.val • P.Λ₀ s.val) L (𝓝 (0 : E)) := by
    simpa only [zero_smul, Function.comp_apply] using
      hbase.smul (P.differentiable_Λ₀.continuous.tendsto _ |>.comp hbase)
  have hfirst : Tendsto (fun s : D ↦ s.val •
      (if hf : P.f₀ = 0 then 0 else
        Checked.inv s.val (s.property.1.resolve_right hf).isUnit • P.f₀)) L (𝓝 P.f₀) := by
    by_cases hf : P.f₀ = 0
    · simpa [hf] using (tendsto_const_nhds (x := (0 : E)) :
        Tendsto (fun _ : D ↦ (0 : E)) L (𝓝 0))
    · simp only [dite_eq_right hf]
      convert (tendsto_const_nhds (x := P.f₀) :
        Tendsto (fun _ : D ↦ P.f₀) L (𝓝 _)) using 1
      funext s
      simp only [smul_smul, mul_inv_cancel₀, one_smul]
  have hsecond : Tendsto (fun s : D ↦ s.val •
      (if hg : P.ε • P.g₀ = 0 then 0 else
        Checked.inv (s.val - P.k)
          (sub_ne_zero.mpr (s.property.2.resolve_right hg)).isUnit • (P.ε • P.g₀)))
      L (𝓝 (0 : E)) := by
    by_cases hg : P.ε • P.g₀ = 0
    · simpa only [dite_eq_left hg, smul_zero] using (tendsto_const_nhds (x := (0 : E)) :
        Tendsto (fun _ : D ↦ (0 : E)) L (𝓝 0))
    · simp only [dite_eq_right hg]
      have hu (s : D) : IsUnit (s.val - P.k) :=
        (sub_ne_zero.mpr (s.property.2.resolve_right hg)).isUnit
      have hk : IsUnit ((0 : ℂ) - P.k) := by
        simpa only [zero_sub] using (ofReal_ne_zero.mpr P.hk.ne').isUnit.neg
      have hi := (hbase.sub_const (P.k : ℂ)).inv₀ (h0 := hu) (ha := hk)
      simpa only [zero_smul] using hbase.smul (hi.smul_const (P.ε • P.g₀))
  simpa only [Λ, smul_add, smul_sub, zero_sub, add_zero] using (hentire.sub hfirst).add hsecond

end WeakFEPair

namespace IsStrongFEPair
/-!
## Main theorems on strong FE-pairs
-/

open WeakFEPair

variable {P : WeakFEPair E} (hP : IsStrongFEPair P)
include hP

/-- The modified and original kernels of a strong pair agree off the singleton `1`. -/
lemma f_modif_ae_eq :
    (fun t : Ioi (0 : ℝ) ↦ P.f_modif t.val) =ᵐ[volume.comap Subtype.val]
      fun t ↦ P.f t.val := by
  filter_upwards [WeakFEPair.ae_pos_ne_one] with t ht
  simp only [f_modif, hP.hf₀, sub_zero, hP.hg₀, smul_zero, Pi.add_apply]
  rcases lt_or_gt_of_ne ht with ht | ht
  · rw [indicator_of_notMem (notMem_Ioi.mpr ht.le),
      indicator_of_mem (mem_Ioo.mpr ⟨t.property, ht⟩), zero_add]
  · rw [indicator_of_mem (mem_Ioi.mpr ht), indicator_of_notMem (notMem_Ioo_of_ge ht.le),
      add_zero]

/-- A strong pair has a continued value exactly where its positive-ray Mellin integral is
target-valued. -/
theorem hasMellinValue_iff (s : ℂ) :
    P.HasMellinValue s ↔ ∃ v, HasMellin (fun t : Ioi (0 : ℝ) ↦ P.f t.val) s v :=
  ⟨fun ⟨v, hv⟩ ↦ ⟨v, hv.congr hP.f_modif_ae_eq⟩,
    fun ⟨v, hv⟩ ↦ ⟨v, hv.congr hP.f_modif_ae_eq.symm⟩⟩

/-- Both residue corrections vanish, so the continued value at each admissible exponent
is the target-valued Mellin integral of the original kernel. -/
theorem hasMellin (s : ℂ) (h : P.HasMellinValue s := by fe_pair_mellin_value) :
    HasMellin (fun t : Ioi (0 : ℝ) ↦ P.f t.val) s
      (P.Λ ⟨s, Or.inr hP.hf₀, Or.inr (by rw [hP.hg₀, smul_zero])⟩ h) := by
  simp only [Λ, hP.hf₀, hP.hg₀, smul_zero, dite_true, sub_zero, add_zero]
  exact (P.hasMellin_Λ₀ s h).congr hP.f_modif_ae_eq

variable [CompleteSpace E]

/-- For a strong FE-pair in a complete target the continued function is its Mellin transform. -/
lemma Λ_eq (s : {s : ℂ // (s ≠ 0 ∨ P.f₀ = 0) ∧ (s ≠ P.k ∨ P.ε • P.g₀ = 0)}) :
    P.Λ s = mellin (fun t : Ioi (0 : ℝ) ↦ P.f t.val) s.val :=
  (hP.hasMellin s.val).mellin_eq.symm

lemma Λ₀_eq (s : ℂ) : P.Λ₀ s = mellin (fun t : Ioi (0 : ℝ) ↦ P.f t.val) s :=
  ((P.hasMellin_Λ₀ s).congr hP.f_modif_ae_eq).mellin_eq.symm

lemma symm_Λ₀_eq (s : ℂ) : P.symm.Λ₀ s = mellin (fun t : Ioi (0 : ℝ) ↦ P.g t.val) s :=
  hP.symm.Λ₀_eq s

lemma symm_Λ_eq
    (s : {s : ℂ // (s ≠ 0 ∨ P.symm.f₀ = 0) ∧
      (s ≠ P.symm.k ∨ P.symm.ε • P.symm.g₀ = 0)}) :
    P.symm.Λ s = mellin (fun t : Ioi (0 : ℝ) ↦ P.g t.val) s.val :=
  hP.symm.Λ_eq s

/-- If `P` is a strong FE pair, then `P.Λ` is entire. -/
theorem differentiable_Λ :
    Differentiable ℂ (fun s : ℂ ↦
      P.Λ ⟨s, Or.inr hP.hf₀, Or.inr (by rw [hP.hg₀, smul_zero])⟩) := by
  simpa only [hP.Λ_eq] using hP.differentiable_mellin

end IsStrongFEPair
