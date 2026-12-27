/-
Copyright (c) 2022 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Loeffler
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Derivative of the Gamma function

This file shows that the (complex) `Γ` function is complex-differentiable at all `s : ℂ` with
`s ∉ {-n : n ∈ ℕ}`, as well as the real counterpart.

## Main results

* `Complex.differentiableAt_Gamma`: `Γ` is complex-differentiable at all `s : ℂ` with
  `s ∉ {-n : n ∈ ℕ}`.
* `Real.differentiableAt_Gamma`: `Γ` is real-differentiable at all `s : ℝ` with
  `s ∉ {-n : n ∈ ℕ}`.

## Tags

Gamma
-/

public section


noncomputable section

open Filter Set Real Asymptotics MeasureTheory
open scoped Topology Nat

private theorem not_tendsto_of_scaled_limit {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {f : {z : 𝕜 | ∀ m : ℕ, z ≠ -m} → 𝕜} (n : ℕ) (v : 𝕜)
    {r : 𝕜} (hr : r ≠ 0)
    (hscaled : Tendsto (fun z ↦ (z.val + n) * f z) (comap Subtype.val (𝓝 (-(n : 𝕜)))) (𝓝 r)) :
    ¬ Tendsto f (comap Subtype.val (𝓝 (-(n : 𝕜)))) (𝓝 v) := by
  let D := {z : 𝕜 | ∀ m : ℕ, z ≠ -m}
  have hd : Dense D := by
    have hc := Set.Countable.dense_compl 𝕜 (Set.countable_range fun m : ℕ ↦ -(m : 𝕜))
    convert hc using 1
    ext z
    simp [D, eq_comm]
  have : NeBot (comap (Subtype.val : D → 𝕜) (𝓝 (-(n : 𝕜)))) :=
    mem_closure_iff_comap_neBot.mp (hd _)
  intro h
  have ht : Tendsto (Subtype.val : D → 𝕜)
      (comap Subtype.val (𝓝 (-(n : 𝕜)))) (𝓝 (-(n : 𝕜))) := tendsto_comap
  have heq := tendsto_nhds_unique hscaled ((ht.add_const (n : 𝕜)).mul h)
  rw [neg_add_cancel, zero_mul] at heq
  exact hr heq

namespace Complex

/-! Now check that the `Γ` function is differentiable, wherever this makes sense. -/


section GammaHasDeriv

/-- The derivative on the open regular domain is exactly the derivative of any ambient
function agreeing with Gamma there. -/
theorem hasDerivAt_GammaOn_iff {g : ℂ → ℂ} (hg : ∀ z hz, g z = Gamma z hz)
    {s d : ℂ} (hs : ∀ n : ℕ, s ≠ -n) :
    HasDerivAt GammaOn d ⟨s, hs⟩ Subtype.val ↔ HasDerivAt g d s := by
  have he : GammaOn = fun z : GammaDomain ↦ g z := funext fun z ↦ (hg z z.property).symm
  rw [he]
  constructor
  · intro h
    exact hasDerivAt_iff_hasFDerivAt.mpr (h.hasFDerivAt.of_restrict (coord := id)
      (x := (⟨s, hs⟩ : GammaDomain)) (isOpen_GammaDomain.mem_nhds hs))
  · intro h
    exact hasDerivAt_iff_hasFDerivAt.mpr <|
      h.hasFDerivAt.comp_tendsto Subtype.val
        ((continuous_subtype_val.tendsto (⟨s, hs⟩ : GammaDomain)).prodMap
          (tendsto_pure_pure Subtype.val _))

/-- On the convergent half-plane the Gamma integral is the Mellin transform of exponential
decay. -/
theorem hasMellin_exp_neg {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun x : Ioi (0 : ℝ) ↦ ↑(Real.exp (-x.val))) s (GammaIntegral s hs) := by
  rw [hasMellin_iff_hasBochnerIntegral (F := fun x : ℝ ↦ (Real.exp (-x) : ℂ))]
  simpa only [GammaIntegral, smul_eq_mul, mul_comm] using
    hasBochnerIntegral_integral (GammaIntegral_convergent hs).bochnerIntegralExists

/-- On the right half-plane, differentiation of Euler's integral introduces a logarithmic
factor. The resulting integral converges and gives the derivative of `Γ`. -/
private theorem hasBochnerIntegral_deriv_Gamma_extension {g : ℂ → ℂ}
    (hg : ∀ z hz, g z = Gamma z hz) {s : ℂ} (hs : 0 < s.re) :
    ∃ v, HasBochnerIntegral (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (Real.log t * Real.exp (-t)))
      v (volume.restrict (Ioi 0)) ∧ HasDerivAt g v s := by
  have hM : ∀ᶠ z in 𝓝 s,
      HasMellin (fun t : Ioi (0 : ℝ) ↦ ↑(Real.exp (-t.val))) z (g z) := by
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds hs)] with z hz
    rw [hg z (Gamma_regular_of_re_pos hz), Gamma_eq_integral hz]
    exact hasMellin_exp_neg hz
  suffices h : ∃ v, HasMellin (fun t : Ioi (0 : ℝ) ↦
      Real.log t.val • (↑(Real.exp (-t.val)) : ℂ)) s v ∧ HasDerivAt g v s by
    obtain ⟨v, hv, hd⟩ := h
    refine ⟨v, ?_, hd⟩
    rw [hasMellin_iff_hasBochnerIntegral (F := fun t : ℝ ↦
      Real.log t • (↑(Real.exp (-t)) : ℂ))] at hv
    simpa only [smul_eq_mul, real_smul, ofReal_mul] using hv
  refine mellin_hasDerivAt_of_isBigO_rpow (E := ℂ) (a := s.re + 1) (b := 0)
    (f := fun t : ℝ ↦ ↑(Real.exp (-t))) ?_ ?_ (lt_add_one _) ?_ hs hM
  · refine (Continuous.continuousOn ?_).locallyIntegrableOn measurableSet_Ioi
    exact continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)
  · rw [← isBigO_norm_left]
    simp_rw [norm_real, isBigO_norm_left]
    simpa only [neg_one_mul] using (isLittleO_exp_neg_mul_rpow_atTop zero_lt_one _).isBigO
  · simp_rw [neg_zero, rpow_zero]
    refine isBigO_const_of_tendsto (?_ : Tendsto _ _ (𝓝 (1 : ℂ))) one_ne_zero
    rw [(by simp : (1 : ℂ) = Real.exp (-0))]
    exact (continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousWithinAt

/-- On the right half-plane the derivative of Gamma is given by Euler's integral with a
logarithmic factor. -/
theorem hasBochnerIntegral_deriv_Gamma {s : ℂ} (hs : 0 < s.re) :
    ∃ v, HasBochnerIntegral (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (Real.log t * Real.exp (-t)))
      v (volume.restrict (Ioi 0)) ∧
        HasDerivAt GammaOn v ⟨s, Gamma_regular_of_re_pos hs⟩ Subtype.val := by
  obtain ⟨g, hg⟩ := exists_Gamma_extension
  obtain ⟨v, hv, hd⟩ := hasBochnerIntegral_deriv_Gamma_extension hg hs
  exact ⟨v, hv, (hasDerivAt_GammaOn_iff hg _).mpr hd⟩

/-- The derivative of `Γ` on the right half-plane as a checked integral. -/
theorem hasDerivAt_Gamma_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt GammaOn (integral (volume.restrict (Ioi 0))
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * (Real.log t * Real.exp (-t)))
      (hasBochnerIntegral_deriv_Gamma hs).choose_spec.1.bochnerIntegralExists)
      ⟨s, Gamma_regular_of_re_pos hs⟩ Subtype.val := by
  rw [(hasBochnerIntegral_deriv_Gamma hs).choose_spec.1.integral_eq]
  exact (hasBochnerIntegral_deriv_Gamma hs).choose_spec.2

/-- Differentiation of Euler's integral on its open half-plane of convergence. -/
theorem hasDerivAt_GammaIntegral (s : {z : ℂ // 0 < z.re}) :
    HasDerivAt (fun z : {z : ℂ // 0 < z.re} ↦ GammaIntegral z z.2)
      (integral (volume.restrict (Ioi 0))
        (fun t : ℝ ↦ (t : ℂ) ^ ((s : ℂ) - 1) * (Real.log t * Real.exp (-t)))
        (hasBochnerIntegral_deriv_Gamma s.2).choose_spec.1.bochnerIntegralExists)
      s Subtype.val := by
  obtain ⟨g, hg⟩ := exists_Gamma_extension
  have hd := (hasDerivAt_GammaOn_iff hg _).mp (hasDerivAt_Gamma_of_re_pos s.2)
  have he : (fun z : {z : ℂ // 0 < z.re} ↦ GammaIntegral z z.2) =
      fun z : {z : ℂ // 0 < z.re} ↦ g z := by
    funext z
    rw [hg z (Gamma_regular_of_re_pos z.2), Gamma_eq_integral z.2]
  rw [he]
  exact hasDerivAt_iff_hasFDerivAt.mpr <|
    hd.hasFDerivAt.comp_tendsto Subtype.val
      ((continuous_subtype_val.tendsto s).prodMap (tendsto_pure_pure Subtype.val s))

/-- The derivative argument is local on the regular domain, independently of any choices
for a representative away from that domain. -/
theorem differentiableAt_Gamma_extension {g : ℂ → ℂ} (hg : ∀ z hz, g z = Gamma z hz)
    {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) : DifferentiableAt ℂ g s := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-s.re)
  induction n generalizing s with
  | zero =>
    have hp : 0 < s.re := by simpa using hn
    exact ((hasDerivAt_GammaOn_iff hg _).mp (hasDerivAt_Gamma_of_re_pos hp)).differentiableAt
  | succ n ih =>
    have hsne : s ≠ 0 := by simpa using hs 0
    have hstep := ih (Gamma_regular_add_one hs) (by
      rw [Nat.cast_succ] at hn
      rw [add_re, one_re]
      linarith)
    have hcomp := hstep.comp s (show DifferentiableAt ℂ (fun z ↦ z + 1) s by fun_prop)
    have hquot := hcomp.div differentiableAt_id hsne.isUnit
    let x : {z : ℂ | IsUnit z} := ⟨s, hsne.isUnit⟩
    have heq : (fun z : {z : ℂ | IsUnit z} ↦ g z) =ᶠ[𝓝 x]
        (fun z ↦ g ((z : ℂ) + 1) /ₚ z.property.unit) := by
      filter_upwards [(continuous_subtype_val.tendsto x).eventually
        (isOpen_GammaDomain.mem_nhds hs)] with z hz
      change g z = g ((z : ℂ) + 1) / (z : ℂ)
      rw [hg z hz, hg _ (Gamma_regular_add_one hz), Gamma_add_one _ hz, mul_div_cancel_left₀]
    refine DifferentiableAt.of_restrict (f := g) (s := {z : ℂ | IsUnit z})
      (x := x) (coord := id) ?_ (Units.isOpen.mem_nhds hsne.isUnit)
    obtain ⟨d, hd⟩ := hquot
    refine ⟨d, HasFDerivAt.of_isLittleOTVS ?_⟩
    apply hd.isLittleOTVS.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [heq] with z hz
    change g z = g (z.val + 1) /ₚ z.property.unit at hz
    rw [hz, heq.eq_of_nhds]
    rfl

theorem deriv_Gamma_extension {g : ℂ → ℂ} (hg : ∀ z hz, g z = Gamma z hz)
    {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) :
    deriv g s = deriv GammaOn ⟨s, hs⟩ Subtype.val :=
  (((hasDerivAt_GammaOn_iff hg hs).mpr (differentiableAt_Gamma_extension hg hs).hasDerivAt).deriv
    isOpen_GammaDomain.isOpenEmbedding_subtypeVal).symm

@[fun_prop]
theorem differentiableAt_Gamma (s : ℂ) (hs : ∀ m : ℕ, s ≠ -m) :
    DifferentiableAt ℂ GammaOn ⟨s, hs⟩ Subtype.val := by
  obtain ⟨g, hg⟩ := exists_Gamma_extension
  exact ((hasDerivAt_GammaOn_iff hg hs).mpr
    (differentiableAt_Gamma_extension hg hs).hasDerivAt).differentiableAt

theorem differentiableAt_Gamma_one :
    DifferentiableAt ℂ GammaOn ⟨1, Gamma_regular_of_re_pos (by simp)⟩ Subtype.val :=
  differentiableAt_Gamma _ _

theorem continuousAt_Gamma (s : ℂ) (hs : ∀ m : ℕ, s ≠ -m) :
    ContinuousAt GammaOn ⟨s, hs⟩ :=
  (differentiableAt_Gamma s hs).continuousAt continuousAt_subtype_val

theorem continuousAt_Gamma_one :
    ContinuousAt GammaOn ⟨1, Gamma_regular_of_re_pos (by simp)⟩ :=
  continuousAt_Gamma _ _

theorem deriv_Gamma_add_one (s : ℂ) (hs : ∀ m : ℕ, s ≠ -m) :
    deriv GammaOn ⟨s + 1, Gamma_regular_add_one hs⟩ Subtype.val =
      Gamma s hs + s * deriv GammaOn ⟨s, hs⟩ Subtype.val := by
  obtain ⟨g, hg⟩ := exists_Gamma_extension
  rw [← deriv_Gamma_extension hg, ← deriv_Gamma_extension hg, ← hg s hs,
    ← deriv_comp_add_const]
  have h : (fun z : ℂ ↦ g (z + 1)) =ᶠ[𝓝 s] fun z ↦ z * g z := by
    filter_upwards [isOpen_GammaDomain.mem_nhds hs] with z hz
    rw [hg z hz, hg _ (Gamma_regular_add_one hz), Gamma_add_one _ hz]
  rw [h.deriv_eq]
  simpa using ((hasDerivAt_id s).fun_mul
    (differentiableAt_Gamma_extension hg hs).hasDerivAt).deriv

/-- At zero, the regular germ has residue one. -/
theorem tendsto_self_mul_Gamma_nhds_zero :
    Tendsto (fun s : GammaDomain ↦ s.val * GammaOn s)
      (comap Subtype.val (𝓝 (0 : ℂ))) (𝓝 1) := by
  let shift : GammaDomain → GammaDomain := fun s ↦ ⟨s.val + 1, Gamma_regular_add_one s.2⟩
  have ht : Tendsto shift (comap Subtype.val (𝓝 (0 : ℂ)))
      (𝓝 ⟨1, Gamma_regular_of_re_pos (by simp)⟩) := by
    apply tendsto_subtype_rng.mpr
    have h : Tendsto (Subtype.val : GammaDomain → ℂ) (comap Subtype.val (𝓝 0)) (𝓝 0) :=
      tendsto_comap
    simpa only [zero_add] using h.add_const (1 : ℂ)
  have h := continuousAt_Gamma_one.tendsto.comp ht
  rw [show GammaOn ⟨1, Gamma_regular_of_re_pos (by simp)⟩ = 1 from Gamma_one] at h
  exact h.congr fun s ↦ Gamma_add_one s.1 s.2

/-- The residue of Gamma at each nonpositive integer, computed on its actual scalar domain.
The recurrence transports the limit at zero without assigning a value at any pole. -/
theorem tendsto_add_nat_mul_Gamma_nhds_neg_nat (n : ℕ) :
    Tendsto (fun s : GammaDomain ↦ (s.val + n) * GammaOn s)
      (comap Subtype.val (𝓝 (-(n : ℂ)))) (𝓝 ((-1 : ℂ) ^ n / (n ! : ℂ))) := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero, neg_zero, add_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one₀] using tendsto_self_mul_Gamma_nhds_zero
  | succ n ih =>
    let shift : GammaDomain → GammaDomain := fun s ↦ ⟨s.val + 1, Gamma_regular_add_one s.2⟩
    have ht : Tendsto (Subtype.val : GammaDomain → ℂ)
        (comap Subtype.val (𝓝 (-(↑(n + 1) : ℂ)))) (𝓝 (-(↑(n + 1) : ℂ))) :=
      tendsto_comap
    have hshift : Tendsto shift (comap Subtype.val (𝓝 (-(↑(n + 1) : ℂ))))
        (comap Subtype.val (𝓝 (-(n : ℂ)))) := by
      apply tendsto_comap_iff.mpr
      simpa only [show -(↑(n + 1) : ℂ) + 1 = -n by push_cast; ring] using! ht.add_const 1
    have hne : -(↑(n + 1) : ℂ) ≠ 0 :=
      neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    have hreg (s : GammaDomain) : IsUnit s.val :=
      (show s.val ≠ 0 by simpa using s.2 0).isUnit
    have h := (ih.comp hshift).div₀ ht (h₀ := hreg) (hb := hne.isUnit)
    have heq : ((-1 : ℂ) ^ n / (n ! : ℂ)) / (-(↑(n + 1) : ℂ)) =
        (-1 : ℂ) ^ (n + 1) / ((n + 1)! : ℂ) := by
      rw [div_eq_div_iff, div_mul_eq_mul_div₀, div_eq_iff, Nat.factorial_succ,
        Nat.cast_mul, pow_succ]
      ring
    rw [heq] at h
    refine h.congr fun s ↦ ?_
    change Checked.div ((s.val + 1 + n) * Gamma (s.val + 1) (Gamma_regular_add_one s.2))
      s.val (hreg s) = _
    rw [Gamma_add_one _ s.2, div_eq_iff, Nat.cast_succ]
    unfold GammaOn
    ring

/-- No finite value gives a continuous extension at a pole. -/
theorem not_tendsto_Gamma_nhds_neg_nat (n : ℕ) (v : ℂ) :
    ¬ Tendsto GammaOn (comap Subtype.val (𝓝 (-(n : ℂ)))) (𝓝 v) := by
  apply not_tendsto_of_scaled_limit n v _ (tendsto_add_nat_mul_Gamma_nhds_neg_nat n)
  exact div_ne_zero (pow_ne_zero n (by norm_num : (-1 : ℂ) ≠ 0))

end GammaHasDeriv

end Complex

namespace Real

/-- The derivative on the open regular domain is exactly the derivative of any ambient
function agreeing with Gamma there. -/
theorem hasDerivAt_GammaOn_iff {g : ℝ → ℝ} (hg : ∀ z hz, g z = Gamma z hz)
    {s d : ℝ} (hs : ∀ n : ℕ, s ≠ -n) :
    HasDerivAt GammaOn d ⟨s, hs⟩ Subtype.val ↔ HasDerivAt g d s := by
  have he : GammaOn = fun z : GammaDomain ↦ g z := funext fun z ↦ (hg z z.property).symm
  rw [he]
  constructor
  · intro h
    exact hasDerivAt_iff_hasFDerivAt.mpr (h.hasFDerivAt.of_restrict (coord := id)
      (x := (⟨s, hs⟩ : GammaDomain)) (isOpen_GammaDomain.mem_nhds hs))
  · intro h
    exact hasDerivAt_iff_hasFDerivAt.mpr <|
      h.hasFDerivAt.comp_tendsto Subtype.val
        ((continuous_subtype_val.tendsto (⟨s, hs⟩ : GammaDomain)).prodMap
          (tendsto_pure_pure Subtype.val _))

theorem differentiableAt_Gamma_extension {g : ℝ → ℝ} (hg : ∀ z hz, g z = Gamma z hz)
    {s : ℝ} (hs : ∀ n : ℕ, s ≠ -n) : DifferentiableAt ℝ g s := by
  obtain ⟨G, hG⟩ := Complex.exists_Gamma_extension
  have hc := (Complex.differentiableAt_Gamma_extension hG
    (Complex.Gamma_regular_ofReal hs)).hasDerivAt.real_of_complex
  apply hc.differentiableAt.congr_of_eventuallyEq
  filter_upwards [isOpen_GammaDomain.mem_nhds hs] with z hz
  exact (hg z hz).trans (congrArg Complex.re (hG z (Complex.Gamma_regular_ofReal hz))).symm

theorem deriv_Gamma_extension {g : ℝ → ℝ} (hg : ∀ z hz, g z = Gamma z hz)
    {s : ℝ} (hs : ∀ n : ℕ, s ≠ -n) :
    deriv g s = deriv GammaOn ⟨s, hs⟩ Subtype.val :=
  (((hasDerivAt_GammaOn_iff hg hs).mpr (differentiableAt_Gamma_extension hg hs).hasDerivAt).deriv
    isOpen_GammaDomain.isOpenEmbedding_subtypeVal).symm

@[fun_prop]
theorem differentiableAt_Gamma {s : ℝ} (hs : ∀ m : ℕ, s ≠ -m) :
    DifferentiableAt ℝ GammaOn ⟨s, hs⟩ Subtype.val := by
  obtain ⟨g, hg⟩ := exists_Gamma_extension
  exact ((hasDerivAt_GammaOn_iff hg hs).mpr
    (differentiableAt_Gamma_extension hg hs).hasDerivAt).differentiableAt

theorem differentiableOn_Gamma_Ioi {g : ℝ → ℝ}
    (hg : ∀ z (hz : 0 < z), g z = Gamma z (Gamma_regular_of_pos hz)) :
    DifferentiableOn ℝ g (Ioi 0) := by
  obtain ⟨G, hG⟩ := exists_Gamma_extension
  refine fun z hz ↦ DifferentiableAt.differentiableWithinAt ?_
  apply (differentiableAt_Gamma_extension hG
    (Gamma_regular_of_pos (mem_Ioi.mp hz))).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds hz] with y hy
  exact (hg y hy).trans (hG y (Gamma_regular_of_pos hy)).symm

/-- The principal coefficient at a nonpositive integer is the same over the reals. -/
theorem tendsto_add_nat_mul_Gamma_nhds_neg_nat (n : ℕ) :
    Tendsto (fun s : GammaDomain ↦ (s.val + n) * GammaOn s)
      (comap Subtype.val (𝓝 (-(n : ℝ)))) (𝓝 ((-1 : ℝ) ^ n / (n ! : ℝ))) := by
  let e : GammaDomain → Complex.GammaDomain := fun s ↦ ⟨s.val, Complex.Gamma_regular_ofReal s.2⟩
  have he : Tendsto e (comap Subtype.val (𝓝 (-(n : ℝ))))
      (comap Subtype.val (𝓝 (-(n : ℂ)))) := by
    apply tendsto_comap_iff.mpr
    have h : Tendsto (Subtype.val : GammaDomain → ℝ)
        (comap Subtype.val (𝓝 (-(n : ℝ)))) (𝓝 (-(n : ℝ))) := tendsto_comap
    simpa only [Complex.ofReal_neg, Complex.ofReal_natCast] using! tendsto_ofReal_iff.mpr h
  apply tendsto_ofReal_iff.mp
  have hcast : (↑((-1 : ℝ) ^ n / (n ! : ℝ)) : ℂ) = (-1 : ℂ) ^ n / (n ! : ℂ) := by
    rw [Complex.ofReal_div, div_eq_div_iff, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one, Complex.ofReal_natCast]
  rw [hcast]
  refine ((Complex.tendsto_add_nat_mul_Gamma_nhds_neg_nat n).comp he).congr fun s ↦ ?_
  change ((s.val : ℂ) + n) * Complex.Gamma s.val (Complex.Gamma_regular_ofReal s.2) =
    ↑((s.val + n) * GammaOn s)
  rw [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast, Complex.Gamma_ofReal _ s.2]

/-- No finite value gives a continuous extension at a pole. -/
theorem not_tendsto_Gamma_nhds_neg_nat (n : ℕ) (v : ℝ) :
    ¬ Tendsto GammaOn (comap Subtype.val (𝓝 (-(n : ℝ)))) (𝓝 v) := by
  apply not_tendsto_of_scaled_limit n v _ (tendsto_add_nat_mul_Gamma_nhds_neg_nat n)
  exact div_ne_zero (pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0))

end Real
