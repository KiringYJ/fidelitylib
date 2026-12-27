/-
Copyright (c) 2025 Miyahara Kō. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miyahara Kō
-/
module

public import Mathlib.Analysis.Meromorphic.GermOrder
public import Mathlib.Analysis.Meromorphic.Section
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# The meromorphic Gamma section

The analytic germ on the regular domain determines the same meromorphic germ as the
inverse of the entire reciprocal Gamma function. At every nonpositive integer the latter
has a simple zero, so the section has order `-1`. Its residue is the scaled limit of
regular values, as in [DLMF §5.2(i)](https://dlmf.nist.gov/5.2.i).
-/

@[expose] public noncomputable section

open Set TopologicalSpace MeromorphicSection
open scoped Topology

namespace Complex

/-- The entire reciprocal Gamma function as a regular meromorphic section. -/
abbrev reciprocalGammaSection : MeromorphicSection (⊤ : Opens ℂ) :=
  ofAnalyticOn reciprocalGamma analyticOnNhd_reciprocalGamma

/-- The reciprocal Gamma function is nonzero as a germ everywhere. -/
theorem reciprocalGammaSection_nonvanishing : reciprocalGammaSection.Nonvanishing :=
  nonvanishing_of_preconnected analyticOnNhd_reciprocalGamma isPreconnected_univ
    (mem_univ (1 : ℂ)) (by simp [reciprocalGamma_one])

/-- The meromorphic Gamma section on the complex plane, defined by inversion of the
entire reciprocal Gamma section. At its poles this section still has a meromorphic germ. -/
def meromorphicGamma : MeromorphicSection (⊤ : Opens ℂ) :=
  ((unit reciprocalGammaSection reciprocalGammaSection_nonvanishing)⁻¹ :
    (MeromorphicSection ⊤)ˣ).val

private theorem reciprocalGamma_germ_mul_gamma (z : ℂ) :
    germ ⟨z, mem_univ z⟩ reciprocalGammaSection * germ ⟨z, mem_univ z⟩ meromorphicGamma = 1 := by
  let u := unit reciprocalGammaSection reciprocalGammaSection_nonvanishing
  exact (congrArg (germ ⟨z, mem_univ z⟩) u.val_inv).trans (map_one _)

/-- An ambient representative is analytic at every regular argument. -/
theorem analyticAt_Gamma_extension {g : ℂ → ℂ} (hg : ∀ s hs, g s = Gamma s hs)
    {z : ℂ} (hz : ∀ n : ℕ, z ≠ -n) : AnalyticAt ℂ g z := by
  have hd : DifferentiableOn ℂ g GammaDomain := fun _ hw ↦
    (differentiableAt_Gamma_extension hg hw).differentiableWithinAt
  exact hd.analyticOnNhd isOpen_GammaDomain z hz

/-- Regular Gamma is analytic in the ambient complex coordinate. -/
theorem analyticAt_Gamma {z : ℂ} (hz : ∀ n : ℕ, z ≠ -n) :
    AnalyticAt ℂ GammaOn ⟨z, hz⟩ Subtype.val := by
  obtain ⟨g, hg⟩ := exists_Gamma_extension
  have he : GammaOn = g ∘ Subtype.val := funext fun s ↦ (hg s s.property).symm
  rw [he]
  exact (analyticAt_Gamma_extension hg hz).comp_domain (g := Subtype.val)
    (x := (⟨z, hz⟩ : GammaDomain))

/-- Every representative agreeing with Gamma on the regular set has the same analytic germ. -/
theorem existsUnique_GammaGerm {z : ℂ} (hz : ∀ n : ℕ, z ≠ -n) :
    ∃! a : AnalyticGerm z, ∀ (g : ℂ → ℂ) (hg : ∀ s hs, g s = Gamma s hs),
      a = AnalyticGerm.ofFun g (analyticAt_Gamma_extension hg hz) := by
  obtain ⟨g, hg⟩ := exists_Gamma_extension
  refine ⟨AnalyticGerm.ofFun g (analyticAt_Gamma_extension hg hz), ?_, fun a ha ↦ ha g hg⟩
  intro f hf
  apply AnalyticGerm.ofFun_eq_iff.mpr
  filter_upwards [isOpen_GammaDomain.mem_nhds hz] with w hw
  exact (hg w hw).trans (hf w hw).symm

/-- The unique analytic germ shared by all representatives of regular Gamma. -/
def GammaGerm {z : ℂ} (hz : ∀ n : ℕ, z ≠ -n) : AnalyticGerm z :=
  (existsUnique_GammaGerm hz).exists.choose

theorem GammaGerm_eq_of_extension {g : ℂ → ℂ} (hg : ∀ s hs, g s = Gamma s hs)
    {z : ℂ} (hz : ∀ n : ℕ, z ≠ -n) :
    GammaGerm hz = AnalyticGerm.ofFun g (analyticAt_Gamma_extension hg hz) :=
  (existsUnique_GammaGerm hz).exists.choose_spec g hg

@[simp] theorem eval_GammaGerm {z : ℂ} (hz : ∀ n : ℕ, z ≠ -n) :
    AnalyticGerm.eval (GammaGerm hz) = Gamma z hz := by
  obtain ⟨g, hg⟩ := exists_Gamma_extension
  rw [GammaGerm_eq_of_extension hg hz, AnalyticGerm.eval_ofFun, hg z hz]

/-- Computing the germ directly on the open domain gives the same result. -/
theorem GammaGerm_eq_ofDomain {z : ℂ} (hz : ∀ n : ℕ, z ≠ -n) :
    GammaGerm hz =
      AnalyticGerm.ofDomain GammaDomain isOpen_GammaDomain GammaOn ⟨z, hz⟩
        (analyticAt_Gamma hz) := by
  obtain ⟨g, hg⟩ := exists_Gamma_extension
  rw [GammaGerm_eq_of_extension hg hz, eq_comm, AnalyticGerm.ofDomain_eq_ofFun_iff]
  exact .of_forall fun w ↦ (hg w w.property).symm

theorem germ_meromorphicGamma_of_regular {z : ℂ} (hz : ∀ n : ℕ, z ≠ -n) :
    germ ⟨z, mem_univ z⟩ meromorphicGamma =
      MeromorphicGerm.ofAnalytic (GammaGerm hz) := by
  obtain ⟨g, hg⟩ := exists_Gamma_extension
  apply mul_left_cancel₀ (reciprocalGammaSection_nonvanishing ⟨z, mem_univ z⟩)
  rw [reciprocalGamma_germ_mul_gamma, germ_ofAnalyticOn, GammaGerm_eq_of_extension hg,
    ← map_mul, ← map_one (MeromorphicGerm.ofAnalytic (z := z))]
  apply congrArg MeromorphicGerm.ofAnalytic
  rw [← AnalyticGerm.ofFun_mul, ← AnalyticGerm.ofFun_one, AnalyticGerm.ofFun_eq_iff]
  filter_upwards [isOpen_GammaDomain.mem_nhds hz] with w hw
  exact (show reciprocalGamma w * g w = 1 by rw [hg w hw, reciprocalGamma_mul_Gamma hw]).symm

/-- Gamma admits a complex value precisely away from the nonpositive integers. -/
theorem mem_regularLocus_meromorphicGamma_iff (z : ℂ) :
    (⟨z, mem_univ z⟩ : (⊤ : Opens ℂ)) ∈ regularLocus meromorphicGamma ↔ ∀ n : ℕ, z ≠ -n := by
  constructor
  · intro hr n hn
    exact MeromorphicGerm.not_regular_of_mul_eq_one
      (f := AnalyticGerm.ofFun reciprocalGamma (analyticOnNhd_reciprocalGamma z (mem_univ z)))
      ((reciprocalGamma_eq_zero_iff z).mpr ⟨n, hn⟩) (reciprocalGamma_germ_mul_gamma z) hr
  · intro hz
    exact ⟨_, (germ_meromorphicGamma_of_regular hz).symm⟩

@[simp] theorem eval_meromorphicGamma {z : ℂ} (hz : ∀ n : ℕ, z ≠ -n) :
    eval meromorphicGamma ⟨⟨z, mem_univ z⟩, (mem_regularLocus_meromorphicGamma_iff z).mpr hz⟩ =
      Gamma z hz := by
  refine Eq.trans ?_ ((MeromorphicGerm.eval_ofAnalytic (GammaGerm hz)).trans (eval_GammaGerm hz))
  exact congrArg MeromorphicGerm.eval (Subtype.ext (germ_meromorphicGamma_of_regular hz))

/-- Each zero of reciprocal Gamma is simple. -/
theorem analyticOrderAt_reciprocalGamma_neg_nat (n : ℕ) :
    analyticOrderAt reciprocalGamma (-(n : ℂ))
      (analyticOnNhd_reciprocalGamma _ (mem_univ _)) = 1 :=
  AnalyticAt.analyticOrderAt_eq_one_of_zero_deriv_ne_zero _
    (reciprocalGamma_neg_nat n) (deriv_reciprocalGamma_neg_nat_ne_zero n)

/-- Gamma has a simple pole at each nonpositive integer. -/
theorem order_meromorphicGamma_neg_nat (n : ℕ) :
    (germ (⟨-n, mem_univ _⟩ : (⊤ : Opens ℂ)) meromorphicGamma).order = ↑(-1 : ℤ) := by
  let z : ℂ := -n
  let R := AnalyticGerm.ofFun reciprocalGamma (analyticOnNhd_reciprocalGamma z (mem_univ z))
  have hR : R ≠ 0 := MeromorphicGerm.ofAnalytic_ne_zero.mp
    (reciprocalGammaSection_nonvanishing ⟨z, mem_univ _⟩)
  have h : germ (⟨z, mem_univ _⟩ : (⊤ : Opens ℂ)) meromorphicGamma =
      Checked.div (MeromorphicGerm.ofAnalytic 1) (MeromorphicGerm.ofAnalytic R)
        (MeromorphicGerm.ofAnalytic_ne_zero.mpr hR).isUnit := by
    apply eq_div_iff.mpr
    rw [map_one, mul_comm]
    exact reciprocalGamma_germ_mul_gamma z
  have h₁ : (1 : AnalyticGerm z).order = 0 :=
    (AnalyticGerm.order_eq_zero_iff _).mpr (by simp)
  have ho : R.order = 1 := by
    unfold R
    rw [AnalyticGerm.order_ofFun]
    exact analyticOrderAt_reciprocalGamma_neg_nat n
  rw [h, MeromorphicGerm.order_div _ _ hR]
  simp only [h₁, ho, ENat.map_zero, Nat.cast_zero, ENat.map_one, Nat.cast_one]
  exact WithTop.checked_sub_coe (0 : ℤ) 1 _

open Filter Nat in
/-- A single local analytic function cancels the pole of Gamma and divides the coordinate
by reciprocal Gamma. Its value at the center is the residue. -/
theorem exists_analyticAt_mul_Gamma_neg_nat (n : ℕ) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H (-n) ∧ H (-n) = (-1 : ℂ) ^ n / (n ! : ℂ) ∧
      (∀ᶠ z in 𝓝 (-(n : ℂ)), reciprocalGamma z * H z = z + n) ∧
      ∀ᶠ z in 𝓝 (-(n : ℂ)), ∀ hz, H z = (z + n) * Gamma z hz := by
  have hR := analyticOnNhd_reciprocalGamma (-(n : ℂ)) (mem_univ _)
  have horder : analyticOrderAt reciprocalGamma (-(n : ℂ)) hR = ↑(1 : ℕ) :=
    analyticOrderAt_reciprocalGamma_neg_nat n
  obtain ⟨g, hg, hg₀, he⟩ := hR.analyticOrderAt_eq_natCast.mp horder
  obtain ⟨H, hH, hprod⟩ := hg.exists_mul_eq_one hg₀.isUnit
  have h : (fun z ↦ reciprocalGamma z * H z) =ᶠ[𝓝 (-(n : ℂ))] fun z ↦ z + n := by
    filter_upwards [he, hprod] with z hz hp
    change reciprocalGamma z = (z - -(n : ℂ)) ^ 1 * g z at hz
    simp only [hz, sub_neg_eq_add, pow_one, mul_assoc, hp, mul_one]
  refine ⟨H, hH, ?_, h, ?_⟩
  · have hd := ((hasDerivAt_reciprocalGamma_neg_nat n).fun_mul
      hH.differentiableAt.hasDerivAt).congr_of_eventuallyEq h.symm
    have hv := hd.unique ((hasDerivAt_id (-(n : ℂ))).add_const (n : ℂ))
    rw [reciprocalGamma_neg_nat, zero_mul, add_zero] at hv
    have hfac : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    apply (eq_div_iff (hb := hfac.isUnit)).mpr
    apply mul_left_cancel₀ (pow_ne_zero n (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0)))
    rw [mul_comm (H _), ← mul_assoc, hv, ← mul_pow, neg_mul_neg, one_mul, one_pow]
  · filter_upwards [h] with z hz hreg
    rw [← hz, mul_right_comm, reciprocalGamma_mul_Gamma hreg, one_mul]

open Filter Nat in
/-- Residues of the Gamma section from the regular locus, including the pole at zero. -/
theorem meromorphicGamma_residue_neg_nat (n : ℕ) :
    Tendsto (fun s : GammaDomain ↦ (s.val + n) * meromorphicGamma.eval
      ⟨⟨s.val, mem_univ _⟩, (mem_regularLocus_meromorphicGamma_iff s.val).mpr s.property⟩)
      (comap Subtype.val (𝓝 (-(n : ℂ)))) (𝓝 ((-1 : ℂ) ^ n / (n ! : ℂ))) := by
  refine (tendsto_add_nat_mul_Gamma_nhds_neg_nat n).congr fun s ↦ ?_
  exact congrArg ((s.val + n) * ·) (eval_meromorphicGamma s.property).symm

end Complex
