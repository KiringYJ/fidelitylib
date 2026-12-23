/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.NumberTheory.LSeries.HurwitzZeta.Meromorphic
public import Mathlib.NumberTheory.LSeries.RiemannZeta.Meromorphic
import Mathlib.NumberTheory.LSeries.ZMod
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# The half shift of the Hurwitz zeta function

Splitting the positive-integer series into the two residue classes modulo two gives
`ζ(s, 1/2) = (2 ^ s - 1) ζ(s)`. The identity also holds for the germs at the pole.
-/

@[expose] public noncomputable section

open Complex TopologicalSpace MeromorphicSection Set

namespace HurwitzZeta

private theorem hurwitzZeta_half_of_one_lt_re {s : ℂ} (hs : 1 < s.re) (h : s ≠ 1) :
    hurwitzZeta (↑(1 / 2 : ℝ)) s h = ((2 : ℂ) ^ s - 1) * riemannZeta s h := by
  have he := (ZMod.LFunction_eq_hurwitzZeta_sum (fun _ : ZMod 2 ↦ (1 : ℂ)) h).symm.trans
    ((ZMod.LFunction_eq_LSeries (fun _ : ZMod 2 ↦ (1 : ℂ)) hs).trans
      (LSeriesHasSum_one hs).LSeries_eq)
  have hc : ZMod.toAddCircle (1 : ZMod 2) = ↑(1 / 2 : ℝ) := by
    rw [ZMod.toAddCircle_apply, ZMod.val_one]
    norm_num
  have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [hu, Finset.sum_pair zero_ne_one, map_zero, hc, one_mul, one_mul,
    hurwitzZeta_zero _ (hs := h), Nat.cast_ofNat] at he
  have hn : IsUnit ((2 : ℂ) ^ s) :=
    (cpow_ne_zero_iff.mpr (Or.inl (by norm_num))).isUnit
  rw [cpow_neg _ _ (hxy := hn)] at he
  have hm := congrArg ((2 : ℂ) ^ s * ·) he
  rw [← mul_assoc, mul_inv_cancel₀, one_mul] at hm
  rw [sub_mul, one_mul, eq_sub_iff_add_eq, add_comm]
  exact hm

/-- The factor relating the half shift to the zero shift is entire. -/
theorem analyticAt_two_cpow_sub_one (s : ℂ) :
    AnalyticAt ℂ (fun z : ℂ ↦ (2 : ℂ) ^ z - 1) s :=
  ((differentiable_const_cpow_of_neZero 2).sub_const 1).analyticAt s

/-- The half-shift formula on the regular domain of the two zeta functions. -/
theorem hurwitzZeta_half (s : ℂ) (hs : s ≠ 1) :
    hurwitzZeta (↑(1 / 2 : ℝ)) s hs = ((2 : ℂ) ^ s - 1) * riemannZeta s hs := by
  have ha : AnalyticOnNhd ℂ (fun z : {s : ℂ // s ≠ 1} ↦ (2 : ℂ) ^ z.val - 1)
      univ Subtype.val := fun z _ ↦ (analyticAt_two_cpow_sub_one z.val).comp_domain
    (g := Subtype.val) (x := z)
  have he := (analyticOnNhd_hurwitzZeta (↑(1 / 2 : ℝ))).eq_of_preconnected_subtype
    (ha.mul analyticOn_riemannZeta Topology.IsEmbedding.subtypeVal) riemannZetaSeriesDomain_le
    riemannZetaSeriesDomain.isOpen riemannZetaDomain.isOpen
    isPreconnected_riemannZetaDomain
    riemannZetaSeriesDomain_nonempty (fun z ↦ hurwitzZeta_half_of_one_lt_re
      (s := z.val) z.property (riemannZetaSeriesDomain_le z.property))
  exact congrFun he ⟨s, hs⟩

/-- The half-shift formula as an equality of sections, including the germs at one. -/
theorem meromorphicHurwitzZeta_half :
    meromorphicHurwitzZeta (↑(1 / 2 : ℝ)) =
      ofAnalyticOn (fun z : ℂ ↦ (2 : ℂ) ^ z - 1) (fun z _ ↦ analyticAt_two_cpow_sub_one z) *
        meromorphicRiemannZeta := by
  apply eq_of_restrict_of_preconnected (le_top : riemannZetaSeriesDomain ≤ ⊤)
    isPreconnected_univ riemannZetaSeriesDomain_nonempty
  apply Subtype.ext
  funext z
  let y : riemannZetaDomain := inclusion riemannZetaSeriesDomain_le z
  change germ y (restrict (le_top : riemannZetaDomain ≤ ⊤) (meromorphicHurwitzZeta _)) =
    germ y (restrict (le_top : riemannZetaDomain ≤ ⊤)
      (ofAnalyticOn (fun w : ℂ ↦ (2 : ℂ) ^ w - 1) (fun w _ ↦ analyticAt_two_cpow_sub_one w) *
        meromorphicRiemannZeta))
  rw [restrict_meromorphicHurwitzZeta, map_mul, restrict_meromorphicRiemannZeta, map_mul]
  let F : riemannZetaDomain → ℂ := hurwitzZetaOn (↑(1 / 2 : ℝ))
  let G : riemannZetaDomain → ℂ := riemannZetaOn
  have hF : AnalyticAt ℂ F y Subtype.val := analyticOnNhd_hurwitzZeta _ y trivial
  have hG : AnalyticAt ℂ G y Subtype.val := analyticOn_riemannZeta y trivial
  change MeromorphicGerm.ofAnalytic
      (AnalyticGerm.ofDomain riemannZetaDomain riemannZetaDomain.isOpen F y hF) =
    MeromorphicGerm.ofAnalytic (AnalyticGerm.ofFun _ (analyticAt_two_cpow_sub_one y)) *
      MeromorphicGerm.ofAnalytic
        (AnalyticGerm.ofDomain riemannZetaDomain riemannZetaDomain.isOpen G y hG)
  rw [← map_mul]
  apply congrArg MeromorphicGerm.ofAnalytic
  simp only [AnalyticGerm.ofDomain, ← AnalyticGerm.ofFun_mul, AnalyticGerm.ofFun_eq_iff]
  filter_upwards [riemannZetaSeriesDomain.isOpen.mem_nhds z.property] with w hw
  let x : riemannZetaDomain := ⟨w, riemannZetaSeriesDomain_le hw⟩
  have he (f : riemannZetaDomain → ℂ) :
      Function.extend Subtype.val f 0 w = f x :=
    Subtype.val_injective.extend_apply _ _ x
  exact (he F).trans ((hurwitzZeta_half_of_one_lt_re (s := w) hw x.property).trans
    (congrArg (((2 : ℂ) ^ w - 1) * ·) (he G)).symm)

end HurwitzZeta
