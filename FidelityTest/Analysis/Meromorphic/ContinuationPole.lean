/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.Analysis.Meromorphic.AnalyticContinuation

/-! The reciprocal has a simple pole, whereas the fraction `z / z` extends through zero. -/

open TopologicalSpace MeromorphicSection AnalyticGerm
open scoped Topology

noncomputable section

private abbrev plane : Opens ℂ := ⊤
private abbrev origin : plane := ⟨0, by simp⟩
private def punctured : Opens ℂ := ⟨{z | z ≠ 0}, isClosed_singleton.isOpen_compl⟩

private theorem analyticZ (z : plane) :
    AnalyticAt ℂ (Subtype.val : plane → ℂ) z Subtype.val :=
  analyticAt_id.comp_domain (g := Subtype.val) (x := z)

private theorem analyticOne (z : plane) : AnalyticAt ℂ (1 : plane → ℂ) z Subtype.val :=
  analyticAt_const.comp_domain (g := Subtype.val) (x := z)

private theorem z_ne (z : plane) :
    ofDomain plane plane.isOpen Subtype.val z (analyticZ z) ≠ 0 := by
  rw [(ofDomain_eq_ofFun_iff plane plane.isOpen Subtype.val z (analyticZ z) id
    analyticAt_id).mpr Filter.EventuallyEq.rfl]
  exact ofFun_ne_zero_of_preconnected (U := Set.univ) (fun _ _ ↦ analyticAt_id)
    isPreconnected_univ z.property (w := 1) trivial one_ne_zero

private def pole := ofAnalyticFraction (U := plane) 1 Subtype.val analyticOne analyticZ z_ne

private def reciprocal (z : punctured) : ℂ := Checked.inv z.val (show z.val ≠ 0 from z.2).isUnit

private theorem analyticReciprocal (z : punctured) :
    AnalyticAt ℂ reciprocal z Subtype.val :=
  (analyticAt_inv (𝕜 := ℂ) (show z.val ≠ 0 from z.2).isUnit.unit).comp_domain
    (g := fun w : punctured ↦ (show w.val ≠ 0 from w.2).isUnit.unit) (x := z)

-- The same reciprocal as in the holomorphic nonexistence test extends meromorphically.
private theorem reciprocal_continues :
    IsMeromorphicContinuation (show punctured ≤ plane from le_top)
    (ofAnalyticDomain reciprocal analyticReciprocal) pole := by
  apply Subtype.ext
  funext z
  change germ (⟨z.val, by simp⟩ : plane) pole =
    germ z (ofAnalyticDomain reciprocal analyticReciprocal)
  rw [pole, germ_ofAnalyticFraction, germ_ofAnalyticDomain, div_eq_iff, ← map_mul]
  apply congrArg MeromorphicGerm.ofAnalytic
  simp only [ofDomain, ← ofFun_mul, ofFun_eq_iff]
  filter_upwards [punctured.isOpen.mem_nhds z.property] with w hw
  have hg (f : plane → ℂ) : Function.extend Subtype.val f 0 w = f ⟨w, by simp⟩ :=
    Subtype.val_injective.extend_apply _ _ ⟨w, by simp⟩
  have hr : Function.extend Subtype.val reciprocal 0 w = reciprocal ⟨w, hw⟩ :=
    Subtype.val_injective.extend_apply _ _ ⟨w, hw⟩
  rw [Pi.mul_apply]
  calc
    _ = (1 : plane → ℂ) ⟨w, by simp⟩ := hg 1
    _ = reciprocal ⟨w, hw⟩ * (⟨w, by simp⟩ : plane).val := (inv_mul_cancel₀).symm
    _ = _ := (congrArg₂ (· * ·) hr (hg Subtype.val)).symm

private theorem order_pole : (germ origin pole).order = ↑(-1 : ℤ) := by
  have hg := germ_ofAnalyticFraction (U := plane) 1 Subtype.val analyticOne analyticZ z_ne origin
  refine (congrArg MeromorphicGerm.order hg).trans ?_
  refine (MeromorphicGerm.order_div _ _ (z_ne origin)).trans ?_
  have hn : (ofDomain plane plane.isOpen 1 origin (analyticOne origin)).order = 0 := by
    apply (order_eq_zero_iff _).mpr
    rw [eval_ofDomain]
    exact one_ne_zero
  have hd : ofDomain plane plane.isOpen Subtype.val origin (analyticZ origin) = coordinate 0 := by
    apply (ofDomain_eq_ofFun_iff _ _ _ _ _ _ _).mpr
    exact Filter.Eventually.of_forall fun w ↦ (sub_zero w.val).symm
  have hc := order_coordinate_pow (z := 0) 1
  rw [pow_one] at hc
  simp only [hn, hd, hc]
  exact WithTop.checked_sub_coe (0 : ℤ) 1 _

private theorem origin_not_regular : origin ∉ pole.regularLocus := by
  intro h
  have he := (MeromorphicGerm.mem_regularSubring_iff_order_nonneg (germ origin pole)).mp h
  rw [order_pole] at he
  exact (show ¬ (0 : ℤ) ≤ -1 by decide) (WithTop.coe_le_coe.mp he)

-- The analytic extension recovered from the section has exactly the punctured domain.
example : pole.regularDomain = punctured ∧
    IsAnalyticContinuation reciprocal_continues.le_regularDomain reciprocal
      pole.evalOnRegularDomain := by
  refine ⟨le_antisymm ?_ reciprocal_continues.le_regularDomain,
    reciprocal_continues.isAnalyticContinuation⟩
  intro z hz
  change z ≠ 0
  rintro rfl
  exact origin_not_regular ((pole.mem_regularDomain_iff origin).mp hz)

example : ¬ ∃! f : plane → ℂ, ∃ hf, ofAnalyticDomain f hf = pole := by
  rw [pole.existsUnique_ofAnalyticDomain_iff]
  exact fun h ↦ origin_not_regular (h.symm ▸ Set.mem_univ origin)

/--
error: Application type mismatch: The argument
  origin
has type
  ↥plane
but is expected to have type
  ↑pole.regularLocus
in the application
  pole.eval origin
-/
#guard_msgs in
example : ℂ := pole.eval origin

-- The source itself can contain a pole, and restriction preserves its order.
example : ∃ (V : Opens ℂ) (i : V ≤ plane) (x : V) (s : MeromorphicSection V),
    V ≠ plane ∧ IsMeromorphicContinuation i s pole ∧ (germ x s).order = ↑(-1 : ℤ) := by
  let V : Opens ℂ := ⟨{z | z ≠ 1}, isClosed_singleton.isOpen_compl⟩
  let i : V ≤ plane := le_top
  let x : V := ⟨0, zero_ne_one⟩
  have h : IsMeromorphicContinuation i (restrict i pole) pole := rfl
  refine ⟨V, i, x, restrict i pole, ?_, h, (h.order_eq x).trans order_pole⟩
  intro he
  have h1 : (1 : ℂ) ∈ V := he.symm ▸ (show (1 : ℂ) ∈ plane by simp)
  exact h1 rfl

private def cancelled := ofAnalyticFraction (U := plane) Subtype.val Subtype.val
  analyticZ analyticZ z_ne

private theorem selfFraction (f : plane → ℂ) (hf : ∀ z, AnalyticAt ℂ f z Subtype.val)
    (hn : ∀ z, ofDomain plane plane.isOpen f z (hf z) ≠ 0) :
    ofAnalyticFraction (U := plane) f f hf hf hn = 1 :=
  (unit (ofAnalyticDomain f hf) (fun x ↦ MeromorphicGerm.ofAnalytic_ne_zero.mpr (hn x))).val_inv

private theorem cancelled_eq_one : cancelled = 1 := selfFraction _ analyticZ z_ne

example : ∃! f : plane → ℂ, ∃ hf, ofAnalyticDomain f hf = cancelled := by
  rw [cancelled.existsUnique_ofAnalyticDomain_iff, cancelled_eq_one]
  exact Set.eq_univ_of_forall fun x ↦ (MeromorphicGerm.regularSubring x).one_mem

private theorem one_ne (z : plane) :
    ofDomain plane plane.isOpen 1 z (analyticOne z) ≠ 0 := by
  intro h
  have he := congrArg AnalyticGerm.eval h
  rw [eval_ofDomain, map_zero] at he
  exact one_ne_zero he

example : cancelled = ofAnalyticFraction (U := plane) 1 1 analyticOne analyticOne one_ne :=
  cancelled_eq_one.trans (selfFraction _ analyticOne one_ne).symm

example : IsMeromorphicContinuation (show punctured ≤ plane from le_top) 1 cancelled := by
  rw [cancelled_eq_one]
  rfl

example : ∃ h : origin ∈ cancelled.regularLocus, cancelled.eval ⟨origin, h⟩ = 1 := by
  rw [cancelled_eq_one]
  have h : origin ∈ (1 : MeromorphicSection plane).regularLocus :=
    (MeromorphicGerm.regularSubring _).one_mem
  refine ⟨h, ?_⟩
  exact map_one (MeromorphicGerm.eval (z := (0 : ℂ)))
