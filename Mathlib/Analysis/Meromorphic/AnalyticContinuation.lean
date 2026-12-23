/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.Analysis.Complex.AnalyticContinuation
public import Mathlib.Analysis.Meromorphic.Continuation
public import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# Analytic and meromorphic continuation

The embedding `MeromorphicSection.ofAnalyticDomain` commutes with restriction. Consequently
`isAnalyticContinuation_iff_isMeromorphicContinuation` identifies the two extension relations
for holomorphic functions. A meromorphic section comes from such a function on the entire
domain exactly when it is regular everywhere.

For a meromorphic continuation of an analytic source, use
`IsMeromorphicContinuation.isAnalyticContinuation` to recover the holomorphic extension
on its regular domain, including removable points and excluding poles.
-/

@[expose] public section

open TopologicalSpace Set Filter Topology

noncomputable section

variable {U D : Opens ℂ} {f : U → ℂ} {F : D → ℂ}

namespace MeromorphicSection

open AnalyticGerm MeromorphicGerm

/-- An analytic function on an open set is determined by its section of germs. -/
theorem ofAnalyticDomain_injective {g : U → ℂ} {hf : ∀ x : U, AnalyticAt ℂ f x Subtype.val}
    {hg : ∀ x : U, AnalyticAt ℂ g x Subtype.val}
    (h : ofAnalyticDomain f hf = ofAnalyticDomain g hg) : f = g := by
  funext x
  have e := congrArg (germ x) h
  rw [germ_ofAnalyticDomain, germ_ofAnalyticDomain] at e
  exact ((ofDomain_eq_iff U U.isOpen f g x (hf x) (hg x)).mp
    (ofAnalytic_injective e)).eq_of_nhds

/-- Restricting the section of an analytic function gives the section of its restriction. -/
theorem restrict_ofAnalyticDomain (i : U ≤ D) (F : D → ℂ)
    (hF : ∀ x : D, AnalyticAt ℂ F x Subtype.val) :
    restrict i (ofAnalyticDomain F hF) =
      ofAnalyticDomain (U := U) (F ∘ inclusion i)
        (fun z ↦ (hF (inclusion i z)).comp_domain (g := inclusion i) (x := z)) := by
  apply Subtype.ext
  funext z
  change ofAnalytic (ofDomain D D.isOpen F (inclusion i z) (hF _)) =
    ofAnalytic (ofDomain U U.isOpen (F ∘ inclusion i) z
      ((hF (inclusion i z)).comp_domain (g := inclusion i) (x := z)))
  apply congrArg ofAnalytic
  simp only [ofDomain, ofFun_eq_iff]
  filter_upwards [U.isOpen.mem_nhds z.property] with y hy
  exact (Subtype.val_injective.extend_apply F 0 (inclusion i ⟨y, hy⟩)).trans
    (Subtype.val_injective.extend_apply (F ∘ inclusion i) 0 ⟨y, hy⟩).symm

/-- The germ of an analytic function is regular at each point of its domain. -/
theorem mem_regularLocus_ofAnalyticDomain (f : U → ℂ)
    (hf : ∀ x : U, AnalyticAt ℂ f x Subtype.val) (x : U) :
    x ∈ (ofAnalyticDomain f hf).regularLocus :=
  ⟨ofDomain U U.isOpen f x (hf x), rfl⟩

/-- Evaluating an embedded analytic function recovers its original value. -/
@[simp] theorem eval_ofAnalyticDomain (f : U → ℂ) (hf : ∀ x : U, AnalyticAt ℂ f x Subtype.val)
    (x : U) :
    (ofAnalyticDomain f hf).eval ⟨x, mem_regularLocus_ofAnalyticDomain f hf x⟩ = f x := by
  change MeromorphicGerm.eval (analyticEquivRegular x (ofDomain U U.isOpen f x (hf x))) = f x
  rw [eval_ofAnalytic, eval_ofDomain]

variable (S : MeromorphicSection D)

/-- The open set of complex points where the section admits a scalar value. -/
def regularDomain : Opens ℂ where
  carrier := Subtype.val '' S.regularLocus
  is_open' := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    have hn := (S.meromorphicOn_eval x x.property).1
    filter_upwards [eventually_nhdsWithin_iff.mp hn] with y hy
    by_cases he : y = x.val
    · exact he.symm ▸ (show x.val ∈ Subtype.val '' S.regularLocus from ⟨x, hx, rfl⟩)
    obtain ⟨z, hz⟩ := hy he
    exact ⟨z.val, z.property, hz⟩

/-- The regular domain lies in the original open set. -/
theorem regularDomain_le : S.regularDomain ≤ D := by
  rintro _ ⟨x, _, rfl⟩
  exact x.property

/-- The regular domain is the image of the regular locus in the complex plane. -/
theorem mem_regularDomain_iff (x : D) : (x : ℂ) ∈ S.regularDomain ↔ x ∈ S.regularLocus :=
  Subtype.val_injective.mem_set_image

/-- Evaluation on the regular domain in ambient coordinates. -/
def evalOnRegularDomain (x : S.regularDomain) : ℂ :=
  S.eval ⟨⟨x.val, S.regularDomain_le x.property⟩, (S.mem_regularDomain_iff _).mp x.property⟩

/-- Evaluation on an open subset consisting of regular points is analytic. -/
theorem analyticAt_eval (i : U ≤ D)
    (hr : ∀ x : U, (⟨x.val, i x.property⟩ : D) ∈ S.regularLocus) (x : U) :
    AnalyticAt ℂ (fun y : U ↦ S.eval ⟨⟨y.val, i y.property⟩, hr y⟩) x Subtype.val := by
  let e : U → S.regularLocus := fun y ↦ ⟨⟨y.val, i y.property⟩, hr y⟩
  have ha : AnalyticAt ℂ S.eval (e x) (fun y : S.regularLocus ↦ (y.val : ℂ)) :=
    MeromorphicNFAt.analyticAt_of_mem (S.meromorphicNFOn_eval (i x.property))
  exact ha.comp_domain (g := e) (x := x)

/-- Scalar evaluation is holomorphic on the full regular domain. -/
theorem analyticOnNhd_evalOnRegularDomain :
    AnalyticOnNhd ℂ S.evalOnRegularDomain univ Subtype.val :=
  fun x _ ↦ S.analyticAt_eval S.regularDomain_le
    (fun y ↦ (S.mem_regularDomain_iff _).mp y.property) x

/-- On any regular open subset, the analytic section formed from evaluation is the restriction
of the original section. The fraction identity works even at common zeros in a local chart. -/
theorem restrict_eq_ofAnalyticDomain_eval (i : U ≤ D)
    (hr : ∀ x : U, (⟨x.val, i x.property⟩ : D) ∈ S.regularLocus) :
    restrict i S = ofAnalyticDomain _ (S.analyticAt_eval i hr) := by
  let a := fun y : U ↦ S.eval ⟨⟨y.val, i y.property⟩, hr y⟩
  apply Subtype.ext
  funext x
  let z : D := ⟨x.val, i x.property⟩
  obtain ⟨V, hV, hx, _, p, q, hp, hq, hqn, he⟩ := S.property z
  change germ z S = ofAnalytic (ofDomain U U.isOpen a x (S.analyticAt_eval i hr x))
  apply mul_right_cancel₀ (ofAnalytic_ne_zero.mpr (hqn z hx))
  refine (he z hx).symm.trans ?_
  rw [← map_mul]
  apply congrArg ofAnalytic
  simp only [ofDomain, ← ofFun_mul, ofFun_eq_iff]
  filter_upwards [U.isOpen.mem_nhds x.property, hV.mem_nhds hx] with y hy hyV
  have ha : Function.extend Subtype.val a 0 y = a ⟨y, hy⟩ :=
    Subtype.val_injective.extend_apply _ _ ⟨y, hy⟩
  refine Eq.trans ?_ (congrArg (· * q y) ha).symm
  exact (eval_mul_eq_of_mul_eq (hr ⟨y, hy⟩) (he ⟨y, i hy⟩ hyV).symm).symm

/-- A section is represented by a unique analytic function on its whole domain exactly when
all its germs are regular. The representing function is evaluation at each point. -/
theorem existsUnique_ofAnalyticDomain_iff :
    (∃! f : D → ℂ, ∃ hf, ofAnalyticDomain f hf = S) ↔ S.regularLocus = univ := by
  constructor
  · rintro ⟨f, ⟨hf, rfl⟩, _⟩
    exact eq_univ_of_forall (mem_regularLocus_ofAnalyticDomain f hf)
  · intro h
    have hr (x : D) : x ∈ S.regularLocus := h ▸ mem_univ x
    have he : ofAnalyticDomain _ (S.analyticAt_eval (le_refl D) hr) = S :=
      (S.restrict_eq_ofAnalyticDomain_eval (le_refl D) hr).symm
    refine ⟨_, ⟨_, he⟩, ?_⟩
    rintro g ⟨hg, hge⟩
    exact ofAnalyticDomain_injective (hge.trans he.symm)

end MeromorphicSection

open MeromorphicSection

/-- For two analytic functions, agreement under restriction is equivalent to meromorphic
continuation of their sections. -/
theorem isAnalyticContinuation_iff_isMeromorphicContinuation (i : U ≤ D)
    (hf : AnalyticOnNhd ℂ f univ Subtype.val) (hF : AnalyticOnNhd ℂ F univ Subtype.val) :
    IsAnalyticContinuation i f F ↔
      IsMeromorphicContinuation i (ofAnalyticDomain f (fun x ↦ hf x trivial))
        (ofAnalyticDomain F (fun x ↦ hF x trivial)) := by
  rw [IsMeromorphicContinuation, restrict_ofAnalyticDomain]
  constructor
  · intro h
    have he : F ∘ inclusion i = f := funext h.eqOn
    subst f
    rfl
  · intro h
    exact ⟨U.isOpen, D.isOpen, hF, congrFun (ofAnalyticDomain_injective h)⟩

namespace IsMeromorphicContinuation

variable {i : U ≤ D} {hf : ∀ x : U, AnalyticAt ℂ f x Subtype.val} {S : MeromorphicSection D}

/-- A meromorphic extension of a holomorphic source is regular throughout the source. -/
theorem le_regularDomain (h : IsMeromorphicContinuation i (ofAnalyticDomain f hf) S) :
    U ≤ S.regularDomain := by
  intro z hz
  apply (S.mem_regularDomain_iff ⟨z, i hz⟩).mpr
  change (⟨z, hz⟩ : U) ∈ (restrict i S).regularLocus
  rw [show restrict i S = _ from h]
  exact mem_regularLocus_ofAnalyticDomain f hf _

/-- Evaluating a meromorphic extension on its full regular domain yields an analytic
continuation, with every removable point included. -/
theorem isAnalyticContinuation (h : IsMeromorphicContinuation i (ofAnalyticDomain f hf) S) :
    IsAnalyticContinuation h.le_regularDomain f S.evalOnRegularDomain := by
  have hr (x : U) : (⟨x.val, i x.property⟩ : D) ∈ S.regularLocus :=
    (S.mem_regularDomain_iff _).mp (h.le_regularDomain x.property)
  have he := ofAnalyticDomain_injective ((S.restrict_eq_ofAnalyticDomain_eval i hr).symm.trans h)
  exact ⟨U.isOpen, S.regularDomain.isOpen, S.analyticOnNhd_evalOnRegularDomain, congrFun he⟩

end IsMeromorphicContinuation
