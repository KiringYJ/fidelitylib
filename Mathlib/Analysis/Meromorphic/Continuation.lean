/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.Analysis.Meromorphic.Section
public import Mathlib.Analysis.Meromorphic.GermOrder
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Meromorphic continuation on open subsets of the complex plane

`IsMeromorphicContinuation i s S` means that the section `S` restricts to `s` along the
inclusion `i`. Agreement includes the germs at poles. Only regular germs have scalar values.

* `MeromorphicSection.restrict_injective_iff` characterizes when the source determines
  every section on the target. It must meet each connected component.
* `IsMeromorphicContinuation.existsUnique_iff` applies this criterion to an existing extension.

For a holomorphic source, use `MeromorphicSection.ofAnalyticDomain`. The comparison with
holomorphic continuation on the regular locus is in
`Mathlib.Analysis.Meromorphic.AnalyticContinuation`.
-/

@[expose] public section

open TopologicalSpace Set Filter Topology MeromorphicSection

/-- A single-valued meromorphic extension to a specified open set, with equality of germs
throughout the source, including its poles. -/
def IsMeromorphicContinuation {U D : Opens ℂ} (i : U ≤ D)
    (s : MeromorphicSection U) (S : MeromorphicSection D) : Prop :=
  restrict i S = s

variable {U D V : Opens ℂ} {i : U ≤ D} {j : D ≤ V}
  {s t : MeromorphicSection U} {S T : MeromorphicSection D} {R : MeromorphicSection V}

namespace MeromorphicSection

/-- Whether a section vanishes as a germ is locally constant. A zero of the value alone
does not suffice. In a local fraction chart the numerator detects vanishing of the germ. -/
theorem isLocallyConstant_germ_eq_zero (S : MeromorphicSection D) :
    IsLocallyConstant (fun x : D ↦ germ x S = 0) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  obtain ⟨W, hW, hx, _, f, g, hf, hg, hn, he⟩ := S.property x
  let C := connectedComponentIn W x.val
  have ho : IsOpen C := hW.connectedComponentIn
  have hC : C ⊆ W := connectedComponentIn_subset W x.val
  have hzero (z : D) (hz : z.val ∈ C) : germ z S = 0 ↔ ∀ w ∈ C, f w = 0 := by
    have heq : MeromorphicGerm.ofAnalytic (AnalyticGerm.ofFun f (hf z (hC hz))) =
        germ z S * MeromorphicGerm.ofAnalytic (AnalyticGerm.ofFun g (hg z (hC hz))) :=
      he z (hC hz)
    have hne := MeromorphicGerm.ofAnalytic_ne_zero.mpr (hn z (hC hz))
    rw [← mul_eq_zero_iff_right hne, ← heq, ← map_zero MeromorphicGerm.ofAnalytic,
      MeromorphicGerm.ofAnalytic_injective.eq_iff]
    constructor
    · intro h w hw
      by_contra hw'
      exact AnalyticGerm.ofFun_ne_zero_of_preconnected (hf.mono hC)
        isPreconnected_connectedComponentIn hz hw hw' h
    · intro h
      apply (AnalyticGerm.ofFun_eq_iff (hg := analyticAt_const (v := (0 : ℂ)))).mpr
      exact Filter.eventually_of_mem (ho.mem_nhds hz) h
  refine ⟨Subtype.val ⁻¹' C, ho.preimage continuous_subtype_val, mem_connectedComponentIn hx, ?_⟩
  intro y hy
  exact propext ((hzero y hy).trans (hzero x (mem_connectedComponentIn hx)).symm)

/-- Two meromorphic sections agreeing on a source that meets every component agree everywhere. -/
theorem eq_of_restrict (i : U ≤ D)
    (hit : ∀ x ∈ (D : Set ℂ), ((U : Set ℂ) ∩ connectedComponentIn (D : Set ℂ) x).Nonempty)
    (he : restrict i S = restrict i T) : S = T := by
  apply sub_eq_zero.mp
  refine Subtype.ext (funext fun x ↦ ?_)
  change germ x (S - T) = 0
  obtain ⟨y, hy, hc⟩ := hit x x.property
  rw [connectedComponentIn_eq_image x.property] at hc
  obtain ⟨z, hz, rfl⟩ := hc
  have heq := (isLocallyConstant_germ_eq_zero (S - T)).apply_eq_of_isPreconnected
    isPreconnected_connectedComponent mem_connectedComponent hz
  apply Eq.mpr heq
  change germ (⟨z.val, hy⟩ : U) (restrict i S - restrict i T) = 0
  rw [he, sub_self, map_zero]

/-- On a preconnected target any nonempty open source determines a meromorphic section. -/
theorem eq_of_restrict_of_preconnected (i : U ≤ D) (hc : IsPreconnected (D : Set ℂ))
    (hne : (U : Set ℂ).Nonempty) (he : restrict i S = restrict i T) : S = T := by
  apply eq_of_restrict i _ he
  intro x hx
  rw [hc.connectedComponentIn hx, inter_eq_left.mpr (show (U : Set ℂ) ⊆ D from i)]
  exact hne

/-- Restriction is injective exactly when every target component meets the source.
A missed component supports a nonzero locally constant section in the kernel. -/
theorem restrict_injective_iff (i : U ≤ D) :
    Function.Injective (restrict i) ↔
      ∀ x ∈ (D : Set ℂ), ((U : Set ℂ) ∩ connectedComponentIn (D : Set ℂ) x).Nonempty := by
  classical
  refine ⟨?_, fun hit _ _ he ↦ eq_of_restrict i hit he⟩
  intro hinj x hx
  by_contra miss
  let a : ℂ → ℂ := fun y ↦ if connectedComponentIn (D : Set ℂ) y =
    connectedComponentIn (D : Set ℂ) x then 1 else 0
  have ha : AnalyticOnNhd ℂ a D := by
    intro y hy
    apply (analyticAt_const (𝕜 := ℂ) (v := a y)).congr
    filter_upwards [D.isOpen.connectedComponentIn.mem_nhds (mem_connectedComponentIn hy)] with z hz
    dsimp [a]
    rw [connectedComponentIn_eq hz]
  have hzero : ∀ z ∈ (U : Set ℂ), a z = 0 := by
    intro z hz
    have hn : connectedComponentIn (D : Set ℂ) z ≠ connectedComponentIn (D : Set ℂ) x := by
      intro he
      exact miss ⟨z, hz, he ▸ mem_connectedComponentIn (i hz)⟩
    exact ite_eq_right hn
  have he : ofAnalyticOn (U := D) a ha = 0 := by
    apply hinj
    refine Subtype.ext (funext fun y ↦ ?_)
    change MeromorphicGerm.ofAnalytic (AnalyticGerm.ofFun a (ha y (i y.property))) = 0
    have hz : a =ᶠ[𝓝 y.val] 0 := Filter.eventually_of_mem (U.isOpen.mem_nhds y.property) hzero
    have hz' : AnalyticGerm.ofFun a (ha y (i y.property)) = 0 :=
      (AnalyticGerm.ofFun_eq_iff (hg := analyticAt_const (v := (0 : ℂ)))).mpr hz
    rw [hz', map_zero]
  have hv := congrArg (germ (⟨x, hx⟩ : D)) he
  rw [germ_ofAnalyticOn, map_zero, ← map_zero MeromorphicGerm.ofAnalytic] at hv
  have h := congrArg AnalyticGerm.eval (MeromorphicGerm.ofAnalytic_injective hv)
  simp [a] at h

end MeromorphicSection

namespace IsMeromorphicContinuation

/-- Every section extends itself. -/
theorem refl (s : MeromorphicSection U) : IsMeromorphicContinuation le_rfl s s := rfl

/-- Meromorphic continuation is transitive along nested open sets. -/
theorem trans (h : IsMeromorphicContinuation i s S) (k : IsMeromorphicContinuation j S R) :
    IsMeromorphicContinuation (i.trans j) s R := by
  change restrict i (restrict j R) = s
  rw [show restrict j R = S from k]
  exact h

/-- Restrict the target of a continuation to any intermediate open set. -/
theorem restrict_target (i : U ≤ D) (j : D ≤ V)
    (h : IsMeromorphicContinuation (i.trans j) s R) :
    IsMeromorphicContinuation i s (restrict j R) := h

/-- Addition of continuations extends addition of sections, even when poles cancel. -/
theorem add (h : IsMeromorphicContinuation i s S) (k : IsMeromorphicContinuation i t T) :
    IsMeromorphicContinuation i (s + t) (S + T) :=
  congrArg₂ (· + ·) (show restrict i S = s from h) (show restrict i T = t from k)

/-- Multiplication of continuations extends multiplication of sections. -/
theorem mul (h : IsMeromorphicContinuation i s S) (k : IsMeromorphicContinuation i t T) :
    IsMeromorphicContinuation i (s * t) (S * T) :=
  congrArg₂ (· * ·) (show restrict i S = s from h) (show restrict i T = t from k)

/-- Continuation preserves the germ at each source point. -/
theorem germ_eq (h : IsMeromorphicContinuation i s S) (x : U) :
    germ x s = germ (⟨x.val, i x.property⟩ : D) S :=
  congrArg (germ x) (show restrict i S = s from h).symm

/-- Germ orders agree, including negative orders at poles and infinite order at a zero germ. -/
theorem order_eq (h : IsMeromorphicContinuation i s S) (x : U) :
    (germ x s).order = (germ (⟨x.val, i x.property⟩ : D) S).order :=
  congrArg MeromorphicGerm.order (h.germ_eq x)

/-- The source regular locus is the preimage of the target regular locus. -/
theorem mem_regularLocus_iff (h : IsMeromorphicContinuation i s S) (x : U) :
    x ∈ s.regularLocus ↔ (⟨x.val, i x.property⟩ : D) ∈ S.regularLocus := by
  change restrict i S = s at h
  subst s
  rfl

/-- Scalar evaluation agrees at every regular source point. -/
theorem eval_eq (h : IsMeromorphicContinuation i s S) (x : s.regularLocus) :
    s.eval x =
      S.eval ⟨⟨x.val.val, i x.val.property⟩, (h.mem_regularLocus_iff x.val).mp x.property⟩ :=
  congrArg MeromorphicGerm.eval (Subtype.ext (h.germ_eq x.val))

/-- An extension is unique when the source meets every target component. -/
theorem unique (h : IsMeromorphicContinuation i s S) (k : IsMeromorphicContinuation i s T)
    (hit : ∀ x ∈ (D : Set ℂ), ((U : Set ℂ) ∩ connectedComponentIn (D : Set ℂ) x).Nonempty) :
    S = T :=
  eq_of_restrict i hit ((show restrict i S = s from h).trans k.symm)

/-- On a preconnected target a nonempty source determines the extension. -/
theorem unique_of_preconnected (h : IsMeromorphicContinuation i s S)
    (k : IsMeromorphicContinuation i s T) (hc : IsPreconnected (D : Set ℂ))
    (hne : (U : Set ℂ).Nonempty) : S = T :=
  eq_of_restrict_of_preconnected i hc hne ((show restrict i S = s from h).trans k.symm)

/-- Given an extension, uniqueness is equivalent to meeting every component.
Translate a difference of sections with equal restrictions by the given extension. -/
theorem existsUnique_iff (h : IsMeromorphicContinuation i s S) :
    (∃! A, IsMeromorphicContinuation i s A) ↔
      ∀ x ∈ (D : Set ℂ), ((U : Set ℂ) ∩ connectedComponentIn (D : Set ℂ) x).Nonempty := by
  refine ⟨fun hu ↦ (restrict_injective_iff i).mp ?_, fun hit ↦
    ⟨S, h, fun _ k ↦ k.unique h hit⟩⟩
  intro a b hab
  have hk : IsMeromorphicContinuation i s (a - b + S) := by
    change restrict i a - restrict i b + restrict i S = s
    rw [hab, sub_self, zero_add]
    exact h
  exact sub_eq_zero.mp (add_right_cancel ((hu.unique hk h).trans (zero_add S).symm))

/-- Without an extension in hand one needs both existence and component coverage. -/
theorem existsUnique_iff_exists_and (i : U ≤ D) (s : MeromorphicSection U) :
    (∃! S, IsMeromorphicContinuation i s S) ↔
      (∃ S, IsMeromorphicContinuation i s S) ∧
      ∀ x ∈ (D : Set ℂ), ((U : Set ℂ) ∩ connectedComponentIn (D : Set ℂ) x).Nonempty := by
  constructor
  · intro h
    obtain ⟨S, hS⟩ := h.exists
    exact ⟨h.exists, hS.existsUnique_iff.mp h⟩
  · rintro ⟨⟨S, hS⟩, hit⟩
    exact hS.existsUnique_iff.mpr hit

end IsMeromorphicContinuation
