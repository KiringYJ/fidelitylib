/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Analytic continuation on open subsets of the complex plane

`IsAnalyticContinuation i f F` says that the holomorphic function `F` extends `f` along the
inclusion `i : U ⊆ D`. Both functions take values only on their specified domains. For example,
a branch on a slit plane need not assign values on the slit.

* `AnalyticOnNhd.eq_of_preconnected_subtype` compares two candidates directly, for instance
  when their agreement on the initial open set follows from `HasSum.unique`.
* `IsAnalyticContinuation.existsUnique_iff` characterizes uniqueness given existence.
  The source must meet each connected component of the target.

This concerns a single-valued holomorphic extension to a fixed open set. It makes no assertion
about continuation along paths or the existence of a maximal domain.
-/

@[expose] public section

open Set Filter Topology

/-- A single-valued holomorphic extension from the open set `U` to the open set `D`.
Analyticity of the source follows by restriction. -/
def IsAnalyticContinuation {U D : Set ℂ} (i : U ⊆ D) (f : U → ℂ) (F : D → ℂ) : Prop :=
  IsOpen U ∧ IsOpen D ∧ AnalyticOnNhd ℂ F univ Subtype.val ∧
    ∀ z : U, F (inclusion i z) = f z

variable {U D : Set ℂ} {i : U ⊆ D} {f : U → ℂ} {F G : D → ℂ}

/-- Restriction along an inclusion preserves analyticity in the ambient coordinate. -/
theorem AnalyticOnNhd.restrict_subtype (hF : AnalyticOnNhd ℂ F univ Subtype.val) (i : U ⊆ D) :
    AnalyticOnNhd ℂ (F ∘ inclusion i) univ Subtype.val :=
  fun z _ ↦ (hF (inclusion i z) trivial).comp_domain (g := inclusion i) (x := z)

-- Any ambient representative works since the coordinate covers a neighbourhood of each point.
private theorem analyticOnNhd_of_subtype {a : ℂ → ℂ} (hD : IsOpen D)
    (hF : AnalyticOnNhd ℂ F univ Subtype.val) (ha : ∀ z : D, a z = F z) :
    AnalyticOnNhd ℂ a D := by
  intro x hx
  have he : a ∘ (Subtype.val : D → ℂ) = F := funext ha
  rw [← he] at hF
  apply (hF ⟨x, hx⟩ trivial).of_comp_domain
  rw [Subtype.range_val]
  exact hD.mem_nhds hx

/-- Two analytic functions on an open complex domain agree if they agree on an open subset
meeting every connected component. The conclusion is equality of functions on the domain. -/
theorem AnalyticOnNhd.eq_of_subtype (hF : AnalyticOnNhd ℂ F univ Subtype.val)
    (hG : AnalyticOnNhd ℂ G univ Subtype.val) (i : U ⊆ D) (hU : IsOpen U) (hD : IsOpen D)
    (hit : ∀ x ∈ D, (U ∩ connectedComponentIn D x).Nonempty)
    (eq : ∀ z : U, F (inclusion i z) = G (inclusion i z)) : F = G := by
  let a : ℂ → ℂ := Function.extend Subtype.val F 0
  let b : ℂ → ℂ := Function.extend Subtype.val G 0
  have ha : ∀ z : D, a z = F z := Subtype.val_injective.extend_apply _ _
  have hb : ∀ z : D, b z = G z := Subtype.val_injective.extend_apply _ _
  funext x
  obtain ⟨y, hy, hc⟩ := hit x x.property
  have he : a =ᶠ[𝓝 y] b := by
    filter_upwards [hU.mem_nhds hy] with z hz
    let w : U := ⟨z, hz⟩
    exact (ha (inclusion i w)).trans ((eq w).trans (hb (inclusion i w)).symm)
  rw [← ha x, ← hb x]
  have h := connectedComponentIn_subset D x
  exact ((analyticOnNhd_of_subtype hD hF ha).mono h).eqOn_of_preconnected_of_eventuallyEq
    ((analyticOnNhd_of_subtype hD hG hb).mono h) isPreconnected_connectedComponentIn hc he
    (mem_connectedComponentIn x.property)

/-- The identity theorem on a preconnected open complex domain, with agreement on a
nonempty open subset. -/
theorem AnalyticOnNhd.eq_of_preconnected_subtype (hF : AnalyticOnNhd ℂ F univ Subtype.val)
    (hG : AnalyticOnNhd ℂ G univ Subtype.val) (i : U ⊆ D) (hU : IsOpen U) (hD : IsOpen D)
    (hc : IsPreconnected D) (hne : U.Nonempty)
    (eq : ∀ z : U, F (inclusion i z) = G (inclusion i z)) : F = G := by
  apply hF.eq_of_subtype hG i hU hD _ eq
  intro x hx
  rw [hc.connectedComponentIn hx, inter_eq_left.mpr i]
  exact hne

namespace IsAnalyticContinuation

/-- The extension is analytic throughout its target. -/
theorem analyticOnNhd (h : IsAnalyticContinuation i f F) :
    AnalyticOnNhd ℂ F univ Subtype.val := h.2.2.1

/-- The extension agrees with the source at every point of its domain. -/
theorem eqOn (h : IsAnalyticContinuation i f F) (z : U) : F (inclusion i z) = f z :=
  h.2.2.2 z

/-- The source of an analytic continuation is analytic. -/
theorem analyticOnNhd_source (h : IsAnalyticContinuation i f F) :
    AnalyticOnNhd ℂ f univ Subtype.val := by
  rw [← show F ∘ inclusion i = f from funext h.eqOn]
  exact h.analyticOnNhd.restrict_subtype i

/-- An analytic function on an open set extends itself. -/
theorem refl (hD : IsOpen D) (hF : AnalyticOnNhd ℂ F univ Subtype.val) :
    IsAnalyticContinuation (Subset.refl D) F F :=
  ⟨hD, hD, hF, fun _ ↦ rfl⟩

/-- Compose analytic continuations along nested open sets. -/
theorem trans {V : Set ℂ} {j : D ⊆ V} {H : V → ℂ}
    (h : IsAnalyticContinuation i f F) (g : IsAnalyticContinuation j F H) :
    IsAnalyticContinuation (i.trans j) f H :=
  ⟨h.1, g.2.1, g.analyticOnNhd, fun z ↦ (g.eqOn (inclusion i z)).trans (h.eqOn z)⟩

/-- An extension is unique if its source meets every component of the target. -/
theorem unique (h : IsAnalyticContinuation i f F) (g : IsAnalyticContinuation i f G)
    (hit : ∀ x ∈ D, (U ∩ connectedComponentIn D x).Nonempty) : F = G :=
  h.analyticOnNhd.eq_of_subtype g.analyticOnNhd i h.1 h.2.1 hit
    (fun z ↦ (h.eqOn z).trans (g.eqOn z).symm)

/-- An extension from a nonempty open set to a preconnected open set is unique. -/
theorem unique_of_preconnected (h : IsAnalyticContinuation i f F)
    (g : IsAnalyticContinuation i f G) (hc : IsPreconnected D) (hne : U.Nonempty) : F = G :=
  h.analyticOnNhd.eq_of_preconnected_subtype g.analyticOnNhd i h.1 h.2.1 hc hne
    (fun z ↦ (h.eqOn z).trans (g.eqOn z).symm)

/-- Given an extension, uniqueness holds exactly when the source meets every connected
component of the target. On a missed component we can add one without changing the source. -/
theorem existsUnique_iff (h : IsAnalyticContinuation i f F) :
    (∃! G, IsAnalyticContinuation i f G) ↔ ∀ x ∈ D, (U ∩ connectedComponentIn D x).Nonempty := by
  classical
  constructor
  · intro hu x hx
    by_contra miss
    let a : ℂ → ℂ := fun y ↦ if connectedComponentIn D y = connectedComponentIn D x then 1 else 0
    have ha (z : D) : AnalyticAt ℂ a z.val := by
      apply (analyticAt_const (𝕜 := ℂ) (v := a z.val)).congr
      have ho := h.2.1.connectedComponentIn.mem_nhds (mem_connectedComponentIn z.property)
      filter_upwards [ho] with y hy
      dsimp [a]
      rw [connectedComponentIn_eq hy]
    have hg : IsAnalyticContinuation i f (F + a ∘ Subtype.val) := by
      refine ⟨h.1, h.2.1, fun z _ ↦ (h.analyticOnNhd z trivial).add ((ha z).comp_domain
        (g := (Subtype.val : D → ℂ)) (x := z)), ?_⟩
      intro z
      have hn : connectedComponentIn D z.val ≠ connectedComponentIn D x := by
        intro he
        exact miss ⟨z.val, z.property, he ▸ mem_connectedComponentIn (i z.property)⟩
      simp [h.eqOn z, a, hn]
    have he := congrFun (hu.unique h hg) ⟨x, hx⟩
    simp [a] at he
  · exact fun hit ↦ ⟨F, h, fun _ g ↦ g.unique h hit⟩

end IsAnalyticContinuation
