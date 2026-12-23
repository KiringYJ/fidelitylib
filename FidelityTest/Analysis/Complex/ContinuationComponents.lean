/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.Analysis.Complex.AnalyticContinuation
import Mathlib.Analysis.Normed.Module.Connected

/-! Analytic continuation on disconnected and empty open sets. -/

open Metric Set

private theorem zeroContinuation {U D : Set ℂ} (i : U ⊆ D) (hU : IsOpen U) (hD : IsOpen D) :
    IsAnalyticContinuation i 0 0 := by
  refine ⟨hU, hD, fun z _ => ?_, fun _ => rfl⟩
  exact (analyticAt_const (𝕜 := ℂ) (v := (0 : ℂ)) (x := z.val)).comp_domain
    (g := (Subtype.val : D → ℂ)) (x := z)

local notation "D₀" => ball (0 : ℂ) 1
local notation "D₂" => ball (2 : ℂ) 1

-- An open source meeting both disks determines the extension on their union.
example {U : Set ℂ} {i : U ⊆ D₀ ∪ D₂} {f : U → ℂ} {F G : ↥(D₀ ∪ D₂) → ℂ}
    (hF : IsAnalyticContinuation i f F) (hG : IsAnalyticContinuation i f G)
    (h₀ : (U ∩ D₀).Nonempty) (h₂ : (U ∩ D₂).Nonempty) : F = G := by
  apply hF.unique hG
  intro x hx
  rcases hx with hx | hx
  · exact h₀.mono (inter_subset_inter_right _ <|
      isPreconnected_ball.subset_connectedComponentIn hx subset_union_left)
  · exact h₂.mono (inter_subset_inter_right _ <|
      isPreconnected_ball.subset_connectedComponentIn hx subset_union_right)

-- Zero on the first disk has both the zero extension and a distinct extension.
example : ∃ G : ↥(D₀ ∪ D₂) → ℂ, IsAnalyticContinuation
    (show D₀ ⊆ D₀ ∪ D₂ from subset_union_left) 0 G ∧ G ≠ 0 := by
  have h := zeroContinuation (show D₀ ⊆ D₀ ∪ D₂ from subset_union_left)
    isOpen_ball (isOpen_ball.union isOpen_ball)
  by_contra! hall
  have hx : (2 : ℂ) ∈ D₂ := mem_ball_self zero_lt_one
  have hd : Disjoint D₀ D₂ := ball_disjoint_ball (by norm_num [dist_zero_left])
  have hmem := mem_connectedComponentIn (show (2 : ℂ) ∈ D₀ ∪ D₂ from Or.inr hx)
  obtain ⟨y, hy, hc⟩ := h.existsUnique_iff.mp ⟨0, h, hall⟩ 2 (Or.inr hx)
  rcases isPreconnected_connectedComponentIn.subset_or_subset isOpen_ball isOpen_ball hd
      (connectedComponentIn_subset (D₀ ∪ D₂) 2) with h₀ | h₂
  · exact disjoint_left.mp hd (h₀ hmem) hx
  · exact disjoint_left.mp hd hy (h₂ hc)

example : ∃! F, IsAnalyticContinuation (empty_subset (∅ : Set ℂ)) 0 F :=
  (zeroContinuation _ isOpen_empty isOpen_empty).existsUnique_iff.mpr
    (fun _ hx => hx.elim)

example {D : Set ℂ} (hD : IsOpen D) (hne : D.Nonempty) :
    ¬ ∃! F, IsAnalyticContinuation (empty_subset D) 0 F := by
  obtain ⟨x, hx⟩ := hne
  intro hu
  obtain ⟨_, he, _⟩ := (zeroContinuation _ isOpen_empty hD).existsUnique_iff.mp hu x hx
  exact he.elim
