/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.Analysis.Meromorphic.Continuation
import Mathlib.Analysis.Normed.Module.Connected

/-! Component coverage, nonexistence, and pointwise versus germ equality. -/

open TopologicalSpace MeromorphicSection Set Metric Filter Topology

noncomputable section

private def leftDisk : Opens ℂ := ⟨ball 0 1, isOpen_ball⟩
private def rightDisk : Opens ℂ := ⟨ball 2 1, isOpen_ball⟩
private def disks := leftDisk ⊔ rightDisk

-- The source may be disconnected and meet both disks.
example {U : Opens ℂ} (i : U ≤ disks) (hl : ((U : Set ℂ) ∩ leftDisk).Nonempty)
    (hr : ((U : Set ℂ) ∩ rightDisk).Nonempty) : Function.Injective (restrict i) := by
  apply (restrict_injective_iff i).mpr
  intro x hx
  rcases hx with hx | hx
  · exact hl.mono (inter_subset_inter_right _ <|
      isPreconnected_ball.subset_connectedComponentIn hx subset_union_left)
  · exact hr.mono (inter_subset_inter_right _ <|
      isPreconnected_ball.subset_connectedComponentIn hx subset_union_right)

private theorem splitSection :
    ∃ s : MeromorphicSection disks, restrict (show leftDisk ≤ disks from le_sup_left) s = 0 ∧
      restrict (show rightDisk ≤ disks from le_sup_right) s = 1 := by
  classical
  have hd : Disjoint (leftDisk : Set ℂ) rightDisk :=
    ball_disjoint_ball (by norm_num [dist_zero_left])
  let f : ℂ → ℂ := fun z ↦ if z ∈ leftDisk then 0 else 1
  have hl (z : ℂ) (hz : z ∈ leftDisk) : f =ᶠ[𝓝 z] 0 := by
    filter_upwards [leftDisk.isOpen.mem_nhds hz] with y hy
    exact ite_eq_left hy
  have hr (z : ℂ) (hz : z ∈ rightDisk) : f =ᶠ[𝓝 z] 1 := by
    filter_upwards [rightDisk.isOpen.mem_nhds hz] with y hy
    exact ite_eq_right (disjoint_left.mp hd.symm hy)
  have hf : AnalyticOnNhd ℂ f disks := by
    intro z hz
    rcases hz with h | h
    · exact (analyticAt_const (v := (0 : ℂ))).congr (hl z h).symm
    · exact (analyticAt_const (v := (1 : ℂ))).congr (hr z h).symm
  refine ⟨ofAnalyticOn f hf, ?_, ?_⟩
  · apply Subtype.ext
    funext z
    change MeromorphicGerm.ofAnalytic (AnalyticGerm.ofFun f (hf z (Or.inl z.property))) = 0
    rw [← map_zero MeromorphicGerm.ofAnalytic]
    exact congrArg MeromorphicGerm.ofAnalytic
      ((AnalyticGerm.ofFun_eq_iff (hg := analyticAt_const (v := (0 : ℂ)))).mpr
        (hl z z.property))
  · apply Subtype.ext
    funext z
    change MeromorphicGerm.ofAnalytic (AnalyticGerm.ofFun f (hf z (Or.inr z.property))) = 1
    rw [← map_one MeromorphicGerm.ofAnalytic]
    exact congrArg MeromorphicGerm.ofAnalytic
      ((AnalyticGerm.ofFun_eq_iff (hg := analyticAt_const (v := (1 : ℂ)))).mpr
        (hr z z.property))

-- A source missing the second disk has two distinct extensions of zero.
example : ∃ S : MeromorphicSection disks,
    IsMeromorphicContinuation (show leftDisk ≤ disks from le_sup_left) 0 S ∧ S ≠ 0 := by
  obtain ⟨S, hl, hr⟩ := splitSection
  refine ⟨S, hl, ?_⟩
  rintro rfl
  let z : rightDisk := ⟨2, mem_ball_self zero_lt_one⟩
  exact zero_ne_one (congrArg (germ z) hr)

-- Both disks meet the sole target component but their prescribed constants are incompatible.
example : Function.Injective (restrict (show disks ≤ ⊤ from le_top)) ∧
    ∃ s : MeromorphicSection disks, ¬ ∃ S, IsMeromorphicContinuation le_top s S := by
  obtain ⟨s, hl, hr⟩ := splitSection
  have h₀ : (0 : ℂ) ∈ leftDisk := mem_ball_self zero_lt_one
  have h₂ : (2 : ℂ) ∈ rightDisk := mem_ball_self zero_lt_one
  refine ⟨fun _ _ he ↦ eq_of_restrict_of_preconnected (show disks ≤ ⊤ from le_top)
    isPreconnected_univ
    ⟨0, Or.inl h₀⟩ he, s, ?_⟩
  rintro ⟨S, he⟩
  change restrict le_top S = s at he
  subst s
  have h0 : S = 0 := eq_of_restrict_of_preconnected (show leftDisk ≤ ⊤ from le_top)
    isPreconnected_univ ⟨0, h₀⟩ hl
  have h1 : S = 1 := eq_of_restrict_of_preconnected (show rightDisk ≤ ⊤ from le_top)
    isPreconnected_univ ⟨2, h₂⟩ hr
  exact zero_ne_one (congrArg (germ (⟨0, trivial⟩ : (⊤ : Opens ℂ))) (h0.symm.trans h1))

example : ∃! S, IsMeromorphicContinuation (show (⊥ : Opens ℂ) ≤ ⊥ from le_rfl) 0 S := by
  have h : IsMeromorphicContinuation (show (⊥ : Opens ℂ) ≤ ⊥ from le_rfl) 0 0 := rfl
  exact h.existsUnique_iff.mpr (fun _ hx ↦ hx.elim)

example {D : Opens ℂ} (hne : (D : Set ℂ).Nonempty) :
    ¬ ∃! S, IsMeromorphicContinuation (show ⊥ ≤ D from bot_le) 0 S := by
  have h : IsMeromorphicContinuation (show ⊥ ≤ D from bot_le) 0 0 := rfl
  obtain ⟨x, hx⟩ := hne
  intro hu
  obtain ⟨_, he, _⟩ := h.existsUnique_iff.mp hu x hx
  exact he.elim

example : ¬ ∃ U : Opens ℂ, (U : Set ℂ) = {0} := by
  rintro ⟨U, he⟩
  exact not_isOpen_singleton (0 : ℂ) (he ▸ U.isOpen)

/--
error: Application type mismatch: The argument
  {0}
has type
  Set ℂ
but is expected to have type
  Opens ℂ
in the application
  MeromorphicSection {0}
-/
#guard_msgs in
example : Type := MeromorphicSection ({0} : Set ℂ)

-- The coordinate and zero have the same value at the origin but distinct germs there.
example :
    let x : (⊤ : Opens ℂ) := ⟨0, trivial⟩
    ∃ S T : MeromorphicSection (⊤ : Opens ℂ), ∃ hs : x ∈ S.regularLocus,
      ∃ ht : x ∈ T.regularLocus, S.eval ⟨x, hs⟩ = T.eval ⟨x, ht⟩ ∧ germ x S ≠ germ x T := by
  intro x
  have hf : AnalyticOnNhd ℂ (fun z : ℂ ↦ z - 0) (⊤ : Opens ℂ) :=
    fun _ _ ↦ analyticAt_id.sub analyticAt_const
  have hg : AnalyticOnNhd ℂ (0 : ℂ → ℂ) (⊤ : Opens ℂ) := fun _ _ ↦ analyticAt_const
  refine ⟨ofAnalyticOn _ hf, ofAnalyticOn _ hg, mem_regularLocus_ofAnalyticOn _ hf x,
    mem_regularLocus_ofAnalyticOn _ hg x, ?_, ?_⟩
  · simp [x]
  · exact MeromorphicGerm.ofAnalytic_injective.ne (AnalyticGerm.coordinate_ne_zero 0)
