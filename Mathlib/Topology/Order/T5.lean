/-
Copyright (c) 2022 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Order.Interval.Set.OrdConnectedComponent
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Separation.Regular

/-!
# Linear order is a completely normal Hausdorff topological space

In this file we prove that a linear order with order topology is a completely normal Hausdorff
topological space.
-/

public section


open Filter Set OrderDual

open scoped Topology

variable {X : Type*} [LinearOrder X] [TopologicalSpace X] [OrderTopology X] {a : X} {s t : Set X}

namespace Set

@[simp]
theorem ordConnectedComponent_mem_nhds : ordConnectedComponent s a ∈ 𝓝 a ↔ s ∈ 𝓝 a := by
  refine ⟨fun h => mem_of_superset h ordConnectedComponent_subset, fun h => ?_⟩
  rcases exists_Icc_mem_subset_of_mem_nhds h with ⟨b, c, ha, ha', hs⟩
  exact mem_of_superset ha' (subset_ordConnectedComponent ha hs)

private theorem compl_section_ordSeparatingSet_mem_nhdsGE {S : Set X}
    (hS_sub : S ⊆ ordSeparatingSet s t)
    (hS_inj : ∀ ⦃x y⦄, x ∈ S → y ∈ S → uIcc x y ⊆ ordSeparatingSet s t → x = y)
    (hd : Disjoint s (closure t)) (ha : a ∈ s) : Sᶜ ∈ 𝓝[≥] a := by
  have hmem : tᶜ ∈ 𝓝[≥] a := mem_nhdsWithin_of_mem_nhds <| by
    rw [← mem_interior_iff_mem_nhds, interior_compl]
    exact disjoint_left.1 hd ha
  rcases exists_Icc_mem_subset_of_mem_nhdsGE hmem with ⟨b, hab, hmem', hsub⟩
  by_cases H : Disjoint (Icc a b) S
  · exact mem_of_superset hmem' (disjoint_left.1 H)
  · simp only [Set.disjoint_left, not_forall, Classical.not_not] at H
    rcases H with ⟨c, ⟨hac, hcb⟩, hc⟩
    have hsub' : Icc a b ⊆ ordConnectedComponent tᶜ a :=
      subset_ordConnectedComponent (left_mem_Icc.2 hab) hsub
    have hd : Disjoint s S := disjoint_left_ordSeparatingSet.mono_right hS_sub
    replace hac : a < c := hac.lt_of_ne <| Ne.symm <| ne_of_mem_of_not_mem hc <|
      disjoint_left.1 hd ha
    filter_upwards [Ico_mem_nhdsGE hac] with x hx hx'
    refine hx.2.ne (hS_inj hx' hc ?_)
    refine subset_inter (subset_iUnion₂_of_subset a ha ?_) ?_
    · exact OrdConnected.uIcc_subset inferInstance (hsub' ⟨hx.1, hx.2.le.trans hcb⟩)
        (hsub' ⟨hac.le, hcb⟩)
    · rcases mem_iUnion₂.1 (hS_sub hx').2 with ⟨y, hyt, hxy⟩
      refine subset_iUnion₂_of_subset y hyt (OrdConnected.uIcc_subset inferInstance hxy ?_)
      refine subset_ordConnectedComponent left_mem_uIcc hxy ?_
      suffices c < y by
        rw [uIcc_of_ge (hx.2.trans this).le]
        exact ⟨hx.2.le, this.le⟩
      refine lt_of_not_ge fun hyc => ?_
      have hya : y < a := not_le.1 fun hay => hsub ⟨hay, hyc.trans hcb⟩ hyt
      exact hxy (Icc_subset_uIcc ⟨hya.le, hx.1⟩) ha

theorem compl_ordConnectedSection_ordSeparatingSet_mem_nhdsGE (hd : Disjoint s (closure t))
    (ha : a ∈ s) : (ordConnectedSection <| ordSeparatingSet s t)ᶜ ∈ 𝓝[≥] a :=
  compl_section_ordSeparatingSet_mem_nhdsGE ordConnectedSection_subset
    (fun _ _ hx hy => eq_of_mem_ordConnectedSection_of_uIcc_subset hx hy) hd ha

theorem compl_ordConnectedSection_ordSeparatingSet_mem_nhdsLE (hd : Disjoint s (closure t))
    (ha : a ∈ s) : (ordConnectedSection <| ordSeparatingSet s t)ᶜ ∈ 𝓝[≤] a := by
  let e : Xᵒᵈ ≃ₜ X := ⟨ofDual, continuous_ofDual, continuous_toDual⟩
  have hd' : Disjoint (ofDual ⁻¹' s) (closure <| ofDual ⁻¹' t) := by
    change Disjoint (e ⁻¹' s) (closure (e ⁻¹' t))
    rw [← e.preimage_closure]
    exact hd.preimage ofDual
  have ha' : toDual a ∈ ofDual ⁻¹' s := ha
  have hS_sub : ofDual ⁻¹' ordConnectedSection (ordSeparatingSet s t) ⊆
      ordSeparatingSet (ofDual ⁻¹' s) (ofDual ⁻¹' t) := by
    rw [dual_ordSeparatingSet]
    exact preimage_mono ordConnectedSection_subset
  have hS_inj : ∀ ⦃x y : Xᵒᵈ⦄, x ∈ ofDual ⁻¹' ordConnectedSection (ordSeparatingSet s t) →
      y ∈ ofDual ⁻¹' ordConnectedSection (ordSeparatingSet s t) →
      uIcc x y ⊆ ordSeparatingSet (ofDual ⁻¹' s) (ofDual ⁻¹' t) → x = y := by
    intro x y hx hy hxy
    rw [dual_ordSeparatingSet] at hxy
    exact OrderDual.ext <| eq_of_mem_ordConnectedSection_of_uIcc_subset hx hy fun z hz =>
      hxy (show toDual z ∈ uIcc x y by simpa [mem_uIcc] using hz)
  have h := compl_section_ordSeparatingSet_mem_nhdsGE hS_sub hS_inj hd' ha'
  exact (continuous_toDual.continuousWithinAt.tendsto_nhdsWithin (s := Iic a) (t := Ici (toDual a))
    fun _ hx => hx) h

theorem compl_ordConnectedSection_ordSeparatingSet_mem_nhds (hd : Disjoint s (closure t))
    (ha : a ∈ s) : (ordConnectedSection <| ordSeparatingSet s t)ᶜ ∈ 𝓝 a := by
  rw [← nhdsLE_sup_nhdsGE, mem_sup]
  exact ⟨compl_ordConnectedSection_ordSeparatingSet_mem_nhdsLE hd ha,
    compl_ordConnectedSection_ordSeparatingSet_mem_nhdsGE hd ha⟩

theorem ordT5Nhd_mem_nhdsSet (hd : Disjoint s (closure t)) : ordT5Nhd s t ∈ 𝓝ˢ s :=
  bUnion_mem_nhdsSet fun x hx => ordConnectedComponent_mem_nhds.2 <| inter_mem
    (by
      rw [← mem_interior_iff_mem_nhds, interior_compl]
      exact disjoint_left.1 hd hx)
    (compl_ordConnectedSection_ordSeparatingSet_mem_nhds hd hx)

end Set

open Set

/-- A linear order with order topology is a completely normal Hausdorff topological space. -/
instance (priority := 100) OrderTopology.completelyNormalSpace : CompletelyNormalSpace X :=
  ⟨fun s t h₁ h₂ => Filter.disjoint_iff.2
    ⟨ordT5Nhd s t, ordT5Nhd_mem_nhdsSet h₂, ordT5Nhd t s, ordT5Nhd_mem_nhdsSet h₁.symm,
      disjoint_ordT5Nhd⟩⟩

instance (priority := 100) OrderTopology.t5Space : T5Space X := T5Space.mk
