/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.MeasureTheory.Measure.AddContent

/-! Crossing partitions of an integer square with infinite mass at the origin. -/

open Set MeasureTheory
open scoped ENNReal Classical

noncomputable section

private abbrev Point := ℤ × ℤ

private def grid : Finset Point := {(0, 0), (0, 1), (1, 0), (1, 1)}

private lemma grid_eq : (grid : Set Point) = Ico 0 2 ×ˢ Ico 0 2 := by
  ext ⟨x, y⟩
  simp [grid]
  omega

private lemma allSets : IsSetRing (univ : Set (Set Point)) :=
  ⟨mem_univ _, fun _ _ _ _ ↦ mem_univ _, fun _ _ _ _ ↦ mem_univ _⟩

private def weight (s : Set Point) (x : Point) : ℝ≥0∞ :=
  if x ∈ s then (if x = (0, 0) then ∞ else 1) else 0

private def mass : AddContent ℝ≥0∞ (univ : Set (Set Point)) :=
  allSets.addContent_of_union
    (fun s ↦ ∑ x ∈ grid, weight s x)
    (by simp [weight]) (by
      intro s t _ _ h
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      unfold weight
      by_cases hx : x ∈ s
      · simp [hx, Set.disjoint_left.mp h hx]
      simp [hx])

private def stripe (d : Bool) (i : ℤ) : Set Point :=
  {p | p ∈ grid ∧ (if d then p.1 else p.2) = i}

private def cuts (d : Bool) : Finset (Set Point) := {stripe d 0, stripe d 1}

private lemma covers (d : Bool) : ⋃₀ (cuts d : Set (Set Point)) = grid := by
  ext ⟨x, y⟩
  cases d <;> simp [cuts, stripe, grid] <;> grind

private lemma separated (d : Bool) : (cuts d : Set (Set Point)).PairwiseDisjoint id := by
  intro s hs t ht hne
  simp [cuts] at hs ht
  apply Set.disjoint_left.mpr
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> grind [stripe]

example (d : Bool) : ¬ ∀ s ∈ cuts d, ∃ t ∈ cuts (!d), s ⊆ t := by
  intro h
  obtain ⟨t, ht, hst⟩ := h (stripe d 0) (by simp [cuts])
  have h₀ := hst (show ((0, 0) : Point) ∈ stripe d 0 by simp [stripe, grid])
  have h₁ := hst (show (if d then (0, 1) else (1, 0) : Point) ∈ stripe d 0 by
    cases d <;> simp [stripe, grid])
  simp [cuts] at ht
  rcases ht with rfl | rfl <;> cases d <;> simp_all [stripe]

private lemma stripe_inter (r c : ℤ) (hr : r ∈ Ico (0 : ℤ) 2) (hc : c ∈ Ico (0 : ℤ) 2) :
    stripe true r ∩ stripe false c = {(r, c)} := by
  ext ⟨x, y⟩
  simp only [stripe, mem_inter_iff, mem_ofPred_eq, Finset.mem_coe.symm, mem_singleton_iff,
    Prod.mk.injEq]
  grind [grid_eq]

example : ∑ s ∈ cuts true, mass s = ∑ t ∈ cuts false, mass t :=
  sum_addContent_eq_of_sUnion_eq allSets.isSetSemiring _ _ (subset_univ _) (separated true)
    (subset_univ _) (separated false) ((covers true).trans (covers false).symm)

example (d : Bool) : ∑ s ∈ cuts d, mass s = ∞ := by
  let S : SemiringOfSets Point := ⟨univ, allSets.isSetSemiring⟩
  let square : S := ⟨grid, mem_univ _⟩
  rw [← mass.onGeneratedRing_eq_sum_of_sUnion S (S.inclusion square) (cuts d)
    (subset_univ _) (separated d) (covers d).symm,
    mass.onGeneratedRing_inclusion S square]
  change (∑ x ∈ grid, weight grid x) = ∞
  exact ENNReal.sum_eq_top.mpr ⟨(0, 0), by simp [grid], by simp [weight, grid]⟩

private def cells : Finset (Set Point) := grid.image fun x ↦ {x}

example : ∑ s ∈ cuts true, mass s = ∑ p ∈ cells, mass p := by
  apply sum_addContent_eq_of_sUnion_eq allSets.isSetSemiring _ _ (subset_univ _)
    (separated true) (subset_univ _)
  · intro s hs t ht hne
    simp only [cells, Finset.mem_coe, Finset.mem_image] at hs ht
    obtain ⟨x, _, rfl⟩ := hs
    obtain ⟨y, _, rfl⟩ := ht
    exact Set.disjoint_singleton.mpr (fun h ↦ hne (h ▸ rfl))
  rw [covers]
  ext p
  simp [cells]

example (d : Bool) : ∑ s ∈ insert ∅ (cuts d), mass s = ∑ s ∈ cuts d, mass s := by
  have h : ∅ ∉ cuts d := by
    have h₀ : ((0, 0) : Point) ∈ stripe d 0 := by simp [stripe, grid]
    have h₁ : ((1, 1) : Point) ∈ stripe d 1 := by simp [stripe, grid]
    simp only [cuts, Finset.mem_insert, Finset.mem_singleton]
    rintro (he | he)
    · rw [← he] at h₀
      exact h₀
    · rw [← he] at h₁
      exact h₁
  rw [Finset.sum_insert h, addContent_empty, zero_add]

private def stripes (d : Bool) : Finpartition (grid : Set Point) :=
  .ofErase (cuts d) (Finset.supIndep_iff_pairwiseDisjoint.mpr (separated d))
    ((Finset.sup_id_set_eq_sUnion _).trans (covers d))

example : ↑(stripes true ⊓ stripes false).parts ⊆ (univ : Set (Set Point)) :=
  allSets.isSetSemiring.parts_inf_subset (subset_univ _) (subset_univ _)

example (r c : ℤ) (hr : r ∈ Ico (0 : ℤ) 2) (hc : c ∈ Ico (0 : ℤ) 2) :
    {(r, c)} ∈ (stripes true ⊓ stripes false).parts := by
  have hp : (r, c) ∈ stripe true r ∩ stripe false c := by rw [stripe_inter r c hr hc]; simp
  have hm (d : Bool) (i : ℤ) (hi : i ∈ Ico (0 : ℤ) 2) (h : (r, c) ∈ stripe d i) :
      stripe d i ∈ (stripes d).parts := by
    apply Finset.mem_erase.mpr
    refine ⟨Set.nonempty_iff_ne_empty.mp ⟨_, h⟩, ?_⟩
    have : i = 0 ∨ i = 1 := by simp only [mem_Ico] at hi; omega
    rcases this with rfl | rfl <;> simp [cuts]
  exact (IsSetSemiring.mem_parts_inf_iff _ _).mpr
    ⟨singleton_ne_empty _, _, hm true r hr hp.1, _, hm false c hc hp.2, stripe_inter r c hr hc⟩
