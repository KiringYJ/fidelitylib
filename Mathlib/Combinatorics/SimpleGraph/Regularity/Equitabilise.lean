/-
Copyright (c) 2022 Yaël Dillies, Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies, Bhavik Mehta
-/
module

public import Mathlib.Data.Nat.Monus.Lemmas
public import Mathlib.Algebra.Order.Ring.Canonical
public import Mathlib.Order.Partition.Equipartition

/-!
# Equitabilising a partition

This file allows to blow partitions up into parts of controlled size. Given a partition `P` and
`a b m : ℕ` with `m > 0`, we seek a partition `Q` with `a` parts of size `m` and `b` parts of size
`m + 1` such that all parts of `P` are "as close as possible" to unions of parts of `Q`. By
"as close as possible", we mean that each part of `P` can be written as the union of some parts of
`Q` along with at most `m` other elements.

## Main declarations

* `Finpartition.IsEquitabilisation`: prescribed sizes and approximate refinement.
* `Finpartition.exists_equitabilisation`: any feasible size equation admits such a partition.
* `Finpartition.exists_equipartition_card_eq`: We can find equipartitions of arbitrary size.

## References

[Yaël Dillies, Bhavik Mehta, *Formalising Szemerédi’s Regularity Lemma in Lean*][srl_itp]
-/

@[expose] public section


open Finset Nat

namespace Finpartition

variable {α : Type*} [DecidableEq α] {s t : Finset α} {m n a b : ℕ} {P : Finpartition s}

/-- A partition `Q` with prescribed part sizes that almost refines `P`. The new parts
contained in each old part cover all but at most `m` of its elements. For `m = 0` the
new parts are singletons and `a` carries no information. -/
structure IsEquitabilisation (P Q : Finpartition s) (a b m : ℕ) : Prop where
  size : a * m + b * (m + 1) = #s
  card_eq : ∀ x ∈ Q.parts, #x = m ∨ #x = m + 1
  remainder_le : ∀ x ∈ P.parts, #(x \ {y ∈ Q.parts | y ⊆ x}.biUnion id) ≤ m
  card_big : #{x ∈ Q.parts | #x = m + 1} = b

variable (P) in
/-- Every feasible size equation admits an equitabilisation. -/
theorem exists_equitabilisation (hs : a * m + b * (m + 1) = #s) :
    ∃ Q : Finpartition s, P.IsEquitabilisation Q a b m := by
  -- Get rid of the easy case `m = 0`
  obtain rfl | m_pos := m.eq_zero_or_pos
  · refine ⟨⊥, hs, by simp, ?_, by simpa [Finset.filter_true_of_mem] using hs.symm⟩
    simp only [le_zero_iff, card_eq_zero, mem_biUnion, mem_filter, id,
      and_assoc, sdiff_eq_empty_iff_subset, subset_iff]
    exact fun x hx a ha =>
      ⟨{a}, mem_map_of_mem _ (P.le hx ha), singleton_subset_iff.2 ha, mem_singleton_self _⟩
  -- Prove the case `m > 0` by strong induction on `s`
  induction s using Finset.strongInduction generalizing a b with | H s ih => _
  -- If `a = b = 0`, then `s = ∅` and we can partition into zero parts
  by_cases hab : a = 0 ∧ b = 0
  · -- Rewrite using `← bot_eq_empty` because we have theorems about `Finpartition ⊥`,
    -- and nothing about `Finpartition ∅`, even though they are defeq in this case.
    -- TODO: specialize the `Finpartition ⊥` lemmas to `Finpartition ∅`?
    simp only [hab.1, hab.2, add_zero, zero_mul, eq_comm, card_eq_zero, ← bot_eq_empty] at hs
    subst hs
    exact ⟨Finpartition.empty _, by simp [hab.1, hab.2], by simp,
      by simp [Unique.eq_default P, -bot_eq_empty], by simp [hab.2]⟩
  simp_rw [not_and_or, ← Ne.eq_def, ← pos_iff_ne_zero] at hab
  -- `n` will be the size of the smallest part
  set n := if 0 < a then m else m + 1 with hn
  -- Some easy facts about it
  obtain ⟨hn₀, hn₁, hn₂, hn₃⟩ : 0 < n ∧ n ≤ m + 1 ∧ n ≤ a * m + b * (m + 1) ∧
      ite (0 < a) (a ∸ 1) a * m + ite (0 < a) b (b ∸ 1) * (m + 1) = #s ∸ n := by
    rw [hn, ← hs]
    split_ifs with h <;> rw [Nat.monus_mul, one_mul]
    · refine ⟨m_pos, le_succ _, le_add_right (Nat.le_mul_of_pos_left _ ‹0 < a›), ?_⟩
      rw [Nat.monus_add_eq_add_monus (Nat.le_mul_of_pos_left _ h)]
    · refine ⟨succ_pos', le_rfl,
        le_add_left (Nat.le_mul_of_pos_left _ <| hab.resolve_left ‹¬0 < a›), ?_⟩
      rw [← Nat.add_monus_assoc (Nat.le_mul_of_pos_left _ <| hab.resolve_left ‹¬0 < a›)]
  /- Remove a set of size `n` and apply the induction hypothesis on its complement.
    Use any such subset if every old part has at most `m` vertices. Otherwise remove
    it from a single part of size at least `m + 1`. -/
  by_cases! h : ∀ u ∈ P.parts, #u < m + 1
  · obtain ⟨t, hts, htn⟩ := exists_subset_card_eq (hn₂.trans_eq hs)
    have ht : t.Nonempty := by rwa [← card_pos, htn]
    have hcard : ite (0 < a) (a ∸ 1) a * m + ite (0 < a) b (b ∸ 1) * (m + 1) = #(s \ t) := by
      rw [card_sdiff_of_subset ‹t ⊆ s›, htn, hn₃]
    obtain ⟨R, -, hR₁, _, hR₃⟩ :=
      @ih (s \ t) (sdiff_ssubset hts ‹t.Nonempty›) (if 0 < a then a ∸ 1 else a)
        (if 0 < a then b else b ∸ 1) (P.avoid t) hcard
    refine ⟨R.extend ht.ne_empty sdiff_disjoint (sdiff_sup_cancel hts), hs, ?_, ?_, ?_⟩
    · simp only [extend_parts, mem_insert, forall_eq_or_imp, and_iff_left hR₁, htn, hn]
      exact ite_eq_or_eq _ _ _
    · exact fun x hx => (card_le_card sdiff_subset).trans (Nat.lt_succ_iff.1 <| h _ hx)
    simp_rw [extend_parts, filter_insert, htn, n, m.succ_ne_self.symm.ite_eq_right_iff]
    split_ifs with ha
    · rw [hR₃, ite_eq_left ha]
    rw [card_insert_of_notMem, hR₃, ite_eq_right ha, Nat.monus_add_cancel_of_le]
    · exact hab.resolve_left ha
    · intro H; exact ht.ne_empty (le_sdiff_right.1 <| R.le <| filter_subset _ _ H)
  obtain ⟨u, hu₁, hu₂⟩ := h
  obtain ⟨t, htu, htn⟩ := exists_subset_card_eq (hn₁.trans hu₂)
  have ht : t.Nonempty := by rwa [← card_pos, htn]
  have hcard : ite (0 < a) (a ∸ 1) a * m + ite (0 < a) b (b ∸ 1) * (m + 1) = #(s \ t) := by
    rw [card_sdiff_of_subset (htu.trans <| P.le hu₁), htn, hn₃]
  obtain ⟨R, -, hR₁, hR₂, hR₃⟩ :=
    @ih (s \ t) (sdiff_ssubset (htu.trans <| P.le hu₁) ht) (if 0 < a then a ∸ 1 else a)
      (if 0 < a then b else b ∸ 1) (P.avoid t) hcard
  refine
    ⟨R.extend ht.ne_empty sdiff_disjoint (sdiff_sup_cancel <| htu.trans <| P.le hu₁),
      hs, ?_, ?_, ?_⟩
  · simp only [mem_insert, forall_eq_or_imp, extend_parts, and_iff_left hR₁, htn, hn]
    exact ite_eq_or_eq _ _ _
  · conv in _ ∈ _ => rw [← insert_erase hu₁]
    simp only [mem_insert, forall_eq_or_imp, extend_parts]
    refine ⟨?_, fun x hx => (card_le_card ?_).trans <| hR₂ x ?_⟩
    · simp only [filter_insert, ite_eq_left htu, biUnion_insert, id]
      obtain rfl | hut := eq_or_ne u t
      · rw [sdiff_eq_empty_iff_subset.2 subset_union_left]
        exact bot_le
      refine
        (card_le_card fun i => ?_).trans
          (hR₂ (u \ t) <| P.mem_avoid.2 ⟨u, hu₁, fun i => hut <| i.antisymm htu, rfl⟩)
      simpa using fun hi₁ hi₂ hi₃ =>
        ⟨⟨hi₁, hi₂⟩, fun x hx hx' => hi₃ _ hx <| hx'.trans sdiff_subset⟩
    · apply sdiff_subset_sdiff Subset.rfl (biUnion_subset_biUnion_of_subset_left _ _)
      exact filter_subset_filter _ (subset_insert _ _)
    simp only [avoid, ofErase, mem_erase, mem_image, bot_eq_empty]
    exact
      ⟨(nonempty_of_mem_parts _ <| mem_of_mem_erase hx).ne_empty, _, mem_of_mem_erase hx,
        (disjoint_of_subset_right htu <|
            P.disjoint (mem_of_mem_erase hx) hu₁ <| ne_of_mem_erase hx).sdiff_eq_left⟩
  simp only [extend_parts, filter_insert, htn, hn, m.succ_ne_self.symm.ite_eq_right_iff]
  split_ifs with h
  · rw [hR₃, ite_eq_left h]
  · rw [card_insert_of_notMem, hR₃, ite_eq_right h, Nat.monus_add_cancel_of_le (hab.resolve_left h)]
    intro H; exact ht.ne_empty (le_sdiff_right.1 <| R.le <| filter_subset _ _ H)

namespace IsEquitabilisation

variable {Q : Finpartition s} (h : P.IsEquitabilisation Q a b m)

include h

theorem isEquipartition : Q.IsEquipartition :=
  Set.equitableOn_iff_exists_eq_eq_add_one.2 ⟨m, h.card_eq⟩

theorem card_small (hm : m ≠ 0) : #{u ∈ Q.parts | #u = m} = a := by
  refine (mul_eq_mul_right_iff.1 <| (add_left_inj (b * (m + 1))).1 ?_).resolve_right hm
  rw [h.size, ← Q.sum_card_parts]
  have hunion : Q.parts = {u ∈ Q.parts | #u = m} ∪ {u ∈ Q.parts | #u = m + 1} := by
    rw [← filter_or, filter_true_of_mem]
    exact h.card_eq
  nth_rw 2 [hunion]
  rw [sum_union, sum_const_nat fun x hx => (mem_filter.1 hx).2,
    sum_const_nat fun x hx => (mem_filter.1 hx).2, h.card_big]
  refine disjoint_filter_filter' _ _ ?_
  intro x ha hb i hi
  exact (succ_ne_self m) ((hb i hi).symm.trans (ha i hi))

theorem card_parts (hm : m ≠ 0) : #Q.parts = a + b := by
  rw [← filter_true_of_mem h.card_eq, filter_or, card_union_of_disjoint,
    h.card_small hm, h.card_big]
  aesop (add norm disjoint_filter)

end IsEquitabilisation

variable (s)

/-- We can find equipartitions of arbitrary size. -/
theorem exists_equipartition_card_eq (hn : n ≠ 0) (hs : n ≤ #s) :
    ∃ P : Finpartition s, P.IsEquipartition ∧ #P.parts = n := by
  rw [← pos_iff_ne_zero] at hn
  let q := Nat.euclideanDiv #s n hn.ne'
  have hq : q ≠ 0 := (Nat.euclideanDiv_pos hn.ne' hs).ne'
  have : (n ∸ #s % n) * q + #s % n * (q + 1) = #s := by
    rw [Nat.monus_mul, mul_add, ← add_assoc,
      Nat.monus_add_cancel_of_le (Nat.mul_le_mul_right _ (mod_lt _ hn).le), mul_one]
    exact Nat.euclideanDiv_mul_add_mod _ _ hn.ne'
  obtain ⟨Q, hQ⟩ :=
    (indiscrete (card_pos.1 <| hn.trans_le hs).ne_empty).exists_equitabilisation this
  exact ⟨Q, hQ.isEquipartition, (hQ.card_parts hq).trans
    (Nat.monus_add_cancel_of_le (mod_lt _ hn).le)⟩

end Finpartition
