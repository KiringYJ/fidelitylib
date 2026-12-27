/-
Copyright (c) 2022 Yaël Dillies, Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies, Bhavik Mehta
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Regularity.Chunk
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Energy

/-!
# Increment partition for Szemerédi Regularity Lemma

In the proof of Szemerédi Regularity Lemma, we need to partition each part of a starting partition
to increase the energy. This file defines the partition obtained by gluing the parts partitions
together (the *increment partition*) and shows that the energy globally increases.

This entire file is internal to the proof of Szemerédi Regularity Lemma.

## Main declarations

* `SzemerediRegularity.Refinement.increment`: glue the supplied chunks together.
* `SzemerediRegularity.Refinement.card_increment`: the exact size under the size hypothesis.
* `SzemerediRegularity.Refinement.energy_increment`: the uniform lower bound for the energy gain.

## Implementation notes

Edge densities exist only between nonempty finsets. The sums of squared edge densities over pairs
of parts are indexed by the finsets of pairs themselves, so that each pair carries the membership
from which the nonemptiness of its parts follows.

## TODO

Once ported to mathlib4, this file will be a great golfing ground for Heather's new tactic
`gcongr`.

## References

[Yaël Dillies, Bhavik Mehta, *Formalising Szemerédi’s Regularity Lemma in Lean*][srl_itp]
-/

@[expose] public section


open Finset Fintype SimpleGraph SzemerediRegularity

open scoped SzemerediRegularity.Positivity

variable {α : Type*} [Fintype α] [DecidableEq α] {P : Finpartition (univ : Finset α)}
  {G : SimpleGraph α} [DecidableRel G.Adj] {ε : ℝ}

namespace SzemerediRegularity.Refinement

variable (R : Refinement P G ε)

/-- The increment partition in Szemerédi's regularity lemma, obtained by combining
the chunks of `R`. Different refinements may produce different partitions. -/
def increment : Finpartition (univ : Finset α) :=
  P.bind fun _ hU ↦ R.chunk hU

open Finpartition

/-- The increment partition has a prescribed (very big) size in terms of the original partition. -/
theorem card_increment (hPα : #P.parts * 16 ^ #P.parts ≤ card α) (hPG : ¬P.IsUniform G ε) :
    #R.increment.parts = stepBound #P.parts := by
  have hPα' : stepBound #P.parts ≤ card α := by grw [← hPα, stepBound]; gcongr; simp
  have hparts := nonempty_of_not_uniform hPG
  have hm : chunkSize P hparts ≠ 0 :=
    (Nat.euclideanDiv_pos (stepBound_pos hparts.card_pos).ne' hPα').ne'
  rw [increment, card_bind]
  simp [card_chunk hm, stepBound]

theorem increment_isEquipartition : R.increment.IsEquipartition := by
  intro A B hA hB
  rw [mem_coe, increment, mem_bind] at hA hB
  obtain ⟨U, hU, hA⟩ := hA
  obtain ⟨V, hV, hB⟩ := hB
  exact (card_le_m_add_one_of_mem_chunk_parts hA).trans
    (Nat.succ_le_succ (m_le_card_of_mem_chunk_parts hB))

/-- The pairs of new parts lying in the two specified distinct parts of `P`. -/
def distinctPairs (x : {x // x ∈ P.parts.offDiag}) : Finset (Finset α × Finset α) :=
  (R.chunk (mem_offDiag.1 x.2).1).parts ×ˢ (R.chunk (mem_offDiag.1 x.2).2.1).parts

variable {R}

/-- The two finsets of a pair in `distinctPairs` are parts of chunks, hence nonempty. -/
private theorem nonempty_of_mem_distinctPairs {x : {x // x ∈ P.parts.offDiag}}
    {i : Finset α × Finset α} (hi : i ∈ R.distinctPairs x) : i.1.Nonempty ∧ i.2.Nonempty := by
  rw [distinctPairs, mem_product] at hi
  exact ⟨Finpartition.nonempty_of_mem_parts _ hi.1, Finpartition.nonempty_of_mem_parts _ hi.2⟩

private theorem distinctPairs_increment :
    P.parts.offDiag.attach.biUnion R.distinctPairs ⊆ R.increment.parts.offDiag := by
  rintro ⟨Ui, Vj⟩
  simp only [distinctPairs, increment, mem_offDiag, bind_parts, mem_biUnion, Prod.exists,
    mem_product, mem_attach, true_and, Subtype.exists, and_imp,
    mem_offDiag, forall_exists_index, Ne]
  refine fun U V hUV hUi hVj => ⟨⟨_, hUV.1, hUi⟩, ⟨_, hUV.2.1, hVj⟩, ?_⟩
  rintro rfl
  obtain ⟨i, hi⟩ := nonempty_of_mem_parts _ hUi
  exact hUV.2.2 (P.disjoint.elim_finset hUV.1 hUV.2.1 i (Finpartition.le _ hUi hi) <|
    Finpartition.le _ hVj hi)

private lemma pairwiseDisjoint_distinctPairs :
    (P.parts.offDiag.attach : Set {x // x ∈ P.parts.offDiag}).PairwiseDisjoint
      R.distinctPairs := by
  simp +unfoldPartialApp only [distinctPairs, Set.PairwiseDisjoint,
    Function.onFun, Finset.disjoint_left, mem_product]
  rintro ⟨⟨s₁, s₂⟩, hs⟩ _ ⟨⟨t₁, t₂⟩, ht⟩ _ hst ⟨u, v⟩ huv₁ huv₂
  rw [mem_offDiag] at hs ht
  obtain ⟨a, ha⟩ := Finpartition.nonempty_of_mem_parts _ huv₁.1
  obtain ⟨b, hb⟩ := Finpartition.nonempty_of_mem_parts _ huv₁.2
  exact hst <| Subtype.ext <| Prod.ext
    (P.disjoint.elim_finset hs.1 ht.1 a (Finpartition.le _ huv₁.1 ha) <|
      Finpartition.le _ huv₂.1 ha) <|
        P.disjoint.elim_finset hs.2.1 ht.2.1 b (Finpartition.le _ huv₁.2 hb) <|
          Finpartition.le _ huv₂.2 hb

variable [Nonempty α]

variable (R)

lemma le_sum_distinctPairs_edgeDensity_sq (x : {i // i ∈ P.parts.offDiag}) (hε₁ : ε ≤ 1)
    (hPα : #P.parts * 16 ^ #P.parts ≤ card α) (hPε : ↑100 ≤ ↑4 ^ #P.parts * ε ^ 5) :
    (G.edgeDensity x.1.1 x.1.2 (P.nonempty_of_mem_parts (mem_offDiag.1 x.2).1)
        (P.nonempty_of_mem_parts (mem_offDiag.1 x.2).2.1) : ℝ) ^ 2 +
      ((if G.IsUniform ε x.1.1 x.1.2 (P.nonempty_of_mem_parts (mem_offDiag.1 x.2).1)
          (P.nonempty_of_mem_parts (mem_offDiag.1 x.2).2.1) then 0 else ε ^ 4 / 3) - ε ^ 5 / 25) ≤
    (∑ i : ↥(R.distinctPairs x), (G.edgeDensity i.1.1 i.1.2
      (Finpartition.nonempty_of_mem_parts _ (mem_product.1 i.2).1)
      (Finpartition.nonempty_of_mem_parts _ (mem_product.1 i.2).2) : ℝ) ^ 2) /
        (16 : ℝ) ^ #P.parts := by
  rw [← add_sub_assoc, add_sub_right_comm]
  split_ifs with h
  · rw [add_zero]
    exact R.edgeDensity_chunk_uniform hPα hPε _ _
  · exact R.edgeDensity_chunk_not_uniform hPα hPε hε₁ (mem_offDiag.1 x.2).2.2 h

/-- The increment partition has energy greater than the original one by a known fixed amount. -/
theorem energy_increment (hP₇ : 7 ≤ #P.parts)
    (hPε : 100 ≤ 4 ^ #P.parts * ε ^ 5) (hPα : #P.parts * 16 ^ #P.parts ≤ card α)
    (hPG : ¬P.IsUniform G ε) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    ↑(P.energy G) + ε ^ 5 / 4 ≤ R.increment.energy G := by
  have hPne : P.parts.Nonempty := P.parts_nonempty univ_nonempty.ne_empty
  have hIne : R.increment.parts.Nonempty :=
    R.increment.parts_nonempty univ_nonempty.ne_empty
  have hcard := R.card_increment hPα hPG
  have hk : (0 : ℝ) < #P.parts := by positivity
  have hk2 : IsUnit ((#P.parts : ℝ) ^ 2) := (pow_pos hk 2).ne'.isUnit
  have hm2 : IsUnit (((#P.parts : ℝ) * 4 ^ #P.parts) ^ 2) :=
    (pow_pos (mul_pos hk (by positivity)) 2).ne'.isUnit
  -- The pairs of parts of the chunks of distinct parts of `P` are distinct parts of the increment.
  have hinj : ∑ x : P.parts.offDiag, ∑ i : ↥(R.distinctPairs x), (G.edgeDensity i.1.1 i.1.2
      (nonempty_of_mem_distinctPairs i.2).1 (nonempty_of_mem_distinctPairs i.2).2 : ℝ) ^ 2 ≤
      ∑ y : R.increment.parts.offDiag, (G.edgeDensity y.1.1 y.1.2
        (R.increment.nonempty_of_mem_parts (mem_offDiag.1 y.2).1)
        (R.increment.nonempty_of_mem_parts (mem_offDiag.1 y.2).2.1) : ℝ) ^ 2 := by
    rw [← Fintype.sum_sigma' fun (x : P.parts.offDiag) (i : ↥(R.distinctPairs x)) ↦
      (G.edgeDensity i.1.1 i.1.2 (nonempty_of_mem_distinctPairs i.2).1
        (nonempty_of_mem_distinctPairs i.2).2 : ℝ) ^ 2]
    refine sum_le_sum_of_injOn
      (fun xi ↦ ⟨xi.2.1, distinctPairs_increment (mem_biUnion.2 ⟨xi.1, mem_attach _ _, xi.2.2⟩)⟩)
      ?_ (subset_univ _) (fun _ _ ↦ le_rfl) fun _ _ _ ↦ sq_nonneg _
    rintro ⟨x, i⟩ - ⟨x', i'⟩ - h
    have hii' : i.1 = i'.1 := congrArg Subtype.val h
    obtain rfl : x = x' := by
      by_contra hxx'
      have := pairwiseDisjoint_distinctPairs (R := R) (mem_attach _ x)
        (mem_attach _ x') hxx'
      exact Finset.disjoint_left.1 this i.2 (hii' ▸ i'.2)
    obtain rfl : i = i' := Subtype.ext hii'
    rfl
  -- The non-uniform pairs of parts of `P`, counted among the pairs of distinct parts.
  have hnon : #(univ.filter fun x : P.parts.offDiag ↦ ¬G.IsUniform ε x.1.1 x.1.2
      (P.nonempty_of_mem_parts (mem_offDiag.1 x.2).1)
      (P.nonempty_of_mem_parts (mem_offDiag.1 x.2).2.1)) = #(P.nonUniforms G ε) := by
    refine card_bij (fun x _ ↦ x.1) (fun x hx ↦ ?_) (fun _ _ _ _ ↦ Subtype.ext) fun y hy ↦ ?_
    · obtain ⟨hu, hv, huv⟩ := mem_offDiag.1 x.2
      exact (mk_mem_nonUniforms _ _).2 ⟨hu, hv, huv, (mem_filter.1 hx).2⟩
    · obtain ⟨u, v⟩ := y
      obtain ⟨hu, hv, huv, h⟩ := (mk_mem_nonUniforms _ _).1 hy
      exact ⟨⟨(u, v), mem_offDiag.2 ⟨hu, hv, huv⟩⟩, mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩
  rw [Finpartition.IsUniform, not_le, Nat.mul_monus_one, ← offDiag_card] at hPG
  -- Each pair of distinct parts of `P` gains energy, and the non-uniform pairs gain more.
  have hsum : ∑ x : P.parts.offDiag, (G.edgeDensity x.1.1 x.1.2
        (P.nonempty_of_mem_parts (mem_offDiag.1 x.2).1)
        (P.nonempty_of_mem_parts (mem_offDiag.1 x.2).2.1) : ℝ) ^ 2 + #P.parts ^ 2 * (ε ^ 5 / 4) ≤
      ∑ x : P.parts.offDiag, (∑ i : ↥(R.distinctPairs x), (G.edgeDensity i.1.1 i.1.2
        (nonempty_of_mem_distinctPairs i.2).1 (nonempty_of_mem_distinctPairs i.2).2 : ℝ) ^ 2) /
          (16 : ℝ) ^ #P.parts := by
    calc
      _ ≤ ∑ x : P.parts.offDiag, (G.edgeDensity x.1.1 x.1.2
            (P.nonempty_of_mem_parts (mem_offDiag.1 x.2).1)
            (P.nonempty_of_mem_parts (mem_offDiag.1 x.2).2.1) : ℝ) ^ 2 +
          (#(P.nonUniforms G ε) * (ε ^ 4 / 3) - #P.parts.offDiag * (ε ^ 5 / 25)) := by
        gcongr
        calc
          _ = ((6 : ℝ) / 7 * #P.parts ^ 2) * ε ^ 5 * ((7 : ℝ) / 24) := by ring
          _ ≤ #P.parts.offDiag * ε ^ 5 * ((22 : ℝ) / 75) := by
              gcongr ?_ * _ * ?_
              · rw [← mul_div_right_comm₀, div_le_iff₀ (by simp), offDiag_card]
                norm_cast
                rw [Nat.monus_mul]
                refine Nat.le_monus_of_add_le' ?_
                nlinarith
              · norm_num
          _ = (#P.parts.offDiag * ε * (ε ^ 4 / 3) - #P.parts.offDiag * (ε ^ 5 / 25)) := by ring
          _ ≤ (#(P.nonUniforms G ε) * (ε ^ 4 / 3) - #P.parts.offDiag * (ε ^ 5 / 25)) := by
              gcongr
      _ = ∑ x : P.parts.offDiag, ((G.edgeDensity x.1.1 x.1.2
            (P.nonempty_of_mem_parts (mem_offDiag.1 x.2).1)
            (P.nonempty_of_mem_parts (mem_offDiag.1 x.2).2.1) : ℝ) ^ 2 +
          ((if G.IsUniform ε x.1.1 x.1.2 (P.nonempty_of_mem_parts (mem_offDiag.1 x.2).1)
            (P.nonempty_of_mem_parts (mem_offDiag.1 x.2).2.1) then (0 : ℝ) else ε ^ 4 / 3) -
              ε ^ 5 / 25)) := by
        rw [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, sum_ite, sum_const_zero,
          zero_add, sum_const, nsmul_eq_mul, hnon, card_univ, Fintype.card_coe]
      _ ≤ _ := sum_le_sum fun i _ ↦ R.le_sum_distinctPairs_edgeDensity_sq i hε₁ hPα hPε
  rw [P.coe_energy G hPne, R.increment.coe_energy G hIne]
  calc
    _ = (∑ x : P.parts.offDiag, (G.edgeDensity x.1.1 x.1.2
          (P.nonempty_of_mem_parts (mem_offDiag.1 x.2).1)
          (P.nonempty_of_mem_parts (mem_offDiag.1 x.2).2.1) : ℝ) ^ 2 +
            #P.parts ^ 2 * (ε ^ 5 / 4)) / (#P.parts : ℝ) ^ 2 := by
      rw [add_div, mul_div_cancel_left₀]
    _ ≤ (∑ x : P.parts.offDiag, (∑ i : ↥(R.distinctPairs x), (G.edgeDensity i.1.1 i.1.2
          (nonempty_of_mem_distinctPairs i.2).1 (nonempty_of_mem_distinctPairs i.2).2 : ℝ) ^ 2) /
            (16 : ℝ) ^ #P.parts) / (#P.parts : ℝ) ^ 2 := by gcongr
    _ = (∑ x : P.parts.offDiag, ∑ i : ↥(R.distinctPairs x), (G.edgeDensity i.1.1 i.1.2
          (nonempty_of_mem_distinctPairs i.2).1 (nonempty_of_mem_distinctPairs i.2).2 : ℝ) ^ 2) /
            ((#P.parts : ℝ) * 4 ^ #P.parts) ^ 2 := by
      have h4 : ((#P.parts : ℝ) * 4 ^ #P.parts) ^ 2 = #P.parts ^ 2 * 16 ^ #P.parts := by
        rw [mul_pow, ← pow_mul, show (16 : ℝ) = 4 ^ 2 by norm_num, ← pow_mul]
        ring
      simp only [h4, div_eq_mul_inv₀, sum_mul, mul_inv_rev₀, mul_assoc]
    _ ≤ (∑ y : R.increment.parts.offDiag, (G.edgeDensity y.1.1 y.1.2
          (R.increment.nonempty_of_mem_parts (mem_offDiag.1 y.2).1)
          (R.increment.nonempty_of_mem_parts (mem_offDiag.1 y.2).2.1) : ℝ) ^ 2) /
            ((#P.parts : ℝ) * 4 ^ #P.parts) ^ 2 := by gcongr
    _ = _ := by simp only [hcard, coe_stepBound]

end SzemerediRegularity.Refinement
