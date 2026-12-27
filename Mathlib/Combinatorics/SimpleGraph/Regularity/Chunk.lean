/-
Copyright (c) 2022 Yaël Dillies, Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies, Bhavik Mehta
-/
module

public import Mathlib.Data.Nat.Monus.Lemmas
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Equitabilise
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform

/-!
# Chunk of the increment partition for Szemerédi Regularity Lemma

In the proof of Szemerédi Regularity Lemma, we need to partition each part of a starting partition
to increase the energy. This file defines those partitions of parts and shows that they locally
increase the energy.

This entire file is internal to the proof of Szemerédi Regularity Lemma.

## Main declarations

* `SzemerediRegularity.Refinement`: one coherent family of cuts and a certified partition
  of each part of the starting partition.
* `SzemerediRegularity.Refinement.star`: the pieces contained in a cut.
* `SzemerediRegularity.Refinement.edgeDensity_chunk_uniform`: a lower bound for all pairs
  of chunks.
* `SzemerediRegularity.Refinement.edgeDensity_chunk_not_uniform`: a stronger lower bound
  for nonuniform pairs.

## Implementation notes

Edge densities exist only between nonempty finsets. Sums of edge densities over the pairs of a
finset of pairs of parts are indexed by that finset itself, so that each pair carries the
membership from which the nonemptiness of its parts follows.

## TODO

Once ported to mathlib4, this file will be a great golfing ground for Heather's new tactic
`gcongr`.

## References

[Yaël Dillies, Bhavik Mehta, *Formalising Szemerédi’s Regularity Lemma in Lean*][srl_itp]
-/

@[expose] public section


open Finpartition Finset Fintype Rel Nat
open scoped SzemerediRegularity.Positivity

namespace SzemerediRegularity

variable {α : Type*} [Fintype α] [DecidableEq α] {P : Finpartition (univ : Finset α)}
  {G : SimpleGraph α} [DecidableRel G.Adj] {ε : ℝ} {U V : Finset α}

local notation3 (prettyPrint := false) "m" => chunkSize P

/-! ### Partitions of the individual blocks -/

/-- Data for one step in Szemerédi's regularity argument. Each chunk almost refines the
atoms of the indicated cuts. The same chunks determine the stars and the increment.
The prescribed counts sum to `4 ^ #P.parts`, even when the small size is zero and
only the large parts can occur. -/
structure Refinement (P : Finpartition (univ : Finset α)) (G : SimpleGraph α)
    [DecidableRel G.Adj] (ε : ℝ) where
  equipartition : P.IsEquipartition
  /-- The paired cuts used for atomization. -/
  witnesses : P.NonuniformCuts G ε
  /-- The chosen partition of each block of `P`. -/
  chunk : ∀ {U : Finset α}, U ∈ P.parts → Finpartition U
  chunk_spec : ∀ {U} (hU : U ∈ P.parts), ∃ a b, a + b = 4 ^ #P.parts ∧
    (atomise U (witnesses.cuts U)).IsEquitabilisation (chunk hU) a b (chunkSize P ⟨U, hU⟩)

/-- Any coherent family of cuts can be used to construct a refinement. -/
theorem exists_refinement (hP : P.IsEquipartition) (W : P.NonuniformCuts G ε) :
    ∃ R : Refinement P G ε, R.witnesses = W := by
  have hex : ∀ U, ∀ hU : U ∈ P.parts, ∃ Q : Finpartition U, ∃ a b, a + b = 4 ^ #P.parts ∧
      (atomise U (W.cuts U)).IsEquitabilisation Q a b (chunkSize P ⟨U, hU⟩) := by
    intro U hU
    have hp : P.parts.Nonempty := ⟨U, hU⟩
    by_cases hu : #U = m * 4 ^ #P.parts +
        (Nat.euclideanDiv (card α) #P.parts hp.card_pos.ne' ∸ m * 4 ^ #P.parts)
    · obtain ⟨Q, hQ⟩ := (atomise U (W.cuts U)).exists_equitabilisation (card_aux₁ hp hu)
      refine ⟨Q, _, _, ?_, hQ⟩
      exact Nat.monus_add_cancel_of_le (le_of_lt (a_add_one_le_four_pow_parts_card hp))
    · obtain ⟨Q, hQ⟩ := (atomise U (W.cuts U)).exists_equitabilisation (card_aux₂ hP hU hu)
      refine ⟨Q, _, _, ?_, hQ⟩
      exact Nat.monus_add_cancel_of_le (a_add_one_le_four_pow_parts_card hp)
  choose Q hQ using hex
  exact ⟨⟨hP, W, fun {_} hu ↦ Q _ hu, fun {_} hu ↦ hQ _ hu⟩, rfl⟩

namespace Refinement

variable {R : Refinement P G ε} {hU : U ∈ P.parts} {s : Finset α}
  {𝒜 : Finset (Finset α)} {hU₀ : U.Nonempty} {hV₀ : V.Nonempty}

/-- The parts of the chunk of `U` contained in its cut against `V`. -/
def star (R : Refinement P G ε) (h : (U, V) ∈ P.nonUniforms G ε) : Finset (Finset α) :=
  {A ∈ (R.chunk (left_mem_of_mem_nonUniforms h)).parts | A ⊆ R.witnesses.cut h}

theorem biUnion_star_subset_cut (R : Refinement P G ε) (h : (U, V) ∈ P.nonUniforms G ε) :
    (R.star h).biUnion id ⊆ R.witnesses.cut h :=
  biUnion_subset_iff_forall_subset.2 fun _ hA => (mem_filter.1 hA).2

theorem star_subset_chunk {h : (U, V) ∈ P.nonUniforms G ε} :
    R.star h ⊆ (R.chunk (left_mem_of_mem_nonUniforms h)).parts :=
  filter_subset _ _

private theorem card_cut_sdiff_biUnion_star (R : Refinement P G ε)
    (h : (U, V) ∈ P.nonUniforms G ε) :
    #(R.witnesses.cut h \ (R.star h).biUnion id) ≤
      2 ^ (#P.parts ∸ 1) * chunkSize P ⟨U, left_mem_of_mem_nonUniforms h⟩ := by
  have hU := left_mem_of_mem_nonUniforms h
  have hX := R.witnesses.cut_mem_cuts h
  have q : R.witnesses.cut h \ (R.star h).biUnion id ⊆
      {B ∈ (atomise U (R.witnesses.cuts U)).parts |
        B ⊆ R.witnesses.cut h ∧ B.Nonempty}.biUnion
        fun B => B \ {A ∈ (R.chunk hU).parts | A ⊆ B}.biUnion id := by
    intro x hx
    rw [← biUnion_filter_atomise hX (R.witnesses.isWitness h).left_subset, star, mem_sdiff,
      mem_biUnion] at hx
    simp only [not_exists, mem_biUnion, and_imp, mem_filter,
      not_and, mem_sdiff, id, mem_sdiff] at hx ⊢
    obtain ⟨⟨B, hB₁, hB₂⟩, hx⟩ := hx
    exact ⟨B, hB₁, hB₂, fun A hA AB => hx A hA <| AB.trans hB₁.2.1⟩
  apply (card_le_card q).trans (card_biUnion_le.trans _)
  trans ∑ B ∈ (atomise U (R.witnesses.cuts U)).parts with B ⊆ R.witnesses.cut h ∧ B.Nonempty, m
  · obtain ⟨_, _, _, hQ⟩ := R.chunk_spec hU
    exact sum_le_sum fun B hB ↦ hQ.remainder_le B (filter_subset _ _ hB)
  grw [sum_const, smul_eq_mul, card_filter_atomise_le_two_pow (s := U) hX,
    R.witnesses.card_cuts_le]

private theorem one_sub_eps_mul_card_cut_le_card_star (R : Refinement P G ε)
    (h : (U, V) ∈ P.nonUniforms G ε) (hPε : ↑100 ≤ ↑4 ^ #P.parts * ε ^ 5)
    (hε₁ : ε ≤ 1) :
    (1 - ε / 10) * #(R.witnesses.cut h) ≤ #((R.star h).biUnion id) := by
  have hU := left_mem_of_mem_nonUniforms h
  have hU₀ := P.nonempty_of_mem_parts hU
  have hP₁ : 0 < #P.parts := Finset.card_pos.2 ⟨_, hU⟩
  have hε₀ : 0 < ε := eps_pos hPε
  have : (↑2 ^ #P.parts : ℝ) * m / (#U : ℝ) / ε ≤ ε / 10 := by
    rw [div_le_iff₀' hε₀]
    refine le_of_mul_le_mul_left ?_ (pow_pos zero_lt_two #P.parts)
    calc
      ↑2 ^ #P.parts * ((↑2 ^ #P.parts * m : ℝ) / (#U : ℝ)) =
          ((2 : ℝ) * 2) ^ #P.parts * m / (#U : ℝ) := by
        rw [mul_pow, ← mul_div_assoc₀, mul_assoc]
      _ = (4 : ℝ) ^ #P.parts * m / (#U : ℝ) := by norm_num
      _ ≤ 1 := div_le_one_of_le₀ (pow_mul_m_le_card_part R.equipartition hU) (cast_nonneg _)
      _ ≤ ↑2 ^ #P.parts * ε ^ 2 / 10 := by
        refine (one_le_sq_iff₀ <| by positivity).1 ?_
        rw [div_pow₀, mul_pow, pow_right_comm, ← pow_mul ε, one_le_div (by positivity)]
        calc
          (↑10 ^ 2) = 100 := by norm_num
          _ ≤ ↑4 ^ #P.parts * ε ^ 5 := hPε
          _ ≤ ↑4 ^ #P.parts * ε ^ 4 := by
            gcongr _ * ?_
            exact pow_le_pow_of_le_one (by sz_positivity) hε₁ (by decide)
          _ = (↑2 ^ 2) ^ #P.parts * ε ^ (2 * 2) := by norm_num
      _ = ↑2 ^ #P.parts * (ε * (ε / 10)) := by rw [mul_div_assoc₀, sq, mul_div_assoc₀]
  rw [div_div₀] at this
  calc
    (↑1 - ε / 10) * #(R.witnesses.cut h) ≤
        (↑1 - (2 : ℝ) ^ #P.parts * m / (#U * ε)) * #(R.witnesses.cut h) := by gcongr
    _ = (#(R.witnesses.cut h) : _root_.Real) -
        (2 : ℝ) ^ #P.parts * m / (#U * ε) * #(R.witnesses.cut h) := by
      rw [sub_mul, one_mul]
    _ ≤ (#(R.witnesses.cut h) : _root_.Real) - (2 : ℝ) ^ (#P.parts ∸ 1) * m := by
      refine sub_le_sub_left ?_ _
      have : (2 : ℝ) ^ #P.parts = ↑2 ^ (#P.parts ∸ 1) * 2 := by
        rw [← _root_.pow_succ, Nat.monus_add_cancel_of_le (succ_le_iff.2 hP₁)]
      rw [← mul_div_right_comm₀, this, mul_right_comm _ (2 : ℝ), mul_assoc, le_div_iff₀]
      · gcongr _ * ?_
        exact (R.witnesses.isWitness h).left_card.trans
          (le_mul_of_one_le_left (cast_nonneg _) one_le_two)
      have := Finset.card_pos.mpr (P.nonempty_of_mem_parts hU)
      sz_positivity
    _ ≤ #((R.star h).biUnion id) := by
      rw [sub_le_comm, ←
        cast_monus (card_le_card <| R.biUnion_star_subset_cut h), ←
        card_sdiff_of_subset (R.biUnion_star_subset_cut h)]
      exact mod_cast R.card_cut_sdiff_biUnion_star h

/-! ### Sizes of chunks and stars -/

theorem card_chunk (hm : m ≠ 0) : #(R.chunk hU).parts = 4 ^ #P.parts := by
  obtain ⟨_, _, hab, hQ⟩ := R.chunk_spec hU
  exact (hQ.card_parts hm).trans hab

theorem card_eq_of_mem_parts_chunk (hs : s ∈ (R.chunk hU).parts) :
    #s = m ∨ #s = m + 1 := by
  obtain ⟨_, _, _, hQ⟩ := R.chunk_spec hU
  exact hQ.card_eq s hs

theorem m_le_card_of_mem_chunk_parts (hs : s ∈ (R.chunk hU).parts) : m ≤ #s :=
  (card_eq_of_mem_parts_chunk hs).elim ge_of_eq fun i => by simp [i]

theorem card_le_m_add_one_of_mem_chunk_parts (hs : s ∈ (R.chunk hU).parts) : #s ≤ m + 1 :=
  (card_eq_of_mem_parts_chunk hs).elim (fun i => by simp [i]) fun i => i.le

theorem card_biUnion_star_le_m_add_one_card_star_mul {h : (U, V) ∈ P.nonUniforms G ε} :
    (#((R.star h).biUnion id) : ℝ) ≤
      #(R.star h) * (chunkSize P ⟨U, left_mem_of_mem_nonUniforms h⟩ + 1) :=
  mod_cast card_biUnion_le_card_mul _ _ _ fun _ hs =>
    card_le_m_add_one_of_mem_chunk_parts <| star_subset_chunk hs

/-- The stars of a nonuniform pair of parts are nonempty. -/
private theorem biUnion_star_nonempty (R : Refinement P G ε) (h : (U, V) ∈ P.nonUniforms G ε)
    (hPε : ↑100 ≤ ↑4 ^ #P.parts * ε ^ 5) (hε₁ : ε ≤ 1) : ((R.star h).biUnion id).Nonempty := by
  have hε₀ : 0 < ε := eps_pos hPε
  have hc := R.one_sub_eps_mul_card_cut_le_card_star h hPε hε₁
  have hW : (0 : ℝ) < #(R.witnesses.cut h) :=
    Nat.cast_pos.2 (R.witnesses.isWitness h).left_nonempty.card_pos
  rw [← card_pos, ← Nat.cast_pos (α := ℝ)]
  refine lt_of_lt_of_le (mul_pos ?_ hW) hc
  linarith

private theorem star_nonempty (R : Refinement P G ε) (h : (U, V) ∈ P.nonUniforms G ε)
    (hPε : ↑100 ≤ ↑4 ^ #P.parts * ε ^ 5) (hε₁ : ε ≤ 1) : (R.star h).Nonempty := by
  obtain ⟨A, hA, -⟩ := biUnion_nonempty.1 (R.biUnion_star_nonempty h hPε hε₁)
  exact ⟨A, hA⟩

/-! ### Density estimates -/

private theorem le_sum_card_subset_chunk_parts (h𝒜 : 𝒜 ⊆ (R.chunk hU).parts) (hs : s ∈ 𝒜) :
    (#𝒜 : ℝ) * #s * ((m : ℝ) / (m + 1 : ℝ)) ≤ #(𝒜.sup id) := by
  rw [← mul_div_assoc₀, div_le_iff₀ coe_m_add_one_pos, mul_right_comm]
  gcongr
  · rw [← (ofSubset _ h𝒜 rfl).sum_card_parts, ofSubset_parts, ← cast_mul, cast_le]
    exact card_nsmul_le_sum _ _ _ fun x hx => m_le_card_of_mem_chunk_parts <| h𝒜 hx
  · exact mod_cast card_le_m_add_one_of_mem_chunk_parts (h𝒜 hs)

private theorem sum_card_subset_chunk_parts_le (m_pos : (0 : ℝ) < m)
    (h𝒜 : 𝒜 ⊆ (R.chunk hU).parts) (hs : s ∈ 𝒜) :
    (#(𝒜.sup id) : ℝ) ≤ #𝒜 * #s * ((m + 1 : ℝ) / (m : ℝ)) := by
  rw [sup_eq_biUnion, ← mul_div_assoc₀, le_div_iff₀ m_pos, mul_right_comm]
  gcongr
  · norm_cast
    refine card_biUnion_le_card_mul _ _ _ fun x hx => ?_
    apply card_le_m_add_one_of_mem_chunk_parts (h𝒜 hx)
  · exact mod_cast m_le_card_of_mem_chunk_parts (h𝒜 hs)

private theorem one_sub_le_m_div_m_add_one_sq [Nonempty α]
    (hPα : #P.parts * 16 ^ #P.parts ≤ card α) (hPε : ↑100 ≤ ↑4 ^ #P.parts * ε ^ 5) :
    ↑1 - ε ^ 5 / ↑50 ≤ ((m : ℝ) / (m + 1 : ℝ)) ^ 2 := by
  have : (m : ℝ) / (m + 1 : ℝ) = 1 - 1 / (m + 1 : ℝ) := by
    rw [one_sub_div, add_sub_cancel_right]
  rw [this, sub_sq, one_pow, mul_one]
  refine le_trans ?_ (le_add_of_nonneg_right <| sq_nonneg _)
  rw [sub_le_sub_iff_left, ← le_div_iff₀' (show (0 : ℝ) < 2 by simp), div_div₀,
    one_div_le coe_m_add_one_pos, one_div_div₀]
  · refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
    norm_num
    apply hundred_div_ε_pow_five_le_m hPα hPε
  sz_positivity

private theorem m_add_one_div_m_le_one_add [Nonempty α]
    (hPα : #P.parts * 16 ^ #P.parts ≤ card α) (hPε : ↑100 ≤ ↑4 ^ #P.parts * ε ^ 5) (hε₁ : ε ≤ 1) :
    (Checked.div ((m : ℝ) + 1) m (Nat.cast_pos.2 (m_pos hPα)).ne'.isUnit) ^ 2 ≤
      ↑1 + ε ^ 5 / 49 := by
  have : 0 ≤ ε := by sz_positivity
  have hε₀ : 0 < ε := eps_pos hPε
  have hm₀ : (0 : ℝ) < m := Nat.cast_pos.2 (m_pos hPα)
  rw [same_add_div]
  calc
    _ ≤ (1 + ε ^ 5 / 100) ^ 2 := by
      have h : (1 : ℝ) / (m : ℝ) ≤ ε ^ 5 / 100 := calc
        (1 : ℝ) / (m : ℝ) ≤ 1 / (100 / ε ^ 5) :=
          one_div_le_one_div_of_le (by sz_positivity) (hundred_div_ε_pow_five_le_m hPα hPε)
        _ = ε ^ 5 / 100 := one_div_div₀
      have : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
      gcongr
    _ = 1 + ε ^ 5 * (50⁻¹ + ε ^ 5 / 10000) := by ring
    _ ≤ 1 + ε ^ 5 * (50⁻¹ + 1 ^ 5 / 10000) := by gcongr
    _ ≤ 1 + ε ^ 5 * 49⁻¹ := by gcongr; norm_num
    _ = 1 + ε ^ 5 / 49 := by rw [div_eq_mul_inv₀]

/-- The union of a nonempty finset of parts of `chunk` is nonempty. -/
private theorem biUnion_nonempty_of_subset_chunk {A : Finset (Finset α)}
    (hA : A ⊆ (R.chunk hU).parts) (hA' : A.Nonempty) : (A.biUnion id).Nonempty :=
  hA'.biUnion fun _ ha ↦ (R.chunk hU).nonempty_of_mem_parts (hA ha)

/-- The number of edges between the unions of two finsets of parts of chunks is the sum of the
numbers of edges between their pairs of parts. -/
private theorem card_interedges_biUnion {hU : U ∈ P.parts} {hV : V ∈ P.parts}
    {A B : Finset (Finset α)} (hA : A ⊆ (R.chunk hU).parts)
    (hB : B ⊆ (R.chunk hV).parts) :
    (#(G.interedges (A.biUnion id) (B.biUnion id)) : ℝ) =
      ∑ ab : ↥(A ×ˢ B), (#(G.interedges ab.1.1 ab.1.2) : ℝ) := by
  rw [SimpleGraph.interedges, ← sup_eq_biUnion, ← sup_eq_biUnion,
    Rel.card_interedges_finpartition _ (ofSubset _ hA rfl) (ofSubset _ hB rfl), ofSubset_parts,
    ofSubset_parts, Nat.cast_sum, ← sum_coe_sort]
  rfl

private theorem density_sub_eps_le_sum_density_div_card [Nonempty α]
    (hPα : #P.parts * 16 ^ #P.parts ≤ card α) (hPε : ↑100 ≤ ↑4 ^ #P.parts * ε ^ 5)
    {hU : U ∈ P.parts} {hV : V ∈ P.parts} {A B : Finset (Finset α)}
    (hA : A ⊆ (R.chunk hU).parts) (hB : B ⊆ (R.chunk hV).parts) (hA' : A.Nonempty)
    (hB' : B.Nonempty) :
    (G.edgeDensity (A.biUnion id) (B.biUnion id) (biUnion_nonempty_of_subset_chunk hA hA')
      (biUnion_nonempty_of_subset_chunk hB hB') : ℝ) - ε ^ 5 / 50 ≤
    (∑ ab : ↥(A ×ˢ B), (G.edgeDensity ab.1.1 ab.1.2
      ((R.chunk hU).nonempty_of_mem_parts (hA (mem_product.1 ab.2).1))
      ((R.chunk hV).nonempty_of_mem_parts (hB (mem_product.1 ab.2).2)) : ℝ)) /
        ((#A : ℝ) * #B) := by
  have hAU := biUnion_nonempty_of_subset_chunk hA hA'
  have hBV := biUnion_nonempty_of_subset_chunk hB hB'
  have : ↑(G.edgeDensity (A.biUnion id) (B.biUnion id) hAU hBV) - ε ^ 5 / ↑50 ≤
      (↑1 - ε ^ 5 / 50) * G.edgeDensity (A.biUnion id) (B.biUnion id) hAU hBV := by
    rw [sub_mul, one_mul, sub_le_sub_iff_left]
    refine mul_le_of_le_one_right (by sz_positivity) ?_
    exact mod_cast G.edgeDensity_le_one _ _ _ _
  refine this.trans ?_
  have hc := one_sub_le_m_div_m_add_one_sq hPα hPε
  calc
    _ = ∑ ab : ↥(A ×ˢ B), (1 - ε ^ 5 / 50) * (#(G.interedges ab.1.1 ab.1.2) : ℝ) /
          ((#(A.biUnion id) : ℝ) * #(B.biUnion id)) := by
      rw [SimpleGraph.edgeDensity_def]
      push_cast
      rw [card_interedges_biUnion hA hB]
      simp only [div_eq_mul_inv₀, mul_sum, sum_mul, mul_assoc]
    _ ≤ ∑ ab : ↥(A ×ˢ B), (G.edgeDensity ab.1.1 ab.1.2
          ((R.chunk hU).nonempty_of_mem_parts (hA (mem_product.1 ab.2).1))
          ((R.chunk hV).nonempty_of_mem_parts (hB (mem_product.1 ab.2).2)) : ℝ) /
            ((#A : ℝ) * #B) := by
      refine sum_le_sum fun ab _ ↦ ?_
      obtain ⟨⟨x, y⟩, hxy⟩ := ab
      obtain ⟨hx, hy⟩ := mem_product.1 hxy
      have := (R.chunk hU).nonempty_of_mem_parts (hA hx)
      have := (R.chunk hV).nonempty_of_mem_parts (hB hy)
      have hxA := le_sum_card_subset_chunk_parts hA hx
      have hyB := le_sum_card_subset_chunk_parts hB hy
      rw [sup_eq_biUnion] at hxA hyB
      dsimp only
      rw [SimpleGraph.edgeDensity_def]
      push_cast
      rw [div_div₀, div_le_div_iff₀ (by positivity) (by positivity)]
      calc (1 - ε ^ 5 / 50) * (#(G.interedges x y) : ℝ) * (#x * #y * (#A * #B))
          = #(G.interedges x y) * ((1 - ε ^ 5 / 50) * (#A * #x * (#B * #y))) := by ring
        _ ≤ #(G.interedges x y) * (((m : ℝ) / (m + 1 : ℝ)) ^ 2 * (#A * #x * (#B * #y))) := by gcongr
        _ = #(G.interedges x y) *
            ((#A * #x * ((m : ℝ) / (m + 1 : ℝ))) * (#B * #y * ((m : ℝ) / (m + 1 : ℝ)))) := by
          ring
        _ ≤ #(G.interedges x y) * ((#(A.biUnion id) : ℝ) * #(B.biUnion id)) := by gcongr
    _ = _ := by simp only [div_eq_mul_inv₀, sum_mul]

private theorem sum_density_div_card_le_density_add_eps [Nonempty α]
    (hPα : #P.parts * 16 ^ #P.parts ≤ card α) (hPε : ↑100 ≤ ↑4 ^ #P.parts * ε ^ 5)
    (hε₁ : ε ≤ 1) {hU : U ∈ P.parts} {hV : V ∈ P.parts} {A B : Finset (Finset α)}
    (hA : A ⊆ (R.chunk hU).parts) (hB : B ⊆ (R.chunk hV).parts) (hA' : A.Nonempty)
    (hB' : B.Nonempty) :
    (∑ ab : ↥(A ×ˢ B), (G.edgeDensity ab.1.1 ab.1.2
      ((R.chunk hU).nonempty_of_mem_parts (hA (mem_product.1 ab.2).1))
      ((R.chunk hV).nonempty_of_mem_parts (hB (mem_product.1 ab.2).2)) : ℝ)) /
        ((#A : ℝ) * #B) ≤
    G.edgeDensity (A.biUnion id) (B.biUnion id) (biUnion_nonempty_of_subset_chunk hA hA')
      (biUnion_nonempty_of_subset_chunk hB hB') + ε ^ 5 / 49 := by
  have hAU := biUnion_nonempty_of_subset_chunk hA hA'
  have hBV := biUnion_nonempty_of_subset_chunk hB hB'
  have : (↑1 + ε ^ 5 / ↑49) * G.edgeDensity (A.biUnion id) (B.biUnion id) hAU hBV ≤
      G.edgeDensity (A.biUnion id) (B.biUnion id) hAU hBV + ε ^ 5 / 49 := by
    rw [add_mul, one_mul, add_le_add_iff_left]
    refine mul_le_of_le_one_right (by sz_positivity) ?_
    exact mod_cast G.edgeDensity_le_one _ _ _ _
  refine le_trans ?_ this
  have hm : (0 : ℝ) < m := by sz_positivity
  have hc := m_add_one_div_m_le_one_add hPα hPε hε₁
  calc
    _ = ∑ ab : ↥(A ×ˢ B), (G.edgeDensity ab.1.1 ab.1.2
          ((R.chunk hU).nonempty_of_mem_parts (hA (mem_product.1 ab.2).1))
          ((R.chunk hV).nonempty_of_mem_parts (hB (mem_product.1 ab.2).2)) : ℝ) /
            ((#A : ℝ) * #B) := by simp only [div_eq_mul_inv₀, sum_mul]
    _ ≤ ∑ ab : ↥(A ×ˢ B), (1 + ε ^ 5 / 49) * (#(G.interedges ab.1.1 ab.1.2) : ℝ) /
          ((#(A.biUnion id) : ℝ) * #(B.biUnion id)) := by
      refine sum_le_sum fun ab _ ↦ ?_
      obtain ⟨⟨x, y⟩, hxy⟩ := ab
      obtain ⟨hx, hy⟩ := mem_product.1 hxy
      have := (R.chunk hU).nonempty_of_mem_parts (hA hx)
      have := (R.chunk hV).nonempty_of_mem_parts (hB hy)
      have hxA := sum_card_subset_chunk_parts_le hm hA hx
      have hyB := sum_card_subset_chunk_parts_le hm hB hy
      rw [sup_eq_biUnion] at hxA hyB
      dsimp only
      rw [SimpleGraph.edgeDensity_def]
      push_cast
      rw [div_div₀, div_le_div_iff₀ (by positivity) (by positivity)]
      calc (#(G.interedges x y) : ℝ) * (#(A.biUnion id) * #(B.biUnion id))
          ≤ #(G.interedges x y) *
            ((#A * #x * ((m + 1 : ℝ) / (m : ℝ))) * (#B * #y * ((m + 1 : ℝ) / (m : ℝ)))) := by
            gcongr
        _ = #(G.interedges x y) * (((m + 1 : ℝ) / (m : ℝ)) ^ 2 * (#A * #x * (#B * #y))) := by ring
        _ ≤ #(G.interedges x y) * ((1 + ε ^ 5 / 49) * (#A * #x * (#B * #y))) := by gcongr
        _ = (1 + ε ^ 5 / 49) * #(G.interedges x y) * (#x * #y * (#A * #B)) := by ring
    _ = _ := by
      rw [SimpleGraph.edgeDensity_def]
      push_cast
      rw [card_interedges_biUnion hA hB]
      simp only [div_eq_mul_inv₀, mul_sum, sum_mul, mul_assoc]

private theorem average_density_near_total_density [Nonempty α]
    (hPα : #P.parts * 16 ^ #P.parts ≤ card α) (hPε : ↑100 ≤ ↑4 ^ #P.parts * ε ^ 5)
    (hε₁ : ε ≤ 1) {hU : U ∈ P.parts} {hV : V ∈ P.parts} {A B : Finset (Finset α)}
    (hA : A ⊆ (R.chunk hU).parts) (hB : B ⊆ (R.chunk hV).parts) (hA' : A.Nonempty)
    (hB' : B.Nonempty) :
    |(∑ ab : ↥(A ×ˢ B), (G.edgeDensity ab.1.1 ab.1.2
      ((R.chunk hU).nonempty_of_mem_parts (hA (mem_product.1 ab.2).1))
      ((R.chunk hV).nonempty_of_mem_parts (hB (mem_product.1 ab.2).2)) : ℝ)) /
        ((#A : ℝ) * #B) -
      G.edgeDensity (A.biUnion id) (B.biUnion id) (biUnion_nonempty_of_subset_chunk hA hA')
        (biUnion_nonempty_of_subset_chunk hB hB')| ≤ ε ^ 5 / 49 := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add']
    exact sum_density_div_card_le_density_add_eps hPα hPε hε₁ hA hB hA' hB'
  suffices (G.edgeDensity (A.biUnion id) (B.biUnion id) (biUnion_nonempty_of_subset_chunk hA hA')
      (biUnion_nonempty_of_subset_chunk hB hB') : ℝ) -
      (∑ ab : ↥(A ×ˢ B), (G.edgeDensity ab.1.1 ab.1.2
        ((R.chunk hU).nonempty_of_mem_parts (hA (mem_product.1 ab.2).1))
        ((R.chunk hV).nonempty_of_mem_parts (hB (mem_product.1 ab.2).2)) : ℝ)) /
          ((#A : ℝ) * #B) ≤ ε ^ 5 / 50 by
    apply this.trans
    gcongr <;> [sz_positivity; norm_num]
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  apply density_sub_eps_le_sum_density_div_card hPα hPε hA hB hA' hB'

/-- The parts of `chunk` form a nonempty finset. -/
private theorem chunk_parts_nonempty : (R.chunk hU).parts.Nonempty :=
  (R.chunk hU).parts_nonempty (P.nonempty_of_mem_parts hU).ne_empty

/-- The product of the parts of two chunks has `16 ^ #P.parts` elements. -/
private theorem card_chunk_mul_card_chunk [Nonempty α] (hPα : #P.parts * 16 ^ #P.parts ≤ card α)
    {hU : U ∈ P.parts} {hV : V ∈ P.parts} :
    (#(R.chunk hU).parts * #(R.chunk hV).parts : ℝ) = 16 ^ #P.parts := by
  rw [card_chunk (m_pos hPα).ne', card_chunk (m_pos hPα).ne']
  push_cast
  rw [← mul_pow]
  norm_num

private theorem edgeDensity_chunk_aux [Nonempty α] (R : Refinement P G ε)
    (hPα : #P.parts * 16 ^ #P.parts ≤ card α) (hPε : ↑100 ≤ ↑4 ^ #P.parts * ε ^ 5)
    (hU : U ∈ P.parts) (hV : V ∈ P.parts) :
    (G.edgeDensity U V : ℝ) ^ 2 - ε ^ 5 / ↑25 ≤
    ((∑ ab : ↥((R.chunk hU).parts ×ˢ (R.chunk hV).parts), (G.edgeDensity ab.1.1 ab.1.2
      ((R.chunk hU).nonempty_of_mem_parts (mem_product.1 ab.2).1)
      ((R.chunk hV).nonempty_of_mem_parts (mem_product.1 ab.2).2) : ℝ)) /
        ↑16 ^ #P.parts) ^ 2 := by
  obtain hGε | hGε := le_total (G.edgeDensity U V : ℝ) (ε ^ 5 / 50)
  · refine (sub_nonpos_of_le <| (sq_le ?_ ?_).trans <| hGε.trans ?_).trans (sq_nonneg _)
    · exact mod_cast G.edgeDensity_nonneg _ _ _ _
    · exact mod_cast G.edgeDensity_le_one _ _ _ _
    · exact div_le_div_of_nonneg_left (by sz_positivity) (by simp) (by norm_num)
  rw [← sub_nonneg] at hGε
  have : 0 ≤ ε := by sz_positivity
  calc
    _ = (G.edgeDensity U V : ℝ) ^ 2 - 1 * ε ^ 5 / 25 + (0 : ℝ) ^ 10 / 2500 := by ring
    _ ≤ (G.edgeDensity U V : ℝ) ^ 2 - G.edgeDensity U V * ε ^ 5 / 25 + ε ^ 10 / 2500 := by
      gcongr; exact mod_cast G.edgeDensity_le_one ..
    _ = (G.edgeDensity U V - ε ^ 5 / 50) ^ 2 := by ring
    _ ≤ _ := by
      gcongr
      have h := density_sub_eps_le_sum_density_div_card hPα hPε
        (Subset.refl (R.chunk hU).parts) (Subset.refl (R.chunk hV).parts)
        chunk_parts_nonempty chunk_parts_nonempty
      simp only [biUnion_parts, card_chunk_mul_card_chunk hPα] at h
      exact h

private theorem abs_density_star_sub_density_le_eps (R : Refinement P G ε)
    (hPε : ↑100 ≤ ↑4 ^ #P.parts * ε ^ 5) (hε₁ : ε ≤ 1) (h : (U, V) ∈ P.nonUniforms G ε) :
    |(G.edgeDensity ((R.star h).biUnion id) ((R.star (swap_mem_nonUniforms h)).biUnion id)
      (R.biUnion_star_nonempty h hPε hε₁)
      (R.biUnion_star_nonempty (swap_mem_nonUniforms h) hPε hε₁) : ℝ) -
      G.edgeDensity (R.witnesses.cut h) (R.witnesses.cut (swap_mem_nonUniforms h))
        (R.witnesses.isWitness h).left_nonempty (R.witnesses.isWitness h).right_nonempty| ≤
      ε / 5 := by
  convert!
    abs_edgeDensity_sub_edgeDensity_le_two_mul G.Adj
      (R.biUnion_star_subset_cut h) (R.biUnion_star_subset_cut (swap_mem_nonUniforms h))
      (R.one_sub_eps_mul_card_cut_le_card_star h hPε hε₁)
      (R.one_sub_eps_mul_card_cut_le_card_star (swap_mem_nonUniforms h) hPε hε₁)
      (R.biUnion_star_nonempty h hPε hε₁)
      (R.biUnion_star_nonempty (swap_mem_nonUniforms h) hPε hε₁) using 1
  linarith

private theorem eps_le_card_star_div [Nonempty α] (R : Refinement P G ε)
    (hPα : #P.parts * 16 ^ #P.parts ≤ card α)
    (hPε : ↑100 ≤ ↑4 ^ #P.parts * ε ^ 5) (hε₁ : ε ≤ 1) (h : (U, V) ∈ P.nonUniforms G ε) :
    ↑4 / ↑5 * ε ≤ (#(R.star h) : ℝ) / ↑4 ^ #P.parts := by
  have hU := left_mem_of_mem_nonUniforms h
  have hU₀ := P.nonempty_of_mem_parts hU
  have hm₀ : (0 : ℝ) < m := by sz_positivity
  have hm : (0 : ℝ) ≤ 1 - (m : ℝ)⁻¹ := sub_nonneg_of_le (inv_le_one_of_one_le₀ <| one_le_m_coe hPα)
  have hε : 0 ≤ 1 - ε / 10 :=
    sub_nonneg_of_le (div_le_one_of_le₀ (hε₁.trans <| by simp) <| by norm_num)
  have hε₀ : 0 < ε := by sz_positivity
  calc
    4 / 5 * ε = (1 - 1 / 10) * (1 - 9⁻¹) * ε := by norm_num
    _ ≤ (1 - ε / 10) * (1 - (m : ℝ)⁻¹) * ((#(R.witnesses.cut h) : ℝ) / (#U : ℝ)) := by
        gcongr
        exacts [mod_cast (show 9 ≤ 100 by simp).trans (hundred_le_m hPα hPε hε₁),
          (le_div_iff₀' <| cast_pos.2 (P.nonempty_of_mem_parts hU).card_pos).2 <|
           (R.witnesses.isWitness h).left_card]
    _ = (1 - ε / 10) * #(R.witnesses.cut h) * ((1 - (m : ℝ)⁻¹) / (#U : ℝ)) := by
      rw [mul_assoc, mul_assoc, mul_div_left_comm₀]
    _ ≤ #((R.star h).biUnion id) * ((1 - (m : ℝ)⁻¹) / (#U : ℝ)) := by
      gcongr
      exact R.one_sub_eps_mul_card_cut_le_card_star h hPε hε₁
    _ ≤ #(R.star h) * (m + 1) * ((1 - (m : ℝ)⁻¹) / (#U : ℝ)) := by
      gcongr
      exact card_biUnion_star_le_m_add_one_card_star_mul
    _ ≤ #(R.star h) * (m + ↑1) * ((↑1 - (m : ℝ)⁻¹) / ((4 : ℝ) ^ #P.parts * m)) := by
      gcongr
      exact pow_mul_m_le_card_part R.equipartition hU
    _ = (#(R.star h) : ℝ) / ↑4 ^ #P.parts *
        ((m + 1 : ℝ) * (1 - (m : ℝ)⁻¹) / (m : ℝ)) := by
      field_simp
    _ ≤ (#(R.star h) : ℝ) / ↑4 ^ #P.parts * 1 := by
      gcongr
      rw [div_le_one hm₀]
      have hinv : (m : ℝ) * (m : ℝ)⁻¹ = 1 := mul_inv_cancel₀
      nlinarith [inv_pos_of_pos hm₀]
    _ = _ := mul_one _

/-- The product of the cardinalities of the stars of a nonuniform pair of parts is positive. -/
private theorem card_star_mul_card_star_pos (R : Refinement P G ε)
    (hPε : ↑100 ≤ ↑4 ^ #P.parts * ε ^ 5) (hε₁ : ε ≤ 1) (h : (U, V) ∈ P.nonUniforms G ε) :
    (0 : ℝ) < #(R.star h) * #(R.star (swap_mem_nonUniforms h)) := by
  have := R.star_nonempty h hPε hε₁
  have := R.star_nonempty (swap_mem_nonUniforms h) hPε hε₁
  positivity

/-! ### Final bounds -/

/-- Lower bound on the change in density when restricting to the two stars. -/
private theorem edgeDensity_star_not_uniform [Nonempty α] (R : Refinement P G ε)
    (hPα : #P.parts * 16 ^ #P.parts ≤ card α) (hPε : ↑100 ≤ ↑4 ^ #P.parts * ε ^ 5)
    (hε₁ : ε ≤ 1) (h : (U, V) ∈ P.nonUniforms G ε) :
    ↑3 / ↑4 * ε ≤
    |Checked.div (∑ ab : ↥((R.star h) ×ˢ (R.star (swap_mem_nonUniforms h))),
        (G.edgeDensity ab.1.1 ab.1.2
          ((R.chunk (left_mem_of_mem_nonUniforms h)).nonempty_of_mem_parts
            (star_subset_chunk (mem_product.1 ab.2).1))
          ((R.chunk (left_mem_of_mem_nonUniforms (swap_mem_nonUniforms h))).nonempty_of_mem_parts
            (star_subset_chunk (mem_product.1 ab.2).2)) : ℝ))
      (#(R.star h) * #(R.star (swap_mem_nonUniforms h)))
      (R.card_star_mul_card_star_pos hPε hε₁ h).ne'.isUnit -
        (∑ ab : ↥((R.chunk (left_mem_of_mem_nonUniforms h)).parts ×ˢ
            (R.chunk (left_mem_of_mem_nonUniforms (swap_mem_nonUniforms h))).parts),
          (G.edgeDensity ab.1.1 ab.1.2
            (Finpartition.nonempty_of_mem_parts _ (mem_product.1 ab.2).1)
            (Finpartition.nonempty_of_mem_parts _ (mem_product.1 ab.2).2) : ℝ)) /
              (16 : ℝ) ^ #P.parts| := by
  have hU := left_mem_of_mem_nonUniforms h
  have hV := left_mem_of_mem_nonUniforms (swap_mem_nonUniforms h)
  have hrs := R.abs_density_star_sub_density_le_eps hPε hε₁ h
  have hst := (R.witnesses.isWitness h).discrepancy
  have hpr := average_density_near_total_density (R := R) (hU := hU) (hV := hV) hPα hPε hε₁
    star_subset_chunk star_subset_chunk (R.star_nonempty h hPε hε₁)
    (R.star_nonempty (swap_mem_nonUniforms h) hPε hε₁)
  have hqt := average_density_near_total_density (R := R) (hU := hU) (hV := hV) hPα hPε hε₁
    (Subset.refl (R.chunk hU).parts) (Subset.refl (R.chunk hV).parts)
    chunk_parts_nonempty chunk_parts_nonempty
  simp only [biUnion_parts, card_chunk_mul_card_chunk hPα] at hqt
  have hε' : ε ^ 5 ≤ ε := by
    simpa using pow_le_pow_of_le_one (by sz_positivity) hε₁ (show 1 ≤ 5 by simp)
  rw [Rat.cast_abs, Rat.cast_sub] at hst
  obtain ⟨hrs₁, hrs₂⟩ := abs_le.1 hrs
  obtain ⟨hpr₁, hpr₂⟩ := abs_le.1 hpr
  obtain ⟨hqt₁, hqt₂⟩ := abs_le.1 hqt
  rcases le_abs.1 hst with h | h
  · exact le_abs.2 (Or.inl (by linarith))
  · exact le_abs.2 (Or.inr (by linarith))

/-- Lower bound on the average squared density between chunks of a nonuniform pair. -/
theorem edgeDensity_chunk_not_uniform [Nonempty α] (R : Refinement P G ε)
    (hPα : #P.parts * 16 ^ #P.parts ≤ card α)
    (hPε : ↑100 ≤ ↑4 ^ #P.parts * ε ^ 5) (hε₁ : ε ≤ 1) {hU : U ∈ P.parts} {hV : V ∈ P.parts}
    (hUVne : U ≠ V)
    (hUV : ¬G.IsUniform ε U V (P.nonempty_of_mem_parts hU) (P.nonempty_of_mem_parts hV)) :
    (G.edgeDensity U V (P.nonempty_of_mem_parts hU) (P.nonempty_of_mem_parts hV) : ℝ) ^ 2 -
      ε ^ 5 / ↑25 + ε ^ 4 / ↑3 ≤
    (∑ ab : ↥((R.chunk hU).parts ×ˢ (R.chunk hV).parts), (G.edgeDensity ab.1.1 ab.1.2
      ((R.chunk hU).nonempty_of_mem_parts (mem_product.1 ab.2).1)
      ((R.chunk hV).nonempty_of_mem_parts (mem_product.1 ab.2).2) : ℝ) ^ 2) /
        ↑16 ^ #P.parts := by
  have h : (U, V) ∈ P.nonUniforms G ε := (P.mk_mem_nonUniforms G).mpr ⟨hU, hV, hUVne, hUV⟩
  have hswa := swap_mem_nonUniforms h
  have hU₀ := P.nonempty_of_mem_parts hU
  have hV₀ := P.nonempty_of_mem_parts hV
  have hε₀ : 0 < ε := by sz_positivity
  have hST : ∀ ab, ab ∈ (R.star h) ×ˢ (R.star hswa) →
      ab ∈ (R.chunk hU).parts ×ˢ (R.chunk hV).parts :=
    fun _ h ↦ product_subset_product star_subset_chunk star_subset_chunk h
  have hs : (#((univ : Finset ↥((R.star h) ×ˢ (R.star hswa))).map
      (Subtype.impEmbedding _ _ hST)) : ℝ) = #(R.star h) * #(R.star hswa) := by
    rw [card_map, Finset.card_univ, Fintype.card_coe, card_product, cast_mul]
  have ht : (#(univ : Finset ↥((R.chunk hU).parts ×ˢ (R.chunk hV).parts)) : ℝ) =
      16 ^ #P.parts := by
    rw [Finset.card_univ, Fintype.card_coe, card_product, cast_mul, card_chunk_mul_card_chunk hPα]
  have hpos := R.card_star_mul_card_star_pos hPε hε₁ h
  have h16 : (0 : ℝ) < 16 ^ #P.parts := by positivity
  have key := add_div_le_sum_sq_div_card
    (s := (univ : Finset ↥((R.star h) ×ˢ (R.star hswa))).map
      (Subtype.impEmbedding _ _ hST)) (t := univ)
    (hsUnit := by rw [hs]; exact hpos.ne'.isUnit) (htUnit := by rw [ht]; exact h16.ne'.isUnit)
    (subset_univ _)
    (fun ab : ↥((R.chunk hU).parts ×ˢ (R.chunk hV).parts) ↦ (G.edgeDensity ab.1.1 ab.1.2
      ((R.chunk hU).nonempty_of_mem_parts (mem_product.1 ab.2).1)
      ((R.chunk hV).nonempty_of_mem_parts (mem_product.1 ab.2).2) : ℝ))
    ((G.edgeDensity U V : ℝ) ^ 2 - ε ^ 5 / 25) (x := 3 / 4 * ε) (by positivity) ?_ ?_
  · simp only [hs, ht] at key
    refine le_trans (add_le_add le_rfl ?_) key
    have Ul := R.eps_le_card_star_div hPα hPε hε₁ h
    have Vl := R.eps_le_card_star_div hPα hPε hε₁ hswa
    have h16' : (#(R.star h) : ℝ) * (#(R.star hswa) : ℝ) / 16 ^ #P.parts =
        (#(R.star h) : ℝ) / 4 ^ #P.parts * ((#(R.star hswa) : ℝ) / 4 ^ #P.parts) := by
      rw [div_mul_div_comm₀]
      congr 1
      rw [← mul_pow]
      norm_num
    rw [h16']
    calc ε ^ 4 / 3 ≤ 4 / 5 * ε * (4 / 5 * ε) * (3 / 4 * ε) ^ 2 := by
          have : 0 ≤ ε ^ 4 := by positivity
          linarith
      _ ≤ _ := by gcongr
  · rw [sum_map]
    simp only [hs, ht]
    exact R.edgeDensity_star_not_uniform hPα hPε hε₁ h
  · simp only [ht]
    exact R.edgeDensity_chunk_aux hPα hPε hU hV

/-- Lower bound on the average squared density between any two chunks. -/
theorem edgeDensity_chunk_uniform [Nonempty α] (R : Refinement P G ε)
    (hPα : #P.parts * 16 ^ #P.parts ≤ card α)
    (hPε : ↑100 ≤ ↑4 ^ #P.parts * ε ^ 5) (hU : U ∈ P.parts) (hV : V ∈ P.parts) :
    (G.edgeDensity U V (P.nonempty_of_mem_parts hU) (P.nonempty_of_mem_parts hV) : ℝ) ^ 2 -
      ε ^ 5 / ↑25 ≤
    (∑ ab : ↥((R.chunk hU).parts ×ˢ (R.chunk hV).parts), (G.edgeDensity ab.1.1 ab.1.2
      ((R.chunk hU).nonempty_of_mem_parts (mem_product.1 ab.2).1)
      ((R.chunk hV).nonempty_of_mem_parts (mem_product.1 ab.2).2) : ℝ) ^ 2) /
        ↑16 ^ #P.parts := by
  apply (R.edgeDensity_chunk_aux hPα hPε hU hV).trans
  have ht : (#(univ : Finset ↥((R.chunk hU).parts ×ˢ (R.chunk hV).parts)) : ℝ) =
      16 ^ #P.parts := by
    rw [Finset.card_univ, Fintype.card_coe, card_product, cast_mul, card_chunk_mul_card_chunk hPα]
  have h16 : (0 : ℝ) < 16 ^ #P.parts := by positivity
  have := mul_sq_le_sum_sq (s := univ) (t := univ) (hsUnit := by rw [ht]; exact h16.ne'.isUnit)
    subset_rfl (fun ab : ↥((R.chunk hU).parts ×ˢ (R.chunk hV).parts) ↦
      (G.edgeDensity ab.1.1 ab.1.2
        ((R.chunk hU).nonempty_of_mem_parts (mem_product.1 ab.2).1)
        ((R.chunk hV).nonempty_of_mem_parts (mem_product.1 ab.2).2) : ℝ)) le_rfl
  simp only [ht] at this
  rw [le_div_iff₀ h16]
  linarith

end Refinement

end SzemerediRegularity
