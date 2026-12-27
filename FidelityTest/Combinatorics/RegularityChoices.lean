/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Combinatorics.SimpleGraph.Regularity.Lemma

/-! Paired cuts and certified choices in the proof of Szemerédi regularity. -/

open Finset Finpartition SimpleGraph

namespace RegularityChoices

private abbrev U : Finset (Fin 4) := {0, 1}
private abbrev V : Finset (Fin 4) := {2, 3}

private def rows : Finpartition (univ : Finset (Fin 4)) where
  parts := {U, V}
  supIndep := (supIndep_pair (by decide : U ≠ V)).mpr (by decide)
  sup_parts := by decide
  bot_notMem := by decide

private def columns : Finpartition (univ : Finset (Fin 4)) where
  parts := {{0, 2}, {1, 3}}
  supIndep := (supIndep_pair (by decide : ({0, 2} : Finset (Fin 4)) ≠ {1, 3})).mpr (by decide)
  sup_parts := by decide
  bot_notMem := by decide

private def block : Finpartition (univ : Finset (Fin 4)) := indiscrete (by decide)

private lemma rowCertificate : block.IsEquitabilisation rows 2 0 2 :=
  ⟨by decide, by decide, by decide, by decide⟩

private lemma columnCertificate : block.IsEquitabilisation columns 2 0 2 :=
  ⟨by decide, by decide, by decide, by decide⟩

-- Distinct choices with exactly the same counts for the same initial block.
example : rows ≠ columns ∧ block.IsEquitabilisation rows 2 0 2 ∧
    block.IsEquitabilisation columns 2 0 2 :=
  ⟨by decide, rowCertificate, columnCertificate⟩

example : #{x ∈ rows.parts | #x = 2} = 2 ∧ #{x ∈ rows.parts | #x = 3} = 0 ∧
    #rows.parts = 2 :=
  ⟨rowCertificate.card_small (by decide), rowCertificate.card_big,
    rowCertificate.card_parts (by decide)⟩

-- Each row misses two vertices when approximated by whole columns. This is admissible
-- for m = 2 even though no column lies in a row. For m = 1 the sizes still work.
example : rows.IsEquitabilisation columns 2 0 2 ∧
    ¬ ∃ c ∈ columns.parts, c ⊆ U :=
  ⟨⟨by decide, by decide, by decide, by decide⟩, by decide⟩

example : columns.IsEquipartition ∧ ¬ rows.IsEquitabilisation columns 0 2 1 := by
  refine ⟨columnCertificate.isEquipartition, fun h ↦ ?_⟩
  have hu := h.remainder_le U (by decide)
  exact (show ¬ #(U \ {c ∈ columns.parts | c ⊆ U}.biUnion id) ≤ 1 by decide) hu

-- The coefficient of zero-sized parts can be arbitrary, but no such part exists.
private lemma zeroCertificate : block.IsEquitabilisation ⊥ 7 4 0 :=
  ⟨by decide, by decide, by decide, by decide⟩

example : #{x ∈ (⊥ : Finpartition (univ : Finset (Fin 4))).parts | #x = 1} = 4 ∧
    #{x ∈ (⊥ : Finpartition (univ : Finset (Fin 4))).parts | #x = 0} = 0 ∧
    #(⊥ : Finpartition (univ : Finset (Fin 4))).parts ≠ 7 + 4 :=
  ⟨zeroCertificate.card_big, by decide, by decide⟩

/--
error: Tactic `assumption` failed

⊢ 0 ≠ 0
-/
#guard_msgs in
example := zeroCertificate.card_small (by assumption)

/--
error: Tactic `assumption` failed

⊢ 0 ≠ 0
-/
#guard_msgs in
example := zeroCertificate.card_parts (by assumption)

-- The edges are 02 and 13, with any additional vertices isolated.
private def matching (n : ℕ) : SimpleGraph (Fin n) where
  Adj x y := (x.val = 0 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 0) ∨
    (x.val = 1 ∧ y.val = 3) ∨ (x.val = 3 ∧ y.val = 1)
  symm := ⟨by intro x y; tauto⟩
  loopless := ⟨by intro x; omega⟩

private instance (n : ℕ) : DecidableRel (matching n).Adj := by
  unfold matching
  dsimp
  infer_instance

private lemma matching_density :
    (matching 4).edgeDensity U V (by decide) (by decide) = 1 / 2 := by
  rw [edgeDensity_def, show #((matching 4).interedges U V) = 2 by decide]
  norm_num [show #U = 2 by decide, show #V = 2 by decide]

private lemma singleton_density {n : ℕ} {x y : Fin n} {m : ℕ}
    (h : #((matching n).interedges {x} {y}) = m) :
    (matching n).edgeDensity {x} {y} (singleton_nonempty _) (singleton_nonempty _) = m := by
  rw [edgeDensity_def, h]
  simp

-- Both edges attain the threshold exactly, in size and in discrepancy.
private lemma witness {x y : Fin 4} (hx : x ∈ U) (hy : y ∈ V)
    (h : #((matching 4).interedges {x} {y}) = 1) :
    (matching 4).IsNonuniformWitness (1 / 2 : ℝ) U V {x} {y} := by
  refine ⟨singleton_subset_iff.mpr hx, singleton_subset_iff.mpr hy,
    singleton_nonempty _, singleton_nonempty _, ?_, ?_, ?_⟩
  · norm_num [show #U = 2 by decide]
  · norm_num [show #V = 2 by decide]
  · rw [singleton_density h, matching_density]
    norm_num

private lemma firstWitness : (matching 4).IsNonuniformWitness (1 / 2 : ℝ) U V {0} {2} :=
  witness (by decide) (by decide) (by decide)

private lemma secondWitness : (matching 4).IsNonuniformWitness (1 / 2 : ℝ) U V {1} {3} :=
  witness (by decide) (by decide) (by decide)

private lemma badPair : (U, V) ∈ rows.nonUniforms (matching 4) (1 / 2 : ℝ) :=
  (rows.mk_mem_nonUniforms _).mpr ⟨by decide, by decide, by decide,
    not_isUniform_iff.mpr ⟨_, _, firstWitness⟩⟩

private def cuts {A B : Finset (Fin 4)}
    (w : (matching 4).IsNonuniformWitness (1 / 2 : ℝ) U V A B) :
    rows.NonuniformCuts (matching 4) (1 / 2 : ℝ) where
  cut {u _} _ := if u = U then A else B
  isWitness := by
    intro u v h
    obtain ⟨hu, hv, hne, _⟩ := (rows.mk_mem_nonUniforms _).mp h
    simp only [rows, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact (hne rfl).elim
    · simpa only [ite_true, ite_eq_right (by decide : V ≠ U)] using w
    · simpa only [ite_true, ite_eq_right (by decide : V ≠ U)] using w.symm
    · exact (hne rfl).elim

example : (cuts firstWitness).cut badPair ≠ (cuts secondWitness).cut badPair ∧
    (cuts firstWitness).cut (swap_mem_nonUniforms badPair) ≠
      (cuts secondWitness).cut (swap_mem_nonUniforms badPair) := by decide

example : (U, U) ∉ rows.nonUniforms (matching 4) (1 / 2 : ℝ) := by simp

/--
error: Tactic `assumption` failed

⊢ (U, U) ∈ rows.nonUniforms (matching 4) (1 / 2)
-/
#guard_msgs in
example := (cuts firstWitness).cut (u := U) (v := U) (by assumption)

example : ¬ ∃ A B, (matching 4).IsNonuniformWitness (1 : ℝ) U V A B := by
  have hU : U.Nonempty := by decide
  have hV : V.Nonempty := by decide
  exact fun h ↦ (not_isUniform_iff (hs := hU) (ht := hV)).mpr h ((matching 4).isUniform_one)

/--
error: Tactic `assumption` failed

W : rows.NonuniformCuts (matching 4) 1
⊢ (U, V) ∈ rows.nonUniforms (matching 4) 1
-/
#guard_msgs in
example (W : rows.NonuniformCuts (matching 4) (1 : ℝ)) :=
  W.cut (u := U) (v := V) (by assumption)

-- Adding one isolated vertex to each side makes the full density 2/9. At threshold
-- 1/3 the two matched pairs still witness nonuniformity, but crossing their cuts fails.
private abbrev L : Finset (Fin 6) := {0, 1, 4}
private abbrev R : Finset (Fin 6) := {2, 3, 5}

private lemma sparse_density :
    (matching 6).edgeDensity L R (by decide) (by decide) = 2 / 9 := by
  rw [edgeDensity_def, show #((matching 6).interedges L R) = 2 by decide]
  norm_num [show #L = 3 by decide, show #R = 3 by decide]

private lemma sparse_witness {x y : Fin 6} (hx : x ∈ L) (hy : y ∈ R)
    (h : #((matching 6).interedges {x} {y}) = 1) :
    (matching 6).IsNonuniformWitness (1 / 3 : ℝ) L R {x} {y} := by
  refine ⟨singleton_subset_iff.mpr hx, singleton_subset_iff.mpr hy,
    singleton_nonempty _, singleton_nonempty _, ?_, ?_, ?_⟩
  · norm_num [show #L = 3 by decide]
  · norm_num [show #R = 3 by decide]
  · rw [singleton_density h, sparse_density]
    norm_num

example : (matching 6).IsNonuniformWitness (1 / 3 : ℝ) L R {0} {2} ∧
    (matching 6).IsNonuniformWitness (1 / 3 : ℝ) L R {1} {3} ∧
    ¬ (matching 6).IsNonuniformWitness (1 / 3 : ℝ) L R {0} {3} := by
  refine ⟨sparse_witness (by decide) (by decide) (by decide),
    sparse_witness (by decide) (by decide) (by decide), fun h ↦ ?_⟩
  have hgap := h.discrepancy
  rw [singleton_density (show #((matching 6).interedges {0} {3}) = 0 by decide),
    sparse_density] at hgap
  norm_num at hgap

open SzemerediRegularity

private lemma chunk_zero : chunkSize rows (by decide) = 0 :=
  Nat.euclideanDiv_eq_zero_of_lt _ (by decide)

-- Each chunk of this small example consists of singletons. The star recovers the
-- actual cut supplied to the refinement, even though the chunk size parameter is zero.
private lemma star_recovers_cut (D : Refinement rows (matching 4) (1 / 2))
    {u v : Finset (Fin 4)} (h : (u, v) ∈ rows.nonUniforms (matching 4) (1 / 2 : ℝ)) :
    (D.star h).biUnion id = D.witnesses.cut h := by
  refine Subset.antisymm (D.biUnion_star_subset_cut h) ?_
  intro x hx
  have hu := left_mem_of_mem_nonUniforms h
  obtain ⟨A, hA, hxA⟩ := (D.chunk hu).exists_mem ((D.witnesses.isWitness h).left_subset hx)
  have hsize := Refinement.card_le_m_add_one_of_mem_chunk_parts hA
  rw [chunk_zero] at hsize
  have he : {x} = A :=
    eq_of_subset_of_card_le (singleton_subset_iff.mpr hxA) (by rw [card_singleton]; exact hsize)
  refine mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨hA, ?_⟩, hxA⟩
  rw [← he]
  exact singleton_subset_iff.mpr hx

example : ∃ D E : Refinement rows (matching 4) (1 / 2),
    (D.star badPair).biUnion id = {0} ∧
    (D.star (swap_mem_nonUniforms badPair)).biUnion id = {2} ∧
    (E.star badPair).biUnion id = {1} ∧
    (E.star (swap_mem_nonUniforms badPair)).biUnion id = {3} := by
  obtain ⟨D, hd⟩ := exists_refinement rowCertificate.isEquipartition (cuts firstWitness)
  obtain ⟨E, he⟩ := exists_refinement rowCertificate.isEquipartition (cuts secondWitness)
  refine ⟨D, E, ?_⟩
  simp only [star_recovers_cut, hd, he]
  decide

section

variable {α : Type*} [Fintype α] [DecidableEq α] {P : Finpartition (univ : Finset α)}
  {G : SimpleGraph α} [DecidableRel G.Adj] {ε : ℝ} (D : Refinement P G ε)
  {u v : Finset α} (h : (u, v) ∈ P.nonUniforms G ε)

-- The very same data define the star, the size bound and the global increment.
example : D.star h =
    {A ∈ (D.chunk (left_mem_of_mem_nonUniforms h)).parts | A ⊆ D.witnesses.cut h} :=
  rfl

example {A : Finset α} (hA : A ∈ D.star h) :
    A ∈ D.increment.parts ∧ A ⊆ D.witnesses.cut h ∧
      #A ≤ chunkSize P ⟨u, left_mem_of_mem_nonUniforms h⟩ + 1 := by
  have hchunk := Refinement.star_subset_chunk hA
  exact ⟨mem_bind.mpr ⟨u, left_mem_of_mem_nonUniforms h, hchunk⟩, (mem_filter.mp hA).2,
    Refinement.card_le_m_add_one_of_mem_chunk_parts hchunk⟩

example [Nonempty α] (hP : 7 ≤ #P.parts) (he : 100 ≤ 4 ^ #P.parts * ε ^ 5)
    (hn : #P.parts * 16 ^ #P.parts ≤ Fintype.card α) (hg : ¬ P.IsUniform G ε)
    (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) :
    D.increment.IsEquipartition ∧ #D.increment.parts = stepBound #P.parts ∧
      ↑(P.energy G) + ε ^ 5 / 4 ≤ D.increment.energy G :=
  ⟨D.increment_isEquipartition, D.card_increment hn hg, D.energy_increment hP he hn hg h₀ h₁⟩

end

-- The existence theorem does not require a nonempty ambient vertex type.
example (G : SimpleGraph Empty) [DecidableRel G.Adj] :
    ∃ P : Finpartition (univ : Finset Empty), P.IsEquipartition ∧ P.IsUniform G (1 / 2 : ℝ) := by
  obtain ⟨P, hP, _, _, hG⟩ :=
    szemeredi_regularity G (by norm_num : 0 < (1 / 2 : ℝ)) (Nat.zero_le _)
  exact ⟨P, hP, hG⟩

end RegularityChoices
