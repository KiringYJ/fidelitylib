/-
Copyright (c) 2022 Yaël Dillies, Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies, Bhavik Mehta
-/
module

public import Mathlib.Data.Nat.Monus.Lemmas
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Order.Partition.Equipartition
public import Mathlib.SetTheory.Cardinal.Order

/-!
# Graph uniformity and uniform partitions

This file defines uniformity for two sets of vertices and for a partition of a graph.
Both properties are also called ε-regularity.

Nonempty vertex sets `s` and `t` are `ε`-uniform in a graph `G` if their edge density is less
than `ε` away from the density of any big enough nonempty `s'` and `t'` with `s' ⊆ s`, `t' ⊆ t`.
Each subset must contain at least an `ε` fraction of its original set. A discrepancy
of exactly `ε` already witnesses failure of uniformity.

A partition `P` of the vertices is `ε`-uniform if at most an `ε` proportion of its ordered
pairs of distinct parts are nonuniform.

Edge densities exist only between nonempty finsets. Uniformity of a pair therefore takes the
nonemptiness of both finsets, and the parts of a partition supply it by their membership.

## Main declarations

* `SimpleGraph.IsUniform`: Graph uniformity of a pair of nonempty finsets of vertices.
* `SimpleGraph.IsNonuniformWitness`: the two subsets that jointly certify nonuniformity.
* `Finpartition.nonUniforms`: Nonuniform pairs of parts of a partition.
* `Finpartition.IsUniform`: Uniformity of a partition.
* `Finpartition.NonuniformCuts`: a coherent choice of the two subsets for each nonuniform
  pair of distinct parts. `SzemerediRegularity.Refinement` in the `Chunk` module uses the
  same cuts for atomization and the energy estimates.

## References

[Yaël Dillies, Bhavik Mehta, *Formalising Szemerédi’s Regularity Lemma in Lean*][srl_itp]
-/

@[expose] public section


open Finset

variable {α 𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-! ### Graph uniformity -/


namespace SimpleGraph

variable (G : SimpleGraph α) [DecidableRel G.Adj] (ε : 𝕜) {s t : Finset α} {a b : α}

/-- A pair of nonempty finsets of vertices is `ε`-uniform (aka `ε`-regular) iff their edge density
is close to the density of any big enough pair of nonempty subsets. Intuitively, the edges between
them are random-like.

Edge densities exist only between nonempty finsets, so the definition takes the nonemptiness of `s`
and `t`, found in the local context by default, and compares the densities of nonempty subsets
only. When `0 < ε`, the cardinality conditions already force the subsets to be nonempty. -/
def IsUniform (s t : Finset α)
    (hs : s.Nonempty := by first | assumption | fail "uniformity needs a nonempty left set")
    (ht : t.Nonempty := by first | assumption | fail "uniformity needs a nonempty right set") :
    Prop :=
  ∀ ⦃s'⦄, s' ⊆ s → ∀ ⦃t'⦄, t' ⊆ t → (#s : 𝕜) * ε ≤ #s' → (#t : 𝕜) * ε ≤ #t' →
    ∀ (hs' : s'.Nonempty) (ht' : t'.Nonempty),
      |(G.edgeDensity s' t' : 𝕜) - (G.edgeDensity s t : 𝕜)| < ε

noncomputable instance (s t : Finset α) (hs : s.Nonempty) (ht : t.Nonempty) :
    Decidable (G.IsUniform ε s t hs ht) := by
  unfold IsUniform; infer_instance

variable {G ε} {hs : s.Nonempty} {ht : t.Nonempty}

theorem IsUniform.mono {ε' : 𝕜} (h : ε ≤ ε') (hε : IsUniform G ε s t) : IsUniform G ε' s t :=
  fun s' hs' t' ht' hs ht hs'' ht'' => by
  refine (hε hs' ht' (le_trans ?_ hs) (le_trans ?_ ht) hs'' ht'').trans_le h <;> gcongr

theorem IsUniform.symm (h : IsUniform G ε s t) : IsUniform G ε t s :=
  fun t' ht' s' hs' ht hs ht'' hs'' => by
  rw [edgeDensity_comm _ t', edgeDensity_comm _ t]
  exact h hs' ht' hs ht hs'' ht''

variable (G)

theorem isUniform_comm : IsUniform G ε s t ↔ IsUniform G ε t s :=
  ⟨IsUniform.symm, IsUniform.symm⟩

lemma isUniform_one : G.IsUniform (1 : 𝕜) s t := by
  intro s' hs' t' ht' hs ht hs'' ht''
  rw [mul_one] at hs ht
  obtain rfl := eq_of_subset_of_card_le hs' (Nat.cast_le.1 hs)
  obtain rfl := eq_of_subset_of_card_le ht' (Nat.cast_le.1 ht)
  rw [sub_self, abs_zero]
  exact zero_lt_one

variable {G}

lemma IsUniform.pos (hG : G.IsUniform ε s t) : 0 < ε :=
  not_le.1 fun hε ↦ (hε.trans <| abs_nonneg _).not_gt <| hG subset_rfl subset_rfl
    (mul_le_of_le_one_right (Nat.cast_nonneg _) <| hε.trans zero_le_one)
    (mul_le_of_le_one_right (Nat.cast_nonneg _) <| hε.trans zero_le_one) hs ht

@[simp] lemma isUniform_singleton :
    G.IsUniform ε {a} {b} (singleton_nonempty a) (singleton_nonempty b) ↔ 0 < ε := by
  refine ⟨IsUniform.pos, fun hε s' hs' t' ht' _ _ hs'' ht'' ↦ ?_⟩
  obtain rfl := hs''.subset_singleton_iff.1 hs'
  obtain rfl := ht''.subset_singleton_iff.1 ht'
  rwa [sub_self, abs_zero]

theorem not_isUniform_zero : ¬G.IsUniform (0 : 𝕜) s t := fun h =>
  (abs_nonneg _).not_gt <| h subset_rfl subset_rfl (by simp) (by simp) hs ht

/-- A pair of nonempty subsets witnessing failure of uniformity. The discrepancy
may equal `ε`, since the uniformity condition is strict. -/
structure IsNonuniformWitness (G : SimpleGraph α) [DecidableRel G.Adj] (ε : 𝕜)
    (s t A B : Finset α) : Prop where
  left_subset : A ⊆ s
  right_subset : B ⊆ t
  left_nonempty : A.Nonempty
  right_nonempty : B.Nonempty
  left_card : #s * ε ≤ #A
  right_card : #t * ε ≤ #B
  discrepancy : ε ≤ |G.edgeDensity A B left_nonempty right_nonempty -
    G.edgeDensity s t (left_nonempty.mono left_subset) (right_nonempty.mono right_subset)|

theorem IsNonuniformWitness.symm {A B : Finset α} (h : G.IsNonuniformWitness ε s t A B) :
    G.IsNonuniformWitness ε t s B A := by
  refine ⟨h.right_subset, h.left_subset, h.right_nonempty, h.left_nonempty, h.right_card,
    h.left_card, ?_⟩
  rw [edgeDensity_comm _ B, edgeDensity_comm _ t]
  exact h.discrepancy

theorem not_isUniform_iff :
    ¬G.IsUniform ε s t ↔ ∃ A B, G.IsNonuniformWitness ε s t A B := by
  unfold IsUniform
  simp only [not_forall, not_lt, exists_prop]
  constructor
  · rintro ⟨A, hA, B, hB, hc, hd, ha, hb, he⟩
    refine ⟨A, B, hA, hB, ha, hb, hc, hd, ?_⟩
    rwa [Rat.cast_abs, Rat.cast_sub]
  · rintro ⟨A, B, h⟩
    refine ⟨A, h.left_subset, B, h.right_subset, h.left_card, h.right_card,
      h.left_nonempty, h.right_nonempty, ?_⟩
    simpa only [Rat.cast_abs, Rat.cast_sub] using h.discrepancy

end SimpleGraph

/-! ### Uniform partitions -/


variable [DecidableEq α] {A : Finset α} (P : Finpartition A) (G : SimpleGraph α)
  [DecidableRel G.Adj] {ε δ : 𝕜} {u v : Finset α}

namespace Finpartition

/-- The pairs of parts of a partition `P` which are not `ε`-dense in a graph `G`. Note that we
dismiss the diagonal. We do not care whether `s` is `ε`-dense with itself. The parts of `P` are
nonempty, so the edge density between two of them exists. -/
noncomputable def sparsePairs (ε : 𝕜) : Finset (Finset α × Finset α) :=
  P.parts.offDiag.filter fun uv ↦ ∃ (hu : uv.1 ∈ P.parts) (hv : uv.2 ∈ P.parts),
    G.edgeDensity uv.1 uv.2 (P.nonempty_of_mem_parts hu) (P.nonempty_of_mem_parts hv) < ε

@[simp]
lemma mk_mem_sparsePairs (u v : Finset α) (ε : 𝕜) :
    (u, v) ∈ P.sparsePairs G ε ↔ ∃ (hu : u ∈ P.parts) (hv : v ∈ P.parts), u ≠ v ∧
      G.edgeDensity u v (P.nonempty_of_mem_parts hu) (P.nonempty_of_mem_parts hv) < ε := by
  rw [sparsePairs, mem_filter, mem_offDiag]
  exact ⟨fun ⟨⟨_, _, huv⟩, hu, hv, h⟩ ↦ ⟨hu, hv, huv, h⟩,
    fun ⟨hu, hv, huv, h⟩ ↦ ⟨⟨hu, hv, huv⟩, hu, hv, h⟩⟩

lemma sparsePairs_mono {ε ε' : 𝕜} (h : ε ≤ ε') : P.sparsePairs G ε ⊆ P.sparsePairs G ε' :=
  monotone_filter_right _ fun _ _ ⟨hu, hv, huv⟩ ↦ ⟨hu, hv, huv.trans_le h⟩

/-- The pairs of parts of a partition `P` which are not `ε`-uniform in a graph `G`. Note that we
dismiss the diagonal. We do not care whether `s` is `ε`-uniform with itself. The parts of `P` are
nonempty, so the uniformity of two of them is defined. -/
noncomputable def nonUniforms (ε : 𝕜) : Finset (Finset α × Finset α) :=
  P.parts.offDiag.filter fun uv ↦ ∃ (hu : uv.1 ∈ P.parts) (hv : uv.2 ∈ P.parts),
    ¬G.IsUniform ε uv.1 uv.2 (P.nonempty_of_mem_parts hu) (P.nonempty_of_mem_parts hv)

@[simp] lemma mk_mem_nonUniforms :
    (u, v) ∈ P.nonUniforms G ε ↔ ∃ (hu : u ∈ P.parts) (hv : v ∈ P.parts), u ≠ v ∧
      ¬G.IsUniform ε u v (P.nonempty_of_mem_parts hu) (P.nonempty_of_mem_parts hv) := by
  rw [nonUniforms, mem_filter, mem_offDiag]
  exact ⟨fun ⟨⟨_, _, huv⟩, hu, hv, h⟩ ↦ ⟨hu, hv, huv, h⟩,
    fun ⟨hu, hv, huv, h⟩ ↦ ⟨⟨hu, hv, huv⟩, hu, hv, h⟩⟩

theorem nonUniforms_mono {ε ε' : 𝕜} (h : ε ≤ ε') : P.nonUniforms G ε' ⊆ P.nonUniforms G ε :=
  monotone_filter_right _ fun _ _ ⟨hu, hv, huv⟩ ↦
    ⟨hu, hv, mt (SimpleGraph.IsUniform.mono h) huv⟩

theorem nonUniforms_bot (hε : 0 < ε) : (⊥ : Finpartition A).nonUniforms G ε = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro ⟨u, v⟩ huv
  obtain ⟨hu, hv, -, h⟩ := (mk_mem_nonUniforms _ _).1 huv
  rw [parts_bot, mem_map] at hu hv
  obtain ⟨x, -, rfl⟩ := hu
  obtain ⟨y, -, rfl⟩ := hv
  exact h (SimpleGraph.isUniform_singleton.2 hε)

/-- A finpartition of a graph's vertex set is `ε`-uniform (aka `ε`-regular) iff the proportion of
its pairs of parts that are not `ε`-uniform is at most `ε`. -/
def IsUniform (ε : 𝕜) : Prop :=
  (#(P.nonUniforms G ε) : 𝕜) ≤ (#P.parts * (#P.parts ∸ 1) : ℕ) * ε

lemma bot_isUniform (hε : 0 < ε) : (⊥ : Finpartition A).IsUniform G ε := by
  rw [Finpartition.IsUniform, Finpartition.card_bot, nonUniforms_bot _ hε, Finset.card_empty,
    Nat.cast_zero]
  positivity

lemma isUniform_one : P.IsUniform G (1 : 𝕜) := by
  rw [IsUniform, mul_one, Nat.cast_le]
  refine (card_filter_le _ _).trans ?_
  rw [offDiag_card, Nat.mul_monus, mul_one]

variable {P G}

theorem IsUniform.mono {ε ε' : 𝕜} (hP : P.IsUniform G ε) (h : ε ≤ ε') : P.IsUniform G ε' :=
  ((Nat.cast_le.2 <| card_le_card <| P.nonUniforms_mono G h).trans hP).trans <| by gcongr

theorem isUniformOfEmpty (hP : P.parts = ∅) : P.IsUniform G ε := by
  simp [IsUniform, hP, nonUniforms]

theorem nonempty_of_not_uniform (h : ¬P.IsUniform G ε) : P.parts.Nonempty :=
  nonempty_of_ne_empty fun h₁ => h <| isUniformOfEmpty h₁

lemma left_mem_of_mem_nonUniforms (h : (u, v) ∈ P.nonUniforms G ε) : u ∈ P.parts := by
  obtain ⟨hu, -⟩ := (P.mk_mem_nonUniforms G).mp h
  exact hu

lemma swap_mem_nonUniforms (h : (u, v) ∈ P.nonUniforms G ε) : (v, u) ∈ P.nonUniforms G ε := by
  obtain ⟨hu, hv, hne, hnot⟩ := (P.mk_mem_nonUniforms G).mp h
  exact (P.mk_mem_nonUniforms G).mpr ⟨hv, hu, hne.symm, fun h ↦ hnot h.symm⟩

/-- For each ordered nonuniform pair of distinct parts, a cut of the first part.
The cuts for the two orientations must form a single witness. Uniform pairs and
diagonal pairs need no data. -/
structure NonuniformCuts (P : Finpartition A) (G : SimpleGraph α) [DecidableRel G.Adj]
    (ε : 𝕜) where
  /-- The subset of the first block used for this ordered pair. -/
  cut : ∀ {u v}, (u, v) ∈ P.nonUniforms G ε → Finset α
  isWitness : ∀ {u v} (h : (u, v) ∈ P.nonUniforms G ε),
    G.IsNonuniformWitness ε u v (cut h) (cut (swap_mem_nonUniforms h))

/-- Coherent cuts exist. The order used to orient each pair is local to this proof. -/
theorem nonempty_nonuniformCuts (P : Finpartition A) (G : SimpleGraph α) [DecidableRel G.Adj]
    (ε : 𝕜) : Nonempty (P.NonuniformCuts G ε) := by
  classical
  have hex : ∀ u v, (u, v) ∈ P.nonUniforms G ε → ∃ B C,
      G.IsNonuniformWitness ε u v B C := by
    intro u v h
    obtain ⟨hu, hv, _, hn⟩ := (P.mk_mem_nonUniforms G).mp h
    exact SimpleGraph.not_isUniform_iff.mp hn
  choose left right hw using hex
  refine ⟨⟨fun {u v} h ↦ if WellOrderingRel u v then left u v h
    else right v u (swap_mem_nonUniforms h), ?_⟩⟩
  intro u v h
  obtain ⟨_, _, hne, _⟩ := (P.mk_mem_nonUniforms G).mp h
  rcases trichotomous_of WellOrderingRel u v with huv | rfl | hvu
  · rw [ite_eq_left huv, ite_eq_right (asymm huv)]
    exact hw u v h
  · exact (hne rfl).elim
  · rw [ite_eq_right (asymm hvu), ite_eq_left hvu]
    exact (hw v u (swap_mem_nonUniforms h)).symm

namespace NonuniformCuts

variable (W : P.NonuniformCuts G ε)

/-- The cuts of `u` used to form its atoms. Repeated cuts contribute only once. -/
noncomputable def cuts (u : Finset α) : Finset (Finset α) :=
  {v ∈ P.parts | (u, v) ∈ P.nonUniforms G ε}.attach.image fun v ↦
    W.cut ((mem_filter (p := fun w ↦ (u, w) ∈ P.nonUniforms G ε)).mp v.2).2

theorem card_cuts_le (u : Finset α) : #(W.cuts u) ≤ #P.parts := by
  unfold cuts
  grw [card_image_le, card_attach, card_filter_le]

theorem cut_mem_cuts (h : (u, v) ∈ P.nonUniforms G ε) : W.cut h ∈ W.cuts u := by
  have hv := left_mem_of_mem_nonUniforms (swap_mem_nonUniforms h)
  have hv' : v ∈ {w ∈ P.parts | (u, w) ∈ P.nonUniforms G ε} := mem_filter.mpr ⟨hv, h⟩
  unfold cuts
  exact mem_image.mpr ⟨⟨v, hv'⟩, mem_attach _ _, rfl⟩

end NonuniformCuts

/-! ### Equipartitions -/

open SimpleGraph in
lemma IsEquipartition.card_interedges_sparsePairs_le' (hP : P.IsEquipartition)
    (hε : 0 ≤ ε) :
    #((P.sparsePairs G ε).biUnion fun (U, V) ↦ G.interedges U V) ≤ ε * (#A + #P.parts) ^ 2 := by
  calc
    _ ≤ ∑ UV ∈ P.sparsePairs G ε, (#(G.interedges UV.1 UV.2) : 𝕜) := mod_cast card_biUnion_le
    _ ≤ ∑ UV ∈ P.sparsePairs G ε, ε * (#UV.1 * #UV.2) := ?_
    _ ≤ ∑ UV ∈ P.parts.offDiag, ε * (#UV.1 * #UV.2) := by gcongr; apply filter_subset
    _ = ε * ∑ UV ∈ P.parts.offDiag, (#UV.1 * #UV.2 : 𝕜) := (mul_sum _ _ _).symm
    _ ≤ _ := ?_
  · gcongr with ⟨U, V⟩ hUV
    obtain ⟨hU, hV, -, hUV⟩ := (P.mk_mem_sparsePairs G U V ε).1 hUV
    rw [edgeDensity_def] at hUV
    push_cast at hUV
    refine ((div_lt_iff₀ ?_).1 hUV).le
    exact mul_pos (Nat.cast_pos.2 (P.nonempty_of_mem_parts hU).card_pos)
      (Nat.cast_pos.2 (P.nonempty_of_mem_parts hV).card_pos)
  norm_cast
  gcongr
  by_cases hk : #P.parts = 0
  · simp [card_eq_zero.mp hk]
  let q := Nat.euclideanDiv #A #P.parts hk
  calc
    (_ : ℕ) ≤ _ := sum_le_card_nsmul P.parts.offDiag (fun i ↦ #i.1 * #i.2)
            ((q + 1) ^ 2 : ℕ) ?_
    _ ≤ (#P.parts * (q) + #P.parts) ^ 2 := ?_
    _ ≤ _ := by
      gcongr
      exact (Nat.le_euclideanDiv_iff_mul_le hk).1 le_rfl
  · simp only [Prod.forall, and_imp, mem_offDiag, sq]
    rintro U V hU hV -
    exact_mod_cast Nat.mul_le_mul (hP.card_part_le_average_add_one hU)
      (hP.card_part_le_average_add_one hV)
  · rw [smul_eq_mul, offDiag_card, Nat.monus_mul, ← sq, ← mul_pow, mul_add_one (α := ℕ)]
    exact Nat.monus_le _ _

lemma IsEquipartition.card_interedges_sparsePairs_le (hP : P.IsEquipartition) (hε : 0 ≤ ε) :
    #((P.sparsePairs G ε).biUnion fun (U, V) ↦ G.interedges U V) ≤ 4 * ε * #A ^ 2 := by
  calc
    _ ≤ _ := hP.card_interedges_sparsePairs_le' hε
    _ ≤ ε * (#A + #A) ^ 2 := by gcongr; exact P.card_parts_le_card
    _ = _ := by ring

private lemma aux {i j : ℕ} (hj : 0 < j) :
    j * (j ∸ 1) * (Nat.euclideanDiv i j hj.ne' + 1) ^ 2 < (i + j) ^ 2 := by
  have : j * (j ∸ 1) < j ^ 2 := by
    rw [sq]; exact Nat.mul_lt_mul_of_pos_left (Nat.monus_lt hj zero_lt_one) hj
  apply (Nat.mul_lt_mul_of_pos_right this <| pow_pos Nat.succ_pos' _).trans_le
  rw [← mul_pow, Nat.mul_succ]
  gcongr
  exact (Nat.le_euclideanDiv_iff_mul_le hj.ne').1 le_rfl

lemma IsEquipartition.card_biUnion_offDiag_le' {hPUnit : IsUnit (#P.parts : 𝕜)}
    (hP : P.IsEquipartition) :
    (#(P.parts.biUnion offDiag) : 𝕜) ≤ (#A : 𝕜) * (#A + #P.parts) / (#P.parts : 𝕜) := by
  let q := Nat.euclideanDiv #A #P.parts (Nat.cast_ne_zero.mp hPUnit.ne_zero)
  have hq : #P.parts * q ≤ #A :=
    (Nat.le_euclideanDiv_iff_mul_le (Nat.cast_ne_zero.mp hPUnit.ne_zero)).1 le_rfl
  calc
    _ ≤ (#P.parts : 𝕜) * ((q : 𝕜) * ↑(q + 1)) :=
        mod_cast card_biUnion_le_card_mul _ _ _ fun U hU ↦ ?_
    _ = #P.parts * (q : 𝕜) * ↑(q + 1) := by rw [mul_assoc]
    _ ≤ (#A : 𝕜) * ((#A : 𝕜) / (#P.parts : 𝕜) + 1) :=
        mul_le_mul (mod_cast hq) ?_ (by positivity) (by positivity)
    _ = _ := by rw [← div_add_same, mul_div_assoc₀]
  · simpa [q] using (Nat.cast_div_le (m := #A) (n := #P.parts) (hn := hPUnit))
  suffices (#U ∸ 1) * #U ≤ q * (q + 1) by
    rwa [Nat.monus_mul, one_mul, ← offDiag_card] at this
  have := hP.card_part_le_average_add_one hU
  refine Nat.mul_le_mul ((Nat.monus_le_monus_right this 1).trans ?_) this
  simp [q]

lemma IsEquipartition.card_biUnion_offDiag_le (hε : 0 < ε) (hP : P.IsEquipartition)
    (hP' : 4 / ε ≤ #P.parts) : #(P.parts.biUnion offDiag) ≤ ε / 2 * #A ^ 2 := by
  obtain rfl | hA : A = ⊥ ∨ _ := A.eq_empty_or_nonempty
  · simp [Subsingleton.elim P ⊥]
  have hPpos : (0 : 𝕜) < #P.parts := Nat.cast_pos.2 (P.parts_nonempty hA.ne_empty).card_pos
  apply (hP.card_biUnion_offDiag_le' (hPUnit := hPpos.ne'.isUnit)).trans
  rw [div_le_iff₀ hPpos]
  have : (#A : 𝕜) + #P.parts ≤ 2 * #A := by
    rw [two_mul]; gcongr; exact P.card_parts_le_card
  refine (mul_le_mul_of_nonneg_left this <| by positivity).trans ?_
  suffices 1 ≤ ε / 4 * #P.parts by
    rw [mul_left_comm, ← sq]
    convert! mul_le_mul_of_nonneg_left this (mul_nonneg zero_le_two <| sq_nonneg (#A : 𝕜)) using 1
      <;> ring
  rwa [← div_le_iff₀', one_div_div₀]
  positivity

lemma IsEquipartition.sum_nonUniforms_lt' (hA : A.Nonempty) (hε : 0 < ε) (hP : P.IsEquipartition)
    (hG : P.IsUniform G ε) :
    ∑ i ∈ P.nonUniforms G ε, (#i.1 * #i.2 : 𝕜) < ε * (#A + #P.parts) ^ 2 := by
  let q := Nat.euclideanDiv #A #P.parts (P.parts_nonempty hA.ne_empty).card_pos.ne'
  calc
    _ ≤ #(P.nonUniforms G ε) • (↑(q + 1) : 𝕜) ^ 2 :=
      sum_le_card_nsmul _ _ _ ?_
    _ = _ := nsmul_eq_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hG <| by positivity
    _ < _ := ?_
  · simp only [Prod.forall, Finpartition.mk_mem_nonUniforms, forall_exists_index, and_imp]
    rintro U V hU hV - -
    rw [sq, ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le]
    exact Nat.mul_le_mul (hP.card_part_le_average_add_one hU)
      (hP.card_part_le_average_add_one hV)
  · rw [mul_right_comm _ ε, mul_comm ε]
    gcongr
    norm_cast
    exact aux (P.parts_nonempty hA.ne_empty).card_pos

lemma IsEquipartition.sum_nonUniforms_lt (hA : A.Nonempty) (hε : 0 < ε) (hP : P.IsEquipartition)
    (hG : P.IsUniform G ε) :
    #((P.nonUniforms G ε).biUnion fun (U, V) ↦ U ×ˢ V) < 4 * ε * #A ^ 2 := by
  calc
    _ ≤ ∑ i ∈ P.nonUniforms G ε, (#i.1 * #i.2 : 𝕜) := by
        norm_cast; simp_rw [← card_product]; exact card_biUnion_le
    _ < _ := hP.sum_nonUniforms_lt' hA hε hG
    _ ≤ ε * (#A + #A) ^ 2 := by gcongr; exact P.card_parts_le_card
    _ = _ := by ring

end Finpartition

/-! ### Reduced graph -/

namespace SimpleGraph

/-- The reduction of the graph `G` along partition `P` has edges between `ε`-uniform pairs of parts
that have edge density at least `δ`. -/
@[simps] def regularityReduced (ε δ : 𝕜) : SimpleGraph α where
  Adj a b := G.Adj a b ∧ ∃ U, ∃ hU : U ∈ P.parts, ∃ V, ∃ hV : V ∈ P.parts, a ∈ U ∧ b ∈ V ∧
    U ≠ V ∧ G.IsUniform ε U V (P.nonempty_of_mem_parts hU) (P.nonempty_of_mem_parts hV) ∧
    δ ≤ G.edgeDensity U V (P.nonempty_of_mem_parts hU) (P.nonempty_of_mem_parts hV)
  symm.symm a b := by
    rintro ⟨ab, U, UP, V, VP, xU, yV, UV, GUV, εUV⟩
    refine ⟨ab.symm, V, VP, U, UP, yV, xU, UV.symm, GUV.symm, ?_⟩
    rwa [edgeDensity_comm]

noncomputable instance regularityReduced.instDecidableRel_adj :
    DecidableRel (G.regularityReduced P ε δ).Adj :=
  inferInstanceAs <| DecidableRel (mk _ _).Adj

variable {G P}

lemma regularityReduced_le : G.regularityReduced P ε δ ≤ G := fun _ _ ↦ And.left

lemma regularityReduced_mono {ε₁ ε₂ : 𝕜} (hε : ε₁ ≤ ε₂) :
    G.regularityReduced P ε₁ δ ≤ G.regularityReduced P ε₂ δ :=
  fun _a _b ⟨hab, U, hU, V, hV, ha, hb, hUV, hGε, hGδ⟩ ↦
    ⟨hab, U, hU, V, hV, ha, hb, hUV, hGε.mono hε, hGδ⟩

lemma regularityReduced_anti {δ₁ δ₂ : 𝕜} (hδ : δ₁ ≤ δ₂) :
    G.regularityReduced P ε δ₂ ≤ G.regularityReduced P ε δ₁ :=
  fun _a _b ⟨hab, U, hU, V, hV, ha, hb, hUV, hUVε, hUVδ⟩ ↦
    ⟨hab, U, hU, V, hV, ha, hb, hUV, hUVε, hδ.trans hUVδ⟩

lemma unreduced_edges_subset :
    (A ×ˢ A).filter (fun (x, y) ↦ G.Adj x y ∧ ¬ (G.regularityReduced P (ε / 8) (ε / 4)).Adj x y) ⊆
      (P.nonUniforms G (ε / 8)).biUnion (fun (U, V) ↦ U ×ˢ V) ∪ P.parts.biUnion offDiag ∪
        (P.sparsePairs G (ε / 4)).biUnion fun (U, V) ↦ G.interedges U V := by
  rintro ⟨x, y⟩
  simp only [mem_filter, regularityReduced_adj, not_and, not_exists,
    not_le, mem_biUnion, mem_union, mem_product, Prod.exists, mem_offDiag, and_imp,
    or_assoc, and_assoc, P.mk_mem_nonUniforms, Finpartition.mk_mem_sparsePairs, mem_interedges_iff]
  intro hx hy h h'
  replace h' := h' h
  obtain ⟨U, hU, hx⟩ := P.exists_mem hx
  obtain ⟨V, hV, hy⟩ := P.exists_mem hy
  obtain rfl | hUV := eq_or_ne U V
  · exact Or.inr (Or.inl ⟨U, hU, hx, hy, G.ne_of_adj h⟩)
  by_cases h₂ : G.IsUniform (ε / 8) U V (P.nonempty_of_mem_parts hU) (P.nonempty_of_mem_parts hV)
  · exact Or.inr <| Or.inr ⟨U, V, ⟨hU, hV, hUV, h' _ hU _ hV hx hy hUV h₂⟩, hx, hy, h⟩
  · exact Or.inl ⟨U, V, ⟨hU, hV, hUV, h₂⟩, hx, hy⟩

end SimpleGraph
