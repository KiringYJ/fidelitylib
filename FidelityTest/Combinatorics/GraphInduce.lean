/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Combinatorics.Graph.Connected.EdgeCut

/-! # Induction, isolated vertices and ambient edge cuts in labelled multigraphs -/

open Graph Set

namespace GraphInduce

section

variable {α β : Type*} (G : Graph α β)

example : Iic V(G) → Iic G := G.induce

example (X : Iic V(G)) : (G.induce X).val ≤ G := (G.induce X).property

example (S : Set α) (hS : S ⊆ V(G)) (e : β) (x y : α) :
    (G.induce ⟨S, hS⟩).val.IsLink e x y ↔ G.IsLink e x y ∧ x ∈ S ∧ y ∈ S := Iff.rfl

example (X : Iic V(G)) (Y : Iic V((G.induce X).val)) :
    ((G.induce X).val.induce Y).val =
      (G.induce ⟨Y.val, fun _ hy ↦ X.property (Y.property hy)⟩).val :=
  G.induce_induce X Y

example (S : Set α) :
    G.edgeCut S = ∅ ↔ (G.induce ⟨S ∩ V(G), inter_subset_right⟩).val ≤c G :=
  G.edgeCut_eq_empty_iff S

/--
error: Application type mismatch: The argument
  S
has type
  Set α
but is expected to have type
  ↑(Iic V(G))
in the application
  G.induce S
-/
#guard_msgs in
example (S : Set α) (_hS : S ⊆ V(G)) := G.induce S

end

/--
error: unsolved goals
⊢ False
-/
#guard_msgs in
example := (⊥ : Graph ℕ ℕ).induce ⟨{2}, by simp⟩

-- Edge 0 is a loop at 0, while 1 and 2 are parallel edges with ends 0 and 1.
private def sample : Graph ℕ ℕ where
  vertexSet := {0, 1}
  IsLink e x y := (e = 0 ∧ x = 0 ∧ y = 0) ∨
    ((e = 1 ∨ e = 2) ∧ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)))
  isLink_symm _ _ := ⟨by grind⟩
  eq_or_eq_of_isLink_of_isLink := by grind
  left_mem_of_isLink := by grind

private def first : Iic V(sample) := ⟨{0}, singleton_subset_iff.mpr (Or.inl rfl)⟩

private def second : Iic V(sample) := ⟨{1}, singleton_subset_iff.mpr (Or.inr rfl)⟩

/--
error: Application type mismatch: The argument
  first
has type
  ↑(Iic V(sample))
but is expected to have type
  ↑(Iic V(⊥))
in the application
  ⊥.induce first
-/
#guard_msgs in
example := (⊥ : Graph ℕ ℕ).induce first

example : V(((Graph.noEdge {0, 1} ℕ).induce first).val) = {0} :=
  rfl

private lemma loop : sample.IsLink 0 0 0 := Or.inl ⟨rfl, rfl, rfl⟩

private lemma parallel {e : ℕ} (he : e = 1 ∨ e = 2) : sample.IsLink e 0 1 :=
  Or.inr ⟨he, Or.inl ⟨rfl, rfl⟩⟩

example : (sample.induce first).val.IsLoopAt 0 0 :=
  ⟨loop, rfl, rfl⟩

example : (sample.induce (first ⊔ second)).val.IsLink 1 0 1 ∧
    (sample.induce (first ⊔ second)).val.IsLink 2 0 1 :=
  ⟨⟨parallel (.inl rfl), .inl rfl, .inr rfl⟩, ⟨parallel (.inr rfl), .inl rfl, .inr rfl⟩⟩

example (e : ℕ) :
    ¬ ((sample.induce first).val.IsLink e 0 1 ∨ (sample.induce second).val.IsLink e 0 1) := by
  simp [first, second]

example : ¬ (∀ e x y, (sample.induce (first ⊔ second)).val.IsLink e x y ↔
    (sample.induce first).val.IsLink e x y ∨ (sample.induce second).val.IsLink e x y) := by
  rw [sample.induce_sup_isLink_iff, not_not]
  exact ⟨1, 0, 1, parallel (.inl rfl), ⟨rfl, by simp [second]⟩, rfl, by simp [first]⟩

example (e x y : ℕ) : ¬ (sample.induce (first ⊓ second)).val.IsLink e x y := by
  rw [sample.induce_inf_isLink]
  simp [first, second]
  grind

example : sample.edgeCut {0, 2} = {1, 2} := by
  ext e
  constructor
  · rintro ⟨x, y, hxy, hx, hy⟩
    rcases hxy with ⟨rfl, rfl, rfl⟩ | ⟨he, _⟩
    · exact (hy hx).elim
    · exact he
  · exact fun he ↦ ⟨0, 1, parallel he, Or.inl rfl, by simp⟩

example : sample.edgeCut {0, 2} = sample.edgeCut {0} := by
  rw [← sample.edgeCut_inter_vertexSet {0, 2}]
  congr 1
  ext x
  simp [sample]
  grind

private lemma outside : Disjoint V(sample) {2} := by simp [sample]

example : sample.edgeCut {2} = ∅ := edgeCut_eq_empty_of_disjoint outside

example : sample.deleteVerts {2} = sample := (sample.deleteVerts_eq_self_iff _).mpr outside

example : (sample.addIsolated {0, 2}).IsLoopAt 0 0 := loop

example : ¬ (sample.addIsolated {0, 2}).Inc 1 2 := by
  intro h
  have : 2 ∈ V(sample) := Inc.vertex_mem (G := sample) h
  simp [sample] at this

example : ((⊥ : Graph ℕ ℕ).addIsolated {2}) ≠ ⊥ := by
  simp

example : (sample.addIsolated {2}).induce ⟨{2}, singleton_subset_iff.mpr (Or.inr rfl)⟩ =
    ⟨noEdge {2} ℕ, noEdge_le_iff.mpr (singleton_subset_iff.mpr (Or.inr rfl))⟩ := by
  apply Subtype.ext
  refine Graph.ext rfl fun e x y ↦ ?_
  rw [noEdge_isLink, iff_false]
  rintro ⟨h, rfl, _⟩
  exact disjoint_left.mp outside (IsLink.left_mem (G := sample) h) rfl

end GraphInduce
