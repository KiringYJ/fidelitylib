/-
Copyright (c) 2026 Jun Kwon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Nelson, Jun Kwon
-/
module

public import Mathlib.Combinatorics.Graph.Subgraph
public import Mathlib.Order.LatticeIntervals

/-!
# Deletion of edges and vertices

This file defines the deletion of edges and vertices from a graph.

## Main definitions

- `restrict`: the subgraph of `G` restricted to the edges in `F` without
  removing vertices
- `deleteEdges`: the subgraph of `G` with the edges in `F` deleted
- `Graph.induce`: the greatest subgraph on a subset of the vertices of `G`
- `addIsolated`: enlarge the vertex set without changing the links
- `deleteVerts`: the graph obtained from `G` by deleting the set `X` of vertices

For `X : Set.Iic V(G)`, the subgraph `G.induce X : Set.Iic G` retains the original
vertex and edge labels. Its value is a graph on the same ambient types as `G`, and
its property gives the subgraph relation. A set of ambient labels can also specify
vertices to delete or new isolated vertices to add. The edge cut of such a set
depends only on its intersection with `V(G)`, as shown in
`Mathlib.Combinatorics.Graph.Connected.EdgeCut`.

## Tags

graphs, edge deletion, vertex deletion
-/

public section

variable {α β : Type*} {x y : α} {e : β} {G H : Graph α β} {F F₀ : Set β} {X : Set α}

open Set

namespace Graph

/-- Restrict `G : Graph α β` to the edges in a set `E₀` without removing vertices -/
@[expose, simps (attr := grind =)]
def restrict (G : Graph α β) (E₀ : Set β) : Graph α β where
  vertexSet := V(G)
  edgeSet := E(G) ∩ E₀
  IsLink e x y := e ∈ E₀ ∧ G.IsLink e x y
  isLink_symm e he := { symm x y h := ⟨h.1, h.2.symm⟩ }
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h h' := h.2.left_eq_or_eq h'.2
  edge_mem_iff_exists_isLink e := ⟨fun h ↦ by simp [G.exists_isLink_of_mem_edgeSet h.1, h.2],
    fun ⟨x, y, h⟩ ↦ ⟨h.2.edge_mem, h.1⟩⟩

@[simp]
lemma restrict_le {E₀ : Set β} : G.restrict E₀ ≤ G where
  vertexSet_mono := le_rfl
  isLink_mono := by simp

@[simp]
lemma restrict_eq_self_iff (G : Graph α β) (E₀ : Set β) : G.restrict E₀ = G ↔ E(G) ⊆ E₀ :=
  ⟨fun h ↦ by simpa using h.ge.edgeSet_mono,
    fun h ↦ (Compatible.of_le restrict_le).ext (by simp) (by simpa)⟩

@[simp]
lemma restrict_self (G : Graph α β) : G.restrict E(G) = G :=
  (Compatible.of_le_le (G := G) (by simp) (by simp)).ext rfl (by simp)

@[simp]
lemma restrict_edgeSet_inter (G : Graph α β) (F : Set β) : G.restrict (E(G) ∩ F) = G.restrict F :=
  (Compatible.of_le_le (G := G) (by simp) (by simp)).ext (by simp) (by simp)

@[simp]
lemma restrict_inter_edgeSet (G : Graph α β) (F : Set β) :
    G.restrict (F ∩ E(G)) = G.restrict F := by
  rw [inter_comm, restrict_edgeSet_inter]

@[gcongr]
lemma restrict_mono_left (h : H ≤ G) (F : Set β) : H.restrict F ≤ G.restrict F := by
  refine (Compatible.of_le_le (G := G) (restrict_le.trans h) (by simp)).le_iff.mpr ⟨?_, ?_⟩
  · simpa using h.vertexSet_mono
  simp [inter_subset_left.trans h.edgeSet_mono]

@[gcongr]
lemma restrict_mono_right (G : Graph α β) (hss : F₀ ⊆ F) : G.restrict F₀ ≤ G.restrict F where
  vertexSet_mono := subset_rfl
  isLink_mono _ _ _ := fun h ↦ ⟨hss h.1, h.2⟩

@[simp, grind =]
lemma restrict_inc : (G.restrict F).Inc e x ↔ G.Inc e x ∧ e ∈ F := by
  simp [Inc, and_comm]

@[simp, grind =]
lemma restrict_isLoopAt : (G.restrict F).IsLoopAt e x ↔ G.IsLoopAt e x ∧ e ∈ F := by
  simp [← isLink_self_iff, and_comm]

@[simp]
lemma restrict_restrict (G : Graph α β) (F₁ F₂ : Set β) :
    (G.restrict F₁).restrict F₂ = G.restrict (F₁ ∩ F₂) := by
  refine (Compatible.of_le_le (G := G) (restrict_le.trans (by simp)) (by simp)).ext (by simp) ?_
  simp only [edgeSet_restrict]
  rw [← inter_assoc, inter_comm _ F₂]

/-- Delete a set `F` of edges from `G`. This is a special case of `restrict`,
but we define it with `copy` so that the edge set is definitionally equal to `E(G) \ F`. -/
@[expose, simps! (attr := grind =)]
def deleteEdges (G : Graph α β) (F : Set β) : Graph α β :=
  (G.restrict (E(G) \ F)).copy (edgeSet := E(G) \ F)
  (IsLink := fun e x y ↦ G.IsLink e x y ∧ e ∉ F) rfl (by simp)
  (fun e x y ↦ by
    simp only [restrict_isLink, mem_sdiff, and_comm, and_congr_left_iff, and_iff_left_iff_imp]
    exact fun h _ ↦ h.edge_mem)

@[simp]
lemma restrict_edgeSet_sdiff_eq_deleteEdges (G : Graph α β) (F : Set β) :
    G.restrict (E(G) \ F) = G.deleteEdges F := copy_eq .. |>.symm

@[deprecated (since := "2026-06-03")]
alias restrict_edgeSet_diff_eq_deleteEdges := restrict_edgeSet_sdiff_eq_deleteEdges

@[simp]
lemma deleteEdges_le : G.deleteEdges F ≤ G := by
  simp [← restrict_edgeSet_sdiff_eq_deleteEdges]

lemma restrict_eq_deleteEdges (G : Graph α β) (F : Set β) :
    G.restrict F = G.deleteEdges (E(G) \ F) :=
  (Compatible.of_le_le restrict_le deleteEdges_le).ext rfl (by simp)

@[simp, grind =]
lemma deleteEdges_empty : G.deleteEdges ∅ = G := by
  simp [← restrict_edgeSet_sdiff_eq_deleteEdges]

@[gcongr]
lemma deleteEdges_mono_left (h : H ≤ G) (F : Set β) : H.deleteEdges F ≤ G.deleteEdges F := by
  simp_rw [← restrict_edgeSet_sdiff_eq_deleteEdges]
  refine (restrict_mono_left h (E(H) \ F)).trans (G.restrict_mono_right ?_)
  exact sdiff_subset_sdiff_left h.edgeSet_mono

@[simp, grind =]
lemma deleteEdges_inc : (G.deleteEdges F).Inc e x ↔ G.Inc e x ∧ e ∉ F := by
  simp [Inc, and_comm]

@[simp, grind =]
lemma deleteEdges_isLoopAt : (G.deleteEdges F).IsLoopAt e x ↔ G.IsLoopAt e x ∧ e ∉ F := by
  simp only [← restrict_edgeSet_sdiff_eq_deleteEdges, restrict_isLoopAt, mem_sdiff,
    and_congr_right_iff, and_iff_right_iff_imp]
  exact fun h _ ↦ h.edge_mem

@[simp]
lemma deleteEdges_deleteEdges (G : Graph α β) (F₁ F₂ : Set β) :
    (G.deleteEdges F₁).deleteEdges F₂ = G.deleteEdges (F₁ ∪ F₂) := by
  simp only [← restrict_edgeSet_sdiff_eq_deleteEdges, sdiff_eq_compl_inter, restrict_inter_edgeSet,
    edgeSet_restrict, restrict_restrict, compl_union]
  rw [← inter_comm, inter_comm F₁ᶜ, inter_assoc, inter_assoc, inter_self, inter_comm,
    inter_assoc, inter_comm, restrict_inter_edgeSet, inter_comm]

/-! ### Induced subgraphs -/

/-- Induce on a subset of the vertices of `G`. Every edge with both ends in that
subset survives, including loops and each of a family of parallel edges. -/
@[expose]
protected def induce (G : Graph α β) (X : Iic V(G)) : Iic G :=
  ⟨{ vertexSet := X.val
     IsLink e x y := G.IsLink e x y ∧ x ∈ X.val ∧ y ∈ X.val
     isLink_symm _ _ := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
     eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h h' := h.1.left_eq_or_eq h'.1
     left_mem_of_isLink _ _ _ h := h.2.1 },
   ⟨X.property, fun _ _ _ h ↦ h.1⟩⟩

@[simp, grind =]
lemma vertexSet_induce (G : Graph α β) (X : Iic V(G)) : V((G.induce X).val) = X.val := rfl

@[simp, grind =]
lemma induce_isLink (G : Graph α β) (X : Iic V(G)) :
    (G.induce X).val.IsLink e x y ↔ G.IsLink e x y ∧ x ∈ X.val ∧ y ∈ X.val := Iff.rfl

@[simp, grind =]
lemma induce_isLoopAt (G : Graph α β) (X : Iic V(G)) :
    (G.induce X).val.IsLoopAt e x ↔ G.IsLoopAt e x ∧ x ∈ X.val := by
  simp only [← isLink_self_iff, induce_isLink, and_self]

lemma edgeSet_induce (G : Graph α β) (X : Iic V(G)) :
    E((G.induce X).val) = {e | ∃ x y, G.IsLink e x y ∧ x ∈ X.val ∧ y ∈ X.val} := rfl

@[simp]
lemma induce_isInducedSubgraph (G : Graph α β) (X : Iic V(G)) : (G.induce X).val ≤i G :=
  ⟨(G.induce X).property, fun _ _ _ h hx hy ↦ ⟨h, hx, hy⟩⟩

/-- Induction gives the greatest subgraph of `G` with all vertices in `X`. -/
lemma le_induce_iff (hHG : H ≤ G) (X : Iic V(G)) :
    H ≤ (G.induce X).val ↔ V(H) ⊆ X.val :=
  ⟨(·.vertexSet_mono), fun h ↦ (G.induce_isInducedSubgraph X).le_of_le_subset hHG h⟩

lemma induce_mono (G : Graph α β) : Monotone G.induce :=
  fun X Y h ↦ (le_induce_iff (G.induce X).property Y).mpr h

@[simp, grind =]
lemma induce_top (G : Graph α β) : G.induce ⊤ = ⊤ :=
  Subtype.ext ((G.induce_isInducedSubgraph ⊤).ext_of_vertexSet rfl)

@[simp, grind =]
lemma induce_bot (G : Graph α β) : G.induce ⊥ = ⊥ :=
  Subtype.ext (vertexSet_eq_empty_iff.mp rfl)

@[simp]
lemma induce_induce (G : Graph α β) (X : Iic V(G)) (Y : Iic V((G.induce X).val)) :
    ((G.induce X).val.induce Y).val =
      (G.induce ⟨Y.val, fun _ hy ↦ X.property (Y.property hy)⟩).val := by
  have h := ((G.induce X).val.induce_isInducedSubgraph Y).trans (G.induce_isInducedSubgraph X)
  exact le_antisymm ((le_induce_iff h.le _).mpr subset_rfl)
    (h.le_of_le_subset (G.induce _).property subset_rfl)

lemma induce_inf_isLink (G : Graph α β) (X Y : Iic V(G)) :
    (G.induce (X ⊓ Y)).val.IsLink e x y ↔
      (G.induce X).val.IsLink e x y ∧ (G.induce Y).val.IsLink e x y := by
  simp only [induce_isLink, Iic.coe_inf, Set.inf_eq_inter, mem_inter_iff]
  tauto

/-- Inducing on a union gives the union of the two link relations exactly when
there is no link between the two differences. -/
lemma induce_sup_isLink_iff (G : Graph α β) (X Y : Iic V(G)) :
    (∀ e x y, (G.induce (X ⊔ Y)).val.IsLink e x y ↔
      (G.induce X).val.IsLink e x y ∨ (G.induce Y).val.IsLink e x y) ↔
      ¬ ∃ e x y, G.IsLink e x y ∧ x ∈ X.val \ Y.val ∧ y ∈ Y.val \ X.val := by
  simp only [induce_isLink, Iic.coe_sup, Set.sup_eq_union, mem_union, mem_sdiff]
  constructor
  · rintro h ⟨e, x, y, hxy, ⟨hx, hx'⟩, hy, hy'⟩
    exact ((h e x y).mp ⟨hxy, .inl hx, .inr hy⟩).elim (fun h ↦ hy' h.2.2) (fun h ↦ hx' h.2.1)
  · intro h e x y
    constructor
    · rintro ⟨hxy, hx, hy⟩
      have hyx := hxy.symm
      grind
    · tauto

/-! ### Isolated extensions and vertex deletion -/

/-- Add the vertices of `Y` missing from `G` as isolated vertices. The links at any
vertices already present in `G` stay unchanged. -/
@[expose, simps (attr := grind =)]
def addIsolated (G : Graph α β) (Y : Set α) : Graph α β :=
  { G with
    vertexSet := V(G) ∪ Y
    left_mem_of_isLink := fun _ _ _ h ↦ Or.inl h.left_mem }

@[simp, grind =]
lemma addIsolated_inc (G : Graph α β) (Y : Set α) :
    (G.addIsolated Y).Inc e x ↔ G.Inc e x := Iff.rfl

@[simp, grind =]
lemma addIsolated_isLoopAt (G : Graph α β) (Y : Set α) :
    (G.addIsolated Y).IsLoopAt e x ↔ G.IsLoopAt e x := Iff.rfl

@[simp]
lemma addIsolated_eq_self_iff (G : Graph α β) (Y : Set α) :
    G.addIsolated Y = G ↔ Y ⊆ V(G) :=
  ⟨fun h ↦ subset_union_right.trans h.le.vertexSet_mono,
    fun h ↦ Graph.ext (union_eq_self_of_subset_right h) fun _ _ _ ↦ Iff.rfl⟩

@[simp]
lemma addIsolated_empty (G : Graph α β) : G.addIsolated ∅ = G := by
  simp

lemma vertexSet_addIsolated_induce (G : Graph α β) (S : Set α) :
    V((G.induce ⟨S ∩ V(G), inter_subset_right⟩).val.addIsolated (S \ V(G))) = S :=
  inter_union_sdiff _ _

lemma addIsolated_induce_isLink (G : Graph α β) (S : Set α) :
    ((G.induce ⟨S ∩ V(G), inter_subset_right⟩).val.addIsolated (S \ V(G))).IsLink e x y ↔
      G.IsLink e x y ∧ x ∈ S ∧ y ∈ S := by
  simp only [addIsolated_isLink, induce_isLink, mem_inter_iff, and_congr_right_iff]
  exact fun h ↦ by simp [h.left_mem, h.right_mem]

/-- The graph obtained from `G` by deleting a set of vertices. -/
def deleteVerts (G : Graph α β) (X : Set α) : Graph α β :=
  (G.induce ⟨V(G) \ X, sdiff_subset⟩).val

@[simp, grind =]
lemma vertexSet_deleteVerts (G : Graph α β) (X : Set α) : V(G.deleteVerts X) = V(G) \ X := by
  unfold deleteVerts
  rfl

@[simp, grind =]
lemma deleteVerts_isLink (G : Graph α β) (X : Set α) :
    (G.deleteVerts X).IsLink e x y ↔ (G.IsLink e x y ∧ x ∉ X ∧ y ∉ X) := by
  simp only [deleteVerts, induce_isLink, mem_sdiff, and_congr_right_iff]
  exact fun h ↦ by simp [h.left_mem, h.right_mem]

@[simp]
lemma edgeSet_deleteVerts (G : Graph α β) (X : Set α) :
    E(G.deleteVerts X) = {e | ∃ x y, G.IsLink e x y ∧ x ∉ X ∧ y ∉ X} := by
  simp [edgeSet_eq_setOfPred_exists_isLink]

@[simp]
lemma deleteVerts_eq_self_iff (G : Graph α β) (X : Set α) :
    G.deleteVerts X = G ↔ Disjoint V(G) X := by
  rw [← sdiff_eq_left]
  exact ⟨fun h ↦ congrArg vertexSet h,
    (G.induce_isInducedSubgraph ⟨V(G) \ X, sdiff_subset⟩).ext_of_vertexSet⟩

@[simp, grind =]
lemma deleteVerts_empty (G : Graph α β) : G.deleteVerts (∅ : Set α) = G := by simp

@[simp] lemma deleteVerts_le : G.deleteVerts X ≤ G :=
  (G.induce ⟨V(G) \ X, sdiff_subset⟩).property

end Graph
