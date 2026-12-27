/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

/-! # Nonadjacency classes, their fibers and descent of graph homomorphisms -/

open SimpleGraph

namespace MultipartiteFibers

section Transport

variable {V W U : Type*} {A : SimpleGraph V} {B : SimpleGraph W} {C : SimpleGraph U}
  (a : A.IsCompleteMultipartite) (b : B.IsCompleteMultipartite) (c : C.IsCompleteMultipartite)

example : A ≃g completeMultipartiteGraph
    (fun i : Quotient a.setoid ↦ {x // Quotient.mk a.setoid x = i}) := a.iso

example (x : V) : a.iso x = ⟨a.partOf x, x, rfl⟩ := rfl

example (i : Quotient a.setoid) (x : a.part i) :
    (a.fiberEmbedding a .refl i x).val = x.val := rfl

example (f : A ↪g B) (g : B ↪g C) (i : Quotient a.setoid) (x : a.part i) :
    (⟨_, a.fiberEmbedding c (g.comp f) i x⟩ : Σ j, c.part j) =
      ⟨_, b.fiberEmbedding c g _ (a.fiberEmbedding b f i x)⟩ :=
  Sigma.subtype_ext (a.partEmbedding_comp b c f g i) rfl

example (p : Quotient a.setoid ↪ Quotient b.setoid) (e : ∀ i, a.part i ↪ b.part (p i))
    (i : Quotient a.setoid) (x : a.part i) :
    (⟨_, a.fiberEmbedding b (a.embeddingOfParts b p e) i x⟩ : Σ j, b.part j) = ⟨p i, e i x⟩ :=
  Sigma.subtype_ext (congrArg (· i) (a.partEmbedding_embeddingOfParts b p e))
    (a.embeddingOfParts_apply b p e i x)

example (f : A ≃g B) : a.isoOfParts b (a.partEquiv b f) (a.fiberEquiv b f) = f :=
  a.isoOfParts_fiberEquiv b f

end Transport

private theorem emptyGraph : (⊥ : SimpleGraph Empty).IsCompleteMultipartite :=
  IsCompleteMultipartite.bot

example : IsEmpty (Quotient emptyGraph.setoid) := inferInstance

example : IsEmpty (Σ c, emptyGraph.part c) := ⟨fun z ↦ z.2.val.elim⟩

example : (⊥ : SimpleGraph Empty).Colorable 0 :=
  emptyGraph.colorable_of_cliqueFree (n := 1) (cliqueFree_of_card_lt (by simp))

-- In a complete graph every class has exactly one vertex.
example {V : Type*} (h : (⊤ : SimpleGraph V).IsCompleteMultipartite) (c : Quotient h.setoid) :
    Nonempty (h.part c) ∧ Subsingleton (h.part c) := by
  refine ⟨h.part_nonempty c, ⟨fun x y ↦ Subtype.ext ?_⟩⟩
  exact not_ne_iff.mp (h.partOf_eq_iff.mp (x.property.trans y.property.symm))

private abbrev G := completeBipartiteGraph Bool Unit

private theorem bip : G.IsCompleteMultipartite :=
  IsCompleteMultipartite.completeBipartiteGraph Bool Unit

private theorem samePart : bip.partOf (.inl true) = bip.partOf (.inl false) :=
  bip.partOf_eq_iff.mpr (by simp [G])

-- The two left vertices are distinct elements of the very same fiber.
example :
    let c := bip.partOf (.inl false)
    let x : bip.part c := ⟨.inl false, rfl⟩
    let y : bip.part c := ⟨.inl true, samePart⟩
    x ≠ y ∧ bip.iso.symm ⟨c, x⟩ = .inl false ∧ bip.iso.symm ⟨c, y⟩ = .inl true := by
  intro c x y
  refine ⟨fun h ↦ ?_, rfl, rfl⟩
  have : (Sum.inl false : Bool ⊕ Unit) = .inl true := congrArg Subtype.val h
  cases this

example (b : Bool) :
    (completeMultipartiteGraph bip.part).Adj (bip.iso (.inl b)) (bip.iso (.inr ())) :=
  bip.adj_iff.mp (by simp [G])

example : ¬ (completeMultipartiteGraph bip.part).Adj
    (bip.iso (.inl true)) (bip.iso (.inl false)) :=
  fun h ↦ h samePart

example (x : bip.part (bip.partOf (.inr ()))) : x.val = .inr () := by
  obtain ⟨x, hx⟩ := x
  cases x with
  | inl b => exact (bip.partOf_eq_iff.mp hx (by simp [G])).elim
  | inr u => rfl

example : G.Colorable 2 := by
  have h : G.CliqueFree 3 :=
    (CompleteBipartiteGraph.bicoloring Bool Unit).colorable.cliqueFree (by simp)
  exact bip.colorable_of_cliqueFree h

-- The identity on the three labels adds an edge between the two left vertices in K₃.
private abbrev intoTriangle : G →g (⊤ : SimpleGraph (Bool ⊕ Unit)) := Hom.ofLE le_top

private theorem triangle : (⊤ : SimpleGraph (Bool ⊕ Unit)).IsCompleteMultipartite :=
  IsCompleteMultipartite.top

example : Function.Injective intoTriangle ∧
    ¬ ∃ p : Quotient bip.setoid → Quotient triangle.setoid,
      ∀ x, p (bip.partOf x) = triangle.partOf (intoTriangle x) := by
  refine ⟨Function.injective_id, ?_⟩
  rw [bip.exists_partMap_iff triangle intoTriangle]
  intro reflects
  have he : (⊤ : SimpleGraph (Bool ⊕ Unit)).Adj
      (intoTriangle (.inl true)) (intoTriangle (.inl false)) := by
    change (Sum.inl true : Bool ⊕ Unit) ≠ .inl false
    decide
  exact bip.partOf_eq_iff.mp samePart (reflects he)

-- The ordinary bicoloring collapses the left fiber and still induces a map on classes.
private abbrev collapse : G →g (⊤ : SimpleGraph Bool) :=
  CompleteBipartiteGraph.bicoloring Bool Unit

private theorem edge : (⊤ : SimpleGraph Bool).IsCompleteMultipartite :=
  IsCompleteMultipartite.top

example : ¬ Function.Injective collapse ∧
    ∃ p : Quotient bip.setoid → Quotient edge.setoid,
      ∀ x, p (bip.partOf x) = edge.partOf (collapse x) := by
  refine ⟨fun hinj ↦ ?_, (bip.exists_partMap_iff edge collapse).mpr ?_⟩
  · have : (Sum.inl true : Bool ⊕ Unit) = .inl false := hinj rfl
    cases this
  · intro x y
    change x.isRight ≠ y.isRight → G.Adj x y
    cases x <;> cases y <;> simp [G]

end MultipartiteFibers
