/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Combinatorics.SimpleGraph.Extremal.TuranDensity
import Mathlib.Combinatorics.SimpleGraph.Operations

/-! # Numberings change labels and preserve graph invariants -/

open SimpleGraph

/-- info: Unknown constant `SimpleGraph.overFin` -/
#guard_msgs in
#check_failure SimpleGraph.overFin

/-- info: Unknown constant `SimpleGraph.overFinIso` -/
#guard_msgs in
#check_failure SimpleGraph.overFinIso

section
variable {V W : Type*} {n : ℕ} (G : SimpleGraph V) (e f : V ≃ Fin n)

example (i j : Fin n) : (G.comap e.symm).Adj i j ↔ G.Adj (e.symm i) (e.symm j) := Iff.rfl

example (x : V) : (Iso.comap e.symm G).symm x = e x := rfl

example : G.comap (Equiv.refl V).symm = G := rfl

example (σ : Equiv.Perm (Fin n)) :
    (G.comap e.symm).comap σ.symm = G.comap (e.trans σ).symm := rfl

example (i : Fin n) :
    ((Iso.comap f.symm G).symm.comp (Iso.comap e.symm G)) i = f (e.symm i) := rfl

example (H : SimpleGraph W) : H ⊑ G.comap e.symm ↔ H ⊑ G.comap f.symm :=
  isContained_congr_right ((Iso.comap f.symm G).symm.comp (Iso.comap e.symm G))

example [DecidableRel G.Adj] :
    (G.comap e.symm).edgeFinset.card = (G.comap f.symm).edgeFinset.card :=
  ((Iso.comap f.symm G).symm.comp (Iso.comap e.symm G)).card_edgeFinset_eq

end

example (G : SimpleGraph Empty) (e : Empty ≃ Fin 0) : G ≃g G.comap e.symm :=
  (Iso.comap e.symm G).symm

private abbrev single : SimpleGraph (Fin 3) := edge 0 1
private abbrev swapLabels : Equiv.Perm (Fin 3) := Equiv.swap 1 2

private lemma movedEdge : single.Adj 0 1 ∧ ¬ (single.comap swapLabels.symm).Adj 0 1 ∧
    (single.comap swapLabels.symm).Adj 0 2 := by
  simp only [single, comap_adj, edge_adj]
  decide

example : single ≠ single.comap swapLabels.symm := by
  intro he
  have h := movedEdge.1
  rw [he] at h
  exact movedEdge.2.1 h

example : single.edgeFinset.card = 1 ∧ (single.comap swapLabels.symm).edgeFinset.card = 1 := by
  rw [(Iso.comap swapLabels.symm single).card_edgeFinset_eq, and_self]
  simp [single, edgeFinset, edgeSet_edge_of_ne (by decide : (0 : Fin 3) ≠ 1)]
