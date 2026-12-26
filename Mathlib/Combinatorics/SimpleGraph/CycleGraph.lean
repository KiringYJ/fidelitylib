/-
Copyright (c) 2024 Iván Renison, Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Iván Renison, Bhavik Mehta
-/
module

public import Mathlib.Data.Nat.Monus.Lemmas
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Definition of cycle graphs

This file defines and proves several fact about cycle graphs on `n` vertices and the cycle around
the cycle graph when `n ≥ 3`.

## Main declarations

* `SimpleGraph.cycleGraph n`: the cycle graph over `Fin n`.
* `(SimpleGraph.cycleGraph n).cycle`: the cycle around `cycleGraph (n + 3)` starting at 0.
-/

@[expose] public section

namespace SimpleGraph

open Walk

/-- Cycle graph over `Fin n` -/
def cycleGraph : (n : ℕ) → SimpleGraph (Fin n)
  | 0 | 1 => ⊥
  | _ + 2 => {
    Adj a b := a - b = 1 ∨ b - a = 1
  }

instance : (n : ℕ) → DecidableRel (cycleGraph n).Adj
  | 0 | 1 => fun _ _ => inferInstanceAs (Decidable False)
  | _ + 2 => by unfold cycleGraph; infer_instance

theorem cycleGraph_zero_adj {u v : Fin 0} : ¬(cycleGraph 0).Adj u v := id

theorem cycleGraph_zero_eq_bot : cycleGraph 0 = ⊥ := Subsingleton.elim _ _
theorem cycleGraph_one_eq_bot : cycleGraph 1 = ⊥ := Subsingleton.elim _ _
theorem cycleGraph_zero_eq_top : cycleGraph 0 = ⊤ := Subsingleton.elim _ _
theorem cycleGraph_one_eq_top : cycleGraph 1 = ⊤ := Subsingleton.elim _ _

theorem cycleGraph_two_eq_top : cycleGraph 2 = ⊤ := by
  simp only [SimpleGraph.ext_iff, funext_iff]
  decide

theorem cycleGraph_three_eq_top : cycleGraph 3 = ⊤ := by
  simp only [SimpleGraph.ext_iff, funext_iff]
  decide

theorem cycleGraph_one_adj {u v : Fin 1} : ¬(cycleGraph 1).Adj u v := by
  simp [cycleGraph_one_eq_bot]

theorem cycleGraph_adj {n : ℕ} {u v : Fin (n + 2)} :
    (cycleGraph (n + 2)).Adj u v ↔ u - v = 1 ∨ v - u = 1 := Iff.rfl

theorem cycleGraph_adj' {n : ℕ} {u v : Fin n} :
    (cycleGraph n).Adj u v ↔ (u - v).val = 1 ∨ (v - u).val = 1 := by
  match n with
  | 0 => exact u.elim0
  | 1 => simp [cycleGraph_one_adj]
  | n + 2 => simp [cycleGraph_adj, Fin.ext_iff]

theorem cycleGraph_neighborSet {n : ℕ} {v : Fin (n + 2)} :
    (cycleGraph (n + 2)).neighborSet v = {v - 1, v + 1} := by
  ext w
  simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add', eq_sub_iff_add_eq, eq_comm]

theorem cycleGraph_neighborFinset {n : ℕ} {v : Fin (n + 2)} :
    (cycleGraph (n + 2)).neighborFinset v = {v - 1, v + 1} := by
  simp [neighborFinset, cycleGraph_neighborSet]

theorem cycleGraph_degree_two_le {n : ℕ} {v : Fin (n + 2)} :
    (cycleGraph (n + 2)).degree v = Finset.card {v - 1, v + 1} := by
  rw [SimpleGraph.degree, cycleGraph_neighborFinset]

theorem cycleGraph_degree_three_le {n : ℕ} {v : Fin (n + 3)} :
    (cycleGraph (n + 3)).degree v = 2 := by
  rw [cycleGraph_degree_two_le, Finset.card_pair]
  simp only [ne_eq, sub_eq_iff_eq_add, add_assoc v, left_eq_add]
  exact ne_of_beq_false rfl

theorem pathGraph_le_cycleGraph {n : ℕ} : pathGraph n ≤ cycleGraph n := by
  match n with
  | 0 | 1 => simp
  | n + 2 =>
    intro u v h
    rw [pathGraph_adj] at h
    rw [cycleGraph_adj']
    have step {a b : Fin (n + 2)} (hab : a.val + 1 = b.val) : (b - a).val = 1 :=
      (Fin.coe_sub_iff_le.mpr (Nat.lt_of_succ_le hab.le).le).trans
        (Nat.eq_monus_of_add_eq' hab).symm
    exact h.elim (fun huv ↦ Or.inr (step huv)) (fun hvu ↦ Or.inl (step hvu))

theorem cycleGraph_preconnected {n : ℕ} : (cycleGraph n).Preconnected :=
  (pathGraph_preconnected n).mono pathGraph_le_cycleGraph

theorem cycleGraph_connected {n : ℕ} : (cycleGraph (n + 1)).Connected :=
  (pathGraph_connected n).mono pathGraph_le_cycleGraph

section cycle

set_option backward.privateInPublic true in
private def cycleGraph.cycleCons (n : ℕ) : ∀ m : Fin (n + 3), (cycleGraph (n + 3)).Walk m 0
  | ⟨0, h⟩ => Walk.nil
  | ⟨m + 1, h⟩ =>
    have hadj : (cycleGraph (n + 3)).Adj ⟨m + 1, h⟩ ⟨m, Nat.lt_of_succ_lt h⟩ :=
      pathGraph_le_cycleGraph (n := n + 3) (pathGraph_adj.mpr (Or.inr rfl))
    Walk.cons hadj (cycleGraph.cycleCons n ⟨m, Nat.lt_of_succ_lt h⟩)

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- The Eulerian cycle of `cycleGraph (n + 3)` -/
def cycleGraph.cycle (n : ℕ) : (cycleGraph (n + 3)).Walk 0 0 :=
  have hadj : (cycleGraph (n + 3)).Adj 0 (Fin.last (n + 2)) := by
    simp [cycleGraph_adj]
  Walk.cons hadj (cycleGraph.cycleCons n (Fin.last (n + 2)))

private theorem cycleGraph.length_cycle_cons (n : ℕ) :
    ∀ m : Fin (n + 3), (cycleGraph.cycleCons n m).length = m.val
  | ⟨0, h⟩ => by
    unfold cycleGraph.cycleCons
    rfl
  | ⟨m + 1, h⟩ => by
    unfold cycleGraph.cycleCons
    simp only [Walk.length_cons]
    rw [cycleGraph.length_cycle_cons n]

variable {n : ℕ}

@[simp, grind =]
theorem cycleGraph.length_cycle : (cycleGraph.cycle n).length = n + 3 := by
  unfold cycleGraph.cycle
  simp [cycleGraph.length_cycle_cons]

private theorem cycleGraph.support_cycleCons_val (m : Fin (n + 3)) (i : ℕ)
    (hi : i < (cycleGraph.cycleCons n m).support.length) :
    (cycleGraph.cycleCons n m).support[i].val = m.val ∸ i := by
  obtain ⟨m, hm⟩ := m
  induction i generalizing m with
  | zero => simp
  | succ i ih =>
    cases m with
    | zero => simp [cycleGraph.length_cycle_cons] at hi
    | succ m =>
      simp only [cycleGraph.cycleCons, support_cons, List.length_cons, Nat.succ_lt_succ_iff] at hi
      simp only [cycleGraph.cycleCons, support_cons, List.getElem_cons_succ, Nat.succ_monus_succ]
      exact ih m (Nat.lt_of_succ_lt hm) hi

theorem cycleGraph.getVert_cycle (m : Fin ((cycleGraph.cycle n).length + 1)) :
    (cycleGraph.cycle n).getVert m = ⟨(n + 3 ∸ m.val) % (n + 3), Nat.mod_lt _ (by lia)⟩ := by
  obtain ⟨m, hm⟩ := m
  have hb : m < (cycleGraph.cycle n).support.length := by simpa only [length_support]
  rw [getVert_eq_support_get]
  apply Fin.ext
  change (cycleGraph.cycle n).support[m].val = (n + 3 ∸ m) % (n + 3)
  cases m with
  | zero => simp
  | succ m =>
    have hi : m < (cycleGraph.cycleCons n (Fin.last (n + 2))).support.length := by
      simpa only [cycleGraph.cycle, support_cons, List.length_cons, Nat.succ_lt_succ_iff] using hb
    rw [Nat.succ_monus_succ, Nat.mod_eq_of_lt (by lia)]
    simp only [cycleGraph.cycle, support_cons, List.getElem_cons_succ]
    exact cycleGraph.support_cycleCons_val _ m hi

theorem cycleGraph.isPath_tail_cycle : (cycleGraph.cycle n).tail.IsPath := by
  rw [isPath_def, support_tail_of_not_nil _ (of_decide_eq_false rfl), cycleGraph.cycle,
    support_cons, List.tail_cons, List.nodup_iff_injective_get]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have he := congrArg Fin.val hij
  simp only [List.get_eq_getElem, cycleGraph.support_cycleCons_val, Fin.val_last] at he
  simp only [length_support, cycleGraph.length_cycle_cons, Fin.val_last] at hi hj
  exact Fin.ext (by lia)

theorem cycleGraph.isCycle_cycle : (cycleGraph.cycle n).IsCycle :=
  isCycle_iff_isPath_tail_and_le_length.mpr ⟨cycleGraph.isPath_tail_cycle, by simp⟩

end cycle

section IsContained

variable {V : Type*} {G : SimpleGraph V}

lemma cycleGraph_isContained_iff {n : ℕ} (hn : 2 < n) :
    cycleGraph n ⊑ G ↔ ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.length = n := by
  have hn' : n ∸ 3 + 3 = n := by lia
  refine ⟨fun ⟨h⟩ ↦ ⟨_, _, cycleGraph.isCycle_cycle.map (hn' ▸ h).injective, by simp [hn']⟩, ?_⟩
  intro ⟨a, p, hp₁, hp₂⟩
  refine ⟨⟨fun n ↦ p.support[n.succ]'(by grind [not_nil_iff_lt_length]), ?_⟩, ?_⟩
  · intro ⟨x, hx⟩ ⟨y, hy⟩ hab
    wlog hle : x > y
    · have hne : x ≠ y := by simpa using hab.ne
      exact this hn hn' a p hp₁ hp₂ y hy x hx hab.symm (by lia) |>.symm
    rcases cycleGraph_adj'.mp hab with hab | hab
    · have hval : ((⟨x, hx⟩ : Fin n) - ⟨y, hy⟩).val = x ∸ y :=
        Fin.sub_val_of_le hle.le
      rw [hval] at hab
      simp_rw [show x = y + 1 by lia]
      exact p.isChain_adj_support.getElem _ _ |>.symm
    · have hval : ((⟨y, hy⟩ : Fin n) - ⟨x, hx⟩).val = n + y ∸ x :=
        Fin.coe_sub_iff_lt.mpr hle
      rw [hval] at hab
      simp_rw [show x = n ∸ 1 by lia, show y = 0 by lia, Fin.succ_mk, show n ∸ 1 + 1 = n by lia]
      simp only [← hp₂, Fin.getElem_fin, support_getElem_length, zero_add, support_getElem_one]
      exact p.adj_snd hp₁.not_nil
  · have hlen : p.tail.support.length = n := by grind [length_tail_add_one]
    have (m : Fin n) : p.support[m.succ]'(by grind) = p.tail.support[m] := by simp [hp₁.not_nil]
    simp_rw [this]
    exact hlen ▸ (isPath_iff_injective_get_support _).mp hp₁.isPath_tail

end IsContained

end SimpleGraph
