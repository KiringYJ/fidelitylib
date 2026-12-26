/-
Copyright (c) 2021 Kyle Miller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Miller, Pim Otte, Daniel Weber, Rida Hamadani
-/
module

public import Mathlib.Data.Nat.Monus.Lemmas
public import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
public import Mathlib.Data.List.Zip

/-!
# Operations on walks

Operations on walks that produce a new walk in the same graph.

## Main definitions

* `SimpleGraph.Walk.copy`: Change the endpoints of a walk using equalities
* `SimpleGraph.Walk.append`: Concatenate two compatible walks
* `SimpleGraph.Walk.concat`: Concatenate an edge to the end of a walk
* `SimpleGraph.Walk.reverse`: Reverse a walk
* `SimpleGraph.Walk.drop`: Remove the first `n` darts of a walk
* `SimpleGraph.Walk.take`: Take the first `n` darts of a walk
* `SimpleGraph.Walk.tail`: Remove the first dart of a walk
* `SimpleGraph.Walk.dropLast`: Remove the last dart of a walk

## Tags
walks
-/

@[expose] public section

open Function

namespace SimpleGraph

namespace Walk

universe u
variable {V : Type u} {G : SimpleGraph V} {u v w : V}

/-- Change the endpoints of a walk using equalities. This is helpful for relaxing
definitional equality constraints and to be able to state otherwise difficult-to-state
lemmas. While this is a simple wrapper around `Eq.rec`, it gives a canonical way to write it.

The simp-normal form is for the `copy` to be pushed outward. That way calculations can
occur within the "copy context." -/
protected def copy {u v u' v'} (p : G.Walk u v) (hu : u = u') (hv : v = v') : G.Walk u' v' :=
  hu ▸ hv ▸ p

@[simp]
theorem copy_rfl_rfl {u v} (p : G.Walk u v) : p.copy rfl rfl = p := rfl

@[simp]
theorem copy_copy {u v u' v' u'' v''} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') (hu' : u' = u'') (hv' : v' = v'') :
    (p.copy hu hv).copy hu' hv' = p.copy (hu.trans hu') (hv.trans hv') := by
  subst_vars
  rfl

@[simp]
theorem copy_nil {u u'} (hu : u = u') : (Walk.nil : G.Walk u u).copy hu hu = nil := by
  subst_vars
  rfl

theorem copy_cons {u v w u' w'} (h : G.Adj u v) (p : G.Walk v w) (hu : u = u') (hw : w = w') :
    (Walk.cons h p).copy hu hw = Walk.cons (hu ▸ h) (p.copy rfl hw) := by
  subst_vars
  rfl

@[simp]
theorem cons_copy {u v w v' w'} (h : G.Adj u v) (p : G.Walk v' w') (hv : v' = v) (hw : w' = w) :
    cons h (p.copy hv hw) = (Walk.cons (hv ▸ h) p).copy rfl hw := by
  subst_vars
  rfl

/-- The concatenation of two compatible walks. -/
@[trans]
def append {u v w : V} : G.Walk u v → G.Walk v w → G.Walk u w
  | nil, q => q
  | cons h p, q => cons h (p.append q)

/-- The reversed version of `SimpleGraph.Walk.cons`, concatenating an edge to
the end of a walk. -/
def concat {u v w : V} (p : G.Walk u v) (h : G.Adj v w) : G.Walk u w := p.append (cons h nil)

theorem concat_eq_append {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    p.concat h = p.append (cons h nil) := rfl

/-- The concatenation of the reverse of the first walk with the second walk. -/
protected def reverseAux {u v w : V} : G.Walk u v → G.Walk u w → G.Walk v w
  | nil, q => q
  | cons h p, q => p.reverseAux <| cons h.symm q

/-- The walk in reverse. -/
@[symm]
def reverse {u v : V} (w : G.Walk u v) : G.Walk v u := w.reverseAux nil

@[simp]
theorem cons_append {u v w x : V} (h : G.Adj u v) (p : G.Walk v w) (q : G.Walk w x) :
    (cons h p).append q = cons h (p.append q) := rfl

@[simp]
theorem cons_nil_append {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    (cons h nil).append p = cons h p := rfl

@[simp]
theorem nil_append {u v : V} (p : G.Walk u v) : nil.append p = p :=
  rfl

@[simp]
theorem append_nil {u v : V} (p : G.Walk u v) : p.append nil = p := by
  induction p <;> simp [*]

theorem append_assoc {u v w x : V} (p : G.Walk u v) (q : G.Walk v w) (r : G.Walk w x) :
    p.append (q.append r) = (p.append q).append r := by
  induction p <;> simp [*]

@[simp]
theorem append_copy_copy {u v w u' v' w'} (p : G.Walk u v) (q : G.Walk v w)
    (hu : u = u') (hv : v = v') (hw : w = w') :
    (p.copy hu hv).append (q.copy hv hw) = (p.append q).copy hu hw := by
  subst_vars
  rfl

theorem concat_nil {u v : V} (h : G.Adj u v) : nil.concat h = cons h nil := rfl

@[simp]
theorem concat_cons {u v w x : V} (h : G.Adj u v) (p : G.Walk v w) (h' : G.Adj w x) :
    (cons h p).concat h' = cons h (p.concat h') := rfl

theorem append_concat {u v w x : V} (p : G.Walk u v) (q : G.Walk v w) (h : G.Adj w x) :
    p.append (q.concat h) = (p.append q).concat h := append_assoc _ _ _

theorem concat_append {u v w x : V} (p : G.Walk u v) (h : G.Adj v w) (q : G.Walk w x) :
    (p.concat h).append q = p.append (cons h q) := by
  rw [concat_eq_append, ← append_assoc, cons_nil_append]

/-- A non-trivial `cons` walk is representable as a `concat` walk. -/
theorem exists_cons_eq_concat {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    ∃ (x : V) (q : G.Walk u x) (h' : G.Adj x w), cons h p = q.concat h' := by
  induction p generalizing u with
  | nil => exact ⟨_, nil, h, rfl⟩
  | cons h' p ih =>
    obtain ⟨y, q, h'', hc⟩ := ih h'
    exact ⟨y, cons h q, h'', hc ▸ concat_cons _ _ _ ▸ rfl⟩

/-- A non-trivial `concat` walk is representable as a `cons` walk. -/
theorem exists_concat_eq_cons {u v w : V} :
    ∀ (p : G.Walk u v) (h : G.Adj v w),
      ∃ (x : V) (h' : G.Adj u x) (q : G.Walk x w), p.concat h = cons h' q
  | nil, h => ⟨_, h, nil, rfl⟩
  | cons h' p, h => ⟨_, h', Walk.concat p h, concat_cons _ _ _⟩

@[simp]
theorem reverse_nil {u : V} : (nil : G.Walk u u).reverse = nil := rfl

theorem reverse_singleton {u v : V} (h : G.Adj u v) : (cons h nil).reverse = cons h.symm nil :=
  rfl

@[simp]
theorem reverse_toWalk {u v : V} (h : G.Adj u v) : h.toWalk.reverse = h.symm.toWalk := rfl

@[simp]
theorem cons_reverseAux {u v w x : V} (p : G.Walk u v) (q : G.Walk w x) (h : G.Adj w u) :
    (cons h p).reverseAux q = p.reverseAux (cons h.symm q) := rfl

@[simp]
protected theorem append_reverseAux {u v w x : V}
    (p : G.Walk u v) (q : G.Walk v w) (r : G.Walk u x) :
    (p.append q).reverseAux r = q.reverseAux (p.reverseAux r) := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact ih q (cons h.symm r)

@[simp]
protected theorem reverseAux_append {u v w x : V}
    (p : G.Walk u v) (q : G.Walk u w) (r : G.Walk w x) :
    (p.reverseAux q).append r = p.reverseAux (q.append r) := by
  induction p with
  | nil => rfl
  | cons h _ ih => simp [ih (cons h.symm q)]

protected theorem reverseAux_eq_reverse_append {u v w : V} (p : G.Walk u v) (q : G.Walk u w) :
    p.reverseAux q = p.reverse.append q := by simp [reverse]

@[simp]
theorem reverse_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    (cons h p).reverse = p.reverse.append (cons h.symm nil) := by simp [reverse]

@[simp]
theorem reverse_copy {u v u' v'} (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).reverse = p.reverse.copy hv hu := by
  subst_vars
  rfl

@[simp]
theorem reverse_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).reverse = q.reverse.append p.reverse := by simp [reverse]

@[simp]
theorem reverse_concat {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    (p.concat h).reverse = cons h.symm p.reverse := by simp [concat_eq_append]

@[simp]
theorem reverse_reverse {u v : V} (p : G.Walk u v) : p.reverse.reverse = p := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem reverse_surjective {u v : V} : Function.Surjective (reverse : G.Walk u v → _) :=
  RightInverse.surjective reverse_reverse

theorem reverse_injective {u v : V} : Function.Injective (reverse : G.Walk u v → _) :=
  RightInverse.injective reverse_reverse

theorem reverse_bijective {u v : V} : Function.Bijective (reverse : G.Walk u v → _) :=
  ⟨reverse_injective, reverse_surjective⟩

@[simp]
theorem length_copy {u v u' v'} (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).length = p.length := by
  subst_vars
  rfl

@[simp]
theorem length_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).length = p.length + q.length := by
  induction p <;> simp [*, add_comm, add_assoc]

@[simp]
theorem length_concat {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    (p.concat h).length = p.length + 1 := length_append _ _

@[simp]
protected theorem length_reverseAux {u v w : V} (p : G.Walk u v) (q : G.Walk u w) :
    (p.reverseAux q).length = p.length + q.length := by
  induction p with
  | nil => simp!
  | cons _ _ ih => simp [ih, Nat.succ_add, add_assoc]

@[simp]
theorem length_reverse {u v : V} (p : G.Walk u v) : p.reverse.length = p.length := by simp [reverse]

section ConcatRec

variable {motive : ∀ u v : V, G.Walk u v → Sort*} (Hnil : ∀ {u : V}, motive u u nil)
  (Hconcat : ∀ {u v w : V} (p : G.Walk u v) (h : G.Adj v w), motive u v p → motive u w (p.concat h))

/-- Auxiliary definition for `SimpleGraph.Walk.concatRec` -/
def concatRecAux {u v : V} : (p : G.Walk u v) → motive v u p.reverse
  | nil => Hnil
  | cons h p => reverse_cons h p ▸ Hconcat p.reverse h.symm (concatRecAux p)

/-- Recursor on walks by inducting on `SimpleGraph.Walk.concat`.

This is inducting from the opposite end of the walk compared
to `SimpleGraph.Walk.rec`, which inducts on `SimpleGraph.Walk.cons`. -/
@[elab_as_elim]
def concatRec {u v : V} (p : G.Walk u v) : motive u v p :=
  reverse_reverse p ▸ concatRecAux @Hnil @Hconcat p.reverse

@[simp]
theorem concatRec_nil (u : V) :
    @concatRec _ _ motive @Hnil @Hconcat _ _ (nil : G.Walk u u) = Hnil := rfl

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem concatRec_concat {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    @concatRec _ _ motive @Hnil @Hconcat _ _ (p.concat h) =
      Hconcat p h (concatRec @Hnil @Hconcat p) := by
  simp only [concatRec]
  apply eq_of_heq (rec_heq_of_heq _ _)
  trans concatRecAux @Hnil @Hconcat (cons h.symm p.reverse)
  · congr
    simp
  · rw [concatRecAux, eqRec_heq_iff]
    congr <;> simp

end ConcatRec

theorem concat_ne_nil {u v : V} (p : G.Walk u v) (h : G.Adj v u) : p.concat h ≠ nil := by
  cases p <;> simp [concat]

theorem concat_inj {u v v' w : V} {p : G.Walk u v} {h : G.Adj v w} {p' : G.Walk u v'}
    {h' : G.Adj v' w} (he : p.concat h = p'.concat h') : ∃ hv : v = v', p.copy rfl hv = p' := by
  induction p with
  | nil =>
    cases p'
    · exact ⟨rfl, rfl⟩
    · simp only [concat_nil, concat_cons, cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      exact (concat_ne_nil _ _ (heq_iff_eq.mp he).symm).elim
  | cons _ _ ih =>
    rw [concat_cons] at he
    cases p'
    · simp only [concat_nil, cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      exact (concat_ne_nil _ _ (heq_iff_eq.mp he)).elim
    · rw [concat_cons, cons.injEq] at he
      obtain ⟨rfl, he⟩ := he
      obtain ⟨rfl, rfl⟩ := ih (heq_iff_eq.mp he)
      exact ⟨rfl, rfl⟩

@[simp]
theorem support_concat (p : G.Walk u v) (h : G.Adj v w) :
    (p.concat h).support = p.support ++ [w] := by
  induction p <;> simp [*, concat_nil]

@[simp]
theorem support_copy {u v u' v'} (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).support = p.support := by
  subst_vars
  rfl

theorem support_append {u v w : V} (p : G.Walk u v) (p' : G.Walk v w) :
    (p.append p').support = p.support ++ p'.support.tail := by
  induction p <;> cases p' <;> simp [*]

@[simp]
theorem support_reverse {u v : V} (p : G.Walk u v) : p.reverse.support = p.support.reverse := by
  induction p <;> simp [support_append, *]

theorem support_append_eq_support_dropLast_append {u v w : V} (p : G.Walk u v) (p' : G.Walk v w) :
    (p.append p').support = p.support.dropLast ++ p'.support := by
  induction p <;> simp_all [List.dropLast_cons_of_ne_nil]

/-- The left part of an append contains the shared endpoint. -/
theorem getVert_append_left (p : G.Walk u v) (q : G.Walk v w)
    (i : Fin ((p.append q).length + 1)) (hi : i.val ≤ p.length) :
    (p.append q).getVert i = p.getVert ⟨i.val, Nat.lt_succ_of_le hi⟩ := by
  rw [(p.append q).getVert_eq_support_getElem (Nat.le_of_lt_succ i.isLt),
    p.getVert_eq_support_getElem hi]
  have h : i.val < p.support.length := by simpa using Nat.lt_succ_of_le hi
  simp only [support_append, List.getElem_append_left h]

/-- The right part of an append starts at the shared endpoint. -/
theorem getVert_append_right (p : G.Walk u v) (q : G.Walk v w)
    (i : Fin ((p.append q).length + 1)) (hi : p.length ≤ i.val) :
    (p.append q).getVert i = q.getVert ⟨i.val ∸ p.length, by
      have := p.length_append q
      omega⟩ := by
  have := p.length_append q
  rw [(p.append q).getVert_eq_support_getElem (Nat.le_of_lt_succ i.isLt),
    q.getVert_eq_support_getElem (show i.val ∸ p.length ≤ q.length by omega)]
  have h : p.support.dropLast.length ≤ i.val := by rwa [length_dropLast_support]
  simp only [support_append_eq_support_dropLast_append, List.getElem_append_right h,
    length_dropLast_support]
  rfl

theorem getVert_append (p : G.Walk u v) (q : G.Walk v w) (i : Fin ((p.append q).length + 1)) :
    (p.append q).getVert i = if h : i.val < p.length then p.getVert ⟨i.val, by omega⟩
      else q.getVert ⟨i.val ∸ p.length, by have := p.length_append q; omega⟩ := by
  split
  · exact p.getVert_append_left q i (by omega)
  · exact p.getVert_append_right q i (by omega)

/-- Use the left walk at the shared vertex. -/
theorem getVert_append' (p : G.Walk u v) (q : G.Walk v w) (i : Fin ((p.append q).length + 1)) :
    (p.append q).getVert i = if h : i.val ≤ p.length then p.getVert ⟨i.val, by omega⟩
      else q.getVert ⟨i.val ∸ p.length, by have := p.length_append q; omega⟩ := by
  split
  · exact p.getVert_append_left q i (by omega)
  · exact p.getVert_append_right q i (by omega)

theorem getVert_reverse (p : G.Walk u v) (i : Fin (p.reverse.length + 1)) :
    p.reverse.getVert i = p.getVert ⟨p.length ∸ i.val, Nat.monus_lt_add_one _ _⟩ := by
  rw [p.reverse.getVert_eq_support_getElem (Nat.le_of_lt_succ i.isLt),
    p.getVert_eq_support_getElem (Nat.monus_le p.length i.val)]
  simp only [support_reverse, List.getElem_reverse, length_support]
  rfl

theorem tail_support_append {u v w : V} (p : G.Walk u v) (p' : G.Walk v w) :
    (p.append p').support.tail = p.support.tail ++ p'.support.tail := by
  rw [support_append, List.tail_append_of_ne_nil (support_ne_nil _)]

@[simp]
theorem dropLast_support_concat (p : G.Walk u v) : p.support.dropLast ++ [v] = p.support := by
  cases p with | nil => rfl | cons h p
  have ⟨_, _, _, hp⟩ := p.exists_cons_eq_concat h
  simp [hp]

@[deprecated dropLast_support_concat (since := "2026-03-16")]
theorem support_eq_concat (p : G.Walk u v) : p.support = p.support.dropLast.concat v := by
  simp

lemma ext_support {u v} {p q : G.Walk u v} (h : p.support = q.support) : p = q := by
  refine darts_injective (Dart.toProd_injective.list_map (List.rightInverse_unzip_zip.injective ?_))
  have : Prod.fst ∘ Dart.toProd = fun d : G.Dart ↦ d.fst := rfl
  have : Prod.snd ∘ Dart.toProd = fun d : G.Dart ↦ d.snd := rfl
  grind [map_fst_darts, map_snd_darts]

@[simp]
theorem mem_tail_support_append_iff {t u v w : V} (p : G.Walk u v) (p' : G.Walk v w) :
    t ∈ (p.append p').support.tail ↔ t ∈ p.support.tail ∨ t ∈ p'.support.tail := by
  rw [tail_support_append, List.mem_append]

@[simp]
theorem mem_support_append_iff {t u v w : V} (p : G.Walk u v) (p' : G.Walk v w) :
    t ∈ (p.append p').support ↔ t ∈ p.support ∨ t ∈ p'.support := by
  grind [mem_support_iff, mem_tail_support_append_iff, end_mem_tail_support_of_ne]

theorem support_prefix_support_concat {u v w : V} (p : G.Walk u v) (hadj : G.Adj v w) :
    p.support <+: (p.concat hadj).support := by
  simp

theorem support_subset_support_concat {u v w : V} (p : G.Walk u v) (hadj : G.Adj v w) :
    p.support ⊆ (p.concat hadj).support := by
  simp

theorem support_prefix_support_append {V : Type u} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) : p.support <+: (p.append q).support := by
  simp [support_append]

@[simp]
theorem support_subset_support_append_left {V : Type u} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) : p.support ⊆ (p.append q).support :=
  support_prefix_support_append p q |>.subset

@[deprecated (since := "2026-05-25")]
alias subset_support_append_left := support_subset_support_append_left

theorem support_suffix_support_append {V : Type u} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) : q.support <:+ (p.append q).support := by
  simp [support_append_eq_support_dropLast_append]

@[simp]
theorem support_subset_support_append_right {V : Type u} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) : q.support ⊆ (p.append q).support :=
  support_suffix_support_append p q |>.subset

@[deprecated (since := "2026-05-25")]
alias subset_support_append_right := support_subset_support_append_right

theorem coe_support_append {u v w : V} (p : G.Walk u v) (p' : G.Walk v w) :
    ((p.append p').support : Multiset V) = {u} + p.support.tail + p'.support.tail := by
  rw [support_append, ← Multiset.coe_add, coe_support]

theorem coe_support_append' [DecidableEq V] {u v w : V} (p : G.Walk u v) (p' : G.Walk v w) :
    ((p.append p').support : Multiset V) = p.support + p'.support - {v} := by
  simp_rw [support_append, ← Multiset.coe_add, coe_support, add_comm ({v} : Multiset V),
    ← add_assoc, add_tsub_cancel_right]

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem ofSupport_support {u v : V} (p : G.Walk u v) :
    ofSupport _ p.support_ne_nil p.isChain_adj_support = p.copy (by simp) (by simp) := by
  match p with
  | nil => rfl
  | cons (v := w) h .nil => rfl
  | cons (v := u') h₁ (.cons (v := v') h₂ p) =>
    have := p.cons h₂ |>.ofSupport_support
    simp at this
    simp [this]

@[simp]
theorem darts_concat {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    (p.concat h).darts = p.darts.concat ⟨(v, w), h⟩ := by
  induction p <;> simp [*, concat_nil]

@[simp]
theorem darts_copy {u v u' v'} (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).darts = p.darts := by
  subst_vars
  rfl

@[simp]
theorem darts_append {u v w : V} (p : G.Walk u v) (p' : G.Walk v w) :
    (p.append p').darts = p.darts ++ p'.darts := by
  induction p <;> simp [*]

@[simp]
theorem darts_reverse {u v : V} (p : G.Walk u v) :
    p.reverse.darts = (p.darts.map Dart.symm).reverse := by
  induction p <;> simp [*]

theorem mem_darts_reverse {u v : V} {d : G.Dart} {p : G.Walk u v} :
    d ∈ p.reverse.darts ↔ d.symm ∈ p.darts := by simp

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem ofDarts_darts {u v : V} {p : G.Walk u v} (hp : ¬p.Nil) :
    ofDarts _ (darts_eq_nil.not.mpr hp) p.isChain_dartAdj_darts = p.copy (by simp) (by simp) := by
  match p, hp with
  | nil, hp => simp at hp
  | cons (v := w) h .nil, _ => rfl
  | cons (v := u') h₁ (.cons (v := v') h₂ p), _ =>
    have := p.cons h₂ |>.ofDarts_darts not_nil_cons
    simp at this
    simp [this]

@[simp]
theorem edges_concat {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    (p.concat h).edges = p.edges.concat s(v, w) := by simp [edges]

@[simp]
theorem edges_copy {u v u' v'} (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).edges = p.edges := by
  subst_vars
  rfl

@[simp]
theorem edges_append {u v w : V} (p : G.Walk u v) (p' : G.Walk v w) :
    (p.append p').edges = p.edges ++ p'.edges := by simp [edges]

@[simp]
theorem edges_reverse {u v : V} (p : G.Walk u v) : p.reverse.edges = p.edges.reverse := by
  simp [edges]

theorem dart_snd_mem_support_of_mem_darts {u v : V} (p : G.Walk u v) {d : G.Dart}
    (h : d ∈ p.darts) : d.snd ∈ p.support := by
  simpa using p.reverse.dart_fst_mem_support_of_mem_darts (by simp [h] : d.symm ∈ p.reverse.darts)

theorem fst_mem_support_of_mem_edges {t u v w : V} (p : G.Walk v w) (he : s(t, u) ∈ p.edges) :
    t ∈ p.support := by
  obtain ⟨d, hd, he⟩ := List.mem_map.mp he
  rw [dart_edge_eq_mk'_iff'] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact dart_fst_mem_support_of_mem_darts _ hd
  · exact dart_snd_mem_support_of_mem_darts _ hd

theorem snd_mem_support_of_mem_edges {t u v w : V} (p : G.Walk v w) (he : s(t, u) ∈ p.edges) :
    u ∈ p.support :=
  p.fst_mem_support_of_mem_edges (Sym2.eq_swap ▸ he)

theorem mem_support_of_mem_edges {u v w : V} {e : Sym2 V} {p : G.Walk u v} (he : e ∈ p.edges)
    (hv : w ∈ e) : w ∈ p.support :=
  hv.elim fun _ heq ↦ p.fst_mem_support_of_mem_edges <| heq ▸ he

theorem edges_nodup_of_support_nodup {u v : V} {p : G.Walk u v} (h : p.support.Nodup) :
    p.edges.Nodup := by
  induction p with
  | nil => simp
  | cons _ p' ih =>
    simp only [support_cons, List.nodup_cons, edges_cons] at h ⊢
    exact ⟨(h.1 <| fst_mem_support_of_mem_edges p' ·), ih h.2⟩

theorem nodup_tail_support_reverse {u : V} {p : G.Walk u u} :
    p.reverse.support.tail.Nodup ↔ p.support.tail.Nodup := by
  refine p.support_reverse ▸ p.support.nodup_tail_reverse ?_
  rw [List.getElem?_eq_getElem (List.length_pos_iff.mpr p.support_ne_nil),
    List.getLast?_eq_some_getLast p.support_ne_nil, List.getElem_zero,
    p.head_support, p.getLast_support]

@[simp]
lemma edgeSet_reverse {u v : V} (p : G.Walk u v) : p.reverse.edgeSet = p.edgeSet := by ext; simp

@[simp]
theorem edgeSet_concat {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    (p.concat h).edgeSet = insert s(v, w) p.edgeSet := by ext; simp [or_comm]

theorem edgeSet_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).edgeSet = p.edgeSet ∪ q.edgeSet := by ext; simp

@[simp]
theorem edgeSet_copy {u v u' v'} (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).edgeSet = p.edgeSet := by ext; simp

@[simp]
lemma nil_append_iff {p : G.Walk u v} {q : G.Walk v w} : (p.append q).Nil ↔ p.Nil ∧ q.Nil := by
  cases p <;> cases q <;> simp

lemma Nil.append {p : G.Walk u v} {q : G.Walk v w} (hp : p.Nil) (hq : q.Nil) :
    (p.append q).Nil := by
  simp [hp, hq]

@[simp]
lemma nil_reverse {p : G.Walk v w} : p.reverse.Nil ↔ p.Nil := by
  cases p <;> simp

lemma getVert_min_zero (p : G.Walk u v) :
    p.getVert ⟨min 0 p.length, Nat.lt_succ_of_le (min_le_right _ _)⟩ = u := by
  convert p.getVert_zero using 2
  exact Fin.ext (Nat.zero_min _)

lemma getVert_min_of_length_le (p : G.Walk u v) {n : ℕ} (hn : p.length ≤ n) :
    p.getVert ⟨min n p.length, Nat.lt_succ_of_le (min_le_right _ _)⟩ = v := by
  convert p.getVert_last using 2
  exact Fin.ext (min_eq_right hn)

lemma getVert_min_cons_succ (p : G.Walk v w) (h : G.Adj u v) (n : ℕ) :
    (cons h p).getVert ⟨min (n + 1) (cons h p).length, Nat.lt_succ_of_le (min_le_right _ _)⟩ =
      p.getVert ⟨min n p.length, Nat.lt_succ_of_le (min_le_right _ _)⟩ := by
  apply congrArg (cons h p).getVert
    (show _ = (⟨min n p.length, Nat.lt_succ_of_le (min_le_right _ _)⟩ :
      Fin (p.length + 1)).succ from Fin.ext (Nat.succ_min_succ _ _))

lemma getVert_min_cons (p : G.Walk v w) (h : G.Adj u v) {n : ℕ} (hn : n ≠ 0) :
    (cons h p).getVert ⟨min n (cons h p).length, Nat.lt_succ_of_le (min_le_right _ _)⟩ =
      p.getVert ⟨min (n ∸ 1) p.length, Nat.lt_succ_of_le (min_le_right _ _)⟩ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  exact p.getVert_min_cons_succ h n

/-- Remove the first `n` darts, stopping at the last vertex if there are fewer than `n`. -/
def drop {u v : V} (p : G.Walk u v) (n : ℕ) :
    G.Walk (p.getVert ⟨min n p.length, Nat.lt_succ_of_le (min_le_right _ _)⟩) v :=
  match p, n with
  | .nil, _ => .nil
  | .cons h q, 0 => (cons h q).copy (cons h q).getVert_min_zero.symm rfl
  | .cons h q, n + 1 => (q.drop n).copy (q.getVert_min_cons_succ h n).symm rfl

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma drop_length (p : G.Walk u v) (n : ℕ) : (p.drop n).length = p.length ∸ n := by
  induction p generalizing n <;> cases n <;> simp [*, drop]

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma drop_support_eq_support_drop_min (p : G.Walk u v) (n : ℕ) :
    (p.drop n).support = p.support.drop (n ⊓ p.length) := by
  induction p generalizing n <;> cases n <;> simp [*, drop]

@[simp]
lemma drop_getVert (p : G.Walk u v) (n : ℕ) (i : Fin ((p.drop n).length + 1)) :
    (p.drop n).getVert i = p.getVert ⟨min n p.length + i.val, by
      have := p.drop_length n
      omega⟩ := by
  have := p.drop_length n
  rw [(p.drop n).getVert_eq_support_getElem (Nat.le_of_lt_succ i.isLt),
    p.getVert_eq_support_getElem (show min n p.length + i.val ≤ p.length by omega)]
  simp only [drop_support_eq_support_drop_min, List.getElem_drop]

lemma drop_getVert_min (p : G.Walk u v) (n m : ℕ) :
    (p.drop n).getVert ⟨min m (p.drop n).length, Nat.lt_succ_of_le (min_le_right _ _)⟩ =
      p.getVert ⟨min (n + m) p.length, Nat.lt_succ_of_le (min_le_right _ _)⟩ := by
  rw [drop_getVert]
  apply congrArg p.getVert
  ext
  simp only [drop_length]
  omega

set_option backward.isDefEq.respectTransparency false in
lemma darts_drop (p : G.Walk u v) (n : ℕ) : (p.drop n).darts = p.darts.drop n := by
  induction p generalizing n <;> cases n <;> simp [*, drop]

set_option backward.isDefEq.respectTransparency false in
lemma edges_drop (p : G.Walk u v) (n : ℕ) : (p.drop n).edges = p.edges.drop n := by
  induction p generalizing n <;> cases n <;> simp [*, drop]

lemma drop_add_eq (p : G.Walk u v) (n m : ℕ) :
    p.drop (n + m) = ((p.drop n).drop m).copy (p.drop_getVert_min n m) rfl := by
  apply darts_injective
  simp [darts_drop]

lemma drop_add_heq (p : G.Walk u v) (n m : ℕ) : p.drop (n + m) ≍ (p.drop n).drop m := by
  rw [drop_add_eq]
  simp [Walk.copy]

lemma nil_drop_iff (p : G.Walk u v) (n : ℕ) : (p.drop n).Nil ↔ p.length ≤ n := by
  simp [← length_eq_zero_iff]

lemma drop_cons_eq (h : G.Adj u v) (p : G.Walk v w) (n : ℕ) (hn : n ≠ 0) :
    (cons h p).drop n = (p.drop (n ∸ 1)).copy (p.getVert_min_cons h hn).symm rfl := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  rfl

/-- Take at most the first `n` darts. The endpoint is the position `min n p.length`. -/
def take {u v : V} (p : G.Walk u v) (n : ℕ) :
    G.Walk u (p.getVert ⟨min n p.length, Nat.lt_succ_of_le (min_le_right _ _)⟩) :=
  match p, n with
  | .nil, _ => .nil
  | .cons h q, 0 => nil.copy rfl (cons h q).getVert_min_zero.symm
  | .cons h q, n + 1 => .cons h ((q.take n).copy rfl (q.getVert_min_cons_succ h n).symm)

@[simp]
lemma take_zero (p : G.Walk u v) : p.take 0 = nil.copy rfl p.getVert_min_zero.symm := by
  cases p <;> simp [take]

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma take_length (p : G.Walk u v) (n : ℕ) : (p.take n).length = n ⊓ p.length := by
  induction p generalizing n <;> cases n <;> simp [*, take]

set_option backward.isDefEq.respectTransparency false in
lemma support_take {u v} (p : G.Walk u v) (n : ℕ) :
    (p.take n).support = p.support.take (n + 1) := by
  induction p generalizing n <;> cases n <;> simp [*, take]

@[simp]
lemma take_getVert (p : G.Walk u v) (n : ℕ) (i : Fin ((p.take n).length + 1)) :
    (p.take n).getVert i = p.getVert ⟨i.val, by
      have := p.take_length n
      omega⟩ := by
  have := p.take_length n
  rw [(p.take n).getVert_eq_support_getElem (Nat.le_of_lt_succ i.isLt),
    p.getVert_eq_support_getElem (show i.val ≤ p.length by omega)]
  simp only [support_take, List.getElem_take]

set_option backward.isDefEq.respectTransparency false in
lemma darts_take (p : G.Walk u v) (n : ℕ) : (p.take n).darts = p.darts.take n := by
  induction p generalizing n <;> cases n <;> simp [*, take]

set_option backward.isDefEq.respectTransparency false in
lemma edges_take (p : G.Walk u v) (n : ℕ) : (p.take n).edges = p.edges.take n := by
  induction p generalizing n <;> cases n <;> simp [*, take]

lemma take_add_eq (p : G.Walk u v) (n m : ℕ) :
    p.take (n + m) = ((p.take n).append ((p.drop n).take m)).copy rfl (p.drop_getVert_min n m) := by
  apply darts_injective
  simp [darts_take, darts_drop, List.take_add]

lemma take_add_heq (p : G.Walk u v) (n m : ℕ) :
    p.take (n + m) ≍ (p.take n).append ((p.drop n).take m) := by
  rw [take_add_eq]
  simp [Walk.copy]

lemma nil_take_iff (p : G.Walk u v) (n : ℕ) : (p.take n).Nil ↔ p.Nil ∨ n = 0 := by
  rw [← length_eq_zero_iff, take_length, ← length_eq_zero_iff]
  omega

lemma take_getVert_min (p : G.Walk u v) (n m : ℕ) :
    (p.take n).getVert ⟨min m (p.take n).length, Nat.lt_succ_of_le (min_le_right _ _)⟩ =
      p.getVert ⟨min (min n m) p.length, Nat.lt_succ_of_le (min_le_right _ _)⟩ := by
  rw [take_getVert]
  apply congrArg p.getVert
  ext
  simp only [take_length]
  omega

@[simp]
lemma take_take (p : G.Walk u v) (n m : ℕ) :
    (p.take n).take m = (p.take (min n m)).copy rfl (p.take_getVert_min n m).symm := by
  apply darts_injective
  simp [darts_take, List.take_take, min_comm]

lemma take_of_length_le {u v n} {p : G.Walk u v} (h : p.length ≤ n) :
    p.take n = p.copy rfl (p.getVert_min_of_length_le h).symm := by
  apply darts_injective
  simp [darts_take, List.take_of_length_le (by simpa using h : p.darts.length ≤ n)]

lemma take_cons_eq (h : G.Adj u v) (p : G.Walk v w) (n : ℕ) (hn : n ≠ 0) :
    (cons h p).take n = cons h ((p.take <| n ∸ 1).copy rfl (p.getVert_min_cons h hn).symm) := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
  rfl

@[simp]
lemma penultimate_concat {t u v} (p : G.Walk u v) (h : G.Adj v t) :
    (p.concat h).penultimate (by simp [not_nil_iff_lt_length]) = v := by
  unfold penultimate concat
  rw [getVert_append_left _ _ _ (by simp)]
  convert p.getVert_last using 2
  ext
  simp

@[simp]
lemma snd_reverse (p : G.Walk u v) (hp : ¬ p.reverse.Nil) :
    p.reverse.snd hp = p.penultimate (by simpa using hp) :=
  p.getVert_reverse ⟨1, by simpa [not_nil_iff_lt_length] using hp⟩

@[simp]
lemma penultimate_reverse (p : G.Walk u v) (hp : ¬ p.reverse.Nil) :
    p.reverse.penultimate hp = p.snd (by simpa using hp) := by
  unfold penultimate snd
  rw [getVert_reverse]
  apply congrArg p.getVert
  ext
  have : 0 < p.length := by simpa [not_nil_iff_lt_length] using hp
  simp only [length_reverse]
  omega

/-- The walk obtained by removing the first dart of a walk. A nil walk stays nil. -/
def tail (p : G.Walk u v) :
    G.Walk (p.getVert ⟨min 1 p.length, Nat.lt_succ_of_le (min_le_right _ _)⟩) v := p.drop 1

lemma tail_start_eq_snd (p : G.Walk u v) (hp : ¬ p.Nil) :
    p.getVert ⟨min 1 p.length, Nat.lt_succ_of_le (min_le_right _ _)⟩ = p.snd hp :=
  congrArg p.getVert (Fin.ext (min_eq_left (not_nil_iff_lt_length.mp hp)))

lemma adj_tail (p : G.Walk u v) (hp : ¬ p.Nil) :
    G.Adj u (p.getVert ⟨min 1 p.length, Nat.lt_succ_of_le (min_le_right _ _)⟩) := by
  rw [p.tail_start_eq_snd hp]
  exact p.adj_snd hp

@[simp]
theorem darts_tail {p : G.Walk u v} : p.tail.darts = p.darts.tail := by
  simp [tail, darts_drop]

@[simp]
theorem edges_tail {p : G.Walk u v} : p.tail.edges = p.edges.tail := by
  simp [tail, edges_drop]

@[simp]
lemma drop_zero {u v} (p : G.Walk u v) :
    p.drop 0 = p.copy p.getVert_min_zero.symm rfl := by
  cases p <;> simp [Walk.drop]

lemma nil_drop_of_length_le {u v n} {p : G.Walk u v} (h : p.length ≤ n) :
    (p.drop n).Nil := (p.nil_drop_iff n).mpr h

@[simp]
theorem drop_drop (p : G.Walk u v) (n m : ℕ) :
    (p.drop n).drop m = (p.drop (n + m)).copy (p.drop_getVert_min n m).symm rfl := by
  apply darts_injective
  simp [darts_drop]

@[simp]
theorem append_take_drop_eq (p : G.Walk u v) (n : ℕ) : (p.take n).append (p.drop n) = p := by
  apply darts_injective
  simp [darts_take, darts_drop]

/-- The walk obtained by removing the last dart of a walk. A nil walk stays nil. -/
def dropLast (p : G.Walk u v) :
    G.Walk u (p.getVert ⟨min (p.length ∸ 1) p.length, Nat.lt_succ_of_le (min_le_right _ _)⟩) :=
  p.take (p.length ∸ 1)

lemma dropLast_end_eq_penultimate (p : G.Walk u v) (hp : ¬ p.Nil) :
    p.getVert ⟨min (p.length ∸ 1) p.length, Nat.lt_succ_of_le (min_le_right _ _)⟩ =
      p.penultimate hp :=
  congrArg p.getVert (Fin.ext (min_eq_left (Nat.monus_le _ _)))

lemma adj_dropLast (p : G.Walk u v) (hp : ¬ p.Nil) :
    G.Adj (p.getVert ⟨min (p.length ∸ 1) p.length, Nat.lt_succ_of_le (min_le_right _ _)⟩) v := by
  rw [p.dropLast_end_eq_penultimate hp]
  exact p.adj_penultimate hp

@[simp]
lemma tail_nil : (@nil _ G v).tail = .nil := rfl

set_option backward.isDefEq.respectTransparency false in
lemma tail_cons_nil (h : G.Adj u v) : (Walk.cons h .nil).tail = .nil := by
  apply darts_injective
  simp

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma tail_cons (h : G.Adj u v) (p : G.Walk v w) :
    (p.cons h).tail = p.copy ((p.getVert_min_cons_succ h 0).trans p.getVert_min_zero).symm rfl := by
  apply darts_injective
  simp

@[simp]
lemma dropLast_nil : (@nil _ G v).dropLast = nil := rfl

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma dropLast_cons_nil (h : G.Adj u v) : (cons h nil).dropLast = nil := by
  apply darts_injective
  simp [dropLast]

set_option backward.isDefEq.respectTransparency false in
lemma dropLast_cons_of_not_nil (h : G.Adj u v) (p : G.Walk v w) (hp : ¬ p.Nil) :
    (cons h p).dropLast = cons h (p.dropLast.copy rfl
      ((p.dropLast_end_eq_penultimate hp).trans ((penultimate_cons_of_not_nil h p hp).symm.trans
        ((cons h p).dropLast_end_eq_penultimate not_nil_cons).symm))) := by
  apply darts_injective
  have hlen : p.length = p.length ∸ 1 + 1 :=
    (Nat.monus_add_cancel_of_le (not_nil_iff_lt_length.mp hp)).symm
  simp only [dropLast, darts_take, darts_cons, darts_copy, length_cons, Nat.succ_monus_one]
  conv_lhs => arg 1; rw [hlen]
  rfl

@[simp]
lemma dropLast_cons_cons {w'} (h : G.Adj u v) (h₂ : G.Adj v w) (p : G.Walk w w') :
    (cons h (cons h₂ p)).dropLast = cons h ((cons h₂ p).dropLast.copy rfl
      ((cons h₂ p).getVert_min_cons_succ h p.length).symm) :=
  dropLast_cons_of_not_nil _ _ not_nil_cons

@[simp]
theorem darts_dropLast {p : G.Walk u v} : p.dropLast.darts = p.darts.dropLast := by
  have hdrop : p.darts.dropLast = p.darts.take (p.darts.length ∸ 1) := List.dropLast_eq_take
  simp [dropLast, darts_take, hdrop]

@[simp]
theorem edges_dropLast {p : G.Walk u v} : p.dropLast.edges = p.edges.dropLast := by
  have hdrop : p.edges.dropLast = p.edges.take (p.edges.length ∸ 1) := List.dropLast_eq_take
  simp [dropLast, edges_take, hdrop]

@[simp]
lemma dropLast_concat {t u v} (p : G.Walk u v) (h : G.Adj v t) :
    (p.concat h).dropLast = p.copy rfl
      (((p.concat h).dropLast_end_eq_penultimate (by simp [not_nil_iff_lt_length])).trans
        (p.penultimate_concat h)).symm := by
  apply darts_injective
  simp

set_option backward.isDefEq.respectTransparency false in
lemma cons_tail_eq (p : G.Walk u v) (hp : ¬ p.Nil) :
    cons (p.adj_tail hp) p.tail = p := by
  cases p with
  | nil => simp at hp
  | cons => apply ext_support; simp

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma concat_dropLast {p : G.Walk u v}
    (hp : G.Adj (p.getVert ⟨min (p.length ∸ 1) p.length, Nat.lt_succ_of_le (min_le_right _ _)⟩) v) :
    p.dropLast.concat hp = p := by
  induction p using concatRec with
  | Hnil => simp at hp
  | Hconcat => apply ext_support; simp

@[simp]
lemma support_tail_of_not_nil (p : G.Walk u v) (hp : ¬ p.Nil) :
    p.tail.support = p.support.tail := by
  simp [← p.cons_tail_eq hp]

lemma cons_support_tail {p : G.Walk u v} (hp : ¬p.Nil) : u :: p.tail.support = p.support := by
  simp [hp]

theorem support_dropLast_concat {p : G.Walk u v} (hp : ¬p.Nil) :
    p.dropLast.support ++ [v] = p.support := by
  rw [← support_concat _ <| p.adj_dropLast hp, concat_dropLast]

@[simp]
theorem support_dropLast {p : G.Walk u v} (hp : ¬p.Nil) :
    p.dropLast.support = p.support.dropLast := by
  simp [← support_dropLast_concat hp]

@[simp]
theorem length_tail (p : G.Walk u v) : p.tail.length = p.length ∸ 1 := p.drop_length 1

lemma length_tail_add_one {p : G.Walk u v} (hp : ¬ p.Nil) :
    p.tail.length + 1 = p.length := by
  rw [← length_cons (p.adj_tail hp), cons_tail_eq _ hp]

@[simp]
lemma length_dropLast (p : G.Walk u v) : p.dropLast.length = p.length ∸ 1 := by
  rw [dropLast, take_length, inf_eq_left.mpr (Nat.monus_le _ _)]

lemma length_dropLast_add_one {p : G.Walk u v} (hp : ¬p.Nil) :
    p.dropLast.length + 1 = p.length := by
  rw [← length_concat _ <| p.adj_dropLast hp, concat_dropLast]

theorem getVert_dropLast (p : G.Walk u v) (i : Fin (p.dropLast.length + 1)) :
    p.dropLast.getVert i = p.getVert ⟨i.val, by
      have := p.length_dropLast
      omega⟩ := p.take_getVert _ i

lemma reverse_dropLast_end (p : G.Walk u v) :
    p.reverse.getVert ⟨min (p.reverse.length ∸ 1) p.reverse.length,
      Nat.lt_succ_of_le (min_le_right _ _)⟩ =
      p.getVert ⟨min 1 p.length, Nat.lt_succ_of_le (min_le_right _ _)⟩ := by
  rw [getVert_reverse]
  apply congrArg p.getVert
  ext
  simp only [length_reverse]
  omega

lemma reverse_tail_start (p : G.Walk u v) :
    p.reverse.getVert ⟨min 1 p.reverse.length, Nat.lt_succ_of_le (min_le_right _ _)⟩ =
      p.getVert ⟨min (p.length ∸ 1) p.length, Nat.lt_succ_of_le (min_le_right _ _)⟩ := by
  rw [getVert_reverse]
  apply congrArg p.getVert
  ext
  simp only [length_reverse]
  omega

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem reverse_tail (p : G.Walk u v) :
    p.tail.reverse = p.reverse.dropLast.copy rfl p.reverse_dropLast_end := by
  match p with
  | nil => simp
  | cons hadj p =>
    apply ext_support
    rw [support_copy]
    simp [-reverse_cons]

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem reverse_dropLast (p : G.Walk u v) :
    p.dropLast.reverse = p.reverse.tail.copy p.reverse_tail_start rfl := by
  match p with
  | nil => simp
  | cons hadj p =>
    apply ext_support
    simp [-reverse_cons, List.dropLast_cons_of_ne_nil p.support_ne_nil]

protected lemma Nil.tail {p : G.Walk v w} (hp : p.Nil) : p.tail.Nil := by
  cases p <;> simp at hp ⊢

lemma not_nil_of_tail_not_nil {p : G.Walk v w} (hp : ¬ p.tail.Nil) : ¬ p.Nil := mt Nil.tail hp

protected lemma Nil.dropLast {p : G.Walk v w} (hp : p.Nil) : p.dropLast.Nil := by
  cases p <;> simp at hp ⊢

@[simp] lemma nil_copy {u' v' : V} {p : G.Walk u v} (hu : u = u') (hv : v = v') :
    (p.copy hu hv).Nil = p.Nil := by
  subst_vars
  rfl

lemma Nil.eq_copy_nil {p : G.Walk u v} (h : p.Nil) : p = Walk.nil.copy rfl h.eq := by
  grind [eq_nil_iff_nil, copy_rfl_rfl]

lemma drop_of_length_le {u v n} {p : G.Walk u v} (h : p.length ≤ n) :
    p.drop n = nil.copy rfl (p.getVert_min_of_length_le h) :=
  (nil_drop_of_length_le h).eq_copy_nil

@[simp] lemma getVert_copy {u v w x : V} (p : G.Walk u v) (h : u = w) (h' : v = x)
    (i : Fin ((p.copy h h').length + 1)) :
    (p.copy h h').getVert i = p.getVert ⟨i.val, by simpa using i.isLt⟩ := by
  subst_vars
  rfl

@[simp] lemma getVert_tail (p : G.Walk u v) (i : Fin (p.tail.length + 1)) :
    p.tail.getVert i = p.getVert ⟨min 1 p.length + i.val, by
      have := p.length_tail
      omega⟩ := p.drop_getVert 1 i

lemma getVert_mem_tail_support (p : G.Walk u v) {i : Fin (p.length + 1)} (hi : i ≠ 0) :
    p.getVert i ∈ p.support.tail := by
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
  cases p with
  | nil => exact Fin.elim0 j
  | cons => exact getVert_mem_support _ _

lemma support_injective {u v : V} : (support (G := G) (u := u) (v := v)).Injective :=
  fun _ _ ↦ ext_support

lemma ext_getVert {u v} {p q : G.Walk u v} (hl : p.length = q.length)
    (h : ∀ i, p.getVert i = q.getVert (i.cast (congrArg Nat.succ hl))) :
    p = q := by
  apply ext_support
  refine List.ext_getElem (by simp [hl]) ?_
  intro i hi hj
  rw [support_getElem_eq_getVert, support_getElem_eq_getVert]
  exact h ⟨i, by simpa using hi⟩

open scoped List in
theorem support_tail_perm_support_dropLast (p : G.Walk u u) :
    p.tail.support ~ p.dropLast.support := by
  cases p with | nil => rfl | cons h p
  grw [← List.perm_cons u, List.perm_comm, ← List.perm_append_singleton,
    cons_support_tail not_nil_cons, support_dropLast_concat not_nil_cons]

open scoped List in
theorem tail_support_perm_dropLast_support (p : G.Walk u u) :
    p.support.tail ~ p.support.dropLast := by
  cases p with | nil => rfl | cons h p
  rw [← support_tail_of_not_nil _ not_nil_cons, ← support_dropLast not_nil_cons]
  exact support_tail_perm_support_dropLast _

end Walk

end SimpleGraph
