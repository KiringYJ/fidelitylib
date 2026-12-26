/-
Copyright (c) 2021 Kyle Miller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Miller, Daniel Weber
-/
module

public import Mathlib.Data.Nat.Monus.Lemmas
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic

/-!
# Traversing walks

Functions that help access different parts of a walk.

## Main definitions

* `SimpleGraph.Walk.getVert`: Evaluate at a position in the ordered support.
  A walk of length `n` has `n + 1` vertex positions, including both endpoints.
  Repeated visits to a vertex occupy distinct positions.
* `SimpleGraph.Walk.snd`: The second vertex of a nonempty walk
* `SimpleGraph.Walk.penultimate`: The penultimate vertex of a nonempty walk
* `SimpleGraph.Walk.firstDart`: The first dart of a non-empty walk
* `SimpleGraph.Walk.lastDart`: The last dart of a non-empty walk

## Tags
walks
-/

@[expose] public section

namespace SimpleGraph

namespace Walk

universe u
variable {V : Type u} {G : SimpleGraph V} {u v w : V}

/-- The vertex at position `i` in the walk, numbered from zero through `p.length`.
See `getVert_eq_support_get` for the identification with the support list. -/
def getVert {u v : V} (p : G.Walk u v) : Fin (p.length + 1) → V :=
  match p with
  | nil => fun _ => u
  | cons _ q => Fin.cases u q.getVert

@[simp]
theorem getVert_zero (p : G.Walk u v) : p.getVert 0 = u := by cases p <;> rfl

@[simp]
theorem getVert_nil (u : V) {i : Fin 1} : (@nil _ G u).getVert i = u := rfl

@[simp]
lemma getVert_cons_succ (p : G.Walk v w) (h : G.Adj u v) {n : Fin (p.length + 1)} :
    (p.cons h).getVert n.succ = p.getVert n := rfl

lemma getVert_cons (p : G.Walk v w) (h : G.Adj u v) {n : Fin ((p.cons h).length + 1)}
    (hn : n ≠ 0) : (p.cons h).getVert n = p.getVert (n.pred hn) := by
  exact (congrArg (p.cons h).getVert (Fin.succ_pred n hn).symm).trans (getVert_cons_succ p h)

@[simp]
theorem getVert_last (p : G.Walk u v) : p.getVert (Fin.last _) = v := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem adj_getVert_succ (p : G.Walk u v) (i : Fin p.length) :
    G.Adj (p.getVert i.castSucc) (p.getVert i.succ) := by
  induction p with
  | nil => exact Fin.elim0 i
  | cons h q ih =>
    refine Fin.cases ?_ (fun j => ih j) i
    change G.Adj _ (q.getVert 0)
    rwa [getVert_zero]

/-- Use `support_getElem_eq_getVert` to rewrite in the reverse direction. -/
lemma getVert_eq_support_getElem {n : ℕ} (p : G.Walk u v) (h : n ≤ p.length) :
    p.getVert ⟨n, Nat.lt_succ_of_le h⟩ = p.support[n]'(p.length_support ▸ Nat.lt_succ_of_le h) := by
  induction p generalizing n with
  | nil =>
    have : n = 0 := Nat.eq_zero_of_le_zero h
    subst n
    rfl
  | cons _ _ ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih (Nat.le_of_succ_le_succ h)

/-- Use `getVert_eq_support_getElem` to rewrite in the reverse direction. -/
lemma support_getElem_eq_getVert {n : ℕ} (p : G.Walk u v) (h) :
    p.support[n]'h = p.getVert ⟨n, p.length_support ▸ h⟩ :=
  (p.getVert_eq_support_getElem <| by grind).symm

lemma getVert_eq_support_getElem? {n : ℕ} (p : G.Walk u v) (h : n ≤ p.length) :
    some (p.getVert ⟨n, Nat.lt_succ_of_le h⟩) = p.support[n]? := by
  rw [getVert_eq_support_getElem p h, ← List.getElem?_eq_getElem]

theorem getVert_eq_support_get (p : G.Walk u v) (i : Fin (p.length + 1)) :
    p.getVert i = p.support.get (i.cast p.length_support.symm) :=
  p.getVert_eq_support_getElem (Nat.le_of_lt_succ i.isLt)

@[simp]
theorem getVert_mem_support (p : G.Walk u v) (i : Fin (p.length + 1)) :
    p.getVert i ∈ p.support := by
  rw [getVert_eq_support_get]
  exact List.get_mem ..

@[simp]
lemma getVert_support_idxOf [DecidableEq V] (p : G.Walk u v) (h : w ∈ p.support) :
    p.getVert ⟨p.support.idxOf w, p.length_support ▸ List.idxOf_lt_length_iff.mpr h⟩ = w := by
  rw [getVert_eq_support_get]
  exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr h)

theorem getVert_comp_cast_eq_get_support (p : G.Walk u v) :
    p.getVert ∘ Fin.cast p.length_support = p.support.get := by
  funext i
  exact p.getVert_eq_support_get _

theorem range_getVert_eq_range_support_getElem (p : G.Walk u v) :
    Set.range p.getVert = Set.range p.support.get := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, (p.getVert_eq_support_get i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.cast p.length_support, p.getVert_eq_support_get _⟩

theorem darts_getElem_eq_getVert {p : G.Walk u v} (n : ℕ) (h : n < p.darts.length) :
    p.darts[n] = ⟨⟨p.getVert ⟨n, Nat.lt_succ_of_lt (p.length_darts ▸ h)⟩,
      p.getVert ⟨n + 1, Nat.succ_lt_succ (p.length_darts ▸ h)⟩⟩,
      p.adj_getVert_succ ⟨n, p.length_darts ▸ h⟩⟩ := by
  have hn : n < p.length := p.length_darts ▸ h
  ext
  · have hd : n < p.support.dropLast.length := p.length_dropLast_support.symm ▸ hn
    calc
      p.darts[n].fst = p.support.dropLast[n]'hd := fst_darts_getElem h
      _ = p.support[n]'(p.length_support.symm ▸ Nat.lt_succ_of_lt hn) := List.getElem_dropLast hd
      _ = p.getVert ⟨n, Nat.lt_succ_of_lt hn⟩ := (p.getVert_eq_support_getElem hn.le).symm
  · have ht : n < p.support.tail.length := p.length_tail_support.symm ▸ hn
    calc
      p.darts[n].snd = p.support.tail[n]'ht := snd_darts_getElem h
      _ = p.support[n + 1]'(p.length_support.symm ▸ Nat.succ_lt_succ hn) := List.getElem_tail ht
      _ = p.getVert ⟨n + 1, Nat.succ_lt_succ hn⟩ := (p.getVert_eq_support_getElem hn).symm

theorem getElem_edges {p : G.Walk u v} {i : ℕ} (h : i < p.edges.length) :
    p.edges[i] = s(p.getVert ⟨i, Nat.lt_succ_of_lt (p.length_edges ▸ h)⟩,
      p.getVert ⟨i + 1, Nat.succ_lt_succ (p.length_edges ▸ h)⟩) := by
  simp [getElem_edges_eq_edge_getElem_darts, darts_getElem_eq_getVert]

theorem mk_mem_edges_iff_exists {u' v' : V} (p : G.Walk u v) :
    s(u', v') ∈ p.edges ↔ ∃ i : Fin p.length,
      s(p.getVert i.castSucc, p.getVert i.succ) = s(u', v') := by
  constructor
  · intro h
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
    exact ⟨⟨i, p.length_edges ▸ hi⟩, (getElem_edges hi).symm.trans e⟩
  · rintro ⟨⟨i, hi⟩, e⟩
    have hi' : i < p.edges.length := p.length_edges.symm ▸ hi
    exact (getElem_edges hi' |>.trans e) ▸ List.getElem_mem hi'

theorem adj_of_infix_support {u v u' v'} {p : G.Walk u v} (h : [u', v'] <:+: p.support) :
    G.Adj u' v' := by
  have ⟨k, hk, h⟩ := List.infix_iff_getElem?.mp h
  have h₀ := Nat.zero_add _ ▸ h 0 Nat.zero_lt_two
  have h₁ := Nat.add_comm .. ▸ h 1 Nat.one_lt_two
  have hk' : 2 + k ≤ p.length + 1 := p.length_support ▸ hk
  have hstep : k < p.length := by omega
  rw [← p.getVert_eq_support_getElem? hstep.le, Option.some.injEq] at h₀
  rw [← p.getVert_eq_support_getElem? hstep, Option.some.injEq] at h₁
  have ha := p.adj_getVert_succ ⟨k, hstep⟩
  change G.Adj (p.getVert ⟨k, Nat.lt_succ_of_lt hstep⟩)
    (p.getVert ⟨k + 1, Nat.succ_lt_succ hstep⟩) at ha
  rwa [h₀, h₁] at ha

/-- The second vertex of a nonempty walk. -/
abbrev snd (p : G.Walk u v) (hp : ¬ p.Nil) : V :=
  p.getVert ⟨1, Nat.succ_lt_succ (not_nil_iff_lt_length.mp hp)⟩

@[simp] lemma adj_snd {p : G.Walk v w} (hp : ¬ p.Nil) :
    G.Adj v (p.snd hp) := by
  have h := p.adj_getVert_succ ⟨0, not_nil_iff_lt_length.mp hp⟩
  change G.Adj (p.getVert 0) (p.snd hp) at h
  rwa [getVert_zero] at h

@[simp]
lemma snd_cons (q : G.Walk v w) (hadj : G.Adj u v) :
    (q.cons hadj).snd not_nil_cons = v := q.getVert_zero

lemma snd_mem_tail_support {p : G.Walk u v} (h : ¬p.Nil) : p.snd h ∈ p.support.tail :=
  p.notNilRec (by simp) h

/-- Use `snd_eq_support_getElem_one` to rewrite in the reverse direction. -/
@[simp]
lemma support_getElem_one {p : G.Walk u v} (hp) :
    p.support[1]'hp = p.snd (by grind [not_nil_iff_lt_length]) :=
  p.support_getElem_eq_getVert hp

/-- Use `support_getElem_one` to rewrite in the reverse direction. -/
lemma snd_eq_support_getElem_one {p : G.Walk u v} (hnil : ¬p.Nil) :
    p.snd hnil = p.support[1]'(by grind [not_nil_iff_lt_length]) :=
  support_getElem_one _ |>.symm

/-- The penultimate vertex of a nonempty walk. -/
abbrev penultimate (p : G.Walk u v) (hp : ¬ p.Nil) : V :=
  p.getVert ⟨p.length ∸ 1, Nat.lt_succ_of_lt (Nat.monus_lt
    (not_nil_iff_lt_length.mp hp) Nat.zero_lt_one)⟩

@[simp]
lemma penultimate_cons_nil (h : G.Adj u v) : (cons h nil).penultimate not_nil_cons = u := rfl

@[simp]
lemma penultimate_cons_cons {w'} (h : G.Adj u v) (h₂ : G.Adj v w) (p : G.Walk w w') :
    (cons h (cons h₂ p)).penultimate not_nil_cons = (cons h₂ p).penultimate not_nil_cons := rfl

lemma penultimate_cons_of_not_nil (h : G.Adj u v) (p : G.Walk v w) (hp : ¬ p.Nil) :
    (cons h p).penultimate not_nil_cons = p.penultimate hp := by
  cases p with
  | nil => exact (hp nil_nil).elim
  | cons => rfl

@[simp]
lemma adj_penultimate {p : G.Walk v w} (hp : ¬ p.Nil) : G.Adj (p.penultimate hp) w := by
  have hl := not_nil_iff_lt_length.mp hp
  let i : Fin p.length := ⟨p.length ∸ 1, Nat.monus_lt hl Nat.zero_lt_one⟩
  have hi : i.succ = Fin.last p.length := by ext; simp [i]; omega
  have h := p.adj_getVert_succ i
  rw [hi, getVert_last] at h
  exact h

lemma penultimate_mem_dropLast_support {p : G.Walk u v} (h : ¬p.Nil) :
    p.penultimate h ∈ p.support.dropLast := by
  have hp := not_nil_iff_lt_length.mp h
  have hi : p.length ∸ 1 < p.support.dropLast.length :=
    p.length_dropLast_support.symm ▸ Nat.monus_lt hp Nat.zero_lt_one
  have heq : p.support.dropLast[p.length ∸ 1]'hi = p.penultimate h := calc
    _ = p.support[p.length ∸ 1]'(p.length_support.symm ▸ Nat.monus_lt_add_one _ _) :=
      List.getElem_dropLast hi
    _ = _ := (p.getVert_eq_support_getElem (Nat.monus_le _ _)).symm
  exact heq ▸ List.getElem_mem hi

lemma support_getElem_length_sub_one_eq_penultimate {p : G.Walk u v} (hp : ¬ p.Nil) :
    p.support[p.length ∸ 1]'(by
      rw [length_support]
      exact Nat.monus_lt_add_one _ _) = p.penultimate hp :=
  (p.getVert_eq_support_getElem (Nat.monus_le p.length 1)).symm

/-- The first dart of a walk. -/
@[simps]
def firstDart (p : G.Walk v w) (hp : ¬ p.Nil) : G.Dart where
  fst := v
  snd := p.snd hp
  adj := p.adj_snd hp

/-- The last dart of a walk. -/
@[simps]
def lastDart (p : G.Walk v w) (hp : ¬ p.Nil) : G.Dart where
  fst := p.penultimate hp
  snd := w
  adj := p.adj_penultimate hp

lemma edge_firstDart (p : G.Walk v w) (hp : ¬ p.Nil) :
    (p.firstDart hp).edge = s(v, p.snd hp) := rfl

lemma edge_lastDart (p : G.Walk v w) (hp : ¬ p.Nil) :
    (p.lastDart hp).edge = s(p.penultimate hp, w) := rfl

theorem firstDart_eq {p : G.Walk v w} (h₁ : ¬ p.Nil) (h₂ : 0 < p.darts.length) :
    p.firstDart h₁ = p.darts[0] := by
  simp [Dart.ext_iff, firstDart_toProd, darts_getElem_eq_getVert, snd]

theorem lastDart_eq {p : G.Walk v w} (h₁ : ¬ p.Nil) (h₂ : 0 < p.darts.length) :
    p.lastDart h₁ = p.darts[p.darts.length ∸ 1] := by
  rw [Dart.ext_iff, lastDart_toProd, darts_getElem_eq_getVert]
  refine Prod.ext ?_ ?_
  · simp [penultimate]
  · convert p.getVert_last.symm using 2
    ext
    simp only [Fin.val_last, length_darts]
    grind

/-- Use `firstDart_eq_head_darts` to rewrite in the reverse direction. -/
@[simp]
theorem head_darts_eq_firstDart {p : G.Walk v w} (hnil : p.darts ≠ []) :
    p.darts.head hnil = p.firstDart (darts_eq_nil.not.mp hnil) := by
  grind [firstDart_eq]

/-- Use `head_darts_eq_firstDart` to rewrite in the reverse direction. -/
theorem firstDart_eq_head_darts {p : G.Walk v w} (hnil : ¬p.Nil) :
    p.firstDart hnil = p.darts.head (darts_eq_nil.not.mpr hnil) :=
  head_darts_eq_firstDart _ |>.symm

@[simp]
theorem firstDart_mem_darts {p : G.Walk v w} (hnil : ¬p.Nil) : p.firstDart hnil ∈ p.darts :=
  p.firstDart_eq_head_darts _ ▸ List.head_mem _

@[simp]
theorem getLast_darts_eq_lastDart {p : G.Walk v w} (hnil : p.darts ≠ []) :
    p.darts.getLast hnil = p.lastDart (darts_eq_nil.not.mp hnil) := by
  have hp := darts_eq_nil.not.mp hnil
  have hd : 0 < p.darts.length := p.length_darts.symm ▸ not_nil_iff_lt_length.mp hp
  have hlast := List.get_length_monus_one (Nat.monus_lt hd Nat.zero_lt_one)
  exact ((p.lastDart_eq hp hd).trans hlast).symm

theorem lastDart_eq_getLast_darts {p : G.Walk v w} (hnil : ¬p.Nil) :
    p.lastDart hnil = p.darts.getLast (darts_eq_nil.not.mpr hnil) :=
  (getLast_darts_eq_lastDart _).symm

@[simp]
theorem lastDart_mem_darts {p : G.Walk v w} (hnil : ¬p.Nil) : p.lastDart hnil ∈ p.darts :=
  p.lastDart_eq_getLast_darts _ ▸ List.getLast_mem _

/-- Use `mk_start_snd_eq_head_edges` to rewrite in the reverse direction. -/
@[simp]
theorem head_edges_eq_mk_start_snd {p : G.Walk v w} (hp) :
    p.edges.head hp = s(v, p.snd (edges_eq_nil.not.mp hp)) := by
  simp [p.edge_firstDart, Walk.edges]

/-- Use `head_edges_eq_mk_start_snd` to rewrite in the reverse direction. -/
theorem mk_start_snd_eq_head_edges {p : G.Walk v w} (hnil : ¬p.Nil) :
    s(v, p.snd hnil) = p.edges.head (edges_eq_nil.not.mpr hnil) :=
  head_edges_eq_mk_start_snd _ |>.symm

theorem mk_start_snd_mem_edges {p : G.Walk v w} (hnil : ¬p.Nil) : s(v, p.snd hnil) ∈ p.edges :=
  p.mk_start_snd_eq_head_edges hnil ▸ List.head_mem _

/-- Use `mk_penultimate_end_eq_getLast_edges` to rewrite in the reverse direction. -/
@[simp]
theorem getLast_edges_eq_mk_penultimate_end {p : G.Walk v w} (hp) :
    p.edges.getLast hp = s(p.penultimate (edges_eq_nil.not.mp hp), w) := by
  simp [p.edge_lastDart, Walk.edges]

/-- Use `getLast_edges_eq_mk_penultimate_end` to rewrite in the reverse direction. -/
theorem mk_penultimate_end_eq_getLast_edges {p : G.Walk v w} (hnil : ¬p.Nil) :
    s(p.penultimate hnil, w) = p.edges.getLast (edges_eq_nil.not.mpr hnil) :=
  getLast_edges_eq_mk_penultimate_end _ |>.symm

theorem mk_penultimate_end_mem_edges {p : G.Walk v w} (hnil : ¬p.Nil) :
    s(p.penultimate hnil, w) ∈ p.edges :=
  p.mk_penultimate_end_eq_getLast_edges hnil ▸ List.getLast_mem _

end Walk

end SimpleGraph
