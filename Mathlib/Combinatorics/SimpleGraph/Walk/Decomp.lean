/-
Copyright (c) 2022 Kyle Miller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Miller, Pim Otte
-/
module

public import Mathlib.Data.Nat.Monus
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Combinatorics.SimpleGraph.Walk.Subwalks

/-!
# Decomposing walks

## Main definitions
- `takeUntil`: The prefix ending at the first visit to a given vertex.
- `dropUntil`: The suffix starting at that same first visit.
- `rotate`: Rotate a loop walk such that it is centered at the given vertex.

A graph map preserves cuts at fixed positions (`map_take`, `map_drop`). It can identify an
earlier vertex with the target, so that the first visit occurs sooner in the image.
See `length_takeUntil_map_eq_iff` for the exact condition.
-/

@[expose] public section

namespace SimpleGraph.Walk

universe u

variable {V : Type u} {G : SimpleGraph V} {v w u : V}

/-! ### Walk decompositions -/

section WalkDecomp

lemma not_nil_of_mem_support (hsu : w ≠ u) {p : G.Walk u v} (h : w ∈ p.support) : ¬ p.Nil := by
  intro hp
  rw [nil_iff_support_eq.mp hp, List.mem_singleton] at h
  exact hsu h

variable [DecidableEq V]

/-- Given a vertex in the support of a path, give the path up until (and including) that vertex. -/
def takeUntil {v w : V} : ∀ (p : G.Walk v w) (u : V), u ∈ p.support → G.Walk v u
  | nil, u, h => by rw [mem_support_nil_iff.mp h]
  | cons r p, u, h =>
    if hx : v = u then
      hx ▸ Walk.nil
    else
      cons r (takeUntil p u <| by
        cases h
        · exact (hx rfl).elim
        · assumption)

@[simp] theorem takeUntil_nil {u : V} {h} : takeUntil (nil : G.Walk u u) u h = nil := rfl

lemma takeUntil_cons {v' : V} {p : G.Walk v' v} (hwp : w ∈ p.support) (h : u ≠ w)
    (hadj : G.Adj u v') :
    (p.cons hadj).takeUntil w (List.mem_of_mem_tail hwp) = (p.takeUntil w hwp).cons hadj := by
  simp [Walk.takeUntil, h]

@[simp]
lemma takeUntil_first (p : G.Walk u v) :
    p.takeUntil u p.start_mem_support = .nil := by cases p <;> simp [Walk.takeUntil]

@[simp]
lemma nil_takeUntil (p : G.Walk u v) (hwp : w ∈ p.support) :
    (p.takeUntil w hwp).Nil ↔ u = w := ⟨Nil.eq, (by cases ·; simp)⟩

lemma getVert_min_support_idxOf (p : G.Walk u v) (h : w ∈ p.support) :
    p.getVert ⟨min (p.support.idxOf w) p.length, Nat.lt_succ_of_le (min_le_right _ _)⟩ = w := by
  have hl : p.support.idxOf w ≤ p.length := by
    rw [Nat.le_iff_lt_add_one, ← length_support]
    exact List.idxOf_lt_length_of_mem h
  exact (congrArg p.getVert (Fin.ext (min_eq_left hl))).trans (p.getVert_support_idxOf h)

set_option backward.isDefEq.respectTransparency.types false in
lemma takeUntil_eq_take (p : G.Walk u v) (h : w ∈ p.support) :
    p.takeUntil w h = (p.take <| p.support.idxOf w).copy rfl (p.getVert_min_support_idxOf h) := by
  apply ext_support
  induction p with
  | nil =>
    simp only [takeUntil, eq_mpr_eq_cast, support_nil, getVert_nil, take, support_copy]
    grind [mem_support_nil_iff, support_nil]
  | cons hadj p ih =>
    grind [takeUntil, support, copy_rfl_rfl, support_take]

lemma length_takeUntil (p : G.Walk u v) (h : w ∈ p.support) :
    (p.takeUntil w h).length = p.support.idxOf w := by
  simp [takeUntil_eq_take, Nat.le_iff_lt_add_one, ← length_support, List.idxOf_lt_length_of_mem h]

/-- Given a vertex in the support of a path, give the path from (and including) that vertex to
the end. In other words, drop vertices from the front of a path until (and not including)
that vertex. -/
def dropUntil {v w : V} : ∀ (p : G.Walk v w) (u : V), u ∈ p.support → G.Walk u w
  | nil, u, h => by rw [mem_support_nil_iff.mp h]
  | cons r p, u, h =>
    if hx : v = u then by
      subst u
      exact cons r p
    else dropUntil p u <| by
      cases h
      · exact (hx rfl).elim
      · assumption

/-- The `takeUntil` and `dropUntil` functions split a walk into two pieces.
The lemma `SimpleGraph.Walk.count_support_takeUntil_eq_one` specifies where this split occurs. -/
@[simp]
theorem take_spec {u v w : V} (p : G.Walk v w) (h : u ∈ p.support) :
    (p.takeUntil u h).append (p.dropUntil u h) = p := by
  induction p
  · rw [mem_support_nil_iff] at h
    subst u
    rfl
  · cases h
    · simp!
    · simp! only
      split_ifs with h' <;> subst_vars <;> simp [*]

@[simp]
lemma dropUntil_first (p : G.Walk u v) (h : u ∈ p.support) : p.dropUntil u h = p := by
  unfold dropUntil
  split <;> simp

set_option backward.isDefEq.respectTransparency.types false in
lemma dropUntil_eq_drop (p : G.Walk u v) (h : w ∈ p.support) :
    p.dropUntil w h = (p.drop <| p.support.idxOf w).copy (p.getVert_min_support_idxOf h) rfl := by
  apply ext_support
  induction p with
  | nil =>
    simp only [dropUntil, eq_mpr_eq_cast, support_nil, getVert_nil, drop, support_copy]
    grind [mem_support_nil_iff, support_nil]
  | @cons a _ _ _ p ih =>
    by_cases! h' : w = a
    · subst h'
      rw [dropUntil_first, support_copy, drop_support_eq_support_drop_min]
      simp
    · rw [drop_cons_eq _ _ _ (by grind), support_copy, dropUntil]
      grind

lemma length_dropUntil (p : G.Walk u v) (h : w ∈ p.support) :
    (p.dropUntil w h).length = p.length ∸ p.support.idxOf w := by
  simp [dropUntil_eq_drop]

theorem isSubwalk_takeUntil (p : G.Walk u v) (h : w ∈ p.support) : (p.takeUntil w h).IsSubwalk p :=
  ⟨nil, p.dropUntil w h, by simp⟩

theorem isSubwalk_dropUntil (p : G.Walk u v) (h : w ∈ p.support) : (p.dropUntil w h).IsSubwalk p :=
  ⟨p.takeUntil w h, nil, by simp⟩

theorem mem_support_iff_exists_append {V : Type u} {G : SimpleGraph V} {u v w : V}
    {p : G.Walk u v} : w ∈ p.support ↔ ∃ (q : G.Walk u w) (r : G.Walk w v), p = q.append r := by
  classical
  constructor
  · exact fun h => ⟨_, _, (p.take_spec h).symm⟩
  · rintro ⟨q, r, rfl⟩
    simp only [mem_support_append_iff, end_mem_support, start_mem_support, or_self_iff]

@[simp]
theorem count_support_takeUntil_eq_one {u v w : V} (p : G.Walk v w) (h : u ∈ p.support) :
    (p.takeUntil u h).support.count u = 1 := by
  induction p
  · rw [mem_support_nil_iff] at h
    subst u
    simp
  · cases h
    · simp
    · simp! only
      split_ifs with h' <;> rw [eq_comm] at h' <;> subst_vars <;> simp! [*, List.count_cons]

theorem count_edges_takeUntil_le_one {u v w : V} (p : G.Walk v w) (h : u ∈ p.support) (x : V) :
    (p.takeUntil u h).edges.count s(u, x) ≤ 1 := by
  induction p with
  | nil =>
    rw [mem_support_nil_iff] at h
    subst u
    simp
  | cons ha p' ih =>
    cases h
    · simp
    · simp! only
      split_ifs with h'
      · subst h'
        simp
      · rw [edges_cons, List.count_cons]
        split_ifs with h''
        · simp only [beq_iff_eq, Sym2.eq, Sym2.rel_iff'] at h''
          obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h''
          · exact (h' rfl).elim
          · cases p' <;> simp!
        · apply ih

@[simp]
theorem takeUntil_copy {u v w v' w'} (p : G.Walk v w) (hv : v = v') (hw : w = w')
    (h : u ∈ (p.copy hv hw).support) :
    (p.copy hv hw).takeUntil u h = (p.takeUntil u (by subst_vars; exact h)).copy hv rfl := by
  subst_vars
  rfl

@[simp]
theorem dropUntil_copy {u v w v' w'} (p : G.Walk v w) (hv : v = v') (hw : w = w')
    (h : u ∈ (p.copy hv hw).support) :
    (p.copy hv hw).dropUntil u h = (p.dropUntil u (by subst_vars; exact h)).copy rfl hw := by
  subst_vars
  rfl

theorem support_takeUntil_prefix_support (p : G.Walk v w) (h : u ∈ p.support) :
    (p.takeUntil u h).support <+: p.support := by
  grw [takeUntil_eq_take, support_copy, support_take, List.take_prefix]

theorem support_takeUntil_subset_support (p : G.Walk v w) (h : u ∈ p.support) :
    (p.takeUntil u h).support ⊆ p.support :=
  p.support_takeUntil_prefix_support h |>.subset

@[deprecated (since := "2026-05-25")]
alias support_takeUntil_subset := support_takeUntil_subset_support

theorem support_dropUntil_suffix_support (p : G.Walk v w) (h : u ∈ p.support) :
    (p.dropUntil u h).support <:+ p.support := by
  grw [dropUntil_eq_drop, support_copy, drop_support_eq_support_drop_min, List.drop_suffix]

theorem support_dropUntil_subset_support (p : G.Walk v w) (h : u ∈ p.support) :
    (p.dropUntil u h).support ⊆ p.support :=
  p.support_dropUntil_suffix_support h |>.subset

@[deprecated (since := "2026-05-25")]
alias support_dropUntil_subset := support_dropUntil_subset_support

theorem darts_takeUntil_prefix_darts (p : G.Walk v w) (h : u ∈ p.support) :
    (p.takeUntil u h).darts <+: p.darts := by
  grw [takeUntil_eq_take, darts_copy, darts_take, List.take_prefix]

theorem darts_takeUntil_subset_darts (p : G.Walk v w) (h : u ∈ p.support) :
    (p.takeUntil u h).darts ⊆ p.darts :=
  p.darts_takeUntil_prefix_darts h |>.subset

@[deprecated (since := "2026-05-25")] alias darts_takeUntil_subset := darts_takeUntil_subset_darts

theorem darts_dropUntil_suffix_darts (p : G.Walk v w) (h : u ∈ p.support) :
    (p.dropUntil u h).darts <:+ p.darts := by
  grw [dropUntil_eq_drop, darts_copy, darts_drop, List.drop_suffix]

theorem darts_dropUntil_subset_darts (p : G.Walk v w) (h : u ∈ p.support) :
    (p.dropUntil u h).darts ⊆ p.darts :=
  p.darts_dropUntil_suffix_darts h |>.subset

@[deprecated (since := "2026-05-25")] alias darts_dropUntil_subset := darts_dropUntil_subset_darts

theorem edges_takeUntil_prefix_edges (p : G.Walk v w) (h : u ∈ p.support) :
    (p.takeUntil u h).edges <+: p.edges :=
  p.darts_takeUntil_prefix_darts h |>.map _

theorem edges_takeUntil_subset_edges (p : G.Walk v w) (h : u ∈ p.support) :
    (p.takeUntil u h).edges ⊆ p.edges :=
  p.edges_takeUntil_prefix_edges h |>.subset

@[deprecated (since := "2026-05-25")] alias edges_takeUntil_subset := edges_takeUntil_subset_edges

theorem edges_dropUntil_suffix_edges (p : G.Walk v w) (h : u ∈ p.support) :
    (p.dropUntil u h).edges <:+ p.edges :=
  p.darts_dropUntil_suffix_darts h |>.map _

theorem edges_dropUntil_subset_edges (p : G.Walk v w) (h : u ∈ p.support) :
    (p.dropUntil u h).edges ⊆ p.edges :=
  p.edges_dropUntil_suffix_edges h |>.subset

@[deprecated (since := "2026-05-25")] alias edges_dropUntil_subset := edges_dropUntil_subset_edges

theorem length_takeUntil_le_length {u v w : V} (p : G.Walk v w) (h : u ∈ p.support) :
    (p.takeUntil u h).length ≤ p.length := by
  simpa using p.darts_takeUntil_prefix_darts h |>.length_le

@[deprecated (since := "2026-05-25")] alias length_takeUntil_le := length_takeUntil_le_length

theorem length_dropUntil_le_length {u v w : V} (p : G.Walk v w) (h : u ∈ p.support) :
    (p.dropUntil u h).length ≤ p.length := by
  simpa using p.darts_dropUntil_suffix_darts h |>.length_le

@[deprecated (since := "2026-05-25")] alias length_dropUntil_le := length_dropUntil_le_length

lemma takeUntil_append_of_mem_left {x : V} (p : G.Walk u v) (q : G.Walk v w) (hx : x ∈ p.support) :
    (p.append q).takeUntil x (support_subset_support_append_left _ _ hx) = p.takeUntil _ hx := by
  induction p with
  | nil => rw [mem_support_nil_iff] at hx; subst_vars; simp
  | cons => grind [cons_append, takeUntil]

lemma getVert_takeUntil {u v : V} {p : G.Walk u v} (hw : w ∈ p.support)
    (i : Fin ((p.takeUntil w hw).length + 1)) :
    (p.takeUntil w hw).getVert i =
      p.getVert ⟨i.val, i.isLt.trans_le (Nat.succ_le_succ (p.length_takeUntil_le_length hw))⟩ := by
  have hi := Nat.le_of_lt_succ i.isLt
  rw [(p.takeUntil w hw).getVert_eq_support_getElem hi,
    p.getVert_eq_support_getElem (hi.trans (p.length_takeUntil_le_length hw))]
  exact (p.support_takeUntil_prefix_support hw).getElem _

lemma snd_takeUntil (hsu : w ≠ u) (p : G.Walk u v) (h : w ∈ p.support) :
    (p.takeUntil w h).snd (not_nil_of_ne hsu.symm) = p.snd (not_nil_of_mem_support hsu h) :=
  p.getVert_takeUntil h ⟨1, Nat.succ_lt_succ (not_nil_iff_lt_length.mp (not_nil_of_ne hsu.symm))⟩

lemma getVert_length_takeUntil {p : G.Walk v w} (h : u ∈ p.support) :
    p.getVert ⟨(p.takeUntil _ h).length, Nat.lt_succ_of_le (p.length_takeUntil_le_length h)⟩ = u :=
  (p.getVert_takeUntil h (Fin.last _)).symm.trans (p.takeUntil _ h).getVert_last

lemma length_takeUntil_le_of_getVert {p : G.Walk v w} (h : u ∈ p.support)
    {i : Fin (p.length + 1)} (hi : p.getVert i = u) : (p.takeUntil _ h).length ≤ i.val := by
  rw [length_takeUntil, Nat.le_iff_lt_add_one, ← List.mem_take_iff_idxOf_lt h,
    List.mem_take_iff_getElem]
  refine ⟨i.val, lt_min (Nat.lt_succ_self _) (p.length_support.symm ▸ i.isLt), ?_⟩
  exact (p.getVert_eq_support_getElem (Nat.le_of_lt_succ i.isLt)).symm.trans hi

lemma getVert_lt_length_takeUntil_ne {p : G.Walk v w} (h : u ∈ p.support)
    {i : Fin (p.length + 1)} (hi : i.val < (p.takeUntil _ h).length) : p.getVert i ≠ u :=
  fun he ↦ hi.not_ge (p.length_takeUntil_le_of_getVert h he)

theorem getVert_le_length_takeUntil_eq_iff {p : G.Walk v w} (h : u ∈ p.support)
    {i : Fin (p.length + 1)} (hi : i.val ≤ (p.takeUntil _ h).length) :
    p.getVert i = u ↔ i.val = (p.takeUntil _ h).length := by
  refine ⟨fun he ↦ hi.antisymm (p.length_takeUntil_le_of_getVert h he), fun he ↦ ?_⟩
  exact (congrArg p.getVert (Fin.ext he)).trans (p.getVert_length_takeUntil h)

lemma length_takeUntil_lt_length {u v w : V} {p : G.Walk v w} (h : u ∈ p.support) (huw : u ≠ w) :
    (p.takeUntil u h).length < p.length := by
  rw [(p.length_takeUntil_le_length h).lt_iff_ne]
  intro hl
  apply huw
  exact (p.getVert_length_takeUntil h).symm.trans ((congrArg p.getVert (Fin.ext hl)).trans
    p.getVert_last)

@[deprecated (since := "2026-05-25")] alias length_takeUntil_lt := length_takeUntil_lt_length

section Map

variable {V' : Type*} [DecidableEq V'] {G' : SimpleGraph V'} (f : G →g G') (p : G.Walk v w)

/-- The first visit to the image vertex can only occur earlier under a graph map. -/
theorem length_takeUntil_map_le (h : u ∈ p.support) :
    ((p.map f).takeUntil (f u) (by rw [support_map]; exact List.mem_map_of_mem h)).length ≤
      (p.takeUntil u h).length := by
  have hi := p.length_takeUntil_le_length h
  refine length_takeUntil_le_of_getVert (i := ⟨(p.takeUntil u h).length, ?_⟩) _ ?_
  · rw [length_map]
    exact Nat.lt_succ_of_le hi
  · rw [getVert_map]
    exact congrArg f (p.getVert_length_takeUntil h)

/-- The first visit stays at the same position exactly when no earlier vertex maps to the
target. This does not require the graph map to be injective elsewhere. -/
theorem length_takeUntil_map_eq_iff (h : u ∈ p.support) :
    ((p.map f).takeUntil (f u) (by rw [support_map]; exact List.mem_map_of_mem h)).length =
      (p.takeUntil u h).length ↔
      ∀ i : Fin (p.length + 1), i.val < (p.takeUntil u h).length → f (p.getVert i) ≠ f u := by
  have hm : f u ∈ (p.map f).support := by rw [support_map]; exact List.mem_map_of_mem h
  constructor
  · intro he i hi
    let j : Fin ((p.map f).length + 1) := ⟨i.val, by rw [length_map]; exact i.isLt⟩
    have hj := (p.map f).getVert_lt_length_takeUntil_ne hm (i := j) (he.symm ▸ hi)
    rw [getVert_map] at hj
    exact hj
  · intro hne
    apply (p.length_takeUntil_map_le f h).eq_of_not_lt
    intro hlt
    have he := (p.map f).getVert_length_takeUntil hm
    rw [getVert_map] at he
    exact hne _ hlt he

end Map

lemma length_dropUntil_lt_length {u v w : V} {p : G.Walk v w} (h : u ∈ p.support) (huv : u ≠ v) :
    (p.dropUntil u h).length < p.length := by
  grind [length_dropUntil, cons_tail_support]

lemma takeUntil_takeUntil {w x : V} (p : G.Walk u v) (hw : w ∈ p.support)
    (hx : x ∈ (p.takeUntil w hw).support) :
    (p.takeUntil w hw).takeUntil x hx =
      p.takeUntil x (p.support_takeUntil_subset_support hw hx) := by
  simp_rw [← takeUntil_append_of_mem_left _ (p.dropUntil w hw) hx, take_spec]

lemma notMem_support_takeUntil_support_takeUntil_subset {p : G.Walk u v} {x : V} (h : x ≠ w)
    (hw : w ∈ p.support) (hx : x ∈ (p.takeUntil w hw).support) :
    w ∉ (p.takeUntil x (p.support_takeUntil_subset_support hw hx)).support := by
  rw [← takeUntil_takeUntil p hw hx]
  intro hw'
  have h1 : (((p.takeUntil w hw).takeUntil x hx).takeUntil w hw').length
      < ((p.takeUntil w hw).takeUntil x hx).length := by
    exact length_takeUntil_lt_length _ h.symm
  have h2 : ((p.takeUntil w hw).takeUntil x hx).length < (p.takeUntil w hw).length := by
    exact length_takeUntil_lt_length _ h
  simp only [takeUntil_takeUntil] at h1 h2
  lia

/-- Rotate a loop walk such that it is centered at the given vertex. -/
def rotate (c : G.Walk v v) (u : V) (h : u ∈ c.support) : G.Walk u u :=
  (c.dropUntil u h).append (c.takeUntil u h)

@[simp]
theorem support_rotate (c : G.Walk v v) (u : V) (h) :
    (c.rotate u h).support.tail ~r c.support.tail := by
  simp only [rotate, tail_support_append]
  apply List.IsRotated.trans List.isRotated_append
  rw [← tail_support_append, take_spec]

@[simp]
theorem mem_support_rotate_iff (c : G.Walk v v) (u : V) (h) :
    w ∈ (c.rotate u h).support ↔ w ∈ c.support := by
  grind [rotate, take_spec, mem_support_append_iff]

theorem rotate_darts (c : G.Walk v v) (u : V) (h) : (c.rotate u h).darts ~r c.darts := by
  simp only [rotate, darts_append]
  apply List.IsRotated.trans List.isRotated_append
  rw [← darts_append, take_spec]

theorem rotate_edges (c : G.Walk v v) (u : V) (h) : (c.rotate u h).edges ~r c.edges :=
  (rotate_darts c u h).map _

@[simp] lemma length_rotate (c : G.Walk v v) (u : V) (h) : (c.rotate u h).length = c.length := by
  simpa using (rotate_edges c u h).perm.length_eq

@[simp]
theorem nil_rotate {c : G.Walk v v} (h) : (c.rotate u h).Nil ↔ c.Nil := by
  simp [← length_eq_zero_iff]

@[deprecated nil_rotate (since := "2026-05-11")]
lemma rotate_eq_nil {c : G.Walk v v} (h) : c.rotate u h = nil ↔ c = nil := by simp

end WalkDecomp

/-- Vertex membership in a walk is witnessed by a position in its support. -/
theorem mem_support_iff_exists_getVert {u v w : V} {p : G.Walk v w} :
    u ∈ p.support ↔ ∃ i : Fin (p.length + 1), p.getVert i = u := by
  constructor
  · intro h
    obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp h
    exact ⟨_, (p.support_getElem_eq_getVert hi).symm.trans he⟩
  · rintro ⟨i, rfl⟩
    exact p.getVert_mem_support i

end SimpleGraph.Walk
