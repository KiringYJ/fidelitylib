/-
Copyright (c) 2021 Vladimir Goryachev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies, Vladimir Goryachev, Kyle Miller, Kim Morrison, Eric Rodriguez
-/
module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Count
public import Mathlib.Data.Nat.SuccPred
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Set.Monotone
public import Mathlib.Order.OrderIsoNat
public import Mathlib.Order.WellFounded

/-!
# The `n`th Number Satisfying a Predicate

This file defines checked and optional enumeration of the natural numbers satisfying a predicate
`p : ℕ → Prop`, together with its order, image, and `Nat.count` properties.

## Main definitions

* `Nat.nth p n h`: The `n`-th natural number `k` (zero-indexed) such that `p k`, requiring a proof
  `h : (n : ℕ∞) < (Set.ofPred p).encard` that the index is valid.
* `Nat.nth? p n`: Optional lookup returning `some (Nat.nth p n h)` when
  `(n : ℕ∞) < (Set.ofPred p).encard` and `none` when `(Set.ofPred p).encard ≤ (n : ℕ∞)`.

## Main results

* `Nat.nth?_eq_some` and `Nat.nth?_eq_none_iff`: Agreement of `Nat.nth?` with `Nat.nth` on valid
  indices and exact characterization of `none`.
* `Nat.nth?_eq_some_iff`: Exact characterization of `Nat.nth? p n = some k` via `p k` and
  `Nat.count p k = n`.
* `Nat.nth_eq_orderEmbOfFin`: Agreement with `Finset.orderEmbOfFin` for finite `Set.ofPred p`.
* `Nat.nth_eq_orderIsoOfNat`: Agreement with `Nat.Subtype.orderIsoOfNat` for infinite
  `Set.ofPred p`.
* `Nat.count_le_iff_le_nth` and `Nat.gc_count_nth`: Pointwise count comparison on valid indices
  and the full Galois connection between `Nat.count p` and `Nat.nth p` when `Set.ofPred p` is
  infinite.
-/

@[expose] public section

open Finset

namespace Nat

variable {p : ℕ → Prop}

/-!
### Validity bounds for `Nat.nth`
-/

theorem lt_encard_of_infinite (hp : (Set.ofPred p).Infinite) {n : ℕ} :
    (n : ℕ∞) < (Set.ofPred p).encard :=
  hp.encard_eq ▸ ENat.natCast_lt_top n

theorem lt_encard_iff_lt_card (hf : (Set.ofPred p).Finite) {n : ℕ} :
    (n : ℕ∞) < (Set.ofPred p).encard ↔ n < #hf.toFinset := by
  rw [hf.encard_eq_coe_toFinset_card, Nat.cast_lt]

theorem lt_card_of_lt_encard (hf : (Set.ofPred p).Finite) {n : ℕ}
    (h : (n : ℕ∞) < (Set.ofPred p).encard) : n < #hf.toFinset :=
  (lt_encard_iff_lt_card hf).mp h

theorem lt_encard_of_lt_card (hf : (Set.ofPred p).Finite) {n : ℕ} (h : n < #hf.toFinset) :
    (n : ℕ∞) < (Set.ofPred p).encard :=
  (lt_encard_iff_lt_card hf).mpr h

theorem lt_encard_iff_forall_finite {n : ℕ} :
    (n : ℕ∞) < (Set.ofPred p).encard ↔ ∀ hf : (Set.ofPred p).Finite, n < #hf.toFinset := by
  rcases (Set.ofPred p).finite_or_infinite with hf | hi
  · exact (lt_encard_iff_lt_card hf).trans ⟨fun h _ => h, fun h => h hf⟩
  · exact iff_of_true (lt_encard_of_infinite hi) fun hf => absurd hf hi

theorem encard_le_iff_exists_finite_card_le {n : ℕ} :
    (Set.ofPred p).encard ≤ (n : ℕ∞) ↔ ∃ hf : (Set.ofPred p).Finite, #hf.toFinset ≤ n := by
  rw [← not_lt, lt_encard_iff_forall_finite]
  push Not
  rfl

theorem lt_encard_of_le {m n : ℕ} (hmn : m ≤ n) (hn : (n : ℕ∞) < (Set.ofPred p).encard) :
    (m : ℕ∞) < (Set.ofPred p).encard :=
  (Nat.cast_le.mpr hmn).trans_lt hn

theorem lt_encard_of_lt {m n : ℕ} (hmn : m < n) (hn : (n : ℕ∞) < (Set.ofPred p).encard) :
    (m : ℕ∞) < (Set.ofPred p).encard :=
  lt_encard_of_le hmn.le hn

theorem zero_lt_encard_of_exists (h : ∃ n, p n) : ((0 : ℕ) : ℕ∞) < (Set.ofPred p).encard :=
  Set.encard_pos.mpr h

open Lean Elab Tactic in
/-- The default discharger for the index validity hypothesis `(n : ℕ∞) < (Set.ofPred p).encard`
of `Nat.nth`.

It closes the goal with a local hypothesis or from a local hypothesis that `Set.ofPred p` is
infinite. Other evidence is passed explicitly. It never chooses `p` or `n`: if either is not
determined when the tactic runs, it fails instead of assigning it from a hypothesis. -/
elab (name := natNthTac) "nat_nth_tac" : tactic => do
  if (← instantiateMVars (← getMainTarget)).hasExprMVar then
    throwError "the predicate or index of `Nat.nth` is not determined; pass the index validity \
      proof explicitly"
  evalTactic (← `(tactic|
    first
      | assumption
      | exact Nat.lt_encard_of_infinite (by assumption)
      | fail "`Nat.nth p n` needs a proof that `(n : ℕ∞) < (Set.ofPred p).encard`"))

/-!
### Checked and optional enumeration
-/

/-- Find the `n`-th natural number satisfying `p` (indexed from `0`, so `nth p 0 h` is the first
natural number satisfying `p`), given a proof `h : (n : ℕ∞) < (Set.ofPred p).encard` that the index
is in range.

For an optional lookup without a prior validity proof, see `Nat.nth?`. See also
`Nat.Subtype.orderIsoOfNat` for the order isomorphism with `ℕ` when `p` holds infinitely often.
The proof `h` can sometimes be omitted; see `nat_nth_tac`. -/
noncomputable def nth (p : ℕ → Prop) (n : ℕ)
    (h : (n : ℕ∞) < (Set.ofPred p).encard := by nat_nth_tac) : ℕ := by
  classical exact
    if hf : (Set.ofPred p).Finite then
      hf.toFinset.orderEmbOfFin rfl ⟨n, lt_card_of_lt_encard hf h⟩
    else
      @Nat.Subtype.orderIsoOfNat (Set.ofPred p) (Set.Infinite.to_subtype hf) n

/-- Find the `n`-th natural number satisfying `p` (indexed from `0`), returning
`some (Nat.nth p n h)` when `(n : ℕ∞) < (Set.ofPred p).encard` and `none` when the index is out of
range. -/
noncomputable def nth? (p : ℕ → Prop) (n : ℕ) : Option ℕ := by
  classical exact
    if h : (n : ℕ∞) < (Set.ofPred p).encard then some (nth p n h) else none

theorem nth?_eq_some {n : ℕ} (h : (n : ℕ∞) < (Set.ofPred p).encard) :
    nth? p n = some (nth p n h) :=
  dite_eq_left h

theorem nth?_eq_some_of_infinite (hp : (Set.ofPred p).Infinite) (n : ℕ) :
    nth? p n = some (nth p n (lt_encard_of_infinite hp)) :=
  nth?_eq_some (lt_encard_of_infinite hp)

theorem nth?_eq_none {n : ℕ} (h : (Set.ofPred p).encard ≤ (n : ℕ∞)) : nth? p n = none :=
  dite_eq_right (not_lt.mpr h)

theorem nth?_eq_none_iff {n : ℕ} : nth? p n = none ↔ (Set.ofPred p).encard ≤ (n : ℕ∞) := by
  classical
  simp [nth?]

theorem nth?_isSome_iff {n : ℕ} : (nth? p n).isSome ↔ (n : ℕ∞) < (Set.ofPred p).encard := by
  classical
  simp [nth?]

theorem nth?_eq_some_iff_nth {n k : ℕ} :
    nth? p n = some k ↔ ∃ h : (n : ℕ∞) < (Set.ofPred p).encard, nth p n h = k := by
  classical
  simp [nth?]

theorem nth?_of_card_le (hf : (Set.ofPred p).Finite) {n : ℕ} (hn : #hf.toFinset ≤ n) :
    nth? p n = none :=
  nth?_eq_none (encard_le_iff_exists_finite_card_le.mpr ⟨hf, hn⟩)

/-!
### Lemmas about `Nat.nth` on a finite set
-/

theorem nth_eq_orderEmbOfFin (hf : (Set.ofPred p).Finite) {n : ℕ} (hn : n < #hf.toFinset)
    {h : (n : ℕ∞) < (Set.ofPred p).encard} :
    nth p n h = hf.toFinset.orderEmbOfFin rfl ⟨n, hn⟩ :=
  dite_eq_left hf

theorem nth_strictMono_fin (hf : (Set.ofPred p).Finite) :
    StrictMono fun n : Fin #hf.toFinset => nth p n.1 (lt_encard_of_lt_card hf n.2) := by
  intro m n h
  dsimp only
  rw [nth_eq_orderEmbOfFin hf m.2, nth_eq_orderEmbOfFin hf n.2]
  exact (hf.toFinset.orderEmbOfFin rfl).strictMono h

theorem nth_lt_nth_of_lt_card (hf : (Set.ofPred p).Finite) {m n : ℕ} (h : m < n)
    (hn : n < #hf.toFinset) {hm : (m : ℕ∞) < (Set.ofPred p).encard}
    {hn' : (n : ℕ∞) < (Set.ofPred p).encard} :
    nth p m hm < nth p n hn' := by
  simpa only [nth_eq_orderEmbOfFin hf (h.trans hn), nth_eq_orderEmbOfFin hf hn] using
    (hf.toFinset.orderEmbOfFin rfl).strictMono (show (⟨m, h.trans hn⟩ : Fin _) < ⟨n, hn⟩ from h)

theorem nth_le_nth_of_lt_card (hf : (Set.ofPred p).Finite) {m n : ℕ} (h : m ≤ n)
    (hn : n < #hf.toFinset) {hm : (m : ℕ∞) < (Set.ofPred p).encard}
    {hn' : (n : ℕ∞) < (Set.ofPred p).encard} :
    nth p m hm ≤ nth p n hn' :=
  h.eq_or_lt.elim (fun h => by subst h; rfl) fun h => (nth_lt_nth_of_lt_card hf h hn).le

theorem range_nth_of_finite (hf : (Set.ofPred p).Finite) :
    Set.range (fun n : Fin #hf.toFinset => nth p n.1 (lt_encard_of_lt_card hf n.2)) =
      Set.ofPred p := by
  calc
    Set.range (fun n : Fin #hf.toFinset => nth p n.1 (lt_encard_of_lt_card hf n.2)) =
        Set.range (hf.toFinset.orderEmbOfFin rfl) := by
      congr 1
      ext ⟨n, hn⟩
      exact nth_eq_orderEmbOfFin hf hn
    _ = Set.ofPred p := by rw [range_orderEmbOfFin, Set.Finite.coe_toFinset]

theorem nth_mem_of_lt_card (hf : (Set.ofPred p).Finite) {n : ℕ} (hlt : n < #hf.toFinset)
    {h : (n : ℕ∞) < (Set.ofPred p).encard} : p (nth p n h) :=
  (range_nth_of_finite hf).subset ⟨⟨n, hlt⟩, rfl⟩

theorem exists_lt_card_finite_nth_eq (hf : (Set.ofPred p).Finite) {x : ℕ} (h : p x) :
    ∃ (n : ℕ) (hn : n < #hf.toFinset), nth p n (lt_encard_of_lt_card hf hn) = x := by
  rw [← @Set.mem_ofPred_eq _ _ p, ← range_nth_of_finite hf] at h
  rcases h with ⟨⟨n, hn⟩, hx⟩
  exact ⟨n, hn, hx⟩

/-!
### Lemmas about `Nat.nth` on an infinite set
-/

/-- When `Set.ofPred p` is infinite, `nth` agrees with `Nat.Subtype.orderIsoOfNat`. -/
theorem nth_apply_eq_orderIsoOfNat (hf : (Set.ofPred p).Infinite) (n : ℕ)
    {h : (n : ℕ∞) < (Set.ofPred p).encard} :
    nth p n h = @Nat.Subtype.orderIsoOfNat (Set.ofPred p) hf.to_subtype n :=
  dite_eq_right hf

/-- When `Set.ofPred p` is infinite, `nth` agrees with `Nat.Subtype.orderIsoOfNat`. -/
theorem nth_eq_orderIsoOfNat (hf : (Set.ofPred p).Infinite) :
    (fun n => nth p n (lt_encard_of_infinite hf)) =
      (↑) ∘ @Nat.Subtype.orderIsoOfNat (Set.ofPred p) hf.to_subtype :=
  funext fun n => nth_apply_eq_orderIsoOfNat hf n

theorem nth_strictMono (hf : (Set.ofPred p).Infinite) :
    StrictMono fun n => nth p n (lt_encard_of_infinite hf) := by
  rw [nth_eq_orderIsoOfNat hf]
  exact (Subtype.strictMono_coe _).comp (OrderIso.strictMono _)

theorem nth_injective (hf : (Set.ofPred p).Infinite) :
    Function.Injective fun n => nth p n (lt_encard_of_infinite hf) :=
  (nth_strictMono hf).injective

theorem nth_monotone (hf : (Set.ofPred p).Infinite) :
    Monotone fun n => nth p n (lt_encard_of_infinite hf) :=
  (nth_strictMono hf).monotone

theorem nth_lt_nth (hf : (Set.ofPred p).Infinite) {k n : ℕ} :
    nth p k (lt_encard_of_infinite hf) < nth p n (lt_encard_of_infinite hf) ↔ k < n :=
  (nth_strictMono hf).lt_iff_lt

theorem nth_le_nth (hf : (Set.ofPred p).Infinite) {k n : ℕ} :
    nth p k (lt_encard_of_infinite hf) ≤ nth p n (lt_encard_of_infinite hf) ↔ k ≤ n :=
  (nth_strictMono hf).le_iff_le

theorem range_nth_of_infinite (hf : (Set.ofPred p).Infinite) :
    Set.range (fun n => nth p n (lt_encard_of_infinite hf)) = Set.ofPred p := by
  rw [nth_eq_orderIsoOfNat hf]
  have := hf.to_subtype
  classical exact Nat.Subtype.coe_comp_ofNat_range

theorem nth_mem_of_infinite (hf : (Set.ofPred p).Infinite) (n : ℕ) :
    p (nth p n (lt_encard_of_infinite hf)) :=
  Set.range_subset_iff.1 (range_nth_of_infinite hf).le n

/-!
### Lemmas that work for finite and infinite sets
-/

theorem nth_mem {n : ℕ} (h : (n : ℕ∞) < (Set.ofPred p).encard) : p (nth p n h) :=
  (Set.ofPred p).finite_or_infinite.elim
    (fun hf => nth_mem_of_lt_card hf (lt_card_of_lt_encard hf h))
    (fun hi => nth_mem_of_infinite hi n)

theorem exists_nth_eq {x : ℕ} (h : p x) :
    ∃ (n : ℕ) (hn : (n : ℕ∞) < (Set.ofPred p).encard), nth p n hn = x := by
  refine (Set.ofPred p).finite_or_infinite.elim (fun hf => ?_) fun hf => ?_
  · rcases exists_lt_card_finite_nth_eq hf h with ⟨n, hn, hx⟩
    exact ⟨n, lt_encard_of_lt_card hf hn, hx⟩
  · rw [← @Set.mem_ofPred_eq _ _ p, ← range_nth_of_infinite hf] at h
    rcases h with ⟨n, hx⟩
    exact ⟨n, lt_encard_of_infinite hf, hx⟩

theorem range_nth :
    Set.range (fun n : {n : ℕ // (n : ℕ∞) < (Set.ofPred p).encard} => nth p n.1 n.2) =
      Set.ofPred p := by
  ext x
  constructor
  · rintro ⟨⟨n, hn⟩, rfl⟩
    exact nth_mem hn
  · intro hx
    rcases exists_nth_eq hx with ⟨n, hn, rfl⟩
    exact ⟨⟨n, hn⟩, rfl⟩

theorem exists_nth?_eq_some {x : ℕ} (h : p x) : ∃ n, nth? p n = some x := by
  rcases exists_nth_eq h with ⟨n, hn, rfl⟩
  exact ⟨n, nth?_eq_some hn⟩

theorem range_nth?_of_finite (hf : (Set.ofPred p).Finite) :
    Set.range (nth? p) = insert none (some '' Set.ofPred p) := by
  ext o
  cases o with
  | none =>
    simp only [Set.mem_range, Set.mem_insert_iff, true_or, iff_true]
    exact ⟨#hf.toFinset, nth?_of_card_le hf le_rfl⟩
  | some k =>
    simp only [Set.mem_range, Set.mem_insert_iff, reduceCtorEq, Set.mem_image, Option.some.injEq,
      exists_eq_right, false_or, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn⟩
      rcases nth?_eq_some_iff_nth.mp hn with ⟨h, rfl⟩
      exact nth_mem h
    · exact exists_nth?_eq_some

theorem range_nth?_of_infinite (hf : (Set.ofPred p).Infinite) :
    Set.range (nth? p) = some '' Set.ofPred p := by
  ext o
  cases o with
  | none =>
    simp [nth?_eq_none_iff, hf.encard_eq]
  | some k =>
    simp only [Set.mem_range, Set.mem_image, Option.some.injEq, exists_eq_right, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn⟩
      rcases nth?_eq_some_iff_nth.mp hn with ⟨h, rfl⟩
      exact nth_mem h
    · exact exists_nth?_eq_some

theorem preimage_some_range_nth? : Option.some ⁻¹' Set.range (nth? p) = Set.ofPred p := by
  ext k
  simp only [Set.mem_preimage, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨n, hn⟩
    rcases nth?_eq_some_iff_nth.mp hn with ⟨h, rfl⟩
    exact nth_mem h
  · exact exists_nth?_eq_some

theorem nth_lt_nth_of_lt {m n : ℕ} (hlt : m < n) (hn : (n : ℕ∞) < (Set.ofPred p).encard)
    {hm : (m : ℕ∞) < (Set.ofPred p).encard} :
    nth p m hm < nth p n hn :=
  (Set.ofPred p).finite_or_infinite.elim
    (fun hf => nth_lt_nth_of_lt_card hf hlt (lt_card_of_lt_encard hf hn))
    (fun hf => (nth_lt_nth hf).2 hlt)

theorem nth_le_nth_of_le {m n : ℕ} (hle : m ≤ n) (hn : (n : ℕ∞) < (Set.ofPred p).encard)
    {hm : (m : ℕ∞) < (Set.ofPred p).encard} :
    nth p m hm ≤ nth p n hn :=
  (Set.ofPred p).finite_or_infinite.elim
    (fun hf => nth_le_nth_of_lt_card hf hle (lt_card_of_lt_encard hf hn))
    (fun hf => (nth_le_nth hf).2 hle)

theorem nth_strictMono_subtype :
    StrictMono fun n : {n : ℕ // (n : ℕ∞) < (Set.ofPred p).encard} => nth p n.1 n.2 :=
  fun _ _ h => nth_lt_nth_of_lt h _

theorem nth_lt_nth_iff {m n : ℕ} (hm : (m : ℕ∞) < (Set.ofPred p).encard)
    (hn : (n : ℕ∞) < (Set.ofPred p).encard) :
    nth p m hm < nth p n hn ↔ m < n :=
  nth_strictMono_subtype.lt_iff_lt (a := ⟨m, hm⟩) (b := ⟨n, hn⟩)

theorem nth_le_nth_iff {m n : ℕ} (hm : (m : ℕ∞) < (Set.ofPred p).encard)
    (hn : (n : ℕ∞) < (Set.ofPred p).encard) :
    nth p m hm ≤ nth p n hn ↔ m ≤ n :=
  nth_strictMono_subtype.le_iff_le (a := ⟨m, hm⟩) (b := ⟨n, hn⟩)

theorem nth_inj {m n : ℕ} {hm : (m : ℕ∞) < (Set.ofPred p).encard}
    {hn : (n : ℕ∞) < (Set.ofPred p).encard} :
    nth p m hm = nth p n hn ↔ m = n := by
  simpa only [Subtype.mk.injEq] using
    nth_strictMono_subtype.injective.eq_iff (a := ⟨m, hm⟩) (b := ⟨n, hn⟩)

theorem le_nth {n : ℕ} (h : (n : ℕ∞) < (Set.ofPred p).encard) : n ≤ nth p n h := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hk : (k : ℕ∞) < (Set.ofPred p).encard := lt_encard_of_lt k.lt_succ_self h
    exact Nat.succ_le_of_lt ((ih hk).trans_lt (nth_lt_nth_of_lt k.lt_succ_self h))

theorem isLeast_nth {n : ℕ} (h : (n : ℕ∞) < (Set.ofPred p).encard) :
    IsLeast {i | p i ∧ ∀ k (hk : k < n), nth p k (lt_encard_of_lt hk h) < i} (nth p n h) :=
  ⟨⟨nth_mem h, fun _k hk => nth_lt_nth_of_lt hk h⟩, fun _x hx =>
    let ⟨k, hk, hkx⟩ := exists_nth_eq hx.1
    (lt_or_ge k n).elim (fun hlt => absurd hkx (hx.2 _ hlt).ne) fun hle =>
      hkx ▸ nth_le_nth_of_le hle hk⟩

theorem nth_eq_sInf {n : ℕ} (h : (n : ℕ∞) < (Set.ofPred p).encard) :
    nth p n h = sInf {x | p x ∧ ∀ k (hk : k < n), nth p k (lt_encard_of_lt hk h) < x} :=
  (isLeast_nth h).csInf_eq.symm

theorem isLeast_nth_zero (h : ((0 : ℕ) : ℕ∞) < (Set.ofPred p).encard) :
    IsLeast (Set.ofPred p) (nth p 0 h) := by
  simpa using isLeast_nth h

theorem nth_zero (h : ((0 : ℕ) : ℕ∞) < (Set.ofPred p).encard) :
    nth p 0 h = sInf (Set.ofPred p) :=
  (isLeast_nth_zero h).csInf_eq.symm

@[simp]
theorem nth_zero_of_zero (h : p 0) {h0 : ((0 : ℕ) : ℕ∞) < (Set.ofPred p).encard} :
    nth p 0 h0 = 0 := by
  simp [nth_zero h0, h]

theorem nth?_zero_of_zero (h : p 0) : nth? p 0 = some 0 := by
  rw [nth?_eq_some (zero_lt_encard_of_exists ⟨0, h⟩), nth_zero_of_zero h]

theorem nth_zero_of_exists [DecidablePred p] (h : ∃ n, p n)
    {h0 : ((0 : ℕ) : ℕ∞) < (Set.ofPred p).encard} : nth p 0 h0 = Nat.find h := by
  rw [nth_zero h0]
  convert! Nat.sInf_def h

theorem nth_eq_zero {n : ℕ} (h : (n : ℕ∞) < (Set.ofPred p).encard) :
    nth p n h = 0 ↔ p 0 ∧ n = 0 := by
  refine ⟨fun h0 => ⟨h0 ▸ nth_mem h, nonpos_iff_eq_zero.1 <| h0 ▸ le_nth h⟩, ?_⟩
  rintro ⟨hp0, rfl⟩
  exact nth_zero_of_zero hp0

theorem nth?_eq_some_zero {n : ℕ} : nth? p n = some 0 ↔ p 0 ∧ n = 0 := by
  rw [nth?_eq_some_iff_nth]
  refine ⟨fun ⟨h, h0⟩ => (nth_eq_zero h).mp h0, ?_⟩
  rintro ⟨hp0, rfl⟩
  exact ⟨zero_lt_encard_of_exists ⟨0, hp0⟩, nth_zero_of_zero hp0⟩

theorem le_nth_of_lt_nth_succ {k a : ℕ} (hk : ((k + 1 : ℕ) : ℕ∞) < (Set.ofPred p).encard)
    (h : a < nth p (k + 1) hk) (ha : p a) :
    a ≤ nth p k (lt_encard_of_lt k.lt_succ_self hk) := by
  rcases exists_nth_eq ha with ⟨n, hn, rfl⟩
  rwa [nth_lt_nth_iff hn hk, Nat.lt_succ_iff,
    ← nth_le_nth_iff hn (lt_encard_of_lt k.lt_succ_self hk)] at h

/-- `Nat.nth p` is the least strictly monotone function on its valid domain whose image is
contained in `Set.ofPred p`. -/
lemma nth_le_of_strictMonoOn_of_mapsTo {p : ℕ → Prop} (f : ℕ → ℕ)
    (hmaps : Set.MapsTo f {n : ℕ | (n : ℕ∞) < (Set.ofPred p).encard} (Set.ofPred p))
    (hmono : StrictMonoOn f {n : ℕ | (n : ℕ∞) < (Set.ofPred p).encard}) {n : ℕ}
    (hn : (n : ℕ∞) < (Set.ofPred p).encard) :
    nth p n hn ≤ f n := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  rw [nth_eq_sInf hn]
  refine csInf_le (by simp) ⟨hmaps hn, fun k hk => ?_⟩
  have hkn : (k : ℕ∞) < (Set.ofPred p).encard := lt_encard_of_lt hk hn
  exact (ih k hk hkn).trans_lt (hmono hkn hn hk)

/-- `Nat.nth p` is the greatest monotone function on its valid domain whose image contains
`Set.ofPred p`. -/
lemma le_nth_of_monotoneOn_of_surjOn {p : ℕ → Prop} (f : ℕ → ℕ)
    (hsurj : Set.SurjOn f {n : ℕ | (n : ℕ∞) < (Set.ofPred p).encard} (Set.ofPred p))
    (hmono : MonotoneOn f {n : ℕ | (n : ℕ∞) < (Set.ofPred p).encard}) {n : ℕ}
    (hn : (n : ℕ∞) < (Set.ofPred p).encard) :
    f n ≤ nth p n hn := by
  induction n with
  | zero =>
    rw [nth_zero hn]
    refine le_csInf ⟨_, nth_mem hn⟩ fun b hb => ?_
    rcases hsurj hb with ⟨k, hk, rfl⟩
    exact hmono hn hk (Nat.zero_le _)
  | succ n ih =>
    rw [nth_eq_sInf hn]
    refine le_csInf ?_ ?_
    · exact ⟨nth p (n + 1) hn, nth_mem hn, fun k hk => nth_lt_nth_of_lt hk hn⟩
    rintro b ⟨hb, h⟩
    rcases hsurj hb with ⟨m, hm, rfl⟩
    apply hmono hn hm
    rw [Nat.succ_le_iff]
    have hn' : (n : ℕ∞) < (Set.ofPred p).encard := lt_encard_of_lt n.lt_succ_self hn
    exact hmono.reflect_lt hn' hm ((ih hn').trans_lt (h n n.lt_succ_self))

/-- `Nat.nth p` is the unique strictly monotone function on its valid domain whose image is
`Set.ofPred p`. -/
lemma eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn {p : ℕ → Prop} (f : ℕ → ℕ)
    (hsurj : Set.SurjOn f {n : ℕ | (n : ℕ∞) < (Set.ofPred p).encard} (Set.ofPred p))
    (hmaps : Set.MapsTo f {n : ℕ | (n : ℕ∞) < (Set.ofPred p).encard} (Set.ofPred p))
    (hmono : StrictMonoOn f {n : ℕ | (n : ℕ∞) < (Set.ofPred p).encard}) {n : ℕ}
    (hn : (n : ℕ∞) < (Set.ofPred p).encard) :
    f n = nth p n hn :=
  le_antisymm
    (le_nth_of_monotoneOn_of_surjOn f hsurj hmono.monotoneOn hn)
    (nth_le_of_strictMonoOn_of_mapsTo f hmaps hmono hn)

lemma encard_comp_of_strictMono {f : ℕ → ℕ} (hf : StrictMono f)
    (h0 : ∀ k, p k → k ∈ Set.range f) :
    (Set.ofPred (fun i => p (f i))).encard = (Set.ofPred p).encard := by
  have hs : f '' Set.ofPred (fun i => p (f i)) = Set.ofPred p := by
    ext i
    refine ⟨fun ⟨_, hi, h⟩ => h ▸ hi, fun he => ?_⟩
    rcases h0 _ he with ⟨t, rfl⟩
    exact ⟨t, he, rfl⟩
  rw [← hs, hf.injective.encard_image]

lemma nth_comp_of_strictMono {n : ℕ} {f : ℕ → ℕ} (hf : StrictMono f)
    (h0 : ∀ k, p k → k ∈ Set.range f) (h : (n : ℕ∞) < (Set.ofPred p).encard)
    {h' : (n : ℕ∞) < (Set.ofPred (fun i => p (f i))).encard} :
    f (nth (fun i => p (f i)) n h') = nth p n h := by
  have hs {p' : ℕ → Prop} (h0p' : ∀ k, p' k → k ∈ Set.range f) :
      f '' {i | p' (f i)} = Set.ofPred p' := by
    ext i
    refine ⟨fun ⟨_, hi, h⟩ => h ▸ hi, fun he => ?_⟩
    rcases h0p' _ he with ⟨t, rfl⟩
    exact ⟨t, he, rfl⟩
  induction n using Nat.case_strong_induction_on with
  | hz =>
    rw [nth_zero h, nth_zero h']
    have hm := nth_mem h
    rw [← hs h0, ← hf.monotone.map_csInf]
    rcases h0 _ hm with ⟨t, ht⟩
    exact ⟨t, Set.mem_ofPred_eq ▸ ht ▸ hm⟩
  | hi n ih =>
    rw [nth_eq_sInf h, nth_eq_sInf h']
    have h0' :
        ∀ k', (p k' ∧ ∀ k (hk : k < n + 1), nth p k (lt_encard_of_lt hk h) < k') →
          k' ∈ Set.range f :=
      fun _ hk' => h0 _ hk'.1
    rw [← hs h0', ← hf.monotone.map_csInf]
    · congr 2
      ext t
      refine and_congr_right fun _ => forall₂_congr fun k hk => ?_
      have hk1 : (k : ℕ∞) < (Set.ofPred p).encard := lt_encard_of_lt hk h
      have hk2 : (k : ℕ∞) < (Set.ofPred (fun i => p (f i))).encard := lt_encard_of_lt hk h'
      rw [← ih k (Nat.lt_add_one_iff.mp hk) hk1 (h' := hk2), hf.lt_iff_lt]
    · rcases h0 _ (nth_mem h) with ⟨t, ht⟩
      exact ⟨t, ht ▸ nth_mem h, fun _ hk => ht ▸ nth_lt_nth_of_lt hk h⟩

lemma encard_add {m : ℕ} (h0 : ∀ k < m, ¬p k) :
    (Set.ofPred (fun i => p (i + m))).encard = (Set.ofPred p).encard := by
  refine encard_comp_of_strictMono (strictMono_id.add_const m) fun k hk => ?_
  obtain ⟨d, hd⟩ := le_iff_exists_add'.mp (not_lt.mp fun hkm => h0 k hkm hk)
  exact ⟨d, hd.symm⟩

lemma nth_add {m n : ℕ} (h0 : ∀ k < m, ¬p k) (h : (n : ℕ∞) < (Set.ofPred p).encard)
    {h' : (n : ℕ∞) < (Set.ofPred (fun i => p (i + m))).encard} :
    nth (fun i => p (i + m)) n h' + m = nth p n h := by
  refine nth_comp_of_strictMono (strictMono_id.add_const m) (fun k hk => ?_) h
  obtain ⟨d, hd⟩ := le_iff_exists_add'.mp (not_lt.mp fun hkm => h0 k hkm hk)
  exact ⟨d, hd.symm⟩

lemma nth_add_eq_sub {m n : ℕ} (h0 : ∀ k < m, ¬p k) (h : (n : ℕ∞) < (Set.ofPred p).encard)
    {h' : (n : ℕ∞) < (Set.ofPred (fun i => p (i + m))).encard} :
    nth (fun i => p (i + m)) n h' = nth p n h ∸ m := by
  rw [← nth_add h0 h (h' := h'), Nat.add_monus_cancel_right]

lemma nth_add_one {n : ℕ} (h0 : ¬p 0) (h : (n : ℕ∞) < (Set.ofPred p).encard)
    {h' : (n : ℕ∞) < (Set.ofPred (fun i => p (i + 1))).encard} :
    nth (fun i => p (i + 1)) n h' + 1 = nth p n h :=
  nth_add (fun _ hk => lt_one_iff.1 hk ▸ h0) h

lemma nth_add_one_eq_sub {n : ℕ} (h0 : ¬p 0) (h : (n : ℕ∞) < (Set.ofPred p).encard)
    {h' : (n : ℕ∞) < (Set.ofPred (fun i => p (i + 1))).encard} :
    nth (fun i => p (i + 1)) n h' = nth p n h ∸ 1 :=
  nth_add_eq_sub (fun _ hk => lt_one_iff.1 hk ▸ h0) h

/-!
### Connection with `Nat.count`
-/

section Count

variable [DecidablePred p]

theorem count_le_encard (n : ℕ) : (count p n : ℕ∞) ≤ (Set.ofPred p).encard := by
  rcases (Set.ofPred p).finite_or_infinite with hf | hi
  · rw [hf.encard_eq_coe_toFinset_card, Nat.cast_le]
    exact count_le_card hf n
  · rw [hi.encard_eq]
    exact le_top

theorem count_lt_encard {n : ℕ} (hn : p n) : (count p n : ℕ∞) < (Set.ofPred p).encard :=
  lt_encard_iff_forall_finite.mpr fun hf => count_lt_card hf hn

theorem lt_encard_of_lt_count {n k : ℕ} (h : k < count p n) :
    (k : ℕ∞) < (Set.ofPred p).encard :=
  (Nat.cast_lt.mpr h).trans_le (count_le_encard n)

theorem count_lt_encard_of_exists_ge {n : ℕ} (h : ∃ k, p k ∧ n ≤ k) :
    (count p n : ℕ∞) < (Set.ofPred p).encard :=
  let ⟨_, hk, hnk⟩ := h
  (Nat.cast_le.mpr (count_monotone p hnk)).trans_lt (count_lt_encard hk)

@[simp]
theorem count_nth_zero {h : ((0 : ℕ) : ℕ∞) < (Set.ofPred p).encard} :
    count p (nth p 0 h) = 0 := by
  rw [count_eq_card_filter_range, Finset.card_eq_zero, filter_eq_empty_iff, nth_zero h]
  exact fun n h₁ h₂ => (mem_range.1 h₁).not_ge (Nat.sInf_le h₂)

theorem filter_range_nth_eq_insert {k : ℕ} (hlt : ((k + 1 : ℕ) : ℕ∞) < (Set.ofPred p).encard) :
    {n ∈ range (nth p (k + 1) hlt) | p n} =
      insert (nth p k (lt_encard_of_lt k.lt_succ_self hlt))
        {n ∈ range (nth p k (lt_encard_of_lt k.lt_succ_self hlt)) | p n} := by
  ext a
  simp only [mem_insert, mem_filter, mem_range]
  have hk : (k : ℕ∞) < (Set.ofPred p).encard := lt_encard_of_lt k.lt_succ_self hlt
  have hlt' : nth p k hk < nth p (k + 1) hlt := nth_lt_nth_of_lt k.lt_succ_self hlt
  constructor
  · rintro ⟨ha, hpa⟩
    exact (le_nth_of_lt_nth_succ hlt ha hpa).eq_or_lt.imp_right fun h => ⟨h, hpa⟩
  · rintro (rfl | ⟨ha, hpa⟩)
    · exact ⟨hlt', nth_mem hk⟩
    · exact ⟨ha.trans hlt', hpa⟩

theorem count_nth {n : ℕ} (h : (n : ℕ∞) < (Set.ofPred p).encard) : count p (nth p n h) = n := by
  induction n with
  | zero => exact count_nth_zero
  | succ k ihk =>
    rw [count_eq_card_filter_range, filter_range_nth_eq_insert h, card_insert_of_notMem,
      ← count_eq_card_filter_range, ihk (lt_encard_of_lt k.lt_succ_self h)]
    simp

theorem count_nth_of_lt_card_finite (hp : (Set.ofPred p).Finite) {n : ℕ} (hlt : n < #hp.toFinset) :
    count p (nth p n (lt_encard_of_lt_card hp hlt)) = n :=
  count_nth (lt_encard_of_lt_card hp hlt)

theorem count_nth_of_infinite (hp : (Set.ofPred p).Infinite) (n : ℕ) :
    count p (nth p n (lt_encard_of_infinite hp)) = n :=
  count_nth (lt_encard_of_infinite hp)

theorem surjective_count_of_infinite_setOfPred (h : {n | p n}.Infinite) :
    Function.Surjective (Nat.count p) :=
  fun n => ⟨nth p n (lt_encard_of_infinite h), count_nth_of_infinite h n⟩

@[deprecated (since := "2026-07-09")]
alias surjective_count_of_infinite_setOf := surjective_count_of_infinite_setOfPred

theorem count_nth_succ {n : ℕ} (h : (n : ℕ∞) < (Set.ofPred p).encard) :
    count p (nth p n h + 1) = n + 1 := by
  rw [count_succ, count_nth h, ite_eq_left (nth_mem h)]

lemma count_nth_succ_of_infinite (hp : (Set.ofPred p).Infinite) (n : ℕ) :
    count p (nth p n (lt_encard_of_infinite hp) + 1) = n + 1 :=
  count_nth_succ (lt_encard_of_infinite hp)

@[simp]
theorem nth_count {n : ℕ} (hpn : p n) {h : (count p n : ℕ∞) < (Set.ofPred p).encard} :
    nth p (count p n) h = n :=
  count_injective (nth_mem h) hpn (count_nth h)

theorem nth?_eq_some_iff {n k : ℕ} : nth? p n = some k ↔ p k ∧ count p k = n := by
  rw [nth?_eq_some_iff_nth]
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨nth_mem h, count_nth h⟩
  · rintro ⟨hk, rfl⟩
    exact ⟨count_lt_encard hk, nth_count hk⟩

theorem nth?_count {n : ℕ} (hpn : p n) : nth? p (count p n) = some n :=
  nth?_eq_some_iff.mpr ⟨hpn, rfl⟩

theorem count_le_iff_le_nth {a n : ℕ} (h : (n : ℕ∞) < (Set.ofPred p).encard) :
    count p a ≤ n ↔ a ≤ nth p n h := by
  refine ⟨fun hle => not_lt.1 fun hlt => ?_, fun hle => count_nth h ▸ count_monotone p hle⟩
  have h1 : n + 1 ≤ count p a := count_nth_succ h ▸ count_monotone p hlt
  omega

theorem nth_lt_iff_lt_count {a n : ℕ} (h : (n : ℕ∞) < (Set.ofPred p).encard) :
    nth p n h < a ↔ n < count p a := by
  rw [← not_le, ← count_le_iff_le_nth h, not_le]

theorem nth_lt_of_lt_count {n k : ℕ} (h : k < count p n) :
    nth p k (lt_encard_of_lt_count h) < n :=
  (nth_lt_iff_lt_count (lt_encard_of_lt_count h)).mpr h

theorem count_le_of_le_nth {n k : ℕ} {hk : (k : ℕ∞) < (Set.ofPred p).encard}
    (h : n ≤ nth p k hk) : count p n ≤ k :=
  (count_le_iff_le_nth hk).mpr h

protected theorem count_eq_zero (h : ∃ n, p n) {n : ℕ}
    {h0 : ((0 : ℕ) : ℕ∞) < (Set.ofPred p).encard} : count p n = 0 ↔ n ≤ nth p 0 h0 := by
  rw [nth_zero_of_exists h, le_find_iff h, Nat.count_iff_forall_not]

theorem nth_count_eq_sInf {n : ℕ} (h : (count p n : ℕ∞) < (Set.ofPred p).encard) :
    nth p (count p n) h = sInf {i : ℕ | p i ∧ n ≤ i} := by
  refine (nth_eq_sInf h).trans (congr_arg sInf ?_)
  refine Set.ext fun a => and_congr_right fun hpa => ?_
  refine ⟨fun hlt => not_lt.1 fun ha => ?_, fun hn k hk =>
    lt_of_lt_of_le (nth_lt_of_lt_count hk) hn⟩
  have hn : nth p (count p a) (lt_encard_of_lt (count_strict_mono hpa ha) h) < a :=
    hlt _ (count_strict_mono hpa ha)
  rwa [nth_count hpa, lt_self_iff_false] at hn

theorem le_nth_count_of_exists {n : ℕ} (hpn : ∃ k, p k ∧ n ≤ k)
    {h : (count p n : ℕ∞) < (Set.ofPred p).encard} : n ≤ nth p (count p n) h :=
  (le_csInf hpn fun _ => And.right).trans (nth_count_eq_sInf h).ge

theorem le_nth_count (hp : (Set.ofPred p).Infinite) (n : ℕ) :
    n ≤ nth p (count p n) (lt_encard_of_infinite hp) :=
  let ⟨m, hpm, hn⟩ := hp.exists_gt n
  le_nth_count_of_exists ⟨m, hpm, hn.le⟩

/-- If a predicate `p : ℕ → Prop` is true for infinitely many numbers, then `Nat.count p` and
`Nat.nth p` form a Galois insertion. -/
noncomputable def giCountNth (hp : (Set.ofPred p).Infinite) :
    GaloisInsertion (count p) fun n => nth p n (lt_encard_of_infinite hp) :=
  GaloisInsertion.monotoneIntro (nth_monotone hp) (count_monotone p) (le_nth_count hp)
    (count_nth_of_infinite hp)

theorem gc_count_nth (hp : (Set.ofPred p).Infinite) :
    GaloisConnection (count p) fun n => nth p n (lt_encard_of_infinite hp) :=
  (giCountNth hp).gc

theorem lt_nth_iff_count_lt (hp : (Set.ofPred p).Infinite) {a b : ℕ} :
    a < count p b ↔ nth p a (lt_encard_of_infinite hp) < b :=
  (gc_count_nth hp).lt_iff_lt

omit [DecidablePred p] in
/-- `nth p (n + 1)` is the least value of `p` exceeding `nth p n`: for any `q` satisfying `p`, it is
`≤ q` exactly when `nth p n < q`. -/
theorem nth_add_one_le_iff {n q : ℕ} (h : ((n + 1 : ℕ) : ℕ∞) < (Set.ofPred p).encard)
    (hq : p q) : nth p (n + 1) h ≤ q ↔ nth p n (lt_encard_of_lt n.lt_succ_self h) < q := by
  classical
  have hq' : (count p q : ℕ∞) < (Set.ofPred p).encard := count_lt_encard hq
  rw [← nth_count hq (h := hq'), nth_le_nth_iff h hq',
    nth_lt_nth_iff (lt_encard_of_lt n.lt_succ_self h) hq', add_one_le_iff]

end Count

/-!
### Constant and bounded predicates
-/

theorem lt_encard_of_forall {n : ℕ} (hp : ∀ n' ≤ n, p n') :
    (n : ℕ∞) < (Set.ofPred p).encard := by
  classical
  have hc : count p n = n := count_of_forall fun k hk => hp k hk.le
  rw [← hc]
  exact count_lt_encard (hp n le_rfl)

theorem nth_of_forall {n : ℕ} (hp : ∀ n' ≤ n, p n')
    {h : (n : ℕ∞) < (Set.ofPred p).encard} : nth p n h = n := by
  classical
  have hc : count p n = n := count_of_forall fun k hk => hp k hk.le
  simpa only [hc] using nth_count (p := p) (hp n le_rfl) (h := hc.symm ▸ h)

theorem nth?_of_forall {n : ℕ} (hp : ∀ n' ≤ n, p n') : nth? p n = some n := by
  rw [nth?_eq_some (lt_encard_of_forall hp), nth_of_forall hp]

@[simp]
theorem nth_true (n : ℕ) {h : (n : ℕ∞) < (Set.ofPred fun _ => True).encard} :
    nth (fun _ => True) n h = n :=
  nth_of_forall fun _ _ => trivial

@[simp]
theorem nth?_true (n : ℕ) : nth? (fun _ => True) n = some n :=
  nth?_of_forall fun _ _ => trivial

theorem nth?_of_forall_not {n : ℕ} (hp : ∀ n' ≥ n, ¬p n') : nth? p n = none := by
  have hsub : Set.ofPred p ⊆ (Finset.range n : Set ℕ) := by
    intro n' hn'
    contrapose! hp
    exact ⟨n', by simpa using hp, Set.mem_ofPred.mp hn'⟩
  refine nth?_eq_none ((Set.encard_le_encard hsub).trans_eq ?_)
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

@[simp]
theorem nth?_false (n : ℕ) : nth? (fun _ => False) n = none :=
  nth?_of_forall_not fun _ _ => id

end Nat
