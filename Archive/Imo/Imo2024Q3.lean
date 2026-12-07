/-
Copyright (c) 2024 Joseph Myers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Myers
-/
module

public import Mathlib.Data.Nat.Monus.Lemmas
public import Mathlib.Algebra.Order.Sub.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.Nth
public import Mathlib.Tactic.ApplyFun

/-!
# IMO 2024 Q3

Let $a_1, a_2, a_3, \ldots$ be an infinite sequence of positive integers, and let $N$ be a
positive integer. Suppose that, for each $n > N$, $a_n$ is equal to the number of times
$a_{n-1}$ appears in the list $a_1, a_2, \ldots, a_{n-1}$.

Prove that at least one of the sequences $a_1, a_3, a_5, \ldots$ and $a_2, a_4, a_6, \ldots$
is eventually periodic.

We follow Solution 1 from the
[official solutions](https://www.imo2024.uk/s/IMO2024-solutions-updated.pdf). We show that
the positive integers up to some positive integer $k$ (referred to as small numbers) all appear
infinitely often in the given sequence while all larger positive integers appear only finitely
often and then that the sequence eventually alternates between small numbers and larger integers.
A further detailed analysis of the eventual behavior of the sequence ends up showing that the
sequence of small numbers is eventually periodic with period at most $k$ (in fact exactly $k$).
-/

@[expose] public section

open scoped Finset

namespace Imo2024Q3

/-- The condition of the problem. Following usual Lean conventions, this is expressed with
indices starting from 0, rather than from 1 as in the informal statement (but `N` remains as the
index of the last term for which `a n` is not defined in terms of previous terms). -/
def Condition (a : ℕ → ℕ) (N : ℕ) : Prop :=
  (∀ i, 0 < a i) ∧ ∀ n, N < n → a n = #{i ∈ Finset.range n | a i = a (n ∸ 1)}

/-- The property of a sequence being eventually periodic. -/
def EventuallyPeriodic (b : ℕ → ℕ) : Prop := ∃ p M, 0 < p ∧ ∀ m, M ≤ m → b (m + p) = b m

/-! ### Definitions and lemmas about the sequence that do not actually need the condition of
the problem -/

/-- A number greater than any of the initial terms `a 0` through `a N` (otherwise arbitrary). -/
def M (a : ℕ → ℕ) (N : ℕ) : ℕ := (Finset.range (N + 1)).sup a + 1

lemma M_pos (a : ℕ → ℕ) (N : ℕ) : 0 < M a N :=
  Nat.add_one_pos _

lemma one_le_M (a : ℕ → ℕ) (N : ℕ) : 1 ≤ M a N :=
  Nat.lt_iff_add_one_le.1 (M_pos a N)

lemma apply_lt_M_of_le_N (a : ℕ → ℕ) {N i : ℕ} (h : i ≤ N) : a i < M a N :=
  Nat.lt_add_one_iff.2 (Finset.le_sup (by grind))

lemma N_lt_of_M_le_apply {a : ℕ → ℕ} {N i : ℕ} (h : M a N ≤ a i) : N < i := by
  by_contra! hi
  exact Nat.not_succ_le_self _ (h.trans (Finset.le_sup (by grind)))

lemma ne_zero_of_M_le_apply {a : ℕ → ℕ} {N i : ℕ} (h : M a N ≤ a i) : i ≠ 0 :=
  Nat.ne_zero_of_lt (N_lt_of_M_le_apply h)

lemma apply_lt_of_M_le_apply {a : ℕ → ℕ} {N i j : ℕ} (hi : M a N ≤ a i) (hj : j ≤ N) :
    a j < a i :=
  (apply_lt_M_of_le_N a hj).trans_le hi

lemma apply_ne_of_M_le_apply {a : ℕ → ℕ} {N i j : ℕ} (hi : M a N ≤ a i) (hj : j ≤ N) :
    a j ≠ a i :=
  (apply_lt_of_M_le_apply hi hj).ne

lemma zero_lt_encard_apply_eq (a : ℕ → ℕ) (i : ℕ) :
    ((0 : ℕ) : ℕ∞) < (Set.ofPred (a · = a i)).encard :=
  Nat.zero_lt_encard_of_exists ⟨i, rfl⟩

lemma apply_nth_zero (a : ℕ → ℕ) (i : ℕ)
    (h : ((0 : ℕ) : ℕ∞) < (Set.ofPred (a · = a i)).encard := zero_lt_encard_apply_eq a i) :
    a (Nat.nth (a · = a i) 0 h) = a i :=
  Nat.nth_mem h

lemma map_add_one_range (p : ℕ → Prop) [DecidablePred p] (n : ℕ) (h0 : ¬ p 0) :
    {x ∈ Finset.range n | p (x + 1)}.map ⟨(· + 1), add_left_injective 1⟩ =
     {x ∈ Finset.range (n + 1) | p x } := by
  ext x
  simp only [Finset.mem_map]
  constructor
  · aesop
  · intro hx
    use x ∸ 1
    cases x <;> simp_all

namespace Condition

/-! ### The basic structure of the sequence, eventually alternating small and large numbers -/

variable {a : ℕ → ℕ} {N : ℕ} (hc : Condition a N)
include hc

protected lemma pos (n : ℕ) : 0 < a n := hc.1 n

@[simp] lemma apply_ne_zero (n : ℕ) : a n ≠ 0 :=
  (hc.pos _).ne'

lemma one_le_apply (n : ℕ) : 1 ≤ a n :=
  Nat.one_le_iff_ne_zero.2 (hc.apply_ne_zero n)

lemma apply_eq_card {n : ℕ} (h : N < n) : a n = #{i ∈ Finset.range n | a i = a (n ∸ 1)} :=
  hc.2 n h

lemma apply_add_one_eq_card {n : ℕ} (h : N ≤ n) :
    a (n + 1) = #{i ∈ Finset.range (n + 1) | a i = a n} := by
  rw [hc.apply_eq_card (Nat.lt_add_one_of_le h)]
  simp

lemma lt_encard_of_apply_add_one {n : ℕ} (h : N ≤ n) :
    ((a (n + 1) ∸ 1 : ℕ) : ℕ∞) < (Set.ofPred (a · = a n)).encard := by
  have hcount : a (n + 1) ∸ 1 = Nat.count (a · = a n) n := by
    rw [hc.apply_add_one_eq_card h]
    simp [Finset.range_add_one, Finset.filter_insert, Nat.count_eq_card_filter_range]
  rw [hcount]
  exact Nat.count_lt_encard rfl

lemma nth_apply_add_one_eq {n : ℕ} (h : N ≤ n)
    (hcard : ((a (n + 1) ∸ 1 : ℕ) : ℕ∞) < (Set.ofPred (a · = a n)).encard :=
      hc.lt_encard_of_apply_add_one h) :
    Nat.nth (a · = a n) (a (n + 1) ∸ 1) hcard = n := by
  have hcount : a (n + 1) ∸ 1 = Nat.count (a · = a n) n := by
    rw [hc.apply_add_one_eq_card h]
    simp [Finset.range_add_one, Finset.filter_insert, Nat.count_eq_card_filter_range]
  simp_rw [hcount]
  exact Nat.nth_count (p := (a · = a n)) rfl

lemma nth?_apply_add_one_eq {n : ℕ} (h : N ≤ n) :
    Nat.nth? (a · = a n) (a (n + 1) ∸ 1) = some n := by
  rw [Nat.nth?_eq_some (hc.lt_encard_of_apply_add_one h), hc.nth_apply_add_one_eq h]

lemma apply_nth_add_one_eq {m n : ℕ} (hfc : (n : ℕ∞) < (Set.ofPred (a · = m)).encard)
    (hn : N ≤ Nat.nth (a · = m) n hfc) : a (Nat.nth (a · = m) n hfc + 1) = n + 1 := by
  rw [hc.apply_eq_card (Nat.lt_add_one_of_le hn), Nat.add_monus_cancel_right,
    ← Nat.count_eq_card_filter_range, Nat.nth_mem hfc, Nat.count_nth_succ hfc]

lemma apply_nth_add_one_eq_of_infinite {m n : ℕ} (hi : {i | a i = m}.Infinite)
    (hn : N ≤ Nat.nth (a · = m) n (Nat.lt_encard_of_infinite hi)) :
    a (Nat.nth (a · = m) n (Nat.lt_encard_of_infinite hi) + 1) = n + 1 :=
  hc.apply_nth_add_one_eq (Nat.lt_encard_of_infinite hi) hn

lemma lt_toFinset_card {j : ℕ} (h : M a N ≤ a (j + 1)) (hf : {i | a i = a j}.Finite) :
    M a N ∸ 1 < #hf.toFinset := by
  rw [Nat.monus_lt_iff_lt_add' (M_pos _ _), Nat.lt_one_add_iff]
  exact (hc.apply_eq_card (N_lt_of_M_le_apply h) ▸ h).trans (Finset.card_le_card (by simp))

lemma nth_ne_zero_of_M_le_of_lt {i k : ℕ} (hi : M a N ≤ a i) (hk : k < a (i + 1))
    (hcard : (k : ℕ∞) < (Set.ofPred (a · = a i)).encard :=
      Nat.lt_encard_of_le (by lia) (hc.lt_encard_of_apply_add_one (N_lt_of_M_le_apply hi).le)) :
    Nat.nth (a · = a i) k hcard ≠ 0 := by
  intro h0
  exact apply_ne_of_M_le_apply hi (Nat.zero_le _) ((Nat.nth_eq_zero hcard).mp h0).1

lemma apply_add_one_lt_of_apply_eq {i j : ℕ} (hi : N ≤ i) (hij : i < j) (ha : a i = a j) :
    a (i + 1) < a (j + 1) := by
  rw [hc.apply_add_one_eq_card hi, hc.apply_add_one_eq_card (by lia), ha]
  refine Finset.card_lt_card (Finset.ssubset_def.mp ⟨Finset.filter_subset_filter _
    (by simp [hij.le]), Finset.not_subset.mpr ⟨j, ?_⟩⟩)
  simp only [Finset.mem_filter, Finset.mem_range, lt_add_iff_pos_right, and_true]
  lia

lemma apply_add_one_ne_of_apply_eq {i j : ℕ} (hi : N ≤ i) (hj : N ≤ j) (hij : i ≠ j)
    (ha : a i = a j) : a (i + 1) ≠ a (j + 1) :=
  hij.lt_or_gt.elim (fun h ↦ (hc.apply_add_one_lt_of_apply_eq hi h ha).ne) fun h ↦
    (hc.apply_add_one_lt_of_apply_eq hj h ha.symm).ne'

lemma exists_infinite_setOfPred_apply_eq : ∃ m, {i | a i = m}.Infinite := by
  by_contra! hi
  have hr : (Set.range a).Infinite := by
    contrapose! hi with hr
    rw [← Set.finite_coe_iff] at hr
    obtain ⟨n, hn⟩ := Finite.exists_infinite_fiber (Set.rangeFactorization a)
    rw [Set.infinite_coe_iff, Set.preimage] at hn
    simp only [Set.mem_singleton_iff, Set.rangeFactorization, Subtype.ext_iff] at hn
    exact ⟨↑n, hn⟩
  let s : Set ℕ := Set.range a \ Set.Ico 0 (M a N)
  have hs : s.Infinite := hr.sdiff (Set.finite_Ico _ _)
  let f : s → ℕ := fun i ↦ Nat.nth (a · = i.1) 0 (Nat.zero_lt_encard_of_exists i.2.1) + 1
  have hinj : Function.Injective f := by
    rintro ⟨_, ⟨i, rfl⟩, _⟩ ⟨_, ⟨j, rfl⟩, _⟩ h
    simp only [f, add_left_inj] at h
    apply Subtype.ext
    simpa only [apply_nth_zero] using congr(a $h)
  have hrange : (Set.range f).Infinite := by
    have := hs.to_subtype
    exact Set.infinite_range_of_injective hinj
  refine (hrange.mono fun x hx ↦ ?_) (hi 1)
  rcases hx with ⟨⟨_, ⟨i, rfl⟩, hi⟩, rfl⟩
  simp only [Set.mem_Ico, zero_le, true_and, not_lt] at hi
  exact hc.apply_nth_add_one_eq (zero_lt_encard_apply_eq a i)
    (N_lt_of_M_le_apply (a := a) (by simp only [apply_nth_zero, hi])).le

@[deprecated (since := "2026-07-09")]
alias exists_infinite_setOf_apply_eq := exists_infinite_setOfPred_apply_eq

lemma nonempty_setOfPred_infinite_setOfPred_apply_eq : {m | {i | a i = m}.Infinite}.Nonempty :=
  hc.exists_infinite_setOfPred_apply_eq

@[deprecated (since := "2026-07-09")]
alias nonempty_setOf_infinite_setOf_apply_eq := nonempty_setOfPred_infinite_setOfPred_apply_eq

lemma injOn_setOfPred_apply_add_one_eq_of_M_le {n : ℕ} (h : M a N ≤ n) :
    Set.InjOn a {i | a (i + 1) = n} := by
  intro i hi j hj hij
  have hi' := hi ▸ hc.nth?_apply_add_one_eq (Nat.lt_add_one_iff.mp (N_lt_of_M_le_apply (hi ▸ h)))
  have hj' := hj ▸ hc.nth?_apply_add_one_eq (Nat.lt_add_one_iff.mp (N_lt_of_M_le_apply (hj ▸ h)))
  exact Option.some.inj (by rw [← hi', ← hj', hij])

@[deprecated (since := "2026-07-09")]
alias injOn_setOf_apply_add_one_eq_of_M_le := injOn_setOfPred_apply_add_one_eq_of_M_le

lemma empty_consecutive_apply_ge_M : {i | M a N ≤ a i ∧ M a N ≤ a (i + 1)} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro i
  induction i using Nat.strong_induction_on with | h i ih =>
  -- Let i be the first index where both `a i` and `a (i + 1)` are at least M.
  rintro ⟨hi1, hi2⟩
  have hi : ∀ j < i, M a N ≤ a j → a (j + 1) < M a N := by simp_all
  -- t is the set of indices before an appearance of the integer (a i).  For each j ∈ t, (a j)
  -- is the (a i)th appearance of that value, so each such value before index i appears at least
  -- M times before that index; since (a i) is the (at least) Mth appearance of that value, there
  -- are at least M positive integers appearing M times before (a i), a contradiction because one of
  -- those must be at least M.
  let t : Finset ℕ := {j ∈ Finset.range i | a (j + 1) = a i}
  let t' : Finset ℕ := {j ∈ Finset.range (i + 1) | a j = a i}
  have t_map_eq_t' : t.map ⟨(· + 1), add_left_injective 1⟩ = t' := by
    refine map_add_one_range (a · = a i) i ?_
    intro H
    rw [← H, M] at hi1
    have a0_le : a 0 ≤ (Finset.range (N + 1)).sup a := Finset.le_sup (by simp)
    lia
  have card_t_eq_card_t' : #t = #t' := by simp [← t_map_eq_t', t]
  have htM : ∀ j ∈ t, a j < M a N := by
    intro j hj
    simp only [t, Finset.mem_filter, Finset.mem_range] at hj
    grind
  have N_le_i : N ≤ i := by
    unfold M at hi1
    by_contra! HH
    have i_in_range : i ∈ Finset.range (N + 1) := by rw [Finset.mem_range]; lia
    have ai_le_sup : a i ≤ (Finset.range (N + 1)).sup a := Finset.le_sup i_in_range
    lia
  have ht' : a (i + 1) = #t' := hc.apply_add_one_eq_card N_le_i
  rw [← card_t_eq_card_t'] at ht'
  have ht'inj : Set.InjOn a t := by
    refine (hc.injOn_setOfPred_apply_add_one_eq_of_M_le hi1).mono ?_
    simp_all [t, t']
  have card_image_eq_card_t : #(Finset.image a t) = #t := Finset.card_image_of_injOn ht'inj
  have card_image_lt_M : #(Finset.image a t) < M a N := by
    refine (Finset.card_le_card (t := Finset.Ico 1 (M a N)) ?_).trans_lt ?_
    · simp only [Finset.subset_iff, Finset.mem_image, Finset.mem_Ico, forall_exists_index, and_imp,
                 forall_apply_eq_imp_iff₂]
      exact fun j hj ↦ ⟨hc.pos _, htM j hj⟩
    · simpa only [Nat.card_Ico] using Nat.monus_one_lt (M_pos a N).ne'
  lia

lemma card_lt_M_of_M_le {n : ℕ} (h : M a N ≤ n) :
    ∃ hf : {i | a i = n}.Finite, #hf.toFinset < M a N := by
  have := empty_consecutive_apply_ge_M hc
  contrapose! this with hin
  have hin' : ((M a N ∸ 1 : ℕ) : ℕ∞) < (Set.ofPred (a · = n)).encard :=
    Nat.lt_encard_iff_forall_finite.mpr fun hf ↦ Nat.monus_one_lt_of_le (M_pos a N) (hin hf)
  use Nat.nth (a · = n) (M a N ∸ 1) hin'
  have ha : M a N ≤ a (Nat.nth (a · = n) (M a N ∸ 1) hin') := (Nat.nth_mem hin').symm ▸ h
  refine ⟨ha, ?_⟩
  suffices H : a (Nat.nth (fun x ↦ a x = n) (M a N ∸ 1) hin' + 1) = M a N from Nat.le_of_eq H.symm
  convert! hc.apply_nth_add_one_eq hin' (N_lt_of_M_le_apply ha).le using 1

lemma bddAbove_setOfPred_infinite_setOfPred_apply_eq : BddAbove {m | {i | a i = m}.Infinite} := by
  refine ⟨M a N, fun x hi ↦ ?_⟩
  by_contra hx
  exact hi (hc.card_lt_M_of_M_le (not_le.mp hx).le).1

@[deprecated (since := "2026-07-09")]
alias bddAbove_setOf_infinite_setOf_apply_eq := bddAbove_setOfPred_infinite_setOfPred_apply_eq

lemma infinite_setOfPred_apply_eq_anti {j k : ℕ} (hj : 0 < j) (hk : {i | a i = k}.Infinite)
    (hjk : j ≤ k) : {i | a i = j}.Infinite := by
  have hk' : {i | a (i + 1) = k}.Infinite := by
    have hinj : Set.InjOn (· + 1) {i | a (i + 1) = k} := (add_left_injective _).injOn
    rw [← Set.infinite_image_iff hinj]
    have hk0 : ({i | a i = k} \ {0}).Infinite := hk.sdiff (Set.finite_singleton _)
    convert! hk0 using 1
    ext i
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, rfl, rfl⟩
      simp
    · rintro ⟨rfl, h⟩
      exact ⟨i ∸ 1, by simp [Nat.monus_add_cancel_of_le (Nat.pos_of_ne_zero h)]⟩
  let s : Set ℕ := {i | a (i + 1) = k} \ Set.Ico 0 N
  have hs : s.Infinite := hk'.sdiff (Set.finite_Ico _ _)
  have hvalid : ∀ x ∈ s, ((j ∸ 1 : ℕ) : ℕ∞) < (Set.ofPred (a · = a x)).encard := by
    intro x hx
    simp only [s, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_Ico, zero_le, true_and, not_lt] at hx
    refine Nat.lt_encard_of_le (n := k ∸ 1) (by lia) ?_
    simpa only [hx.1] using hc.lt_encard_of_apply_add_one hx.2
  let f : s → ℕ := fun x ↦ Nat.nth (a · = a x.1) (j ∸ 1) (hvalid x.1 x.2) + 1
  have hinj : Function.Injective f := by
    intro x y h
    simp only [f, add_left_inj] at h
    have hax : a (Nat.nth (a · = a x.1) (j ∸ 1) (hvalid x.1 x.2)) = a x.1 :=
      Nat.nth_mem (p := (a · = a x.1)) (hvalid x.1 x.2)
    have hay : a (Nat.nth (a · = a y.1) (j ∸ 1) (hvalid y.1 y.2)) = a y.1 :=
      Nat.nth_mem (p := (a · = a y.1)) (hvalid y.1 y.2)
    have haeq : a x.1 = a y.1 := by rw [← hax, h, hay]
    have hx := x.2
    have hy := y.2
    simp only [s, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_Ico, zero_le, true_and, not_lt] at hx hy
    apply Subtype.ext
    by_contra hxy
    exact hc.apply_add_one_ne_of_apply_eq hx.2 hy.2 hxy haeq (hx.1.trans hy.1.symm)
  have hk'' : (Set.range f \ Set.Ico 0 (N + 2)).Infinite := by
    have := hs.to_subtype
    exact (Set.infinite_range_of_injective hinj).sdiff (Set.finite_Ico _ _)
  refine hk''.mono fun _ hi ↦ ?_
  simp only [Set.mem_sdiff, Set.mem_range, Set.mem_Ico, zero_le, true_and, not_lt] at hi
  rcases hi with ⟨⟨x, rfl⟩, hN⟩
  rw [Set.mem_ofPred_eq, hc.apply_nth_add_one_eq (hvalid x.1 x.2) (by lia),
    Nat.monus_add_cancel_of_le hj]

@[deprecated (since := "2026-07-09")]
alias infinite_setOf_apply_eq_anti := infinite_setOfPred_apply_eq_anti

/-! ### The definitions of small, medium and big numbers and the eventual alternation -/

variable (a)

/-- The largest number to appear infinitely often. -/
noncomputable def k : ℕ := sSup {m | {i | a i = m}.Infinite}

/-- Small numbers are those that are at most `k` (that is, those that appear infinitely often). -/
def Small (j : ℕ) : Prop := j ≤ k a

variable {a}

lemma infinite_setOfPred_apply_eq_k : {i | a i = k a}.Infinite :=
  Nat.sSup_mem hc.nonempty_setOfPred_infinite_setOfPred_apply_eq
    hc.bddAbove_setOfPred_infinite_setOfPred_apply_eq

@[deprecated (since := "2026-07-09")]
alias infinite_setOf_apply_eq_k := infinite_setOfPred_apply_eq_k

lemma infinite_setOfPred_apply_eq_iff_small {j : ℕ} (hj : 0 < j) :
    {i | a i = j}.Infinite ↔ Small a j :=
  ⟨fun h ↦ le_csSup hc.bddAbove_setOfPred_infinite_setOfPred_apply_eq h,
   fun h ↦ hc.infinite_setOfPred_apply_eq_anti hj hc.infinite_setOfPred_apply_eq_k h⟩

@[deprecated (since := "2026-07-09")]
alias infinite_setOf_apply_eq_iff_small := infinite_setOfPred_apply_eq_iff_small

lemma finite_setOfPred_apply_eq_iff_not_small {j : ℕ} (hj : 0 < j) :
    {i | a i = j}.Finite ↔ ¬Small a j := by
  contrapose!; exact hc.infinite_setOfPred_apply_eq_iff_small hj

@[deprecated (since := "2026-07-09")]
alias finite_setOf_apply_eq_iff_not_small := finite_setOfPred_apply_eq_iff_not_small

lemma finite_setOfPred_apply_eq_k_add_one : {i | a i = k a + 1}.Finite := by
  rw [hc.finite_setOfPred_apply_eq_iff_not_small (by lia), Small]
  lia

@[deprecated (since := "2026-07-09")]
alias finite_setOf_apply_eq_k_add_one := finite_setOfPred_apply_eq_k_add_one

/-- There are only finitely many `m` that appear more than `k` times. -/
lemma finite_setOfPred_k_lt_card :
    {m | ∀ hf : {i | a i = m}.Finite, k a < #hf.toFinset}.Finite := by
  let s : Set ℕ := {m | ∀ hf : {i | a i = m}.Finite, k a < #hf.toFinset}
  let f : s → ℕ := fun m ↦
    Nat.nth (a · = m.1) (k a) (Nat.lt_encard_iff_forall_finite.mpr m.2) + 1
  have hinj : Function.Injective f := by
    intro i j hij
    simp only [f, add_left_inj] at hij
    apply Subtype.ext
    have hi : a (Nat.nth (a · = i.1) (k a) (Nat.lt_encard_iff_forall_finite.mpr i.2)) = i.1 :=
      Nat.nth_mem (p := (a · = i.1)) (Nat.lt_encard_iff_forall_finite.mpr i.2)
    have hj : a (Nat.nth (a · = j.1) (k a) (Nat.lt_encard_iff_forall_finite.mpr j.2)) = j.1 :=
      Nat.nth_mem (p := (a · = j.1)) (Nat.lt_encard_iff_forall_finite.mpr j.2)
    rw [← hi, hij, hj]
  have hrange : (Set.range f).Finite := by
    refine Set.Finite.of_sdiff (hc.finite_setOfPred_apply_eq_k_add_one.subset fun i hi ↦ ?_)
      (Set.finite_Iic N)
    simp only [Set.mem_sdiff, Set.mem_range, Set.mem_Iic, not_le] at hi
    rcases hi with ⟨⟨j, rfl⟩, hNi⟩
    rw [Set.mem_ofPred_eq, hc.apply_nth_add_one_eq _ (by lia)]
  have huniv : (Set.univ : Set s).Finite :=
    (Set.finite_image_iff hinj.injOn).mp (by simpa using hrange)
  exact Set.finite_coe_iff.mp (Set.finite_univ_iff.mp huniv)

@[deprecated (since := "2026-07-09")]
alias finite_setOf_k_lt_card := finite_setOfPred_k_lt_card

lemma bddAbove_setOfPred_k_lt_card :
    BddAbove {m | ∀ hf : {i | a i = m}.Finite, k a < #hf.toFinset} :=
  hc.finite_setOfPred_k_lt_card.bddAbove

@[deprecated (since := "2026-07-09")]
alias bddAbove_setOf_k_lt_card := bddAbove_setOfPred_k_lt_card

lemma k_pos : 0 < k a := by
  by_contra! hn
  apply nonpos_iff_eq_zero.mp hn ▸ hc.infinite_setOfPred_apply_eq_k
  convert! Set.finite_empty
  ext i
  simp [(hc.pos i).ne']

lemma small_one : Small a 1 := by
  by_contra hns
  simp only [Small, not_le, Nat.lt_one_iff, hc.k_pos.ne'] at hns

lemma infinite_setOfPred_apply_eq_one : {i | a i = 1}.Infinite :=
  (hc.infinite_setOfPred_apply_eq_iff_small (by decide)).mpr hc.small_one

@[deprecated (since := "2026-07-09")]
alias infinite_setOf_apply_eq_one := infinite_setOfPred_apply_eq_one

variable (a)

/-- The largest number to appear more than `k` times. -/
noncomputable def l : ℕ := sSup {m | ∀ hf : {i | a i = m}.Finite, k a < #hf.toFinset}

/-- Medium numbers are those that are more than `k` but at most `l` (and include all numbers
appearing finitely often but more than `k` times). -/
def Medium (j : ℕ) : Prop := k a < j ∧ j ≤ l a

/-- Big numbers are those greater than `l` (thus, appear at most `k` times). -/
def Big (j : ℕ) : Prop := l a < j

variable {a}

lemma k_le_l : k a ≤ l a :=
  le_csSup hc.bddAbove_setOfPred_k_lt_card (fun hf ↦ absurd hf hc.infinite_setOfPred_apply_eq_k)

lemma k_lt_of_big {j : ℕ} (h : Big a j) : k a < j :=
  hc.k_le_l.trans_lt h

lemma pos_of_big {j : ℕ} (h : Big a j) : 0 < j :=
  (Nat.zero_le _).trans_lt (hc.k_lt_of_big h)

lemma not_small_of_big {j : ℕ} (h : Big a j) : ¬Small a j := by simp [Small, hc.k_lt_of_big h]

lemma exists_card_le_of_big {j : ℕ} (h : Big a j) :
    ∃ hf : {i | a i = j}.Finite, #hf.toFinset ≤ k a := by
  have hns := hc.not_small_of_big h
  rw [← hc.finite_setOfPred_apply_eq_iff_not_small (hc.pos_of_big h)] at hns
  use hns
  by_contra! hlt
  exact notMem_of_csSup_lt h hc.bddAbove_setOfPred_k_lt_card fun _ ↦ hlt

variable (a N)

/-- `N'aux` is such that, by position `N'aux`, every medium number has made all its appearances
and every small number has appeared more than max(k, N+1) times. -/
noncomputable def N'aux : ℕ :=
  sSup {i | Medium a (a i)} ⊔
    sSup (Set.range fun i : {j ∈ Set.Icc 1 (k a) | {t | a t = j}.Infinite} ↦
      Nat.nth (a · = i.1) (k a ⊔ (N + 1)) (Nat.lt_encard_of_infinite i.2.2))

/-- `N'` is such that, by position `N'`, every medium number has made all its appearances
and every small number has appeared more than max(k, N+1) times; furthermore, `a N'` is small
(which means that every subsequent big number is preceded by a small number). -/
noncomputable def N' : ℕ := by
  classical
  exact N'aux a N + (if Small a (a (N'aux a N + 1)) then 1 else 2)

variable {a N}

lemma not_medium_of_N'aux_lt {j : ℕ} (h : N'aux a N < j) : ¬Medium a (a j) := by
  let s : Set ℕ := ⋃ i ∈ Set.Ioc (k a) (l a), {j | a j = i}
  have hf : s.Finite := by
    refine (Set.finite_Ioc _ _).biUnion ?_
    rintro i ⟨hk, -⟩
    rwa [hc.finite_setOfPred_apply_eq_iff_not_small (by lia), Small, not_le]
  exact fun hm ↦ notMem_of_csSup_lt (le_sup_left.trans_lt h)
    (hf.subset fun i hi ↦ (by simpa [s] using! hi)).bddAbove hm

lemma small_or_big_of_N'aux_lt {j : ℕ} (h : N'aux a N < j) : Small a (a j) ∨ Big a (a j) := by
  have _ := hc.not_medium_of_N'aux_lt h
  rw [Small, Medium, Big] at *
  lia

lemma small_or_big_of_N'_le {j : ℕ} (h : N' a N ≤ j) : Small a (a j) ∨ Big a (a j) := by
  refine hc.small_or_big_of_N'aux_lt ?_
  rw [N'] at h
  split_ifs at h <;> lia

lemma nth_sup_k_N_add_one_le_N'aux_of_small {j : ℕ} (hj0 : 0 < j) (h : Small a j)
    (hcard : ((k a ⊔ (N + 1) : ℕ) : ℕ∞) < (Set.ofPred (a · = j)).encard :=
      Nat.lt_encard_of_infinite ((hc.infinite_setOfPred_apply_eq_iff_small hj0).mpr h)) :
    Nat.nth (a · = j) (k a ⊔ (N + 1)) hcard ≤ N'aux a N := by
  have hj : j ∈ {j ∈ Set.Icc 1 (k a) | {t | a t = j}.Infinite} :=
    ⟨⟨hj0, h⟩, (hc.infinite_setOfPred_apply_eq_iff_small hj0).mpr h⟩
  have hfin : ({j ∈ Set.Icc 1 (k a) | {t | a t = j}.Infinite}).Finite :=
    (Set.finite_Icc 1 (k a)).subset fun _ h ↦ h.1
  have := hfin.to_subtype
  refine le_trans ?_ le_sup_right
  exact le_csSup (Set.finite_range _).bddAbove ⟨⟨j, hj⟩, rfl⟩

lemma nth_sup_k_le_N'aux_of_small {j : ℕ} (hj0 : 0 < j) (h : Small a j)
    (hcard : (k a : ℕ∞) < (Set.ofPred (a · = j)).encard :=
      Nat.lt_encard_of_infinite ((hc.infinite_setOfPred_apply_eq_iff_small hj0).mpr h)) :
    Nat.nth (a · = j) (k a) hcard ≤ N'aux a N :=
  ((Nat.nth_le_nth ((hc.infinite_setOfPred_apply_eq_iff_small hj0).mpr h)).2 le_sup_left).trans
    (hc.nth_sup_k_N_add_one_le_N'aux_of_small hj0 h)

lemma nth_sup_N_add_one_le_N'aux_of_small {j : ℕ} (hj0 : 0 < j) (h : Small a j)
    (hcard : ((N + 1 : ℕ) : ℕ∞) < (Set.ofPred (a · = j)).encard :=
      Nat.lt_encard_of_infinite ((hc.infinite_setOfPred_apply_eq_iff_small hj0).mpr h)) :
    Nat.nth (a · = j) (N + 1) hcard ≤ N'aux a N :=
  ((Nat.nth_le_nth ((hc.infinite_setOfPred_apply_eq_iff_small hj0).mpr h)).2 le_sup_right).trans
    (hc.nth_sup_k_N_add_one_le_N'aux_of_small hj0 h)

lemma N_lt_N'aux : N < N'aux a N :=
  Nat.add_one_le_iff.mp
    ((Nat.le_nth (Nat.lt_encard_of_infinite hc.infinite_setOfPred_apply_eq_one)).trans
      (hc.nth_sup_N_add_one_le_N'aux_of_small Nat.one_pos hc.small_one))

/-- `N` is less than `N'`. -/
lemma N_lt_N' : N < N' a N := hc.N_lt_N'aux.trans_le (Nat.le_add_right _ _)

lemma lt_card_filter_eq_of_small_nth_lt {i j t : ℕ} (hj0 : 0 < j) (h : Small a j)
    {hcard : (t : ℕ∞) < (Set.ofPred (a · = j)).encard}
    (ht : Nat.nth (a · = j) t hcard < i) : t < #{m ∈ Finset.range i | a m = j} := by
  have _ := (hc.infinite_setOfPred_apply_eq_iff_small hj0).mpr h
  rw [← Nat.count_eq_card_filter_range]
  exact (Nat.nth_lt_iff_lt_count hcard).mp ht

lemma k_lt_card_filter_eq_of_small_of_N'aux_le {i j : ℕ} (hj0 : 0 < j) (h : Small a j)
    (hN'aux : N'aux a N < i) : k a < #{m ∈ Finset.range i | a m = j} :=
  hc.lt_card_filter_eq_of_small_nth_lt hj0 h
    ((hc.nth_sup_k_le_N'aux_of_small hj0 h).trans_lt hN'aux)

lemma N_add_one_lt_card_filter_eq_of_small_of_N'aux_le {i j : ℕ} (hj0 : 0 < j) (h : Small a j)
    (hN'aux : N'aux a N < i) : N + 1 < #{m ∈ Finset.range i | a m = j} :=
  hc.lt_card_filter_eq_of_small_nth_lt hj0 h
    ((hc.nth_sup_N_add_one_le_N'aux_of_small hj0 h).trans_lt hN'aux)

lemma N_add_one_lt_card_filter_eq_of_small_of_N'_le {i j : ℕ} (hj0 : 0 < j) (h : Small a j)
    (hN' : N' a N < i) : N + 1 < #{m ∈ Finset.range i | a m = j} := by
  refine hc.N_add_one_lt_card_filter_eq_of_small_of_N'aux_le hj0 h ?_
  rw [N'] at hN'
  split_ifs at hN' <;> lia

lemma apply_add_one_big_of_apply_small_of_N'aux_le {i : ℕ} (h : Small a (a i))
    (hN'aux : N'aux a N ≤ i) : Big a (a (i + 1)) := by
  have hN'' : N'aux a N < i + 1 := by lia
  suffices ¬Small a (a (i + 1)) by simpa [this] using hc.small_or_big_of_N'aux_lt hN''
  rw [hc.apply_add_one_eq_card (hc.N_lt_N'aux.le.trans hN'aux), Small, not_le]
  exact hc.k_lt_card_filter_eq_of_small_of_N'aux_le (hc.pos _) h hN''

lemma apply_add_one_big_of_apply_small_of_N'_le {i : ℕ} (h : Small a (a i)) (hN' : N' a N ≤ i) :
    Big a (a (i + 1)) :=
  hc.apply_add_one_big_of_apply_small_of_N'aux_le h ((Nat.le_add_right _ _).trans hN')

lemma apply_add_one_small_of_apply_big_of_N'aux_le {i : ℕ} (h : Big a (a i))
    (hN'aux : N'aux a N ≤ i) : Small a (a (i + 1)) := by
  obtain ⟨hf, hfc⟩ := hc.exists_card_le_of_big h
  rw [hc.apply_add_one_eq_card (hc.N_lt_N'aux.le.trans hN'aux)]
  exact (Finset.card_le_card (by simp)).trans hfc

lemma apply_add_one_small_of_apply_big_of_N'_le {i : ℕ} (h : Big a (a i)) (hN' : N' a N ≤ i) :
    Small a (a (i + 1)) :=
  hc.apply_add_one_small_of_apply_big_of_N'aux_le h ((Nat.le_add_right _ _).trans hN')

lemma apply_add_two_small_of_apply_small_of_N'_le {i : ℕ} (h : Small a (a i)) (hN' : N' a N ≤ i) :
    Small a (a (i + 2)) :=
  hc.apply_add_one_small_of_apply_big_of_N'_le (hc.apply_add_one_big_of_apply_small_of_N'_le h hN')
    (by lia)

/-- `a (N' a N)` is a small number. -/
lemma small_apply_N' : Small a (a (N' a N)) := by
  rw [N']
  split_ifs with hi
  · exact hi
  · have hb : Big a (a (N'aux a N + 1)) := by
      simpa [hi] using hc.small_or_big_of_N'aux_lt (Nat.lt_add_one (N'aux a N))
    exact hc.apply_add_one_small_of_apply_big_of_N'aux_le hb (by lia)

lemma small_apply_N'_add_iff_even {n : ℕ} : Small a (a (N' a N + n)) ↔ Even n := by
  induction n with
  | zero => simpa using hc.small_apply_N'
  | succ n ih =>
    by_cases he : Even n <;> rw [← add_assoc] <;> simp only [he, iff_true, iff_false] at ih
    · have hne : ¬ Even (n + 1) := by simp [Nat.not_even_iff_odd, he]
      simp only [hne, iff_false]
      exact hc.not_small_of_big (hc.apply_add_one_big_of_apply_small_of_N'_le ih (by lia))
    · have hb : Big a (a (N' a N + n)) := by
        simpa [ih] using hc.small_or_big_of_N'_le (j := N' a N + n) (by lia)
      simp [hc.apply_add_one_small_of_apply_big_of_N'_le hb (by lia), Nat.not_even_iff_odd.mp he]

lemma small_apply_add_two_mul_iff_small {n : ℕ} (m : ℕ) (hN' : N' a N ≤ n) :
    Small a (a (n + 2 * m)) ↔ Small a (a n) := by
  rw [show n = N' a N + (n ∸ N' a N) by lia, add_assoc, hc.small_apply_N'_add_iff_even,
    hc.small_apply_N'_add_iff_even]
  simp [Nat.even_add]

lemma apply_sub_one_small_of_apply_big_of_N'_le {i : ℕ} (h : Big a (a i)) (hN' : N' a N ≤ i) :
    Small a (a (i ∸ 1)) := by
  have h0i : 1 ≤ i := by
    have := hc.N_lt_N'
    lia
  have h' : N' a N ≤ i ∸ 1 := by
    by_contra hi
    have hi' : i = N' a N := by lia
    exact hc.not_small_of_big (hi' ▸ h) hc.small_apply_N'
  exact (hc.small_or_big_of_N'_le h').elim id fun hb ↦
    False.elim (hc.not_small_of_big h (Nat.monus_add_cancel_of_le h0i ▸
      (hc.apply_add_one_small_of_apply_big_of_N'_le hb h')))

lemma apply_sub_one_big_of_apply_small_of_N'_lt {i : ℕ} (h : Small a (a i)) (hN' : N' a N < i) :
    Big a (a (i ∸ 1)) := by
  have h0i : 1 ≤ i := by lia
  have h' : N' a N ≤ i ∸ 1 := by lia
  exact (hc.small_or_big_of_N'_le h').elim (fun hs ↦ False.elim (hc.not_small_of_big
    (Nat.monus_add_cancel_of_le h0i ▸ hc.apply_add_one_big_of_apply_small_of_N'_le hs h') h)) id

lemma apply_sub_two_small_of_apply_small_of_N'_lt {i : ℕ} (h : Small a (a i)) (hN' : N' a N < i) :
    Small a (a (i ∸ 2)) := by
  convert!
    hc.apply_sub_one_small_of_apply_big_of_N'_le
      (hc.apply_sub_one_big_of_apply_small_of_N'_lt h hN') (by lia) using 1

lemma N_add_one_lt_apply_of_apply_big_of_N'_le {i : ℕ} (h : Big a (a i)) (hN' : N' a N ≤ i) :
    N + 1 < a i := by
  refine hc.apply_eq_card (hc.N_lt_N'.trans_le hN') ▸
    hc.N_add_one_lt_card_filter_eq_of_small_of_N'_le (hc.pos _)
      (hc.apply_sub_one_small_of_apply_big_of_N'_le h hN') ?_
  by_contra
  exact hc.not_small_of_big ((by lia : i = N' a N) ▸ h) hc.small_apply_N'

lemma setOfPred_apply_eq_of_apply_big_of_N'_le {i : ℕ} (h : Big a (a i)) (hN' : N' a N ≤ i) :
    {j | a j = a i} = {j | N < j ∧ Small a (a (j ∸ 1)) ∧
      a i = #{t ∈ Finset.range j | a t = a (j ∸ 1)}} := by
  have hs : {j | N < j ∧ Small a (a (j ∸ 1)) ∧ a i = #{t ∈ Finset.range j | a t = a (j ∸ 1)}} ⊆
      {j | a j = a i} := by
    rintro _ ⟨hNj, -, hj⟩
    exact hj ▸ hc.apply_eq_card hNj
  rcases hc.exists_card_le_of_big h with ⟨hf, hck⟩
  have hf' : {j | N < j ∧ Small a (a (j ∸ 1)) ∧
    a i = #{t ∈ Finset.range j | a t = a (j ∸ 1)}}.Finite := hf.subset hs
  suffices hf.toFinset = hf'.toFinset by simpa using this
  rw [← Set.Finite.toFinset_subset_toFinset (hs := hf') (ht := hf)] at hs
  refine (Finset.eq_of_subset_of_card_le hs (hck.trans ?_)).symm
  let f : {t // t ∈ Finset.Icc 1 (k a)} → ℕ := fun t ↦
    Nat.nth (a · = t.1) (a i ∸ 1)
      (Nat.lt_encard_of_infinite ((hc.infinite_setOfPred_apply_eq_iff_small
        (Finset.mem_Icc.mp t.2).1).mpr (Finset.mem_Icc.mp t.2).2)) + 1
  have hs : #((Finset.Icc 1 (k a)).attach.image f) = k a := by
    rw [Finset.card_image_of_injective _ fun t u htu ↦ ?_, Finset.card_attach, Nat.card_Icc,
      Nat.add_monus_cancel_right]
    simp only [f, add_left_inj] at htu
    have ht : {j | a j = t.1}.Infinite :=
      (hc.infinite_setOfPred_apply_eq_iff_small (Finset.mem_Icc.mp t.2).1).mpr
        (Finset.mem_Icc.mp t.2).2
    have hu : {j | a j = u.1}.Infinite :=
      (hc.infinite_setOfPred_apply_eq_iff_small (Finset.mem_Icc.mp u.2).1).mpr
        (Finset.mem_Icc.mp u.2).2
    apply Subtype.ext
    apply_fun a at htu
    rwa [Nat.nth_mem_of_infinite ht, Nat.nth_mem_of_infinite hu] at htu
  refine hs ▸ Finset.card_le_card (Finset.subset_iff.2 fun j hj ↦ ?_)
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hj
  rcases hj with ⟨t, htmem, rfl⟩
  rcases Finset.mem_Icc.mp htmem with ⟨ht1, htk⟩
  have hN1 : N < a i ∸ 1 := by
    have := hc.N_add_one_lt_apply_of_apply_big_of_N'_le h hN'
    lia
  simp only [f, Nat.add_monus_cancel_right]
  rw [← Small] at htk
  have htki := (hc.infinite_setOfPred_apply_eq_iff_small (by lia)).mpr htk
  rw [Nat.nth_mem_of_infinite htki]
  simp only [htk, true_and]
  refine ⟨Nat.lt_add_one_iff.mpr ((Nat.le_nth (Nat.lt_encard_of_infinite htki)).trans
    ((Nat.nth_le_nth htki).2 hN1.le)), ?_⟩
  rw [← Nat.count_eq_card_filter_range, Nat.count_nth_succ_of_infinite htki]
  lia

@[deprecated (since := "2026-07-09")]
alias setOf_apply_eq_of_apply_big_of_N'_le := setOfPred_apply_eq_of_apply_big_of_N'_le

lemma N_lt_of_apply_eq_of_apply_big_of_N'_le {i j : ℕ} (hj : a j = a i) (h : Big a (a i))
    (hN' : N' a N ≤ i) : N < j :=
  have hj' : j ∈ {t | a t = a i} := by simpa using hj
  (hc.setOfPred_apply_eq_of_apply_big_of_N'_le h hN' ▸ hj').1

lemma small_apply_sub_one_of_apply_eq_of_apply_big_of_N'_le {i j : ℕ} (hj : a j = a i)
    (h : Big a (a i)) (hN' : N' a N ≤ i) : Small a (a (j ∸ 1)) :=
  have hj' : j ∈ {t | a t = a i} := by simpa using hj
  (hc.setOfPred_apply_eq_of_apply_big_of_N'_le h hN' ▸ hj').2.1

/-! ### The main lemmas leading to the required result -/

/-- Lemma 1 from the informal solution. -/
lemma apply_add_one_eq_card_small_le_card_eq {i : ℕ} (hi : N' a N < i) (hib : Big a (a i)) :
    a (i + 1) = #{m ∈ Finset.range (k a + 1) | a i ≤ #{j ∈ Finset.range i | a j = m}} := by
  rw [hc.apply_add_one_eq_card (hc.N_lt_N'.trans hi).le]
  let S : Finset ℕ := {m ∈ Finset.range (k a + 1) | a i ≤ #{j ∈ Finset.range i | a j = m}}
  have hS_inf : ∀ m ∈ S, {j | a j = m}.Infinite := by
    intro m hm
    simp only [S, Finset.mem_filter, Finset.mem_range, Nat.lt_add_one_iff] at hm
    have hm0 : 0 < m := by
      by_contra! h0
      simp [nonpos_iff_eq_zero.mp h0, hc.apply_ne_zero] at hm
    exact (hc.infinite_setOfPred_apply_eq_iff_small hm0).mpr hm.1
  let f : {m // m ∈ S} → ℕ := fun m ↦
    Nat.nth (a · = m.1) (a i ∸ 1) (Nat.lt_encard_of_infinite (hS_inf m.1 m.2)) + 1
  have hinj : Function.Injective f := by
    intro t u htu
    simp only [f, add_left_inj] at htu
    apply Subtype.ext
    apply_fun a at htu
    rwa [Nat.nth_mem_of_infinite (hS_inf t.1 t.2), Nat.nth_mem_of_infinite (hS_inf u.1 u.2)] at htu
  rw [← Finset.card_attach (s := S), ← Finset.card_image_of_injective _ hinj]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_attach, true_and,
    Subtype.exists]
  constructor
  · rintro ⟨hj, hji⟩
    have hjN : N < j := hc.N_lt_of_apply_eq_of_apply_big_of_N'_le hji hib hi.le
    have hmem : a (j ∸ 1) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.lt_add_one_iff.mpr (hc.small_apply_sub_one_of_apply_eq_of_apply_big_of_N'_le
        hji hib hi.le), ?_⟩
      rw [← hji, hc.apply_eq_card hjN]
      have : j ≤ i := by lia
      gcongr
    refine ⟨a (j ∸ 1), hmem, ?_⟩
    have hj1 : j = j ∸ 1 + 1 := by lia
    simp only [f]
    have hnth :
        Nat.nth (a · = a (j ∸ 1)) (a i ∸ 1) (Nat.lt_encard_of_infinite (hS_inf _ hmem)) =
          j ∸ 1 := by
      apply Option.some.inj
      rw [← Nat.nth?_eq_some, ← hji]
      nth_rw 2 [hj1]
      exact hc.nth?_apply_add_one_eq (n := j ∸ 1) (by lia)
    rw [hnth]
    exact hj1.symm
  · rintro ⟨t, htmem, rfl⟩
    have hts := hS_inf t htmem
    have htr : a i ≤ Nat.count (a · = t) i := by
      rw [Nat.count_eq_card_filter_range]
      exact (Finset.mem_filter.mp htmem).2
    simp only [f]
    constructor
    · rwa [add_lt_add_iff_right, ← Nat.lt_nth_iff_count_lt hts,
        Nat.monus_lt_iff_lt_add' (hc.one_le_apply _), Nat.lt_one_add_iff]
    · rw [hc.apply_nth_add_one_eq_of_infinite hts]
      · exact Nat.monus_add_cancel_of_le (hc.one_le_apply _)
      · refine (Nat.le_nth (Nat.lt_encard_of_infinite hts)).trans ((Nat.nth_le_nth hts).2 ?_)
        have := hc.N_add_one_lt_apply_of_apply_big_of_N'_le hib hi.le
        lia

/-- Similar to Lemma 1 from the informal solution, but with a `Small` hypothesis instead of `Big`
and considering a range one larger (the form needed for Lemma 2). -/
lemma apply_eq_card_small_le_card_eq_of_small {i : ℕ} (hi : N' a N + 1 < i)
    (his : Small a (a i)) :
    a i = #{m ∈ Finset.range (k a + 1) | a (i ∸ 1) ≤ #{j ∈ Finset.range i | a j = m}} := by
  have hib : Big a (a (i ∸ 1)) := hc.apply_sub_one_big_of_apply_small_of_N'_lt his (by lia)
  nth_rw 1 [show i = i ∸ 1 + 1 by lia]
  rw [hc.apply_add_one_eq_card_small_le_card_eq (by lia) hib]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
  intro hj
  convert! Iff.rfl using 2
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_range]
  refine ⟨fun ⟨hti, rfl⟩ ↦ ⟨?_, rfl⟩, fun ⟨_, rfl⟩ ↦ ⟨by lia, rfl⟩⟩
  by_contra hti1
  have htieq : t = i ∸ 1 := by lia
  subst htieq
  exact hc.not_small_of_big hib (Nat.lt_add_one_iff.mp hj)

/-- Lemma 2 from the informal solution. -/
lemma exists_apply_sub_two_eq_of_apply_eq {i j : ℕ} (hi : N' a N + 2 < i) (hijlt : i < j)
    (his : Small a (a i)) (hijeq : a i = a j)
    (hij1 : ∀ t, Small a t → #{x ∈ Finset.Ico i j | a x = t} ≤ 1) :
    ∃ t, t ∈ Finset.Ico i j ∧ a (i ∸ 2) = a t := by
  let I : Finset ℕ := {t ∈ Finset.range (k a + 1) | a (i ∸ 1) ≤ #{u ∈ Finset.range i | a u = t}}
  let J : Finset ℕ := {t ∈ Finset.range (k a + 1) | a (j ∸ 1) ≤ #{u ∈ Finset.range j | a u = t}}
  have hIc : a i = #I := hc.apply_eq_card_small_le_card_eq_of_small (by lia) his
  have hJc : a j = #J := hc.apply_eq_card_small_le_card_eq_of_small (by lia) (hijeq ▸ his)
  have hIJc : #I = #J := hIc ▸ hJc ▸ hijeq
  have := hc.N_lt_N'
  have hiju : Finset.range i ∪ Finset.Ico i j = Finset.range j := by
    rw [Finset.range_eq_Ico, Finset.Ico_union_Ico' (by lia) (by lia)]
    simp [hijlt.le]
  have hi2s : a (i ∸ 2) < k a + 1 :=
    Nat.lt_add_one_iff.mpr (hc.apply_sub_two_small_of_apply_small_of_N'_lt his (by lia))
  have hiI : a (i ∸ 2) ∈ I := by
    simp only [I, Finset.mem_filter, Finset.mem_range, hi2s, true_and]
    rw [hc.apply_eq_card (by lia), show i ∸ 1 ∸ 1 = i ∸ 2 by lia]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (by simp))
  have hj2s : a (j ∸ 2) < k a + 1 :=
    Nat.lt_add_one_iff.mpr (hc.apply_sub_two_small_of_apply_small_of_N'_lt (hijeq ▸ his) (by lia))
  have hjJ : a (j ∸ 2) ∈ J := by
    simp only [J, Finset.mem_filter, Finset.mem_range, hj2s, true_and]
    rw [hc.apply_eq_card (by lia), show j ∸ 1 ∸ 1 = j ∸ 2 by lia]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (by simp))
  have hjI : a (j ∸ 2) ∈ I := by
    by_contra hjI
    have hjIf := hjI
    simp only [Finset.mem_filter, Finset.mem_range, hj2s, true_and, not_le, I,
      Nat.lt_iff_add_one_le] at hjIf
    have hjI' : a (j ∸ 1) ≤ a (i ∸ 1) := by
      calc a (j ∸ 1) ≤ #{u ∈ Finset.range j | a u = a (j ∸ 2)} :=
            (Finset.mem_filter.mp hjJ).2
        _ = #{u ∈ Finset.range i ∪ Finset.Ico i j | a u = a (j ∸ 2)} := by rw [hiju]
        _ ≤ #{u ∈ Finset.range i | a u = a (j ∸ 2)} + #{u ∈ Finset.Ico i j | a u = a (j ∸ 2)} := by
            rw [Finset.filter_union]
            exact Finset.card_union_le _ _
        _ ≤ #{u ∈ Finset.range i | a u = a (j ∸ 2)} + 1 := by
            gcongr
            exact hij1 _ (by rwa [Nat.lt_add_one_iff, ← Small] at hj2s)
        _ ≤ a (i ∸ 1) := hjIf
    refine hjI (Finset.eq_of_subset_of_card_le (fun x hxI ↦ ?_) hIJc.symm.le ▸ hjJ)
    simp only [Finset.mem_filter, I, J] at *
    refine ⟨hxI.1, ?_⟩
    calc a (j ∸ 1) ≤ a (i ∸ 1) := hjI'
      _ ≤ #{u ∈ Finset.range i | a u = x} := hxI.2
      _ ≤ #{u ∈ Finset.range j | a u = x} :=
        Finset.card_le_card (Finset.filter_subset_filter _ (by simp [hijlt.le]))
  have hi1j1 : a (i ∸ 1) + 1 ≤ a (j ∸ 1) := by
    calc a (i ∸ 1) + 1 ≤ #{u ∈ Finset.range i | a u = a (j ∸ 2)} + 1 := by grind
      _ ≤ #{u ∈ Finset.range i | a u = a (j ∸ 2)} + #{u ∈ Finset.Ico i j | a u = a (j ∸ 2)} := by
          gcongr
          simp only [Finset.one_le_card]
          refine ⟨j ∸ 2, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_Ico, and_true]
          refine ⟨?_, by lia⟩
          by_contra hj
          have hj' : j = i + 1 := by lia
          subst hj'
          exact hc.not_small_of_big (hc.apply_add_one_big_of_apply_small_of_N'_le his (by lia))
            (hijeq ▸ his)
      _ = #({u ∈ Finset.range i | a u = a (j ∸ 2)} ∪ {u ∈ Finset.Ico i j | a u = a (j ∸ 2)}) := by
          refine (Finset.card_union_of_disjoint ?_).symm
          simp only [Finset.disjoint_iff_ne, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico,
            and_imp]
          rintro t hti - u hiu - -
          lia
      _ = #{u ∈ Finset.range j | a u = a (j ∸ 2)} := by
          rw [← Finset.filter_union, hiju]
      _ = a (j ∸ 1) := by
          rw [hc.apply_eq_card (show N < j ∸ 1 by lia)]
          congr 1
          ext t
          simp only [Finset.mem_filter, Finset.mem_range]
          refine ⟨fun ⟨htj, htj'⟩ ↦ ⟨?_, by convert! htj' using 1⟩,
            fun ⟨htj, htj'⟩ ↦ ⟨by lia, by convert! htj' using 1⟩⟩
          by_contra htj''
          have ht1 : t = j ∸ 1 := by lia
          subst ht1
          exact hc.not_small_of_big (htj' ▸ hc.apply_sub_one_big_of_apply_small_of_N'_lt
            (hijeq ▸ his) (by lia)) (hc.apply_sub_two_small_of_apply_small_of_N'_lt
            (hijeq ▸ his) (by lia))
  have hIJ : I = J := by
    refine (Finset.eq_of_subset_of_card_le (Finset.subset_iff.mp fun x hxJ ↦ ?_) hIJc.le).symm
    simp only [Finset.mem_filter, Finset.mem_range, I, J, Nat.lt_add_one_iff] at *
    refine ⟨hxJ.1, (add_le_add_iff_right 1).mp ?_⟩
    calc a (i ∸ 1) + 1 ≤ a (j ∸ 1) := hi1j1
       _ ≤ #{u ∈ Finset.range j | a u = x} := hxJ.2
       _ = #({u ∈ Finset.range i | a u = x} ∪ {u ∈ Finset.Ico i j | a u = x}) := by
           rw [← Finset.filter_union, hiju]
       _ ≤ #{u ∈ Finset.range i | a u = x} + #{u ∈ Finset.Ico i j | a u = x} :=
           Finset.card_union_le _ _
       _ ≤ #{u ∈ Finset.range i | a u = x} + 1 := by
           gcongr
           exact hij1 _ hxJ.1
  simp only [hIJ, J, Finset.mem_filter] at hiI
  have hiI' := hi1j1.trans hiI.2
  rw [hc.apply_eq_card (by lia), show i ∸ 1 ∸ 1 = i ∸ 2 by lia, Nat.add_one_le_iff,
     ← not_le] at hiI'
  rcases Finset.not_subset.mp (mt Finset.card_le_card hiI') with ⟨t, htj, hti⟩
  simp only [Finset.mem_filter, Finset.mem_range] at htj hti
  simp only [htj.2, and_true, not_lt, Nat.monus_le_iff_le_add] at hti
  refine ⟨t, Finset.mem_Ico.mpr ⟨?_, htj.1⟩, htj.2.symm⟩
  by_contra
  have hti' : t = i ∸ 1 := by lia
  subst hti'
  exact hc.not_small_of_big (hc.apply_sub_one_big_of_apply_small_of_N'_lt his (by lia)) (htj.2 ▸
    (hc.apply_sub_two_small_of_apply_small_of_N'_lt his (by lia)))

variable (a)

/-- The indices, minus `n`, of small numbers appearing for the second or subsequent time at or
after `a n`. -/
def pSet (n : ℕ) : Set ℕ := {t | ∃ i ∈ Finset.Ico n (n + t), Small a (a i) ∧ a (n + t) = a i}

/-- The index, minus `n`, of the second appearance of the first small number to appear twice at
or after `a n`. This is only used for small `a n` with `N' a N + 2 < n`. -/
noncomputable def p (n : ℕ) : ℕ := sInf (pSet a n)

variable {a}

lemma nonempty_pSet (n : ℕ) : (pSet a n).Nonempty := by
  rcases hc.infinite_setOfPred_apply_eq_one.exists_gt n with ⟨i, hi1, hni⟩
  rcases hc.infinite_setOfPred_apply_eq_one.exists_gt i with ⟨j, hj1, hij⟩
  refine ⟨j ∸ n, ?_⟩
  simp only [pSet, Finset.mem_Ico, Set.mem_ofPred_eq]
  exact ⟨i, ⟨hni.le, by lia⟩, hi1 ▸ ⟨hc.small_one, hj1 ▸ (by congr; lia)⟩⟩

lemma exists_mem_Ico_small_and_apply_add_p_eq (n : ℕ) :
    ∃ i ∈ Finset.Ico n (n + p a n), Small a (a i) ∧ a (n + p a n) = a i :=
  csInf_mem (hc.nonempty_pSet _)

lemma p_pos (n : ℕ) : 0 < p a n := by
  by_contra! h
  have hn := hc.exists_mem_Ico_small_and_apply_add_p_eq n
  simp [h] at hn

lemma card_filter_apply_eq_Ico_add_p_le_one (n : ℕ) {j : ℕ} (hjs : Small a j) :
    #{i ∈ Finset.Ico n (n + p a n) | a i = j} ≤ 1 := by
  have h : IsLeast (pSet a n) (p a n) := isLeast_csInf (hc.nonempty_pSet n)
  simp only [IsLeast, pSet, Set.mem_ofPred_eq, mem_lowerBounds, forall_exists_index, and_imp,
    Finset.mem_Ico] at h
  rw [Finset.card_le_one_iff]
  intro x y hx hy
  simp only [Finset.mem_filter, Finset.mem_Ico] at hx hy
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · replace h := h.2 (y ∸ n) x hx.1.1 (by lia) (hx.2 ▸ hjs)
    rw [show n + (y ∸ n) = y by lia, hx.2, hy.2] at h
    lia
  · rfl
  · replace h := h.2 (x ∸ n) y hy.1.1 (by lia) (hy.2 ▸ hjs)
    rw [show n + (x ∸ n) = x by lia, hx.2, hy.2] at h
    lia

lemma apply_add_p_eq {n : ℕ} (hn : N' a N + 2 < n) (hs : Small a (a n)) : a (n + p a n) = a n := by
  rcases hc.exists_mem_Ico_small_and_apply_add_p_eq n with ⟨i, hiIco, his, hin⟩
  suffices i = n by rw [hin, this]
  simp only [Finset.mem_Ico] at hiIco
  by_contra hin'
  have hf (t : ℕ) (hts : Small a t) : #{x ∈ Finset.Ico i (n + p a n) | a x = t} ≤ 1 :=
    calc #{x ∈ Finset.Ico i (n + p a n) | a x = t} ≤ #{x ∈ Finset.Ico n (n + p a n) | a x = t} :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico hiIco.1 le_rfl))
      _ ≤ 1 := hc.card_filter_apply_eq_Ico_add_p_le_one _ hts
  obtain ⟨t, hti, hi2t⟩ := hc.exists_apply_sub_two_eq_of_apply_eq (j := n + p a n) (by lia)
    (by lia) his hin.symm hf
  have h1 := hc.card_filter_apply_eq_Ico_add_p_le_one n
    (hi2t ▸ hc.apply_sub_two_small_of_apply_small_of_N'_lt his (by lia))
  revert h1
  simp only [imp_false, not_le, Finset.one_lt_card_iff, Finset.mem_filter, Finset.mem_Ico, ne_eq,
    exists_and_left]
  simp only [Finset.mem_Ico] at hti
  refine ⟨i ∸ 2, ⟨⟨?_, by lia⟩, hi2t⟩, t, by lia⟩
  by_contra hi2
  have hi1 : n = i ∸ 1 := by lia
  subst hi1
  exact hc.not_small_of_big (hc.apply_sub_one_big_of_apply_small_of_N'_lt his (by lia)) hs

lemma even_p {n : ℕ} (hn : N' a N + 2 < n) (hs : Small a (a n)) : Even (p a n) := by
  have hna : n = N' a N + (n ∸ (N' a N)) := by lia
  have hs' := hc.apply_add_p_eq hn hs ▸ hs
  rw [hna, hc.small_apply_N'_add_iff_even] at hs
  nth_rw 1 [hna] at hs'
  rw [add_assoc, hc.small_apply_N'_add_iff_even] at hs'
  simpa [Nat.even_add, hs] using hs'

lemma p_le_two_mul_k {n : ℕ} (hn : N' a N + 2 < n) (hs : Small a (a n)) : p a n ≤ 2 * k a := by
  by_contra hlt
  obtain ⟨x, hx, y, hy, hxyne, hxy⟩ : ∃ x ∈ Finset.range (k a + 1), ∃ y ∈ Finset.range (k a + 1),
      x ≠ y ∧ a (n + 2 * x) = a (n + 2 * y) := by
    convert! Finset.exists_ne_map_eq_of_card_lt_of_maps_to (t := Finset.Icc 1 (k a)) ?_ ?_
    · simp
    · rintro i -
      simp only [Finset.coe_Icc, Set.mem_Icc]
      rw [← Small, hc.small_apply_add_two_mul_iff_small i (by lia)]
      simp [hs, hc.one_le_apply]
  have hs' : Small a (a (n + 2 * x)) := by rwa [hc.small_apply_add_two_mul_iff_small x (by lia)]
  have hj := hc.card_filter_apply_eq_Ico_add_p_le_one n hs'
  revert hj
  simp only [imp_false, not_le, Finset.one_lt_card_iff, Finset.mem_filter, Finset.mem_Ico, ne_eq,
    exists_and_left]
  simp only [Finset.mem_range] at hx hy
  exact ⟨n + 2 * x, by lia, n + 2 * y, by lia⟩

lemma p_apply_sub_two_le_p_apply {n : ℕ} (hn : N' a N + 4 < n) (hs : Small a (a n)) :
    p a (n ∸ 2) ≤ p a n := by
  obtain ⟨t, hti, _⟩ := hc.exists_apply_sub_two_eq_of_apply_eq (j := n + p a n) (by lia)
    ((lt_add_iff_pos_right n).mpr (hc.p_pos n)) hs
    (hc.apply_add_p_eq (by lia) hs).symm (fun _ ↦ hc.card_filter_apply_eq_Ico_add_p_le_one _)
  by_contra
  have hn2 := (hc.apply_sub_two_small_of_apply_small_of_N'_lt hs (by lia))
  have : p a n ≤ p a (n ∸ 2) ∸ 2 := by
    obtain ⟨_, _⟩ := hc.even_p (by lia) hs
    obtain ⟨_, _⟩ := hc.even_p (by lia) hn2
    lia
  have h := hc.card_filter_apply_eq_Ico_add_p_le_one (n ∸ 2) hn2
  revert h
  simp only [imp_false, not_le, Finset.one_lt_card_iff, Finset.mem_filter, Finset.mem_Ico,
    ne_eq, exists_and_left]
  simp only [Finset.mem_Ico] at hti
  exact ⟨n ∸ 2, ⟨⟨le_rfl, by lia⟩, rfl⟩, t, by lia⟩

lemma p_apply_le_p_apply_add_two {n : ℕ} (hn : N' a N + 2 < n) (hs : Small a (a n)) :
    p a n ≤ p a (n + 2) :=
  hc.p_apply_sub_two_le_p_apply (n := n + 2) (by lia)
    (hc.apply_add_two_small_of_apply_small_of_N'_le hs (by lia))

variable (a N)

lemma exists_p_eq : ∃ b c, ∀ n, b < n → p a (N' a N + 2 * n) = c := by
  let c : ℕ := sSup (Set.range (fun i ↦ p a (N' a N + 2 * (2 + i))))
  have hk : 2 * k a ∈ upperBounds (Set.range (fun i ↦ p a (N' a N + 2 * (2 + i)))) := by
    simp only [mem_upperBounds, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
    exact fun i ↦ hc.p_le_two_mul_k (by lia) (hc.small_apply_N'_add_iff_even.mpr (by simp))
  have hlec : ∀ j ∈ Set.range (fun i ↦ p a (N' a N + 2 * (2 + i))), j ≤ c :=
    fun _ hj ↦ le_csSup ⟨_, hk⟩ hj
  obtain ⟨t, ht⟩ := Set.Nonempty.csSup_mem (Set.range_nonempty _) (BddAbove.finite ⟨2 * k a, hk⟩)
  have heqc (u : ℕ) : p a (N' a N + 2 * (2 + t + u)) = c := by
    induction u with
    | zero => simpa using ht
    | succ u ih =>
      refine le_antisymm ?_ (ih ▸ ?_)
      · simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff] at hlec
        exact add_assoc _ _ (u + 1) ▸ hlec (t + (u + 1))
      · have hs : Small a (a (N' a N + 2 * (2 + t + u))) := by
          rw [hc.small_apply_N'_add_iff_even]
          simp
        convert! hc.p_apply_le_p_apply_add_two (by lia) hs using 1
  refine ⟨1 + t, c, fun n hn ↦ ?_⟩
  rw [show n = 2 + t + (n ∸ (2 + t)) by lia]
  exact heqc _

lemma exists_a_apply_add_eq : ∃ b c, 0 < c ∧ ∀ n, b < n →
    a (N' a N + 2 * n + 2 * c) = a (N' a N + 2 * n) := by
  obtain ⟨b, c', hbc'⟩ := hc.exists_p_eq a N
  have hs (n : ℕ) : Small a (a (N' a N + 2 * n)) := hc.small_apply_N'_add_iff_even.mpr (by simp)
  obtain ⟨c, hhalf⟩ := hc.even_p (by lia) (hs (b + 2))
  have hdouble : c' = 2 * c := by rw [← hbc' (b + 2) (by lia), hhalf, two_mul]
  refine ⟨b + 2, c, ?_, fun n hbn ↦ ?_⟩
  · have hpos := hc.p_pos (N' a N + 2 * (b + 2))
    lia
  · rw [← hdouble, ← hbc' n (by lia)]
    exact hc.apply_add_p_eq (by lia) (hs n)

end Condition

theorem result {a : ℕ → ℕ} {N : ℕ} (h : Condition a N) :
    EventuallyPeriodic (fun i ↦ a (2 * i)) ∨ EventuallyPeriodic (fun i ↦ a (2 * i + 1)) := by
  obtain ⟨b, c, hc, hbc⟩ := h.exists_a_apply_add_eq a N
  obtain ⟨t, _⟩ | ⟨t, _⟩ := Nat.even_or_odd (Condition.N' a N)
  · refine .inl ⟨c, t + b + 1, hc, fun m hm ↦ ?_⟩
    convert hbc (m ∸ t) (by lia) <;> lia
  · refine .inr ⟨c, t + b + 1, hc, fun m hm ↦ ?_⟩
    convert hbc (m ∸ t) (by lia) using 2 <;> lia

end Imo2024Q3
