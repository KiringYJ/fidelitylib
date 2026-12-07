/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Archive.Imo.Imo2024Q3
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.PrimeCounting

/-!
# Checked and optional enumeration via `Nat.nth` and `Nat.nth?`

Regression coverage for Fidelity issue #110 verifying that:
- the zero fallback for out-of-range indices and its fallback-dependent lemmas are retired;
- `Nat.nth p n h` requires `(n : ℕ∞) < (Set.ofPred p).encard` and fails elaboration with an
  explicit obligation error when the bound cannot be met;
- `Nat.nth? p n` agrees with `some (Nat.nth p n h)` on valid indices and returns `none` exactly
  when `(Set.ofPred p).encard ≤ (n : ℕ∞)`;
- all boundary acceptance cases (`∅`, `{0}`, `{2, 5}`, and `Even`) and core laws hold.
-/

open scoped Finset

/-! ## Absence of retired fallback lemmas -/

/-- info: Unknown constant `Nat.nth_of_card_le` -/
#guard_msgs in
#check_failure Nat.nth_of_card_le

/-- info: Unknown constant `Nat.nth_eq_getD_sort` -/
#guard_msgs in
#check_failure Nat.nth_eq_getD_sort

/-- info: Unknown constant `Nat.nth_false` -/
#guard_msgs in
#check_failure Nat.nth_false

/-- info: Unknown constant `Nat.nth_of_forall_not` -/
#guard_msgs in
#check_failure Nat.nth_of_forall_not

/-- info: Unknown constant `Nat.lt_card_toFinset_of_nth_ne_zero` -/
#guard_msgs in
#check_failure Nat.lt_card_toFinset_of_nth_ne_zero

/-- info: Unknown constant `Nat.nth_mem_of_ne_zero` -/
#guard_msgs in
#check_failure Nat.nth_mem_of_ne_zero

/-- info: Unknown constant `Nat.nth_eq_zero_mono` -/
#guard_msgs in
#check_failure Nat.nth_eq_zero_mono

/-- info: Unknown constant `Nat.nth_ne_zero_anti` -/
#guard_msgs in
#check_failure Nat.nth_ne_zero_anti

/-- info: Unknown constant `Nat.nth_mem_anti` -/
#guard_msgs in
#check_failure Nat.nth_mem_anti

/-- info: Unknown constant `Nat.range_nth_subset` -/
#guard_msgs in
#check_failure Nat.range_nth_subset

/-- info: Unknown constant `Nat.subset_range_nth` -/
#guard_msgs in
#check_failure Nat.subset_range_nth

/-- info: Unknown constant `Imo2024Q3.Condition.nth_apply_eq_zero` -/
#guard_msgs in
#check_failure Imo2024Q3.Condition.nth_apply_eq_zero

/-- info: Unknown constant `Imo2024Q3.Condition.apply_nth_add_one_eq_of_lt` -/
#guard_msgs in
#check_failure Imo2024Q3.Condition.apply_nth_add_one_eq_of_lt

/-! ## Out-of-range negative elaboration regressions -/

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: `Nat.nth p n` needs a proof that `(n : ℕ∞) < (Set.ofPred p).encard`
⊢ ↑0 < {x | False}.encard
-/
#guard_msgs in
noncomputable example : ℕ := Nat.nth (fun _ => False) 0

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: `Nat.nth p n` needs a proof that `(n : ℕ∞) < (Set.ofPred p).encard`
n : ℕ
⊢ ↑n < {x | False}.encard
-/
#guard_msgs in
noncomputable example (n : ℕ) : ℕ := Nat.nth (fun _ => False) n

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: `Nat.nth p n` needs a proof that `(n : ℕ∞) < (Set.ofPred p).encard`
⊢ ↑1 < {x | x = 0}.encard
-/
#guard_msgs in
noncomputable example : ℕ := Nat.nth (· = 0) 1

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: `Nat.nth p n` needs a proof that `(n : ℕ∞) < (Set.ofPred p).encard`
⊢ ↑2 < {k | k = 2 ∨ k = 5}.encard
-/
#guard_msgs in
noncomputable example : ℕ := Nat.nth (fun k => k = 2 ∨ k = 5) 2

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: `Nat.nth p n` needs a proof that `(n : ℕ∞) < (Set.ofPred p).encard`
⊢ ↑5 < {k | k = 2 ∨ k = 5}.encard
-/
#guard_msgs in
noncomputable example : ℕ := Nat.nth (fun k => k = 2 ∨ k = 5) 5

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: `Nat.nth p n` needs a proof that `(n : ℕ∞) < (Set.ofPred p).encard`
p : ℕ → Prop
n : ℕ
⊢ ↑n < (Set.ofPred p).encard
-/
#guard_msgs in
noncomputable example (p : ℕ → Prop) (n : ℕ) : ℕ := Nat.nth p n

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: the predicate or index of `Nat.nth` is not determined; pass the index validity proof explicitly
-/
#guard_msgs in
example (p : ℕ → Prop) (n : ℕ) (h : (n : ℕ∞) < (Set.ofPred p).encard) :
    Nat.nth p _ = Nat.nth p n h := rfl

/-! ## Boundary acceptance table -/

private lemma encard_pair_two_five : (Set.ofPred fun k : ℕ => k = 2 ∨ k = 5).encard = 2 := by
  have : Set.ofPred (fun k : ℕ => k = 2 ∨ k = 5) = {2, 5} := Set.ext fun _ => by simp
  rw [this, Set.encard_pair (by decide : (2 : ℕ) ≠ 5)]

private lemma infinite_even : (Set.ofPred (Even : ℕ → Prop)).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 2 * n) ?_ ?_
  · intro a b hab
    dsimp only at hab
    omega
  · intro n
    exact ⟨n, by omega⟩

-- `S = ∅`, `n = 0`: out of range and `none`.
example : ¬ (((0 : ℕ) : ℕ∞) < (Set.ofPred fun _ : ℕ => False).encard) := by
  simp

example : Nat.nth? (fun _ => False) 0 = none := Nat.nth?_false 0

-- `S = ∅`, any `n`: out of range and `none`.
example (n : ℕ) : ¬ ((n : ℕ∞) < (Set.ofPred fun _ : ℕ => False).encard) := by
  simp

example (n : ℕ) : Nat.nth? (fun _ => False) n = none := Nat.nth?_false n

-- `S = {0}`, `n = 0` (last valid index): `0` and `some 0`.
example :
    ∃ h : ((0 : ℕ) : ℕ∞) < (Set.ofPred (· = 0)).encard, Nat.nth (· = 0) 0 h = 0 := by
  have h : ((0 : ℕ) : ℕ∞) < (Set.ofPred (· = 0)).encard := by simp
  exact ⟨h, Nat.nth_zero_of_zero (p := (· = 0)) rfl⟩

example : Nat.nth? (· = 0) 0 = some 0 := Nat.nth?_zero_of_zero rfl

-- `S = {0}`, `n = 1` (first out-of-range index): out of range and `none`.
example : ¬ (((1 : ℕ) : ℕ∞) < (Set.ofPred (· = 0)).encard) := by
  simp

example : Nat.nth? (· = 0) 1 = none := by
  rw [Nat.nth?_eq_none_iff]
  simp

-- `S = {2, 5}`, `n = 0`: `2` and `some 2`.
example :
    ∃ h : ((0 : ℕ) : ℕ∞) < (Set.ofPred fun k => k = 2 ∨ k = 5).encard,
      Nat.nth (fun k => k = 2 ∨ k = 5) 0 h = 2 := by
  have h : ((0 : ℕ) : ℕ∞) < (Set.ofPred fun k => k = 2 ∨ k = 5).encard := by
    rw [encard_pair_two_five]
    decide
  refine ⟨h, ?_⟩
  have hcount : Nat.count (fun k => k = 2 ∨ k = 5) 2 = 0 := by decide
  simpa [hcount] using
    Nat.nth_count (p := fun k => k = 2 ∨ k = 5) (n := 2) (Or.inl rfl) (h := by
      rw [hcount]
      exact h)

example : Nat.nth? (fun k => k = 2 ∨ k = 5) 0 = some 2 := by
  rw [Nat.nth?_eq_some_iff]
  decide

-- `S = {2, 5}`, `n = 1` (last valid index): `5` and `some 5`.
example :
    ∃ h : ((1 : ℕ) : ℕ∞) < (Set.ofPred fun k => k = 2 ∨ k = 5).encard,
      Nat.nth (fun k => k = 2 ∨ k = 5) 1 h = 5 := by
  have h : ((1 : ℕ) : ℕ∞) < (Set.ofPred fun k => k = 2 ∨ k = 5).encard := by
    rw [encard_pair_two_five]
    decide
  refine ⟨h, ?_⟩
  have hcount : Nat.count (fun k => k = 2 ∨ k = 5) 5 = 1 := by decide
  simpa [hcount] using
    Nat.nth_count (p := fun k => k = 2 ∨ k = 5) (n := 5) (Or.inr rfl) (h := by
      rw [hcount]
      exact h)

example : Nat.nth? (fun k => k = 2 ∨ k = 5) 1 = some 5 := by
  rw [Nat.nth?_eq_some_iff]
  decide

-- `S = {2, 5}`, `n = 2` (first out-of-range index): out of range and `none`.
example : ¬ (((2 : ℕ) : ℕ∞) < (Set.ofPred fun k => k = 2 ∨ k = 5).encard) := by
  rw [encard_pair_two_five]
  simp

example : Nat.nth? (fun k => k = 2 ∨ k = 5) 2 = none := by
  rw [Nat.nth?_eq_none_iff, encard_pair_two_five]
  rfl

-- `S = {2, 5}`, `n = 5` (beyond the first out-of-range index): out of range and `none`.
example : ¬ (((5 : ℕ) : ℕ∞) < (Set.ofPred fun k => k = 2 ∨ k = 5).encard) := by
  rw [encard_pair_two_five]
  decide

example : Nat.nth? (fun k => k = 2 ∨ k = 5) 5 = none := by
  rw [Nat.nth?_eq_none_iff, encard_pair_two_five]
  decide

-- `S = Even`, every `n`: `2 * n` and `some (2 * n)`.
private lemma nth_even_eq (n : ℕ) (h : (n : ℕ∞) < (Set.ofPred (Even : ℕ → Prop)).encard) :
    Nat.nth Even n h = 2 * n := by
  symm
  refine Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (fun k => 2 * k) ?_ ?_ ?_ h
  · intro x hx
    rcases hx with ⟨k, rfl⟩
    refine ⟨k, Nat.lt_encard_of_infinite infinite_even, ?_⟩
    dsimp only
    omega
  · intro k _
    exact ⟨k, by dsimp only; omega⟩
  · intro a _ b _ hab
    dsimp only
    omega

example (n : ℕ) :
    ∃ h : (n : ℕ∞) < (Set.ofPred (Even : ℕ → Prop)).encard, Nat.nth Even n h = 2 * n :=
  ⟨Nat.lt_encard_of_infinite infinite_even, nth_even_eq n _⟩

example (n : ℕ) : Nat.nth? Even n = some (2 * n) := by
  rw [Nat.nth?_eq_some (Nat.lt_encard_of_infinite infinite_even), nth_even_eq]

/-! ## Required laws and migrated consumers -/

-- Agreement on valid indices, exact absence, and default discharger from local hypotheses.
example (p : ℕ → Prop) (n : ℕ) (h : (n : ℕ∞) < (Set.ofPred p).encard) :
    Nat.nth? p n = some (Nat.nth p n) :=
  Nat.nth?_eq_some h

example (p : ℕ → Prop) (n : ℕ) :
    Nat.nth? p n = none ↔ (Set.ofPred p).encard ≤ (n : ℕ∞) :=
  Nat.nth?_eq_none_iff

example (p : ℕ → Prop) (n : ℕ) (h : (n : ℕ∞) < (Set.ofPred p).encard) : p (Nat.nth p n) :=
  Nat.nth_mem h

example (p : ℕ → Prop) [DecidablePred p] (n k : ℕ) :
    Nat.nth? p n = some k ↔ p k ∧ Nat.count p k = n :=
  Nat.nth?_eq_some_iff

example (p : ℕ → Prop) [DecidablePred p] (n : ℕ) (h : (n : ℕ∞) < (Set.ofPred p).encard) :
    Nat.count p (Nat.nth p n h) = n :=
  Nat.count_nth h

-- Inverse, strict increase, exact image, and zero characterization.
example (p : ℕ → Prop) [DecidablePred p] {k : ℕ} (hk : p k) :
    Nat.nth p (Nat.count p k) (Nat.count_lt_encard hk) = k :=
  Nat.nth_count hk

example (p : ℕ → Prop) :
    Set.range (fun n : {n : ℕ // (n : ℕ∞) < (Set.ofPred p).encard} => Nat.nth p n.1 n.2) =
      Set.ofPred p :=
  Nat.range_nth

example (p : ℕ → Prop) : Option.some ⁻¹' Set.range (Nat.nth? p) = Set.ofPred p :=
  Nat.preimage_some_range_nth?

example (p : ℕ → Prop) (n : ℕ) (h : (n : ℕ∞) < (Set.ofPred p).encard) :
    Nat.nth p n h = 0 ↔ p 0 ∧ n = 0 :=
  Nat.nth_eq_zero h

example (p : ℕ → Prop) (n : ℕ) : Nat.nth? p n = some 0 ↔ p 0 ∧ n = 0 :=
  Nat.nth?_eq_some_zero

-- Agreement with `Finset.orderEmbOfFin` and `Nat.Subtype.orderIsoOfNat`.
example (p : ℕ → Prop) (hf : (Set.ofPred p).Finite) {n : ℕ} (hn : n < #hf.toFinset) :
    Nat.nth p n (Nat.lt_encard_of_lt_card hf hn) = hf.toFinset.orderEmbOfFin rfl ⟨n, hn⟩ :=
  Nat.nth_eq_orderEmbOfFin hf hn

example (p : ℕ → Prop) (hi : (Set.ofPred p).Infinite) (n : ℕ) :
    Nat.nth p n = @Nat.Subtype.orderIsoOfNat (Set.ofPred p) hi.to_subtype n :=
  Nat.nth_apply_eq_orderIsoOfNat hi n

-- Pointwise count comparison on valid indices and full Galois connection in the infinite case.
example (p : ℕ → Prop) [DecidablePred p] (a n : ℕ) (h : (n : ℕ∞) < (Set.ofPred p).encard) :
    Nat.count p a ≤ n ↔ a ≤ Nat.nth p n h :=
  Nat.count_le_iff_le_nth h

example (p : ℕ → Prop) [DecidablePred p] (hi : (Set.ofPred p).Infinite) :
    GaloisConnection (Nat.count p) fun n => Nat.nth p n (Nat.lt_encard_of_infinite hi) :=
  Nat.gc_count_nth hi

-- Prime enumeration and prime counting consumers.
example : Nat.nth Nat.Prime 0 (Nat.lt_encard_prime 0) = 2 := Nat.nth_prime_zero_eq_two
example : Nat.nth Nat.Prime 4 (Nat.lt_encard_prime 4) = 11 := Nat.nth_prime_four_eq_eleven
example : Nat.nth? Nat.Prime 0 = some 2 := Nat.nth?_prime_zero_eq_two
example (n : ℕ) : Nat.primeCounting' (Nat.nth Nat.Prime n (Nat.lt_encard_prime n)) = n :=
  Nat.primeCounting'_nth_eq n
example (n : ℕ) : n + 2 ≤ Nat.nth Nat.Prime n (Nat.lt_encard_prime n) :=
  Nat.add_two_le_nth_prime n
example (n : ℕ) : (Nat.nth Nat.Prime n (Nat.lt_encard_prime n)).Prime :=
  Nat.prime_nth_prime n
