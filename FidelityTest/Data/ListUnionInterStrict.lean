/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Intervals
import Mathlib.Data.List.Lattice
import Mathlib.Data.List.Perm.Lattice
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Nat.PrimeFin

/-!
# Retirement of `Union (List α)` and `Inter (List α)` instances

Regression coverage for issue #222 verifying that:
1. Under a fresh import (including with `Multiset` and `Finset` in scope), `Union (List _)` and
   `Inter (List _)` instance synthesis and `∪` / `∩` notation on `List` are rejected.
2. Named `List.union` and `List.inter` remain available, preserve list order and duplicates, and
   retain `simp`/`grind` and permutation laws without depending on the retired instances.
3. `Multiset` and `Finset` `∪` / `∩` operations and laws remain intact.
-/

/-! ## Rejection of `Union (List _)` and `Inter (List _)` synthesis and notation -/

/-- error: failed to synthesize
  Union (List ℕ)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs in
#synth Union (List ℕ)

/-- error: failed to synthesize
  Inter (List ℕ)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs in
#synth Inter (List ℕ)

/-- error: failed to synthesize
  Union (List Bool)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs in
#synth Union (List Bool)

/-- error: failed to synthesize
  Inter (List Bool)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs in
#synth Inter (List Bool)

/-- info: failed to synthesize instance of type class
  Inter (List ℕ)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
#check_failure ([1, 1] : List ℕ) ∩ [1]

/-- info: failed to synthesize instance of type class
  Union (List Bool)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
#check_failure ([true] : List Bool) ∪ [false]

/-- error: failed to synthesize instance of type class
  Union (List Bool)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
example : List Bool :=
  letI : BEq Bool := ⟨fun _ _ => true⟩
  ([true] : List Bool) ∪ [false]

/-- error: failed to synthesize instance of type class
  Inter (List ℕ)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
---
error: cannot evaluate code because 'sorryAx' uses 'sorry' and/or contains errors -/
#guard_msgs in
#guard (([1, 1] : List ℕ) ∩ [1]) == [1, 1]

/-- error: failed to synthesize instance of type class
  Union (List ℕ)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
example (l₁ l₂ : List ℕ) : List ℕ := l₁ ∪ l₂

/-- error: failed to synthesize instance of type class
  Inter (List ℕ)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
example (l₁ l₂ : List ℕ) : List ℕ := l₁ ∩ l₂

/-! ## Named `List.union` and `List.inter` preserve order, duplicates, and explicit `BEq` -/

example : ([1, 1] : List ℕ).inter [1] = [1, 1] := rfl
example : ([1] : List ℕ).inter [1, 1] = [1] := rfl
example : ([0, 0, 1, 2, 2, 3] : List ℕ).inter [4, 3, 3, 0] = [0, 0, 3] := rfl

example : ([0, 0, 1, 2, 2, 3] : List ℕ).union [4, 3, 3, 0] = [1, 2, 4, 3, 3, 0] := rfl
example : ([1, 2] : List ℕ).union [2, 2, 3] = [1, 2, 2, 3] := rfl
example : ([true] : List Bool).union [false] = [true, false] := rfl

-- Named `List.union` explicitly depends on the supplied `BEq` dictionary.
example : @List.union Bool ⟨fun _ _ => true⟩ [true] [false] = [false] := rfl

/-! ## Named-operation `simp`, `grind`, permutation, and bridge laws -/

example {α : Type*} [BEq α] (l : List α) : ([] : List α).union l = l := by simp
example {α : Type*} [BEq α] (a : α) (l₁ l₂ : List α) :
    (a :: l₁).union l₂ = (l₁.union l₂).insert a := by simp
example {α : Type*} [BEq α] [LawfulBEq α] {x : α} {l₁ l₂ : List α} :
    x ∈ l₁.union l₂ ↔ x ∈ l₁ ∨ x ∈ l₂ := by simp
example {α : Type*} [BEq α] [LawfulBEq α] {x : α} {l₁ l₂ : List α} :
    x ∈ l₁.union l₂ ↔ x ∈ l₁ ∨ x ∈ l₂ := by grind

example {α : Type*} [BEq α] [LawfulBEq α] {x : α} {l₁ l₂ : List α} :
    x ∈ l₁.inter l₂ ↔ x ∈ l₁ ∧ x ∈ l₂ := by simp
example {α : Type*} [BEq α] [LawfulBEq α] {x : α} {l₁ l₂ : List α} :
    x ∈ l₁.inter l₂ ↔ x ∈ l₁ ∧ x ∈ l₂ := by grind

example {α : Type*} [DecidableEq α] (l : List α) : ([] : List α).inter l = [] := by simp
example {α : Type*} [DecidableEq α] (l : List α) : l.inter [] = [] := by simp
example {α : Type*} [DecidableEq α] (a : α) (l₁ l₂ : List α) :
    (a :: l₁).inter l₂ = if a ∈ l₂ then a :: l₁.inter l₂ else l₁.inter l₂ := by grind

example {α : Type*} [BEq α] [LawfulBEq α] {l₁ l₂ t₁ t₂ : List α}
    (p₁ : l₁.Perm l₂) (p₂ : t₁.Perm t₂) : (l₁.union t₁).Perm (l₂.union t₂) :=
  p₁.union_congr p₂

example {α : Type*} [BEq α] [LawfulBEq α] {l₁ l₂ t₁ t₂ : List α}
    (p₁ : l₁.Perm l₂) (p₂ : t₁.Perm t₂) : (l₁.inter t₁).Perm (l₂.inter t₂) :=
  p₁.inter_congr p₂

example {α : Type*} [BEq α] [LawfulBEq α] (l₁ : List α) {l₂ : List α} (h : l₂.Nodup) :
    (l₁.union l₂).Nodup :=
  h.union l₁

example {α : Type*} [BEq α] {l₁ : List α} (l₂ : List α) (h : l₁.Nodup) :
    (l₁.inter l₂).Nodup :=
  h.inter l₂

example {α : Type*} [DecidableEq α] (l₁ l₂ : List α) :
    (l₁ ++ l₂).dedup = l₁.union l₂.dedup :=
  List.dedup_append l₁ l₂

example {α : Type*} [DecidableEq α] {xs ys : List α} (h : xs.Disjoint ys) :
    xs.union ys = xs.dedup ++ ys :=
  h.union_eq

example (n m l : ℕ) : (List.Ico n m).inter (List.Ico m l) = [] :=
  List.Ico.inter_consecutive n m l

example {a b : ℕ} (hab : a.Coprime b) (p : ℕ) :
    p ∈ (a * b).primeFactorsList ↔ p ∈ a.primeFactorsList.union b.primeFactorsList :=
  Nat.mem_primeFactorsList_mul_of_coprime hab p

/-! ## `Multiset` and `Finset` `∪` / `∩` laws remain intact -/

section MultisetLaws

variable {α : Type*} [DecidableEq α] (s t u : Multiset α)

example : s ∪ t = t ∪ s := Multiset.union_comm s t
example : (s ∪ t) ∪ u = s ∪ (t ∪ u) := sup_assoc s t u
example : s ∪ s = s := sup_idem s

example : s ∩ t = t ∩ s := Multiset.inter_comm s t
example : (s ∩ t) ∩ u = s ∩ (t ∩ u) := inf_assoc s t u
example : s ∩ s = s := inf_idem s

example (a : α) : (s ∪ t).count a = max (s.count a) (t.count a) := Multiset.count_union a s t
example (a : α) : (s ∩ t).count a = min (s.count a) (t.count a) := Multiset.count_inter a s t
example (a : α) : a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t := Multiset.mem_union
example (a : α) : a ∈ s ∩ t ↔ a ∈ s ∧ a ∈ t := Multiset.mem_inter

example (l₁ l₂ : List α) : Multiset.ndunion (l₁ : Multiset α) l₂ = (l₁.union l₂ : List α) :=
  Multiset.coe_ndunion l₁ l₂

example (l₁ l₂ : List α) : Multiset.ndinter (l₁ : Multiset α) l₂ = (l₁.inter l₂ : List α) :=
  Multiset.coe_ndinter l₁ l₂

example (h : s.Nodup) : s.ndunion t = s ∪ t := Multiset.ndunion_eq_union h
example (h : s.Nodup) : s.ndinter t = s ∩ t := Multiset.ndinter_eq_inter h

example : (s ∪ t).toFinset = s.toFinset ∪ t.toFinset := Multiset.toFinset_union s t
example : (s ∩ t).toFinset = s.toFinset ∩ t.toFinset := Multiset.toFinset_inter s t

example : (([1, 1] : List ℕ) : Multiset ℕ) ∩ ([1] : List ℕ) = ({1} : Multiset ℕ) := by decide
example : (([1] : List ℕ) : Multiset ℕ) ∩ ([1, 1] : List ℕ) = ({1} : Multiset ℕ) := by decide

end MultisetLaws

section FinsetLaws

variable {α : Type*} [DecidableEq α] (s t u : Finset α)

example : s ∪ t = t ∪ s := Finset.union_comm s t
example : (s ∪ t) ∪ u = s ∪ (t ∪ u) := Finset.union_assoc s t u
example : s ∪ s = s := Finset.union_self s

example : s ∩ t = t ∩ s := Finset.inter_comm s t
example : (s ∩ t) ∩ u = s ∩ (t ∩ u) := Finset.inter_assoc s t u
example : s ∩ s = s := Finset.inter_self s

example : s ∪ (t ∩ u) = (s ∪ t) ∩ (s ∪ u) := Finset.union_inter_distrib_left s t u
example : s ∩ (t ∪ u) = (s ∩ t) ∪ (s ∩ u) := Finset.inter_union_distrib_left s t u
example (a : α) : a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t := Finset.mem_union
example (a : α) : a ∈ s ∩ t ↔ a ∈ s ∧ a ∈ t := Finset.mem_inter
example : (s ∪ t).card + (s ∩ t).card = s.card + t.card := Finset.card_union_add_card_inter s t

example (l l' : List α) : (l.union l').toFinset = l.toFinset ∪ l'.toFinset :=
  List.toFinset_union l l'

example (l l' : List α) : (l.inter l').toFinset = l.toFinset ∩ l'.toFinset :=
  List.toFinset_inter l l'

example : ([1, 1] : List ℕ).toFinset ∩ [1].toFinset = {1} := by decide
example : ([1] : List ℕ).toFinset ∩ [1, 1].toFinset = {1} := by decide

end FinsetLaws
