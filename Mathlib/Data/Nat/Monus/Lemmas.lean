/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.Data.Nat.Monus

/-!
# Lemmas for natural monus

Order and arithmetic laws for the natural monus, including monus by one.
These lemmas extend the residual and cancellation laws in `Mathlib.Data.Nat.Monus`.
-/

public section

namespace Nat

attribute [grind =] monus_eq

grind_pattern monus_cases => a ∸ b

/-! ### Order -/

theorem monus_le (n m : ℕ) : n ∸ m ≤ n := Nat.sub_le n m

theorem monus_le_self {a b : ℕ} : a ∸ b ≤ a := monus_le a b

theorem monus_le_iff_le_add {a b c : ℕ} : a ∸ b ≤ c ↔ a ≤ c + b := by
  rw [monus_le_iff, Nat.add_comm b c]

theorem monus_le_of_le_add {a b c : ℕ} (h : a ≤ c + b) : a ∸ b ≤ c := Nat.sub_le_of_le_add h

theorem le_add_of_monus_le {a b c : ℕ} (h : a ∸ b ≤ c) : a ≤ c + b := Nat.le_add_of_sub_le h

theorem le_add_monus {a b : ℕ} : a ≤ b + (a ∸ b) := monus_le_iff.mp (Nat.le_refl _)

theorem le_monus_add {a b : ℕ} : a ≤ a ∸ b + b := monus_le_iff_le_add.mp (Nat.le_refl _)

theorem monus_le_iff_monus_le {a b c : ℕ} : a ∸ b ≤ c ↔ a ∸ c ≤ b :=
  monus_le_iff.trans monus_le_iff_le_add.symm

theorem monus_le_monus {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) : a ∸ d ≤ b ∸ c :=
  Nat.le_trans (monus_le_monus_left hcd a) (monus_le_monus_right hab c)

theorem monus_le_monus_iff_right {k m n : ℕ} (h : k ≤ m) : n ∸ k ≤ m ∸ k ↔ n ≤ m :=
  Nat.sub_le_sub_iff_right h

theorem le_of_monus_le_monus_right {n m k : ℕ} (hkm : k ≤ m) (h : n ∸ k ≤ m ∸ k) : n ≤ m :=
  (monus_le_monus_iff_right hkm).mp h

theorem monus_le_monus_iff_left {n m k : ℕ} (h : n ≤ k) : k ∸ m ≤ k ∸ n ↔ n ≤ m :=
  Nat.sub_le_sub_iff_left h

theorem monus_lt_of_lt {a b c : ℕ} (h : a < c) : a ∸ b < c := Nat.sub_lt_of_lt h

theorem monus_lt_of_pos_le {a b : ℕ} (h₀ : 0 < a) (h₁ : a ≤ b) : b ∸ a < b :=
  Nat.sub_lt_of_pos_le h₀ h₁

theorem monus_lt_succ (a b : ℕ) : a ∸ b < a.succ := Nat.sub_lt_succ a b

theorem monus_lt_add_one (a b : ℕ) : a ∸ b < a + 1 := Nat.sub_lt_add_one a b

theorem monus_le_succ_monus (a i : ℕ) : a ∸ i ≤ a.succ ∸ i := Nat.sub_le_succ_sub a i

theorem succ_monus {m n : ℕ} (h : n ≤ m) : m.succ ∸ n = (m ∸ n).succ := Nat.succ_sub h

theorem monus_succ_lt_self (a i : ℕ) (h : i < a) : a ∸ (i + 1) < a ∸ i :=
  Nat.sub_succ_lt_self a i h

theorem monus_lt_monus_iff_left_of_le {a b c : ℕ} (h : b ≤ a) : a ∸ b < a ∸ c ↔ c < b := by
  rw [← Nat.not_le, ← Nat.not_le, monus_le_monus_iff_left h]

theorem lt_monus_iff_add_lt {a b c : ℕ} : a < c ∸ b ↔ a + b < c := Nat.lt_sub_iff_add_lt

theorem lt_monus_of_add_lt {a b c : ℕ} (h : a + b < c) : a < c ∸ b := Nat.lt_sub_of_add_lt h

theorem lt_monus_of_add_lt_left {a b c : ℕ} (h : a + b < c) : b < c ∸ a :=
  lt_monus_iff.mpr h

theorem add_lt_of_lt_monus {a b c : ℕ} (h : a < c ∸ b) : a + b < c := Nat.add_lt_of_lt_sub h

theorem add_lt_of_lt_monus' {a b c : ℕ} (h : b < c ∸ a) : a + b < c := Nat.add_lt_of_lt_sub' h

theorem le_monus_of_add_le {a b c : ℕ} (h : a + b ≤ c) : a ≤ c ∸ b := Nat.le_sub_of_add_le h

theorem le_monus_of_add_le' {n k m : ℕ} (h : m + n ≤ k) : n ≤ k ∸ m := Nat.le_sub_of_add_le' h

theorem le_monus_iff_add_le {k m n : ℕ} (h : k ≤ m) : n ≤ m ∸ k ↔ n + k ≤ m :=
  Nat.le_sub_iff_add_le h

theorem le_monus_iff_add_le' {k m n : ℕ} (h : k ≤ m) : n ≤ m ∸ k ↔ k + n ≤ m :=
  Nat.le_sub_iff_add_le' h

theorem add_le_of_le_monus {a b c : ℕ} (hle : b ≤ c) (h : a ≤ c ∸ b) : a + b ≤ c :=
  Nat.add_le_of_le_sub hle h

theorem add_le_of_le_monus' {n k m : ℕ} (h : m ≤ k) (h₂ : n ≤ k ∸ m) : m + n ≤ k :=
  Nat.add_le_of_le_sub' h h₂

theorem monus_lt_iff_lt_add {a b c : ℕ} (hba : b ≤ a) : a ∸ b < c ↔ a < c + b :=
  Nat.sub_lt_iff_lt_add hba

theorem monus_lt_iff_lt_add' {a b c : ℕ} (hba : b ≤ a) : a ∸ b < c ↔ a < b + c :=
  Nat.sub_lt_iff_lt_add' hba

theorem monus_lt_left_of_lt_add {n k m : ℕ} (H : n ≤ k) (h : k < n + m) : k ∸ n < m :=
  Nat.sub_lt_left_of_lt_add H h

theorem monus_lt_right_of_lt_add {n k m : ℕ} (hle : n ≤ k) (h : k < m + n) : k ∸ n < m :=
  (monus_lt_iff_lt_add hle).mpr h

/-! ### Zero and positivity -/

@[simp] theorem monus_eq_zero_of_le {n m : ℕ} (h : n ≤ m) : n ∸ m = 0 := Nat.sub_eq_zero_of_le h

theorem le_of_monus_eq_zero {n m : ℕ} (h : n ∸ m = 0) : n ≤ m := Nat.le_of_sub_eq_zero h

theorem monus_self_add (n m : ℕ) : n ∸ (n + m) = 0 := Nat.sub_self_add n m

theorem monus_pos_iff_lt {n m : ℕ} : 0 < n ∸ m ↔ m < n := Nat.sub_pos_iff_lt

theorem monus_pos_iff_not_le {a b : ℕ} : 0 < a ∸ b ↔ ¬ a ≤ b :=
  monus_pos_iff_lt.trans Nat.not_le.symm

theorem monus_pos_of_lt {m n : ℕ} (h : m < n) : 0 < n ∸ m := Nat.sub_pos_of_lt h

theorem zero_lt_monus_of_lt {i a : ℕ} (h : i < a) : 0 < a ∸ i := Nat.zero_lt_sub_of_lt h

theorem lt_of_monus_pos {n m : ℕ} (h : 0 < n ∸ m) : m < n := Nat.lt_of_sub_pos h

theorem monus_ne_zero_iff_lt {n m : ℕ} : n ∸ m ≠ 0 ↔ m < n := Nat.sub_ne_zero_iff_lt

theorem monus_ne_zero_of_lt {a b : ℕ} (h : a < b) : b ∸ a ≠ 0 := Nat.sub_ne_zero_of_lt h

theorem lt_of_monus_ne_zero {n m : ℕ} (h : n ∸ m ≠ 0) : m < n := Nat.lt_of_sub_ne_zero h

theorem lt_of_monus_eq_succ {m n l : ℕ} (h : m ∸ n = l.succ) : n < m := Nat.lt_of_sub_eq_succ h

/-! ### Addition and multiplication -/

theorem add_monus_assoc {m k : ℕ} (h : k ≤ m) (n : ℕ) : n + m ∸ k = n + (m ∸ k) :=
  Nat.add_sub_assoc h n

theorem monus_add_comm {n m k : ℕ} (h : k ≤ n) : n + m ∸ k = n ∸ k + m := Nat.sub_add_comm h

theorem monus_add_eq_add_monus {a b c : ℕ} (h : b ≤ a) : a ∸ b + c = a + c ∸ b :=
  (monus_add_comm h).symm

theorem monus_monus_assoc {a b c : ℕ} (hba : b ≤ a) (hcb : c ≤ b) :
    a ∸ (b ∸ c) = a ∸ b + c := by
  calc
    a ∸ (b ∸ c) = (a + c ∸ c) ∸ (b ∸ c) := by rw [add_monus_cancel_right]
    _ = a + c ∸ (c + (b ∸ c)) := monus_monus _ _ _
    _ = a + c ∸ b := by rw [add_monus_cancel_of_le hcb]
    _ = a ∸ b + c := monus_add_comm hba

theorem add_monus_le_assoc {a b c : ℕ} : a + b ∸ c ≤ a + (b ∸ c) := by
  apply monus_le_iff.mpr
  rw [← Nat.add_assoc, Nat.add_comm c a, Nat.add_assoc]
  exact Nat.add_le_add_left le_add_monus _

theorem monus_le_monus_add_monus {a b c : ℕ} : a ∸ c ≤ a ∸ b + (b ∸ c) := by
  apply monus_le_iff.mpr
  rw [Nat.add_comm (a ∸ b) (b ∸ c), ← Nat.add_assoc]
  exact Nat.le_trans le_add_monus (Nat.add_le_add_right le_add_monus _)

theorem monus_right_comm (m n k : ℕ) : m ∸ n ∸ k = m ∸ k ∸ n := Nat.sub_right_comm m n k

theorem add_monus_add_left (k n m : ℕ) : k + n ∸ (k + m) = n ∸ m := Nat.add_sub_add_left k n m

theorem add_monus_add_right (n k m : ℕ) : n + k ∸ (m + k) = n ∸ m := Nat.add_sub_add_right n k m

theorem monus_add_eq (a b c : ℕ) : a ∸ (b + c) = a ∸ b ∸ c := Nat.sub_add_eq a b c

theorem add_monus_monus_cancel {a b c : ℕ} (h : c ≤ a) : a + b ∸ (a ∸ c) = b + c :=
  Nat.add_sub_sub_cancel h

theorem monus_add_monus_cancel {a b c : ℕ} (hab : b ≤ a) (hcb : c ≤ b) : a ∸ b + (b ∸ c) = a ∸ c :=
  Nat.sub_add_sub_cancel hab hcb

theorem monus_monus_monus_cancel_right {a b c : ℕ} (h : c ≤ b) : a ∸ c ∸ (b ∸ c) = a ∸ b :=
  Nat.sub_sub_sub_cancel_right h

@[simp] theorem monus_add_min_cancel (n m : ℕ) : n ∸ m + min n m = n := Nat.sub_add_min_cancel n m

theorem monus_add_eq_max (a b : ℕ) : a ∸ b + b = max a b := Nat.sub_add_eq_max a b

theorem monus_monus_eq_min (a b : ℕ) : a ∸ (a ∸ b) = min a b := Nat.sub_sub_eq_min a b

theorem monus_monus_le {a b : ℕ} : a ∸ (a ∸ b) ≤ b := by
  rw [monus_monus_eq_min]
  exact Nat.min_le_right _ _

theorem monus_eq_monus_min (n m : ℕ) : n ∸ m = n ∸ min n m := Nat.sub_eq_sub_min n m

theorem monus_min_monus_left (a b c : ℕ) : min (a ∸ b) (a ∸ c) = a ∸ max b c :=
  Nat.sub_min_sub_left a b c

theorem monus_min_monus_right (a b c : ℕ) : min (a ∸ c) (b ∸ c) = min a b ∸ c :=
  Nat.sub_min_sub_right a b c

theorem monus_max_monus_left (a b c : ℕ) : max (a ∸ b) (a ∸ c) = a ∸ min b c :=
  Nat.sub_max_sub_left a b c

theorem monus_max_monus_right (a b c : ℕ) : max (a ∸ c) (b ∸ c) = max a b ∸ c :=
  Nat.sub_max_sub_right a b c

theorem eq_add_of_monus_eq {a b c : ℕ} (hle : b ≤ a) (h : a ∸ b = c) : a = c + b :=
  Nat.eq_add_of_sub_eq hle h

theorem monus_eq_of_eq_add {a b c : ℕ} (h : a = c + b) : a ∸ b = c := Nat.sub_eq_of_eq_add h

theorem monus_eq_of_eq_add' {a b c : ℕ} (h : a = b + c) : a ∸ b = c := Nat.sub_eq_of_eq_add' h

theorem eq_monus_of_add_eq {a b c : ℕ} (h : c + b = a) : c = a ∸ b := Nat.eq_sub_of_add_eq h

theorem eq_monus_of_add_eq' {a b c : ℕ} (h : b + c = a) : c = a ∸ b := Nat.eq_sub_of_add_eq' h

theorem monus_eq_iff_eq_add_right {b a c : ℕ} (h : b ≤ a) : a ∸ b = c ↔ a = c + b :=
  Nat.sub_eq_iff_eq_add h

theorem mul_monus (n m k : ℕ) : n * (m ∸ k) = n * m ∸ n * k := Nat.mul_sub n m k

theorem monus_mul (n m k : ℕ) : (n ∸ m) * k = n * k ∸ m * k := Nat.sub_mul n m k

theorem mul_monus_one (n m : ℕ) : n * (m ∸ 1) = n * m ∸ n := Nat.mul_sub_one n m

theorem monus_one_mul (n m : ℕ) : (n ∸ 1) * m = n * m ∸ m := Nat.sub_one_mul n m

/-! ### Divisibility and remainders -/

theorem dvd_monus {k m n : ℕ} (hm : k ∣ m) (hn : k ∣ n) : k ∣ m ∸ n :=
  Nat.dvd_sub hm hn

theorem dvd_monus_mod {n : ℕ} (k : ℕ) : n ∣ k ∸ k % n :=
  Nat.dvd_sub_mod k

theorem mod_eq_monus_mod {a b : ℕ} (h : b ≤ a) : a % b = (a ∸ b) % b :=
  Nat.mod_eq_sub_mod h

theorem monus_mod_eq_zero_of_mod_eq {m k n : ℕ} (h : m % k = n % k) : (m ∸ n) % k = 0 :=
  Nat.sub_mod_eq_zero_of_mod_eq h

theorem monus_mul_mod {x k n : ℕ} (h : n * k ≤ x) : (x ∸ n * k) % n = x % n :=
  Nat.sub_mul_mod h

theorem monus_mod_add_mod_cancel (a b : ℕ) [NeZero a] : a ∸ b % a + b % a = a :=
  Nat.sub_mod_add_mod_cancel a b

theorem gcd_self_monus_left {m n : ℕ} (h : n ≤ m) : (m ∸ n).gcd m = n.gcd m :=
  Nat.gcd_self_sub_left h

theorem gcd_self_monus_right {m n : ℕ} (h : n ≤ m) : m.gcd (m ∸ n) = m.gcd n :=
  Nat.gcd_self_sub_right h

/-! ### Monus by one -/

theorem zero_monus_one : (0 : ℕ) ∸ 1 = 0 := zero_monus 1

theorem add_one_monus_one (n : ℕ) : n + 1 ∸ 1 = n := succ_monus_one n

theorem add_succ_monus_one (m n : ℕ) : m + n.succ ∸ 1 = m + n := by
  rw [Nat.add_succ, succ_monus_one]

theorem succ_add_monus_one (n m : ℕ) : m.succ + n ∸ 1 = m + n := by
  rw [Nat.succ_add, succ_monus_one]

theorem succ_monus_one_of_pos {n : ℕ} (h : 0 < n) : (n ∸ 1).succ = n := monus_add_cancel_of_le h

theorem succ_monus_one_of_ne_zero {a : ℕ} (h : a ≠ 0) : (a ∸ 1).succ = a :=
  succ_monus_one_of_pos (Nat.pos_of_ne_zero h)

theorem monus_one_add_one {a : ℕ} (h : a ≠ 0) : a ∸ 1 + 1 = a := succ_monus_one_of_ne_zero h

theorem monus_one_add_one_eq_of_pos {n : ℕ} (h : 0 < n) : n ∸ 1 + 1 = n :=
  succ_monus_one_of_pos h

theorem monus_one_eq_of_eq_succ {m n : ℕ} (H : m = n.succ) : m ∸ 1 = n := monus_eq_of_eq_add H

@[simp] theorem monus_one_eq_succ_iff {n m : ℕ} : n ∸ 1 = m + 1 ↔ n = m + 2 := by
  cases n with
  | zero => simp
  | succ n => rw [succ_monus_one, Nat.succ.injEq]

theorem monus_one_eq_self {n : ℕ} : n ∸ 1 = n ↔ n = 0 := by
  cases n <;> simp

theorem monus_one_ne_self {a : ℕ} (h : a ≠ 0) : a ∸ 1 ≠ a := fun h' => h (monus_one_eq_self.mp h')

theorem monus_one_cancel {a b : ℕ} (h₁ : 0 < a) (h₂ : 0 < b) (h₃ : a ∸ 1 = b ∸ 1) : a = b :=
  calc
    a = a ∸ 1 + 1 := (monus_one_add_one_eq_of_pos h₁).symm
    _ = b ∸ 1 + 1 := congrArg (· + 1) h₃
    _ = b := monus_one_add_one_eq_of_pos h₂

theorem monus_one_lt {n : ℕ} (h : n ≠ 0) : n ∸ 1 < n :=
  monus_lt (Nat.pos_of_ne_zero h) Nat.zero_lt_one

theorem monus_one_lt_self {a : ℕ} (h : 0 < a) : a ∸ 1 < a := monus_lt h Nat.zero_lt_one

theorem monus_one_lt_of_lt {n m : ℕ} (h : m < n) : n ∸ 1 < n :=
  monus_one_lt_self (Nat.lt_of_le_of_lt (Nat.zero_le m) h)

theorem monus_one_lt_of_le {a b : ℕ} (h₀ : 0 < a) (h₁ : a ≤ b) : a ∸ 1 < b :=
  Nat.lt_of_lt_of_le (monus_one_lt_self h₀) h₁

theorem monus_one_le (n : ℕ) : n ∸ 1 ≤ n := monus_le n 1

theorem monus_one_le_monus_one {n m : ℕ} (h : n ≤ m) : n ∸ 1 ≤ m ∸ 1 := monus_le_monus_right h 1

theorem monus_one_lt_monus_one {n m : ℕ} (h₁ : n ≠ 0) (h₂ : n < m) : n ∸ 1 < m ∸ 1 :=
  (monus_lt_monus_iff_right (Nat.pos_of_ne_zero h₁)).mpr h₂

theorem monus_one_le_iff {n m : ℕ} : n ∸ 1 ≤ m ↔ n ≤ m.succ := monus_le_iff_le_add

theorem monus_one_le_of_le_succ {n m : ℕ} (h : n ≤ m.succ) : n ∸ 1 ≤ m := monus_one_le_iff.mpr h

theorem le_monus_one_of_lt {a b : ℕ} (h : a < b) : a ≤ b ∸ 1 := le_monus_of_add_le h

theorem le_monus_one_iff_lt {m n : ℕ} (h : 0 < m) : n ≤ m ∸ 1 ↔ n < m := le_monus_iff_add_le h

theorem lt_monus_one_iff {n m : ℕ} : n < m ∸ 1 ↔ n.succ < m := lt_monus_iff_add_lt

theorem lt_monus_one_of_succ_lt {n m : ℕ} (h : n.succ < m) : n < m ∸ 1 := lt_monus_one_iff.mpr h

theorem le_of_monus_one_lt {n m : ℕ} (h : m ∸ 1 < n) : m ≤ n :=
  Nat.not_lt.mp fun h' => Nat.not_lt_of_ge (le_monus_one_of_lt h') h

theorem lt_iff_le_monus_one {m n : ℕ} (h : 0 < n) : m < n ↔ m ≤ n ∸ 1 :=
  (le_monus_one_iff_lt h).symm

theorem monus_one_monus (n m : ℕ) : n ∸ 1 ∸ m = (n ∸ m) ∸ 1 := monus_right_comm n 1 m

end Nat
