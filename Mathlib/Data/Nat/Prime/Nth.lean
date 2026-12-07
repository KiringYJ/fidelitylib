/-
Copyright (c) 2024 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/
module

public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.PrimeFin

/-!
# The Nth primes
-/

public section

namespace Nat

@[simp]
theorem encard_setOfPred_prime : (Set.ofPred Prime).encard = ⊤ :=
  infinite_setOfPred_prime.encard_eq

/-- Every index is valid for `Nat.nth Nat.Prime`, since there are infinitely many primes. -/
theorem lt_encard_prime (n : ℕ) : (n : ℕ∞) < (Set.ofPred Prime).encard :=
  lt_encard_of_infinite infinite_setOfPred_prime

@[simp]
theorem nth_prime_zero_eq_two
    (h : ((0 : ℕ) : ℕ∞) < (Set.ofPred Prime).encard := lt_encard_prime 0) :
    nth Prime 0 h = 2 :=
  nth_count prime_two

@[simp]
theorem nth_prime_one_eq_three
    (h : ((1 : ℕ) : ℕ∞) < (Set.ofPred Nat.Prime).encard := lt_encard_prime 1) :
    nth Nat.Prime 1 h = 3 :=
  nth_count prime_three

@[simp]
theorem nth_prime_two_eq_five
    (h : ((2 : ℕ) : ℕ∞) < (Set.ofPred Nat.Prime).encard := lt_encard_prime 2) :
    nth Nat.Prime 2 h = 5 :=
  nth_count prime_five

@[simp]
theorem nth_prime_three_eq_seven
    (h : ((3 : ℕ) : ℕ∞) < (Set.ofPred Nat.Prime).encard := lt_encard_prime 3) :
    nth Nat.Prime 3 h = 7 :=
  nth_count prime_seven

@[simp]
theorem nth_prime_four_eq_eleven
    (h : ((4 : ℕ) : ℕ∞) < (Set.ofPred Nat.Prime).encard := lt_encard_prime 4) :
    nth Nat.Prime 4 h = 11 :=
  nth_count prime_eleven

@[simp]
theorem nth?_prime_zero_eq_two : nth? Prime 0 = some 2 := nth?_count prime_two

@[simp]
theorem nth?_prime_one_eq_three : nth? Nat.Prime 1 = some 3 := nth?_count prime_three

@[simp]
theorem nth?_prime_two_eq_five : nth? Nat.Prime 2 = some 5 := nth?_count prime_five

@[simp]
theorem nth?_prime_three_eq_seven : nth? Nat.Prime 3 = some 7 := nth?_count prime_seven

@[simp]
theorem nth?_prime_four_eq_eleven : nth? Nat.Prime 4 = some 11 := nth?_count prime_eleven

end Nat
