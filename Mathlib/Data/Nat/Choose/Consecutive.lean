/-
Copyright (c) 2026 Adam Kiezun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adam Kiezun
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Binomial coefficients and consecutive products

This file contains results relating divisibility of binomial coefficients to divisibility of
consecutive products.
-/

public section

namespace Nat

namespace Prime

variable {p k n : ℕ}

lemma dvd_choose_add_sub_one_iff (hp : Prime p) (hpn : n < p) :
    p ∣ choose (k + n ∸ 1) n ↔ ∃ i < n, p ∣ k + i := by
  rw [← hp.dvd_ascFactorial_iff, Nat.ascFactorial_eq_factorial_mul_choose']
  exact ⟨fun h => dvd_mul_of_dvd_right h (n !),
    fun h => (hp.coprime_factorial_of_lt hpn).dvd_of_dvd_mul_left h⟩

lemma dvd_choose_iff (hp : Prime p) (hpn : n < p) (hnk : n ≤ k) :
    p ∣ choose k n ↔ ∃ i < n, p ∣ k ∸ i := by
  have hk := Nat.monus_add_cancel_of_le hnk
  have hstart : k = (k ∸ n + 1) + n ∸ 1 := by
    rw [Nat.add_right_comm, Nat.add_one_monus_one, hk]
  nth_rw 1 [hstart]
  rw [hp.dvd_choose_add_sub_one_iff hpn]
  constructor
  · rintro ⟨i, hi, hdvd⟩
    have hj := Nat.monus_add_cancel_of_le (show i + 1 ≤ n from hi)
    refine ⟨n ∸ (i + 1), Nat.monus_lt (Nat.zero_lt_of_lt hi) (Nat.zero_lt_succ i), ?_⟩
    have heq : k ∸ (n ∸ (i + 1)) = k ∸ n + 1 + i := Nat.monus_eq_of_eq_add (by omega)
    rw [heq]
    exact hdvd
  · rintro ⟨i, hi, hdvd⟩
    have hj := Nat.monus_add_cancel_of_le (show i + 1 ≤ n from hi)
    refine ⟨n ∸ (i + 1), Nat.monus_lt (Nat.zero_lt_of_lt hi) (Nat.zero_lt_succ i), ?_⟩
    have heq : k ∸ i = k ∸ n + 1 + (n ∸ (i + 1)) := Nat.monus_eq_of_eq_add (by omega)
    rw [← heq]
    exact hdvd

end Prime

end Nat
