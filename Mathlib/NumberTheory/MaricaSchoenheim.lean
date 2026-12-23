/-
Copyright (c) 2023 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Data.Nat.Monus.Lemmas
public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import Mathlib.Data.Nat.Squarefree

import Mathlib.Util.OpenTheorem

/-!
# The Marica-Schönheim special case of Graham's conjecture

Graham's conjecture states that if $0 < a_1 < \dots a_n$ are integers, then
$\max_{i, j} \frac{a_i}{\gcd(a_i, a_j)} \ge n$. This file proves the conjecture when the $a_i$ are
squarefree as a corollary of the Marica-Schönheim inequality. This proof is independent of
the general theorem `Nat.grahamConjecture`, whose proof is missing from this library.

## References

[*Applications of the FKG Inequality and Its Relatives*, Graham][Graham1983]
-/

@[expose] public section

open Finset
open scoped FinsetFamily

namespace Nat

/-- **Graham's conjecture**, proved by Balasubramanian and Soundararajan in
[On a conjecture of R. L. Graham](https://matwbn.icm.edu.pl/ksiazki/aa/aa75/aa7511.pdf#page=2),
Theorem 1.1 and the preceding discussion for `n ≤ 4`.

For positive values, dividing all entries by their common gcd preserves every ratio
`f i / gcd (f i) (f j)`. Clearing the positive denominator gives the inequality below.
If a value is zero, taking both indices equal to its index gives `0 ≤ 0`. -/
@[unproved]
theorem grahamConjecture (n : ℕ) (f : ℕ → ℕ) :
    n ≠ 0 → StrictMonoOn f (Set.Iio n) → ∃ i < n, ∃ j < n, (f i).gcd (f j) * n ≤ f i := by sorry

/-- The special case of Graham's conjecture where all numbers are squarefree. -/
lemma grahamConjecture_of_squarefree {n : ℕ} (f : ℕ → ℕ) (hf' : ∀ k < n, Squarefree (f k)) :
    n ≠ 0 → StrictMonoOn f (Set.Iio n) → ∃ i < n, ∃ j < n, (f i).gcd (f j) * n ≤ f i := by
  rintro hn hf
  by_contra!
  set 𝒜 := (Iio n).image fun n ↦ primeFactors (f n)
  have hf₀ (i : ℕ) (hi : i < n) (j : ℕ) : (f i).gcd (f j) ≠ 0 :=
    Nat.gcd_ne_zero_left (hf' i hi).ne_zero
  have hf'' (i : ℕ) (hi : i < n) (j : ℕ) :
      Squarefree ((f i).euclideanDiv ((f i).gcd (f j)) (hf₀ i hi j)) := by
    have hq := Nat.mul_euclideanDiv_cancel (hf₀ i hi j) (gcd_dvd_left (f i) (f j))
    exact (hf' i hi).squarefree_of_dvd ⟨_, hq.symm.trans (Nat.mul_comm _ _)⟩
  refine lt_irrefl n ?_
  calc
    n = #𝒜 := ?_
    _ ≤ #(𝒜 \\ 𝒜) := 𝒜.card_le_card_diffs
    _ ≤ #(Ioo 0 n) := card_le_card_of_injOn (fun s ↦ ∏ p ∈ s, p) ?_ ?_
    _ = n ∸ 1 := by rw [card_Ioo, Nat.monus_zero]
    _ < n := Nat.monus_lt hn.bot_lt zero_lt_one
  · rw [Finset.card_image_of_injOn, card_Iio]
    simpa using! prod_primeFactors_invOn_squarefree.2.injOn.comp hf.injOn hf'
  · simp only [𝒜, forall_mem_diffs, forall_mem_image, mem_Ioo, mem_Iio, Set.MapsTo, mem_coe]
    rintro i hi j hj
    rw [← primeFactors_div_gcd (hf' _ hi) (hf' _ hj).ne_zero,
      prod_primeFactors_of_squarefree (hf'' _ hi _)]
    refine ⟨Nat.euclideanDiv_pos _ (gcd_le_left _ (hf' _ hi).ne_zero.bot_lt), ?_⟩
    exact (Nat.euclideanDiv_lt_iff_lt_mul _).2 (this _ hi _ hj)
  · simp only [𝒜, Set.InjOn, mem_coe, forall_mem_diffs, forall_mem_image, mem_Iio]
    rintro a ha b hb c hc d hd
    rw [← primeFactors_div_gcd (hf' _ ha) (hf' _ hb).ne_zero, ← primeFactors_div_gcd
      (hf' _ hc) (hf' _ hd).ne_zero, prod_primeFactors_of_squarefree (hf'' _ ha _),
      prod_primeFactors_of_squarefree (hf'' _ hc _)]
    rintro h
    rw [h]

end Nat
