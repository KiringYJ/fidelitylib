/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.Data.Set.Semiring
public import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# A Noetherian semiring whose polynomial semiring has infinite Krull dimension

The Boolean semiring is the power set of the one-element monoid. Over this semiring,
addition takes unions of supports and multiplication takes sumsets. The polynomials
whose support meets two residue classes modulo `d`, together with zero, form a prime
ideal. The moduli `1, 2, 4, ...` yield an infinite strictly increasing chain.
-/

public section

namespace Counterexample.PolynomialKrullDimension

open Polynomial

local notation "B" => SetSemiring Unit

private instance : Finite B := Finite.of_injective _ SetSemiring.down.injective

private instance : Nontrivial B := SetSemiring.down.surjective.nontrivial

private theorem dim_boolean : ringKrullDim B = 0 := by
  have h (x : PrimeSpectrum B) : x.asIdeal = ⊥ := by
    refine eq_bot_iff.mpr fun a ha ↦ ?_
    apply Ideal.mem_bot.mpr
    by_contra hne
    obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr
      (show a.down ≠ ∅ from fun e ↦ hne (SetSemiring.down.injective e))
    have he : a = 1 := SetSemiring.down.injective (by
      ext v
      cases u
      cases v
      simp [hu])
    exact x.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (he ▸ ha))
  have : Subsingleton (PrimeSpectrum B) :=
    ⟨fun x y ↦ PrimeSpectrum.ext_iff.mpr ((h x).trans (h y).symm)⟩
  exact Order.krullDim_eq_zero

private theorem mem_add {p q : B[X]} {n : ℕ} :
    n ∈ (p + q).support ↔ n ∈ p.support ∨ n ∈ q.support := by
  simp only [mem_support_iff, coeff_add, ne_eq,
    add_eq_zero_iff_of_nonneg zero_le zero_le, not_and_or]

private theorem mem_mul {p q : B[X]} {n : ℕ} :
    n ∈ (p * q).support ↔ ∃ i ∈ p.support, ∃ j ∈ q.support, i + j = n := by
  simp only [mem_support_iff, coeff_mul, ne_eq,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ zero_le), mul_eq_zero,
    not_forall, not_or, exists_prop, Prod.exists, Finset.mem_antidiagonal]
  grind

private def spread (d : ℕ) : Ideal B[X] where
  carrier := {p | p = 0 ∨ ∃ i ∈ p.support, ∃ j ∈ p.support, ¬ i ≡ j [MOD d]}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro p q (rfl | ⟨i, hi, j, hj, h⟩) hq
    · simpa using hq
    exact .inr ⟨i, mem_add.mpr (.inl hi), j, mem_add.mpr (.inl hj), h⟩
  smul_mem' := by
    rintro p q (rfl | ⟨i, hi, j, hj, h⟩)
    · exact .inl (mul_zero _)
    by_cases hp : p = 0
    · exact .inl (by rw [hp, zero_smul])
    obtain ⟨k, hk⟩ := support_nonempty.mpr hp
    exact .inr ⟨k + i, mem_mul.mpr ⟨k, hk, i, hi, rfl⟩,
      k + j, mem_mul.mpr ⟨k, hk, j, hj, rfl⟩, fun e ↦ h (e.add_left_cancel' k)⟩

private theorem prime_spread (d : ℕ) : (spread d).IsPrime := by
  constructor
  · rw [Ne, Ideal.eq_top_iff_one]
    rintro (h | ⟨i, hi, j, hj, h⟩)
    · exact one_ne_zero h
    simp [mem_support_iff, coeff_one] at hi hj
    exact h (hi.trans hj.symm ▸ Nat.ModEq.refl _)
  · rintro p q (h | ⟨i, hi, j, hj, h⟩)
    · exact (mul_eq_zero.mp h).imp Or.inl Or.inl
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_mul.mp hi
    obtain ⟨c, hc, e, he, rfl⟩ := mem_mul.mp hj
    by_cases hac : a ≡ c [MOD d]
    · exact .inr (.inr ⟨b, hb, e, he, fun hbe ↦ h (hac.add hbe)⟩)
    exact .inl (.inr ⟨a, ha, c, hc, hac⟩)

private def point (n : ℕ) : PrimeSpectrum B[X] :=
  ⟨spread (2 ^ n), prime_spread _⟩

private theorem point_strictMono : StrictMono point := by
  apply strictMono_nat_of_lt_succ
  intro n
  let d := 2 ^ n
  have hd : 0 < d := by unfold d; positivity
  have hdiv : d ∣ 2 ^ (n + 1) := pow_dvd_pow _ (Nat.le_succ _)
  constructor
  · rintro p (rfl | ⟨i, hi, j, hj, h⟩)
    · exact .inl rfl
    exact .inr ⟨i, hi, j, hj, fun e ↦ h (e.of_dvd hdiv)⟩
  · intro h
    have hmem : (X ^ d + 1 : B[X]) ∈ (point (n + 1)).asIdeal := by
      refine .inr ⟨d, mem_add.mpr (.inl (by simp)), 0,
        mem_add.mpr (.inr (by simp [mem_support_iff])), ?_⟩
      rw [Nat.modEq_zero_iff_dvd, pow_succ]
      exact fun e ↦ (Nat.not_lt_of_ge (Nat.le_of_dvd hd e)) (show d < d * 2 by omega)
    have hmod : ∀ i ∈ (X ^ d + 1 : B[X]).support, i ≡ 0 [MOD d] := by
      intro i hi
      rcases mem_add.mp hi with hi | hi
      · have hi' : i = d := by simpa using hi
        rw [hi', Nat.modEq_zero_iff_dvd]
      · have hi' : i = 0 := by simpa [mem_support_iff, coeff_one] using hi
        exact hi' ▸ Nat.ModEq.refl _
    rcases h hmem with hzero | ⟨i, hi, j, hj, hij⟩
    · have : 0 ∈ (X ^ d + 1 : B[X]).support := mem_add.mpr (.inr (by simp [mem_support_iff]))
      simp [hzero] at this
    exact hij ((hmod i hi).trans (hmod j hj).symm)

/-- Even a single polynomial variable can raise the dimension of a finite commutative
semiring from zero to infinity. -/
theorem polynomial_dimension :
    IsNoetherianRing B ∧ ringKrullDim B = 0 ∧ ringKrullDim (MvPolynomial (Fin 1) B) = ⊤ := by
  refine ⟨inferInstance, dim_boolean, ?_⟩
  rw [ringKrullDim_eq_of_ringEquiv (MvPolynomial.uniqueAlgEquiv B (Fin 1)).toRingEquiv]
  exact top_unique (Order.krullDim_nat ▸ Order.krullDim_le_of_strictMono point point_strictMono)

/-- The Noetherian polynomial dimension formula fails for commutative semirings. -/
theorem formula_fails :
    ringKrullDim (MvPolynomial (Fin 1) B) ≠ ringKrullDim B + (1 : ℕ) := by
  rw [polynomial_dimension.2.2, dim_boolean]
  simp [← WithBot.coe_top, ← WithBot.coe_one]

-- The corresponding result for rings is a specialization of the finite-variable theorem.
example {R : Type*} [CommRing R] [IsNoetherianRing R] (n : ℕ) :
    ringKrullDim (MvPolynomial (Fin n) R) = ringKrullDim R + n := by
  simp

end Counterexample.PolynomialKrullDimension
