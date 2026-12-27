/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.IsAdjoinRoot

/-!
# Representatives of elements in an adjoined-root presentation

Evaluation at a root descends even without a monic equation. Normalization has a
separate degree condition, which can fail by lack of existence or uniqueness.
-/

open Polynomial

/-- info: Unknown constant `IsAdjoinRoot.repr` -/
#guard_msgs in
#check_failure IsAdjoinRoot.repr

/-- info: Unknown constant `IsAdjoinRoot.map_repr` -/
#guard_msgs in
#check_failure IsAdjoinRoot.map_repr

section Presentation

variable {R S T : Type*} [CommRing R] [Ring S] [Algebra R S] [CommRing T]
  {f : R[X]} (h : IsAdjoinRoot S f)

example (i : R →+* T) (x : T) (hx : f.eval₂ i x = 0) :
    h.lift i x hx = (AdjoinRoot.lift i x hx).comp h.adjoinRootAlgEquiv.symm.toRingEquiv.toRingHom :=
  rfl

example (a b c : R[X]) (habc : h.map c = h.map a + h.map b) :
    c - (a + b) ∈ Ideal.span ({f} : Set R[X]) := by
  rw [Ideal.mem_span_singleton, ← h.map_eq_map_iff, map_add, habc]

example (p q : R[X]) (hpq : h.map p = h.map q) :
    h.adjoinRootAlgEquiv.symm (h.map p) = AdjoinRoot.mk f q := by
  rw [hpq, h.adjoinRootAlgEquiv_symm_apply_map]

example (p q : R[X]) (i : R →+* T) (x : T) (hx : f.eval₂ i x = 0) (hpq : h.map p = h.map q) :
    p.eval₂ i x = q.eval₂ i x :=
  h.eval₂_eq_of_map_eq hx hpq

example (hf : IsUnit f.leadingCoeff) (x : S) :
    h.map ((h.toMonic hf).modByMonicHom x) = x :=
  (h.toMonic hf).map_modByMonicHom x

example (m : IsAdjoinRootMonic S f) (p q : R[X]) (hpq : m.map p = m.map q) :
    m.modByMonicHom (m.map p) = q %ₘ m.monicPolynomial := by
  rw [m.modByMonicHom_map, m.modByMonic_eq_of_map_eq hpq]

end Presentation

section TwiceX

variable {S : Type*} [CommRing S] [Algebra ℤ S] (h : IsAdjoinRoot S (C 2 * X : ℤ[X]))

private theorem root_mod_two : (C 2 * X : ℤ[X]).eval₂ (Int.castRingHom (ZMod 2)) 1 = 0 := by
  rw [eval₂_mul, eval₂_C, eval₂_X, mul_one, map_ofNat]
  exact ZMod.natCast_self 2

example : (C 2 * X : ℤ[X]) ≠ 0 ∧ h.map (C 2 * X) = h.map 0 := by
  exact ⟨mul_ne_zero (C_ne_zero.mpr (by decide)) X_ne_zero, h.map_self.trans (map_zero _).symm⟩

example : h.lift (Int.castRingHom (ZMod 2)) 1 root_mod_two h.root = 1 ∧
    h.lift (Int.castRingHom (ZMod 2)) 1 root_mod_two (h.map (C 2 * X)) = 0 := by
  rw [h.lift_root, h.map_self, map_zero]
  exact ⟨rfl, rfl⟩

example : h.root ≠ 0 := by
  intro hr
  have he := h.lift_root root_mod_two
  rw [hr, map_zero] at he
  exact zero_ne_one he

example : (C 2 * X : ℤ[X]).eval₂ (RingHom.id ℤ) 1 ≠ 0 := by
  simp

end TwiceX

/-! A nonmonic associate admits unique reduced representatives. The degree-zero
case is also valid, with zero as the sole reduced polynomial. -/

example {S : Type*} [Ring S] [Algebra ℤ S] (h : IsAdjoinRoot S (-(X - C 1))) :
    ∀ x : S, ∃! p : ℤ[X], h.map p = x ∧ p.degree < (-(X - C 1) : ℤ[X]).degree := by
  apply h.existsUnique_representative_iff_isUnit_leadingCoeff.mpr
  rw [leadingCoeff_neg, (monic_X_sub_C _).leadingCoeff]
  exact isUnit_one.neg

example {S : Type*} [Ring S] [Algebra ℤ S] (h : IsAdjoinRootMonic S (1 : ℤ[X])) (x : S) :
    h.modByMonicHom x = 0 := by
  have hd := h.degree_modByMonicHom_lt x
  rw [degree_one] at hd
  exact Classical.byContradiction fun hn ↦ hd.not_ge (zero_le_degree_iff.mpr hn)

/-! A linear polynomial with a nonunit leading coefficient can fail to reduce X. -/

example {S : Type*} [Ring S] [Algebra ℤ S] (h : IsAdjoinRoot S (C 2 * X + 1)) (c : ℤ) :
    h.map X ≠ h.map (C c) := by
  intro he
  have hd := leadingCoeff_dvd_leadingCoeff (h.map_eq_map_iff.mp he)
  rw [(monic_X_sub_C c).leadingCoeff, leadingCoeff_add_of_degree_lt'
    (by rw [degree_one, degree_C_mul_X (by decide : (2 : ℤ) ≠ 0)]; exact zero_lt_one),
    leadingCoeff_C_mul_X] at hd
  exact (by decide : ¬ (2 : ℤ) ∣ 1) hd

/-! Over ℤ/4, the unit 1 + 2X identifies distinct constant polynomials. -/

example {S : Type*} [Ring S] [Algebra (ZMod 4) S]
    (h : IsAdjoinRoot S (1 + C 2 * X : (ZMod 4)[X])) :
    h.map 0 = h.map 1 ∧ (0 : (ZMod 4)[X]) ≠ 1 := by
  have hsq : (C 2 * X : (ZMod 4)[X]) ^ 2 = 0 := by
    rw [mul_pow, ← map_pow, show (2 : ZMod 4) ^ 2 = 0 by decide, map_zero, zero_mul]
  refine ⟨?_, fun he ↦ ?_⟩
  · rw [map_zero, eq_comm, h.map_eq_zero_iff]
    refine ⟨1 - C 2 * X, ?_⟩
    rw [← sq_sub_sq, one_pow, hsq, sub_zero]
  · have hh := congrArg (eval (0 : ZMod 4)) he
    rw [eval_zero, eval_one] at hh
    exact (by decide : (0 : ZMod 4) ≠ 1) hh
