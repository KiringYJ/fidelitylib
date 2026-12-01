/-
Copyright (c) 2023 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/
module

public import Mathlib.Data.Nat.Monus
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.EraseLead
public import Mathlib.Data.List.Range

/-!
# A list of coefficients of a polynomial

## Definition

* `coeffList f`: a `List` of the coefficients, from leading term down to constant term.
* `coeffList 0` is defined to be `[]`.

This is useful for talking about polynomials in terms of list operations. It is "redundant" data in
the sense that `Polynomial` is already a `Finsupp` (of its coefficients), and `Polynomial.coeff`
turns this into a function, and these have exactly the same data as `coeffList`. The difference is
that `coeffList` is intended for working together with list operations: getting `List.head`,
comparing adjacent coefficients with each other, or anything that involves induction on Polynomials
by dropping the leading term (which is `Polynomial.eraseLead`).

Note that `coeffList` _starts_ with the highest-degree terms and _ends_ with the constant term. This
might seem backwards in the sense that `Polynomial.coeff` and `List.get!` are reversed to one
another, but it means that induction on `List`s is the same as induction on
`Polynomial.leadingCoeff`.

The most significant theorem here is `coeffList_eraseLead`, which says that `coeffList P` can be
written as `leadingCoeff P :: List.replicate k 0 ++ coeffList P.eraseLead`. That is, the list
of coefficients starts with the leading coefficient, followed by some number of zeros, and then the
coefficients of `P.eraseLead`.
-/

@[expose] public section

namespace Polynomial

variable {R : Type*}

section Semiring

variable [Semiring R]

/-- The list of coefficients starting from the leading term down to the constant term. -/
def coeffList (P : R[X]) : List R :=
  (List.range P.degree.succ).reverse.map P.coeff

variable {P : R[X]}

variable (R) in
@[simp]
theorem coeffList_zero : (0 : R[X]).coeffList = [] := by
  simp [coeffList]

/-- Only the zero polynomial has no coefficients. -/
@[simp]
theorem coeffList_eq_nil {P : R[X]} : P.coeffList = [] ↔ P = 0 := by
  simp [coeffList]

@[simp]
theorem coeffList_C {x : R} (h : x ≠ 0) : (C x).coeffList = [x] := by
  simp [coeffList, List.range_succ, degree_eq_natDegree (C_ne_zero.mpr h)]

theorem coeffList_eq_cons_leadingCoeff (h : P ≠ 0) :
    ∃ ls, P.coeffList = P.leadingCoeff :: ls := by
  simp [coeffList, List.range_succ, withBotSucc_degree_eq_natDegree_add_one h]

@[simp]
theorem head?_coeffList (h : P ≠ 0) :
    P.coeffList.head? = P.leadingCoeff :=
  (coeffList_eq_cons_leadingCoeff h).casesOn fun _ ↦ (Eq.symm · ▸ rfl)

@[simp] theorem head_coeffList (P : R[X]) (hP) :
    P.coeffList.head hP = P.leadingCoeff :=
  let h := coeffList_eq_nil.not.mp hP
  (coeffList_eq_cons_leadingCoeff h).casesOn fun _ _ ↦
    Option.some.injEq _ _ ▸ List.head?_eq_some_head _ ▸ head?_coeffList h

theorem length_coeffList_eq_withBotSucc_degree (P : R[X]) : P.coeffList.length = P.degree.succ := by
  simp [coeffList]

@[simp]
theorem length_coeffList_eq_ite [DecidableEq R] (P : R[X]) :
    P.coeffList.length = if P = 0 then 0 else P.natDegree + 1 := by
  by_cases h : P = 0 <;> simp [h, coeffList, withBotSucc_degree_eq_natDegree_add_one]

theorem leadingCoeff_cons_eraseLead (h : P.nextCoeff ≠ 0) :
    P.leadingCoeff :: P.eraseLead.coeffList = P.coeffList := by
  have h₂ := ne_zero_of_natDegree_gt (natDegree_pos_of_nextCoeff_ne_zero h)
  have h₃ := mt nextCoeff_eq_zero_of_eraseLead_eq_zero h
  simpa [natDegree_eraseLead_add_one h, coeffList, withBotSucc_degree_eq_natDegree_add_one h₂,
    withBotSucc_degree_eq_natDegree_add_one h₃, List.range_succ] using
    (Polynomial.eraseLead_coeff_of_ne · ·.ne)

private theorem coeffList_getElem?_of_add_eq {i k : ℕ}
    (h : i + k + 1 = P.degree.succ) : P.coeffList[i]? = some (P.coeff k) := by
  have hrev : i + k + 1 = ((List.range P.degree.succ).map P.coeff).length := by
    simpa only [List.length_range, List.length_map] using h
  have hk : k < P.degree.succ := by omega
  rw [coeffList, List.map_reverse, List.getElem?_reverse' hrev, List.getElem?_map,
    List.getElem?_range hk, Option.map_some]

@[simp]
theorem coeffList_monomial {x : R} (hx : x ≠ 0) (n : ℕ) :
    (monomial n x).coeffList = x :: List.replicate n 0 := by
  have h := mt (Polynomial.monomial_eq_zero_iff x n).mp hx
  have hd : (monomial n x).degree.succ = n + 1 := by
    rw [withBotSucc_degree_eq_natDegree_add_one h, natDegree_monomial_eq n hx]
  apply List.ext_getElem?
  rintro (_ | k)
  · rw [coeffList_getElem?_of_add_eq (i := 0) (k := n) (by simpa only [Nat.zero_add] using hd.symm),
      coeff_monomial_same, List.getElem?_cons_zero]
  · rw [List.getElem?_cons_succ]
    by_cases hk : k < n
    · obtain ⟨d, hdk⟩ := exists_add_of_le (Nat.succ_le_of_lt hk)
      have hrev : k + 1 + d + 1 = (monomial n x).degree.succ := by omega
      rw [coeffList_getElem?_of_add_eq hrev, coeff_monomial_of_ne _ (by omega),
        List.getElem?_replicate_of_lt hk]
    · have hnil : (monomial n x).coeffList.length ≤ k + 1 := by
        rw [length_coeffList_eq_withBotSucc_degree, hd]
        omega
      rw [List.getElem?_eq_none hnil, List.getElem?_replicate, ite_eq_right hk]

/-- Coefficients of a polynomial `P` are always the leading coefficient, some number of zeros, and
then `coeffList P.eraseLead`. -/
theorem coeffList_eraseLead (h : P ≠ 0) :
    P.coeffList =
      P.leadingCoeff :: (.replicate (P.natDegree ∸ P.eraseLead.degree.succ) 0
        ++ P.eraseLead.coeffList) := by
  by_cases hdp : P.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hdp] at h ⊢
    simp [coeffList_C (C_ne_zero.mp h)]
  by_cases hep : P.eraseLead = 0
  · have h₂ : .monomial P.natDegree P.leadingCoeff = P := by
      simpa [hep] using P.eraseLead_add_monomial_natDegree_leadingCoeff
    nth_rewrite 1 [← h₂]
    simp [coeffList_monomial (Polynomial.leadingCoeff_ne_zero.mpr h), hep]
  have h₁ := withBotSucc_degree_eq_natDegree_add_one h
  have h₂ := withBotSucc_degree_eq_natDegree_add_one hep
  obtain ⟨n, hn, hn2⟩ : ∃ d, P.natDegree = P.eraseLead.natDegree + 1 + d ∧
      d = P.natDegree ∸ P.eraseLead.degree.succ := by
    use P.natDegree ∸ P.eraseLead.natDegree ∸ 1
    have := eraseLead_natDegree_le P
    lia
  rw [← hn2]; clear hn2
  apply List.ext_getElem?
  rintro (_ | k)
  · obtain ⟨w, h⟩ := (coeffList_eq_cons_leadingCoeff h)
    simp_all
  rw [List.getElem?_cons_succ]
  by_cases! hkd : P.natDegree + 1 ≤ k + 1
  · have hl : P.coeffList.length ≤ k + 1 := by
      rwa [length_coeffList_eq_withBotSucc_degree, h₁]
    have hr : (List.replicate n (0 : R) ++ P.eraseLead.coeffList).length ≤ k := by
      rw [List.length_append, List.length_replicate, length_coeffList_eq_withBotSucc_degree, h₂]
      omega
    rw [List.getElem?_eq_none hl, List.getElem?_eq_none hr]
  obtain ⟨dk, hdk⟩ := exists_add_of_le (Nat.le_of_lt_succ hkd)
  have hrev : k + 1 + dk + 1 = P.degree.succ := by omega
  rw [coeffList_getElem?_of_add_eq hrev, ← eraseLead_coeff_of_ne (f := P) dk (by omega)]
  by_cases! hkn : k < n
  · have hpre : k < (List.replicate n (0 : R)).length := by rwa [List.length_replicate]
    rw [List.getElem?_append_left hpre, List.getElem?_replicate_of_lt hkn,
      coeff_eq_zero_of_natDegree_lt (by omega)]
  · have hpre : (List.replicate n (0 : R)).length ≤ k := by rwa [List.length_replicate]
    have happ : (List.replicate n (0 : R) ++ P.eraseLead.coeffList)[k]? =
        P.eraseLead.coeffList[k ∸ (List.replicate n (0 : R)).length]? :=
      List.getElem?_append_right hpre
    obtain ⟨j, hj⟩ := exists_add_of_le hkn
    have hdj : k ∸ (List.replicate n (0 : R)).length = j := by
      rw [List.length_replicate, hj, Nat.add_monus_cancel_left]
    have hrev : j + dk + 1 = P.eraseLead.degree.succ := by omega
    rw [happ, hdj, coeffList_getElem?_of_add_eq hrev]

end Semiring

section Ring

variable [Ring R] (P : R[X])

@[simp]
theorem coeffList_neg : (-P).coeffList = P.coeffList.map (-·) := by
  by_cases hp : P = 0
  · rw [hp, coeffList_zero, neg_zero, coeffList_zero, List.map_nil]
  · simp [coeffList]

end Ring

section NoZeroDivisors

variable [Semiring R] [NoZeroDivisors R] (P : R[X])

theorem coeffList_C_mul {x : R} (hx : x ≠ 0) : (C x * P).coeffList = P.coeffList.map (x * ·) := by
  by_cases hp : P = 0
  · simp [hp]
  · simp [coeffList, Polynomial.degree_C hx]

end NoZeroDivisors
end Polynomial
