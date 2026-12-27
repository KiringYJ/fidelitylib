import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.IsAdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Division by bundled monic polynomials

The divisor carries the proof of monicity. `monic_tac` assists explicit construction
and never silently changes the type of a polynomial in either operation.
-/

open Polynomial

/-! The lemmas that stated values at a divisor that is not monic are removed. -/

/-- info: Unknown identifier `divByMonic_eq_of_not_monic` -/
#guard_msgs in
#check_failure divByMonic_eq_of_not_monic

/-- info: Unknown identifier `modByMonic_eq_of_not_monic` -/
#guard_msgs in
#check_failure modByMonic_eq_of_not_monic

/-- info: Unknown identifier `modByMonic_zero` -/
#guard_msgs in
#check_failure modByMonic_zero

/-- info: Unknown identifier `divByMonic_zero` -/
#guard_msgs in
#check_failure divByMonic_zero

/-! The notation exposes the bundled divisor. -/

/-- info: fun p q => p /ₘ q + p %ₘ q : ℤ[X] → MonicPolynomial ℤ → ℤ[X] -/
#guard_msgs in
#check fun (p : ℤ[X]) (q : MonicPolynomial ℤ) => p /ₘ q + p %ₘ q

/-! Explicit construction and closure, including the extensions of `monic_tac`. -/

example (p : ℤ[X]) (a : ℤ) : p %ₘ MonicPolynomial.mk (X - C a) = C (p.eval a) :=
  modByMonic_X_sub_C_eq_C_eval p a

noncomputable example (p : ℤ[X]) (a : ℤ) : ℤ[X] :=
  p /ₘ MonicPolynomial.mk X + p /ₘ 1 + p /ₘ MonicPolynomial.mk (X + C a)

example (p q r : ℤ[X]) (hq : q.Monic) (hr : r.Monic) :
    p /ₘ MonicPolynomial.mk (q * r) = p /ₘ (MonicPolynomial.mk q * MonicPolynomial.mk r) := rfl

example (p q : ℤ[X]) (hq : q.Monic) (n : ℕ) :
    p /ₘ MonicPolynomial.mk (q ^ n) = p /ₘ MonicPolynomial.mk q ^ n := rfl

noncomputable example (p : ℤ[X]) (a : ℤ) (n : ℕ) : ℤ[X] :=
  p %ₘ MonicPolynomial.mk (X - C a) ^ n

example (p q : ℤ[X]) (hq : q.Monic) :
    p.map (Int.castRingHom ℚ) /ₘ MonicPolynomial.mk (q.map (Int.castRingHom ℚ)) =
      p.map (Int.castRingHom ℚ) /ₘ (MonicPolynomial.mk q).map (Int.castRingHom ℚ) := rfl

example (s : Finset ℤ) :
    MonicPolynomial.mk (∏ a ∈ s, (X - C a)) = ∏ a ∈ s, MonicPolynomial.mk (X - C a) := by
  apply Subtype.ext
  simp

example (p : ℤ[X]) (q : MonicPolynomial ℤ) : p %ₘ q + q.val * (p /ₘ q) = p :=
  modByMonic_add_div p q

example {A B : Type*} [CommRing A] [Ring B] [Algebra A B] (x : B) (hx : IsIntegral A x)
    (p : A[X]) : (p %ₘ MonicPolynomial.mk (minpoly A x)).aeval x = p.aeval x :=
  aeval_modByMonic_eq_self_of_root (q := MonicPolynomial.mk (minpoly A x)) (minpoly.aeval A x)

noncomputable example (p : ℤ[X]) (M : Matrix (Fin 2) (Fin 2) ℤ) : ℤ[X] :=
  p %ₘ MonicPolynomial.mk M.charpoly

noncomputable example (p : ℤ[X]) (n : ℕ) : ℤ[X] := p /ₘ MonicPolynomial.mk (cyclotomic n ℤ)

noncomputable example {S : Type*} [CommRing S] [Algebra ℤ S] (f : ℤ[X])
    (h : IsAdjoinRootMonic S f) (p : ℤ[X]) : ℤ[X] :=
  p %ₘ MonicPolynomial.mk f

example (p q : ℚ[X]) (hq : q ≠ 0) :
    p /ₘ MonicPolynomial.mk (q * C (leadingCoeff q)⁻¹) = p /ₘ q.monicAssociate hq := rfl

example (q : MonicPolynomial ℤ) : q.val ≠ 0 := by nonzero_tac

example {R : Type*} [Semiring R] [Subsingleton R] (n : ℕ) (q : MonicDegreeEq R n) :
    (q.toMonicPolynomial : R[X]) = q.val := rfl

/-! Euclidean division over a field is defined for every nonzero polynomial divisor. -/

example (p : ℚ[X]) : p % 0 = p := EuclideanDomain.mod_zero p

example (p q : ℚ[X]) (hq : q ≠ 0) :
    EuclideanDomain.quotient p q hq = C (leadingCoeff q)⁻¹ * (p /ₘ q.monicAssociate hq) :=
  div_def hq

example (p : ℚ[X]) (q : MonicPolynomial ℚ) :
    EuclideanDomain.quotient p q.val q.monic.ne_zero = p /ₘ q := (divByMonic_eq_div p q).symm

example (p : ℚ[X]) : (X : ℚ[X]) * EuclideanDomain.quotient p X X_ne_zero + p % X = p :=
  EuclideanDomain.div_add_mod _ _ X_ne_zero

example (p q : ℚ[X]) (hp : p ≠ 0) (hq : 0 < q.degree) :
    (EuclideanDomain.quotient p q (ne_zero_of_degree_gt hq)).degree < p.degree :=
  degree_div_lt hp hq

/--
error: could not synthesize default value for parameter 'hb' using tactics
---
error: an invertibility proof is required
p q : ℚ[X]
⊢ IsUnit q
-/
#guard_msgs in
noncomputable example (p q : ℚ[X]) : ℚ[X] := p / q

/--
error: could not synthesize default value for parameter 'hb' using tactics
---
error: an invertibility proof is required
p : ℚ[X]
⊢ IsUnit 0
-/
#guard_msgs in
noncomputable example (p : ℚ[X]) : ℚ[X] := p / 0

/-! Quotient and remainder across the coefficient and degree boundaries. -/

example (p : ℤ[X]) : p /ₘ 1 = p ∧ p %ₘ 1 = 0 := ⟨divByMonic_one p, modByMonic_one p⟩

example (p : ℤ[X]) : p %ₘ MonicPolynomial.mk X = C (p.eval 0) := modByMonic_X p

example :
    let q : MonicPolynomial ℤ := ⟨X ^ 2 + C 1, monic_X_pow_add_C _ (by decide)⟩
    X ^ 2 /ₘ q = 1 ∧ X ^ 2 %ₘ q = -1 := by
  intro q
  apply (div_modByMonic_eq_iff ..).mpr
  constructor
  · simp [q, add_comm]
  · right
    simp only [degree_neg, degree_one, q, degree_X_pow_add_C (by decide : 0 < 2)]
    decide

example {R : Type*} [Ring R] [Subsingleton R] (p : R[X]) :
    let q : MonicPolynomial R := ⟨0, monic_zero_iff_subsingleton.mpr inferInstance⟩
    p /ₘ q = 0 ∧ p %ₘ q = 0 :=
  ⟨Subsingleton.elim .., Subsingleton.elim ..⟩

-- The coefficient product has the order A * B even over a noncommutative ring.
example {R : Type*} [Ring R] [Nontrivial R] (A B : R) :
    let q := MonicPolynomial.mk (X + C A)
    C B * X /ₘ q = C B ∧ C B * X %ₘ q = -C (A * B) := by
  intro q
  apply (div_modByMonic_eq_iff ..).mpr
  constructor
  · simp only [q, add_mul, ← C_mul, (commute_X (C B)).eq]
    rw [add_comm (C B * X), neg_add_cancel_left]
  · right
    rw [degree_neg]
    exact degree_C_le.trans_lt (by simp [q])

-- The zero remainder class is closed under right multiplication, but need not be two-sided.
example {R : Type*} [Ring R] (A B : R) (h : B * A ≠ A * B) :
    let q := MonicPolynomial.mk (X + C A)
    (q.val * C B) %ₘ q = 0 ∧ (C B * q.val) %ₘ q ≠ 0 := by
  intro q
  have : Nontrivial R := ⟨_, _, h⟩
  refine ⟨self_mul_modByMonic q, ?_⟩
  have hcomm : C B * q.val - q.val * C B = C (B * A - A * B) := by
    simp only [q, mul_add, add_mul, (commute_X (C B)).eq, add_sub_add_left_eq_sub,
      map_sub, map_mul]
  have hdeg : degree (C (B * A - A * B)) < degree q.val :=
    degree_C_le.trans_lt (by simp [q])
  intro he
  apply h
  apply sub_eq_zero.mp
  apply C_injective
  rw [C_0, ← (modByMonic_eq_self_iff q).mpr hdeg, ← hcomm, sub_modByMonic,
    self_mul_modByMonic, he, sub_zero]

example (p : (ZMod 4)[X]) (q : MonicPolynomial (ZMod 4)) :
    p %ₘ q + (q : (ZMod 4)[X]) * (p /ₘ q) = p := modByMonic_add_div p q

example :
    let f := Int.castRingHom (ZMod 2)
    let q : MonicPolynomial ℤ := MonicPolynomial.mk (X + C 1)
    let p : ℤ[X] := C 2 * X ^ 2 + 1
    (p /ₘ q).map f = 0 ∧ (p %ₘ q).map f = 1 := by
  intro f q p
  rw [map_divByMonic f q, map_modByMonic f q]
  have hp : p.map f = 1 := by
    have hf : f 2 = 0 := by simp [f]; decide
    simp only [p, Polynomial.map_add, Polynomial.map_mul, map_C, hf, C_0, zero_mul,
      Polynomial.map_one, zero_add]
  rw [hp]
  apply (div_modByMonic_eq_iff ..).mpr
  refine ⟨by simp, Or.inr ?_⟩
  change degree (1 : (ZMod 2)[X]) < ((X + C 1 : ℤ[X]).map f).degree
  rw [degree_one, Polynomial.map_add, map_X, map_C, degree_X_add_C]
  exact zero_lt_one

example (p q : ℤ[X]) (hq : q.Monic) : p /ₘ MonicPolynomial.mk q = p /ₘ ⟨q, hq⟩ := rfl

/--
error: Application type mismatch: The argument
  q
has type
  ℤ[X]
but is expected to have type
  MonicPolynomial ℤ
in the application
  p /ₘ q
-/
#guard_msgs in
noncomputable example (p q : ℤ[X]) (hq : q.Monic) : ℤ[X] := p /ₘ q

/--
error: Application type mismatch: The argument
  q
has type
  ℤ[X]
but is expected to have type
  MonicPolynomial ℤ
in the application
  p %ₘ q
-/
#guard_msgs in
noncomputable example (p q : ℤ[X]) (hq : q.Monic) : ℤ[X] := p.modByMonic q

/-! The quotient section is linear but need not preserve multiplication. -/

example {R : Type*} [CommRing R] (q : MonicPolynomial R) (p : R[X]) :
    AdjoinRoot.modByMonicHom q (AdjoinRoot.mk q.val p) = p %ₘ q :=
  AdjoinRoot.modByMonicHom_mk q p

example {R : Type*} [CommRing R] (q : MonicPolynomial R) (x y : AdjoinRoot q.val) (a : R) :
    AdjoinRoot.modByMonicHom q (a • x + y) =
      a • AdjoinRoot.modByMonicHom q x + AdjoinRoot.modByMonicHom q y := by
  rw [map_add, map_smul]

example {R : Type*} [CommRing R] (q : MonicPolynomial R) :
    Function.RightInverse (AdjoinRoot.modByMonicHom q) (AdjoinRoot.mk q.val) :=
  AdjoinRoot.mk_leftInverse q

example :
    let q : MonicPolynomial ℤ := ⟨X ^ 2 + C 1, monic_X_pow_add_C _ (by decide)⟩
    let x := AdjoinRoot.mk q.val X
    AdjoinRoot.modByMonicHom q (x * x) ≠
      AdjoinRoot.modByMonicHom q x * AdjoinRoot.modByMonicHom q x := by
  intro q x
  have hq : degree q.val = (↑(2 : ℕ) : WithBot ℕ) :=
    degree_X_pow_add_C (by decide : 0 < 2) (1 : ℤ)
  have hx : X %ₘ q = X := (modByMonic_eq_self_iff q).mpr (by rw [hq, degree_X]; decide)
  dsimp only [x]
  rw [← map_mul, AdjoinRoot.modByMonicHom_mk, AdjoinRoot.modByMonicHom_mk, hx, ← pow_two]
  rw [ne_eq, modByMonic_eq_self_iff q, degree_X_pow, hq]
  decide

/-! Raw polynomials and failure to prove monicity at explicit construction. -/

/--
error: Application type mismatch: The argument
  q
has type
  ℤ[X]
but is expected to have type
  MonicPolynomial ℤ
in the application
  p /ₘ q
-/
#guard_msgs in
noncomputable example (p q : ℤ[X]) : ℤ[X] := p /ₘ q

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: the divisor must be monic
p : ℤ[X]
⊢ (2 * X).Monic
-/
#guard_msgs in
noncomputable example (p : ℤ[X]) : ℤ[X] := p %ₘ MonicPolynomial.mk (2 * X)

/-! A hypothesis about another concrete polynomial cannot supply this proof. -/

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: the divisor must be monic
h : (X ^ 1000 + 1).Monic
p : ℤ[X]
⊢ (X ^ 1001 + 1).Monic
-/
#guard_msgs in
noncomputable example (h : (X ^ 1000 + 1 : ℤ[X]).Monic) (p : ℤ[X]) : ℤ[X] :=
  p /ₘ MonicPolynomial.mk (X ^ 1001 + 1)

/-! The discharger never chooses an undetermined divisor. -/

/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: the divisor is not determined; pass its monicity explicitly
-/
#guard_msgs in
example (p : ℤ[X]) : p /ₘ MonicPolynomial.mk _ = p /ₘ MonicPolynomial.mk X := rfl
