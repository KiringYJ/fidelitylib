/-
Copyright (c) 2018 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes, Johannes Hölzl, Kim Morrison, Jens Wagemaker
-/
module

public import Mathlib.Data.Nat.Monus.Lemmas
public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.RingTheory.Multiplicity

/-!
# Division of univariate polynomials

The main defs are `divByMonic` and `modByMonic`, the quotient `p /ₘ q` and the remainder `p %ₘ q`
of the division by a divisor `q : MonicPolynomial R`. Use `MonicPolynomial.mk` to bundle
a polynomial explicitly with its monicity proof. The divisor multiplies the quotient
on the left, including over noncommutative rings. See `modByMonic_add_div` for
reconstruction and `div_modByMonic_eq_iff` for the characterization over all rings.
We also define `rootMultiplicity a p`, the multiplicity of `a` as a root of a nonzero polynomial
`p`. It takes a proof that `p` is nonzero, which the tactic `nonzero_tac` supplies by default.
-/

@[expose] public section

noncomputable section

open Polynomial

open Finset

namespace Polynomial

universe u v w z

variable {R : Type u} {S : Type v} {a b : R} {n : ℕ}

section Semiring

variable [Semiring R]

theorem X_dvd_iff {f : R[X]} : X ∣ f ↔ f.coeff 0 = 0 :=
  ⟨fun ⟨g, hfg⟩ => by rw [hfg, coeff_X_mul_zero], fun hf =>
    ⟨f.divX, by rw [← add_zero (X * f.divX), ← C_0, ← hf, X_mul_divX_add]⟩⟩

theorem X_pow_dvd_iff {f : R[X]} {n : ℕ} : X ^ n ∣ f ↔ ∀ d < n, f.coeff d = 0 :=
  ⟨fun ⟨g, hgf⟩ d hd => by
    simp only [hgf, coeff_X_pow_mul', ite_eq_right_iff, not_le_of_gt hd, IsEmpty.forall_iff],
    fun hd => by
    induction n with
    | zero => simp [pow_zero]
    | succ n hn =>
      obtain ⟨g, hgf⟩ := hn fun d : ℕ => fun H : d < n => hd _ (Nat.lt_succ_of_lt H)
      have := coeff_X_pow_mul g n 0
      rw [zero_add, ← hgf, hd n (Nat.lt_succ_self n)] at this
      obtain ⟨k, hgk⟩ := Polynomial.X_dvd_iff.mpr this.symm
      use k
      rwa [pow_succ, mul_assoc, ← hgk]⟩

variable {p q : R[X]}

theorem finiteMultiplicity_of_degree_pos_of_monic (hp : (0 : WithBot ℕ) < degree p) (hmp : Monic p)
    (hq : q ≠ 0) : FiniteMultiplicity p q :=
  have zn0 : (0 : R) ≠ 1 :=
    haveI := Nontrivial.of_polynomial_ne hq
    zero_ne_one
  ⟨natDegree q, fun ⟨r, hr⟩ => by
    have hp0 : p ≠ 0 := fun hp0 => by simp [hp0] at hp
    have hr0 : r ≠ 0 := fun hr0 => by subst hr0; simp [hq] at hr
    have hpn1 : leadingCoeff p ^ (natDegree q + 1) = 1 := by simp [show _ = _ from hmp]
    have hpn0' : leadingCoeff p ^ (natDegree q + 1) ≠ 0 := hpn1.symm ▸ zn0.symm
    have hpnr0 : leadingCoeff (p ^ (natDegree q + 1)) * leadingCoeff r ≠ 0 := by
      simp only [leadingCoeff_pow' hpn0', leadingCoeff_eq_zero, hpn1, one_mul, Ne,
          hr0, not_false_eq_true]
    have hnp : 0 < natDegree p := Nat.cast_lt.1 <| by
      rw [← degree_eq_natDegree hp0]; exact hp
    have := congr_arg natDegree hr
    rw [natDegree_mul' hpnr0, natDegree_pow' hpn0', add_mul, add_assoc] at this
    exact
      ne_of_lt
        (lt_add_of_le_of_pos (le_mul_of_one_le_right (Nat.zero_le _) hnp)
          (add_pos_of_pos_of_nonneg (by rwa [one_mul]) (Nat.zero_le _)))
        this⟩

/-- See `Polynomial.eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le`
for the other multiplication order. That version, unlike this one, requires commutativity. -/
lemma eq_mul_leadingCoeff_of_monic_of_dvd_of_natDegree_le {p q : R[X]}
    (hp : p.Monic) (hdvd : p ∣ q) (hdeg : q.natDegree ≤ p.natDegree) :
    q = p * C q.leadingCoeff := by
  obtain ⟨r, rfl⟩ := hdvd
  obtain rfl | hr := eq_or_ne r 0
  · simp
  have : r.natDegree = 0 := by simpa [hp.natDegree_mul' hr] using hdeg
  rw [eq_C_of_natDegree_eq_zero this]
  simp [leadingCoeff_monic_mul hp]

lemma eq_of_monic_of_dvd_of_natDegree_le {p q : R[X]} (hp : p.Monic)
    (hq : q.Monic) (hdvd : p ∣ q) (hdeg : q.natDegree ≤ p.natDegree) : q = p := by
  rw [eq_mul_leadingCoeff_of_monic_of_dvd_of_natDegree_le hp hdvd hdeg]
  simp [hq]

end Semiring

section Ring

variable [Ring R] {p q : R[X]}

theorem div_wf_lemma (q : MonicPolynomial R) (h : degree q.val ≤ degree p ∧ p ≠ 0) :
    degree (p - q.val * (C (leadingCoeff p) * X ^ (natDegree p ∸ natDegree q.val))) < degree p :=
  have hp : leadingCoeff p ≠ 0 := mt leadingCoeff_eq_zero.1 h.2
  have hq0 : (q : R[X]) ≠ 0 := q.monic.ne_zero_of_polynomial_ne h.2
  have hlt : natDegree q.val ≤ natDegree p :=
    (Nat.cast_le (α := WithBot ℕ)).1
      (by rw [← degree_eq_natDegree h.2, ← degree_eq_natDegree hq0]; exact h.1)
  degree_sub_lt_left
    (by
      rw [q.monic.degree_mul_comm, q.monic.degree_mul, degree_C_mul_X_pow _ hp,
        degree_eq_natDegree h.2, degree_eq_natDegree hq0, ← Nat.cast_add,
        Nat.monus_add_cancel_of_le hlt])
    h.2 (by rw [leadingCoeff_monic_mul q.monic, leadingCoeff_mul_X_pow, leadingCoeff_C])

/-- See `divByMonic`. -/
noncomputable def divModByMonicAux : R[X] → MonicPolynomial R → R[X] × R[X]
  | p, q =>
    letI := Classical.decEq R
    if h : degree q.val ≤ degree p ∧ p ≠ 0 then
      let z := C (leadingCoeff p) * X ^ (natDegree p ∸ natDegree q.val)
      have _wf := div_wf_lemma q h
      let dm := divModByMonicAux (p - (q : R[X]) * z) q
      ⟨z + dm.1, dm.2⟩
    else ⟨0, p⟩
  termination_by p => p

/-- The extensible part of `monic_tac`: each `macro_rules` alternative for `monic_core` tries one
way to prove that a polynomial is monic. An alternative should unify only at
reducible and instance transparency, so that it fails fast on concrete polynomials. -/
syntax (name := monicCore) "monic_core" : tactic

macro_rules
  | `(tactic| monic_core) => `(tactic| with_reducible_and_instances assumption)
macro_rules
  | `(tactic| monic_core) => `(tactic|
    with_reducible_and_instances apply Polynomial.MonicPolynomial.monic)
macro_rules
  | `(tactic| monic_core) => `(tactic| with_reducible_and_instances apply Polynomial.monic_X)
macro_rules
  | `(tactic| monic_core) => `(tactic| with_reducible_and_instances apply Polynomial.monic_one)
macro_rules
  | `(tactic| monic_core) => `(tactic| with_reducible_and_instances apply Polynomial.monic_X_pow)
macro_rules
  | `(tactic| monic_core) => `(tactic| with_reducible_and_instances apply Polynomial.monic_X_sub_C)
macro_rules
  | `(tactic| monic_core) => `(tactic| with_reducible_and_instances apply Polynomial.monic_X_add_C)
macro_rules
  | `(tactic| monic_core) => `(tactic|
    ((with_reducible_and_instances apply Polynomial.Monic.mul) <;> monic_core))
macro_rules
  | `(tactic| monic_core) => `(tactic|
    ((with_reducible_and_instances apply Polynomial.Monic.pow); monic_core))
macro_rules
  | `(tactic| monic_core) => `(tactic|
    ((with_reducible_and_instances apply Polynomial.Monic.map); monic_core))
macro_rules
  | `(tactic| monic_core) => `(tactic|
    ((with_reducible_and_instances apply Polynomial.monic_prod_of_monic); intro _ _; monic_core))
macro_rules
  | `(tactic| monic_core) => `(tactic|
    ((with_reducible_and_instances apply Polynomial.monic_X_pow_sub_C);
      first | with_reducible_and_instances assumption | exact NeZero.ne _ | omega))

open Lean Elab Tactic in
/-- The default discharger for monicity in `MonicPolynomial.mk`.

It closes the goal with `monic_core`: with a local hypothesis, for the underlying polynomial
of a `MonicPolynomial`, for `X`, `1`, `X - C a`, `X + C a`, and `X ^ n - C a` with `n ≠ 0` from
a hypothesis, `NeZero`, or `omega`, for products, powers,
images under `Polynomial.map`, and finite products of polynomials that it proves monic, or by the
extensions of later files. Its rules unify only at reducible and
instance transparency, so that it fails fast on concrete polynomials. Other evidence is passed
explicitly. It never chooses the divisor: if the divisor is not determined when the tactic runs, it
fails instead of assigning it from a hypothesis. -/
elab (name := monicTac) "monic_tac" : tactic => do
  if (← instantiateMVars (← getMainTarget)).hasExprMVar then
    throwError "the divisor is not determined; pass its monicity explicitly"
  evalTactic (← `(tactic| first | monic_core | fail "the divisor must be monic"))

/-- Bundle a polynomial with its monicity proof. The tactic `monic_tac` handles
standard constructors and explicit monicity hypotheses. -/
abbrev MonicPolynomial.mk {S : Type*} [Semiring S] (p : S[X]) (h : p.Monic := by monic_tac) :
    MonicPolynomial S := ⟨p, h⟩

@[simp]
theorem MonicPolynomial.coe_mk {S : Type*} [Semiring S] (p : S[X]) (h : p.Monic) :
    (MonicPolynomial.mk p h : S[X]) = p := rfl

/-- The quotient of `p` by the monic polynomial `q`, denoted `p /ₘ q`. -/
def divByMonic (p : R[X]) (q : MonicPolynomial R) : R[X] :=
  (divModByMonicAux p q).1

/-- The remainder of `p` by the monic polynomial `q`, denoted `p %ₘ q`. -/
def modByMonic (p : R[X]) (q : MonicPolynomial R) : R[X] :=
  (divModByMonicAux p q).2

@[inherit_doc]
infixl:70 " /ₘ " => divByMonic

@[inherit_doc]
infixl:70 " %ₘ " => modByMonic

theorem degree_modByMonic_lt [Nontrivial R] :
    ∀ (p : R[X]) (q : MonicPolynomial R), degree (p %ₘ q) < degree q.val
  | p, q =>
    letI := Classical.decEq R
    if h : degree q.val ≤ degree p ∧ p ≠ 0 then by
      have _wf := div_wf_lemma q ⟨h.1, h.2⟩
      have := degree_modByMonic_lt
        (p - q.val * (C (leadingCoeff p) * X ^ (natDegree p ∸ natDegree q.val))) q
      grind [divModByMonicAux, modByMonic]
    else
      Or.casesOn (not_and_or.1 h)
        (by
          unfold modByMonic divModByMonicAux
          dsimp
          rw [ite_eq_right h]
          exact lt_of_not_ge)
        (by
          intro hp
          unfold modByMonic divModByMonicAux
          dsimp
          rw [ite_eq_right h, Classical.not_not.1 hp]
          exact lt_of_le_of_ne bot_le (Ne.symm (mt degree_eq_bot.1 q.monic.ne_zero)))
  termination_by p => p

theorem natDegree_modByMonic_lt (p : R[X]) (q : MonicPolynomial R) (hneq : (q : R[X]) ≠ 1) :
    natDegree (p %ₘ q) < q.val.natDegree := by
  by_cases hpq : p %ₘ q = 0
  · rw [hpq, natDegree_zero, Nat.pos_iff_ne_zero]
    contrapose hneq
    exact eq_one_of_monic_natDegree_zero q.monic hneq
  · have := Nontrivial.of_polynomial_ne hpq
    exact natDegree_lt_natDegree hpq (degree_modByMonic_lt p q)

@[simp]
theorem zero_modByMonic (p : MonicPolynomial R) : 0 %ₘ p = 0 := by
  grind [modByMonic, divModByMonicAux]

@[simp]
theorem zero_divByMonic (p : MonicPolynomial R) : 0 /ₘ p = 0 := by
  grind [divByMonic, divModByMonicAux]

theorem modByMonic_eq_self_iff [Nontrivial R] (q : MonicPolynomial R) :
    p %ₘ q = p ↔ degree p < degree q.val :=
  ⟨fun h => h ▸ degree_modByMonic_lt _ q, fun h => by
    have : ¬degree q.val ≤ degree p := not_le_of_gt h
    unfold modByMonic divModByMonicAux; dsimp
    rw [ite_eq_right (mt And.left this)]⟩

theorem degree_modByMonic_le (p : R[X]) (q : MonicPolynomial R) :
    degree (p %ₘ q) ≤ degree q.val := by
  nontriviality R
  exact (degree_modByMonic_lt _ q).le

theorem degree_modByMonic_le_left (q : MonicPolynomial R) : degree (p %ₘ q) ≤ degree p := by
  nontriviality R
  cases lt_or_ge (degree p) (degree q.val)
  · rw [(modByMonic_eq_self_iff q).mpr ‹_›]
  · exact (degree_modByMonic_le p q).trans ‹_›

theorem natDegree_modByMonic_le (p : Polynomial R) (g : MonicPolynomial R) :
    natDegree (p %ₘ g) ≤ g.val.natDegree :=
  natDegree_le_natDegree (degree_modByMonic_le p g)

theorem natDegree_modByMonic_le_left (q : MonicPolynomial R) : natDegree (p %ₘ q) ≤ natDegree p :=
  natDegree_le_natDegree (degree_modByMonic_le_left q)

theorem X_dvd_sub_C : X ∣ p - C (p.coeff 0) := by
  simp [X_dvd_iff, coeff_C]

theorem modByMonic_eq_sub_mul_div :
    ∀ (p : R[X]) (q : MonicPolynomial R), p %ₘ q = p - q.val * (p /ₘ q)
  | p, q =>
    letI := Classical.decEq R
    if h : degree q.val ≤ degree p ∧ p ≠ 0 then by
      have _wf := div_wf_lemma q h
      have ih := modByMonic_eq_sub_mul_div
        (p - q.val * (C (leadingCoeff p) * X ^ (natDegree p ∸ natDegree q.val))) q
      unfold modByMonic divByMonic at ih ⊢
      rw [divModByMonicAux, dite_eq_left h]
      dsimp only
      rw [ih, mul_add, sub_add_eq_sub_sub]
    else by
      unfold modByMonic divByMonic
      rw [divModByMonicAux, dite_eq_right h]
      simp
  termination_by p => p

theorem modByMonic_add_div (p : R[X]) (q : MonicPolynomial R) : p %ₘ q + q.val * (p /ₘ q) = p :=
  eq_sub_iff_add_eq.1 (modByMonic_eq_sub_mul_div p q)

theorem dvd_modByMonic_sub (p : R[X]) (q : MonicPolynomial R) : q.val ∣ (p %ₘ q - p) := by
  simp [modByMonic_eq_sub_mul_div p q]

@[simp] theorem dvd_modByMonic_iff_dvd {q : MonicPolynomial R} : q.val ∣ p %ₘ q ↔ q.val ∣ p := by
  simpa using dvd_iff_dvd_of_dvd_sub <| dvd_modByMonic_sub p q

theorem divByMonic_eq_zero_iff [Nontrivial R] (q : MonicPolynomial R) :
    p /ₘ q = 0 ↔ degree p < degree q.val :=
  ⟨fun h => by
    have := modByMonic_add_div p q
    rwa [h, mul_zero, add_zero, modByMonic_eq_self_iff q] at this,
  fun h => by
    have : ¬degree q.val ≤ degree p := not_le_of_gt h
    unfold divByMonic divModByMonicAux; dsimp
    rw [ite_eq_right (mt And.left this)]⟩

theorem degree_add_divByMonic (q : MonicPolynomial R) (h : degree q.val ≤ degree p) :
    degree q.val + degree (p /ₘ q) = degree p := by
  nontriviality R
  have hdiv0 : p /ₘ q ≠ 0 := by rwa [Ne, divByMonic_eq_zero_iff q, not_lt]
  have hlc : leadingCoeff q.val * leadingCoeff (p /ₘ q) ≠ 0 := by
    rwa [Monic.def.1 q.monic, one_mul, Ne, leadingCoeff_eq_zero]
  have hmod : degree (p %ₘ q) < degree (q.val * (p /ₘ q)) :=
    calc
      degree (p %ₘ q) < degree q.val := degree_modByMonic_lt _ q
      _ ≤ _ := by
        rw [degree_mul' hlc, degree_eq_natDegree q.monic.ne_zero, degree_eq_natDegree hdiv0, ←
            Nat.cast_add, Nat.cast_le]
        exact Nat.le_add_right _ _
  calc
    degree q.val + degree (p /ₘ q) = degree (q.val * (p /ₘ q)) := Eq.symm (degree_mul' hlc)
    _ = degree (p %ₘ q + q.val * (p /ₘ q)) := (degree_add_eq_right_of_degree_lt hmod).symm
    _ = _ := congr_arg _ (modByMonic_add_div _ q)

theorem degree_divByMonic_le (p : R[X]) (q : MonicPolynomial R) : degree (p /ₘ q) ≤ degree p :=
  letI := Classical.decEq R
  if hp0 : p = 0 then by simp only [hp0, zero_divByMonic, le_refl]
  else
    if h : degree q.val ≤ degree p then by
      have := Nontrivial.of_polynomial_ne hp0
      rw [← degree_add_divByMonic q h, degree_eq_natDegree q.monic.ne_zero,
        degree_eq_natDegree (mt (divByMonic_eq_zero_iff q).1 (not_lt.2 h))]
      exact WithBot.coe_le_coe.2 (Nat.le_add_left _ _)
    else by
      unfold divByMonic divModByMonicAux
      simp [h, degree_zero, bot_le]

theorem degree_divByMonic_lt (p : R[X]) (q : MonicPolynomial R) (hp0 : p ≠ 0)
    (h0q : 0 < degree q.val) : degree (p /ₘ q) < degree p :=
  letI := Classical.decEq R
  if hpq : degree p < degree q.val then by
    have := Nontrivial.of_polynomial_ne hp0
    rw [(divByMonic_eq_zero_iff q).2 hpq, degree_eq_natDegree hp0]
    exact WithBot.bot_lt_coe _
  else by
    have := Nontrivial.of_polynomial_ne hp0
    rw [← degree_add_divByMonic q (not_lt.1 hpq), degree_eq_natDegree q.monic.ne_zero,
      degree_eq_natDegree (mt (divByMonic_eq_zero_iff q).1 hpq)]
    exact
      Nat.cast_lt.2
        (Nat.lt_add_of_pos_left (Nat.cast_lt.1 <|
          by simpa [degree_eq_natDegree q.monic.ne_zero] using! h0q))

theorem natDegree_divByMonic (f : R[X]) (g : MonicPolynomial R) :
    natDegree (f /ₘ g) = natDegree f ∸ natDegree g.val := by
  nontriviality R
  by_cases hfg : f /ₘ g = 0
  · rw [hfg, natDegree_zero]
    rw [divByMonic_eq_zero_iff g] at hfg
    rw [Nat.monus_eq_zero_iff_le.mpr (natDegree_le_natDegree <| le_of_lt hfg)]
  have hgf := hfg
  rw [divByMonic_eq_zero_iff g] at hgf
  push Not at hgf
  have := degree_add_divByMonic g hgf
  have hf : f ≠ 0 := by
    intro hf
    apply hfg
    rw [hf, zero_divByMonic]
  rw [degree_eq_natDegree hf, degree_eq_natDegree g.monic.ne_zero, degree_eq_natDegree hfg,
    ← Nat.cast_add, Nat.cast_inj] at this
  rw [← this, Nat.add_monus_cancel_left]

theorem div_modByMonic_unique {f : R[X]} (q r : R[X]) (g : MonicPolynomial R)
    (h : r + g.val * q = f ∧ degree r < degree g.val) : f /ₘ g = q ∧ f %ₘ g = r := by
  nontriviality R
  have h₁ : r - f %ₘ g = -g.val * (q - f /ₘ g) :=
    eq_of_sub_eq_zero
      (by
        rw [← sub_eq_zero_of_eq (h.1.trans (modByMonic_add_div f g).symm)]
        simp [mul_add, sub_eq_add_neg, add_comm, add_left_comm, add_assoc])
  have h₂ : degree (r - f %ₘ g) = degree (g.val * (q - f /ₘ g)) := by simp [h₁]
  have h₄ : degree (r - f %ₘ g) < degree g.val :=
    calc
      degree (r - f %ₘ g) ≤ max (degree r) (degree (f %ₘ g)) := degree_sub_le _ _
      _ < degree g.val := max_lt_iff.2 ⟨h.2, degree_modByMonic_lt _ g⟩
  have h₅ : q - f /ₘ g = 0 :=
    _root_.by_contradiction fun hqf =>
      not_le_of_gt h₄ <|
        calc
          degree g.val ≤ degree g.val + degree (q - f /ₘ g) := by
            rw [degree_eq_natDegree g.monic.ne_zero, degree_eq_natDegree hqf]
            norm_cast
            exact Nat.le_add_right _ _
          _ = degree (r - f %ₘ g) := by rw [h₂, degree_mul']; simpa [Monic.def.1 g.monic]
  exact ⟨Eq.symm <| eq_of_sub_eq_zero h₅, Eq.symm <| eq_of_sub_eq_zero <| by simpa [h₅] using h₁⟩

/-- Characterization of the quotient and remainder, including a trivial coefficient ring.
The zero remainder is allowed even when the divisor itself has degree `⊥`. -/
theorem div_modByMonic_eq_iff (p : R[X]) (q : MonicPolynomial R) (d r : R[X]) :
    p /ₘ q = d ∧ p %ₘ q = r ↔ p = r + (q : R[X]) * d ∧ (r = 0 ∨ degree r < degree q.val) := by
  constructor
  · rintro ⟨rfl, rfl⟩
    refine ⟨(modByMonic_add_div p q).symm, ?_⟩
    rcases subsingleton_or_nontrivial R with _ | _
    · exact Or.inl (Subsingleton.elim ..)
    · exact Or.inr (degree_modByMonic_lt p q)
  · rintro ⟨he, hr⟩
    nontriviality R
    refine div_modByMonic_unique d r q ⟨he.symm, hr.elim (fun h => ?_) id⟩
    rw [h, degree_zero]
    exact Ne.bot_lt fun h => q.monic.ne_zero (degree_eq_bot.1 h)

theorem map_mod_divByMonic [Ring S] (f : R →+* S) (q : MonicPolynomial R) :
    (p /ₘ q).map f = p.map f /ₘ q.map f ∧ (p %ₘ q).map f = p.map f %ₘ q.map f := by
  nontriviality S
  have : Nontrivial R := f.domain_nontrivial
  have : map f p /ₘ q.map f = map f (p /ₘ q) ∧ map f p %ₘ q.map f = map f (p %ₘ q) :=
    div_modByMonic_unique ((p /ₘ q).map f) _ (q.map f)
      ⟨Eq.symm <| by
        rw [MonicPolynomial.coe_map, ← Polynomial.map_mul, ← Polynomial.map_add,
          modByMonic_add_div _ q],
        calc
          _ ≤ degree (p %ₘ q) := degree_map_le
          _ < degree q.val := degree_modByMonic_lt _ q
          _ = _ :=
            Eq.symm <|
              degree_map_eq_of_leadingCoeff_ne_zero _
                (by rw [Monic.def.1 q.monic, f.map_one]; exact one_ne_zero)⟩
  exact ⟨this.1.symm, this.2.symm⟩

theorem map_divByMonic [Ring S] (f : R →+* S) (q : MonicPolynomial R) :
    (p /ₘ q).map f = p.map f /ₘ q.map f :=
  (map_mod_divByMonic f q).1

theorem map_modByMonic [Ring S] (f : R →+* S) (q : MonicPolynomial R) :
    (p %ₘ q).map f = p.map f %ₘ q.map f :=
  (map_mod_divByMonic f q).2

theorem modByMonic_eq_zero_iff_dvd (q : MonicPolynomial R) : p %ₘ q = 0 ↔ q.val ∣ p :=
  ⟨fun h => by rw [← modByMonic_add_div p q, h, zero_add]; exact dvd_mul_right _ _,
    fun ⟨d, hd⟩ => ((div_modByMonic_eq_iff p q d 0).2
      ⟨by rw [zero_add, hd], Or.inl rfl⟩).2⟩

@[simp]
theorem modByMonic_self (p : MonicPolynomial R) : (p : R[X]) %ₘ p = 0 := by
  rw [modByMonic_eq_zero_iff_dvd p]

/-- See `Polynomial.mul_self_modByMonic` for the other multiplication order. That version, unlike
this one, requires commutativity. -/
@[simp]
lemma self_mul_modByMonic (q : MonicPolynomial R) : (q.val * p) %ₘ q = 0 := by
  rw [modByMonic_eq_zero_iff_dvd q]
  exact dvd_mul_right q.val p

theorem map_dvd_map [Ring S] (f : R →+* S) (hf : Function.Injective f) {x y : R[X]}
    (hx : x.Monic) : x.map f ∣ y.map f ↔ x ∣ y := by
  let q := MonicPolynomial.mk x hx
  change (q.map f : S[X]) ∣ y.map f ↔ (q : R[X]) ∣ y
  rw [← modByMonic_eq_zero_iff_dvd q, ← modByMonic_eq_zero_iff_dvd (q.map f),
    ← map_modByMonic f q]
  exact
    ⟨fun H => map_injective f hf <| by rw [H, Polynomial.map_zero], fun H => by
      rw [H, Polynomial.map_zero]⟩

@[simp]
theorem modByMonic_one (p : R[X]) : p %ₘ 1 = 0 :=
  (modByMonic_eq_zero_iff_dvd 1).2 (one_dvd _)

@[simp]
theorem divByMonic_one (p : R[X]) : p /ₘ 1 = p := by
  conv_rhs => rw [← modByMonic_add_div p 1]; simp

theorem sum_modByMonic_coeff (q : MonicPolynomial R) {n : ℕ} (hn : degree q.val ≤ n) :
    (∑ i : Fin n, monomial i ((p %ₘ q).coeff i)) = p %ₘ q := by
  nontriviality R
  exact
    (sum_fin (fun i c => monomial i c) (by simp) ((degree_modByMonic_lt _ q).trans_le hn)).trans
      (sum_monomial_eq _)

theorem mul_divByMonic_cancel_left (p : R[X]) (q : MonicPolynomial R) :
    (q : R[X]) * p /ₘ q = p := by
  exact ((div_modByMonic_eq_iff _ q p 0).2 ⟨by rw [zero_add], Or.inl rfl⟩).1

variable {p₁ p₂ : R[X]} in
lemma modByMonic_eq_of_dvd_sub (q : MonicPolynomial R) (h : q.val ∣ p₁ - p₂) :
    p₁ %ₘ q = p₂ %ₘ q := by
  nontriviality R
  obtain ⟨f, sub_eq⟩ := h
  refine (div_modByMonic_unique (p₂ /ₘ q + f) _ q ⟨?_, degree_modByMonic_lt _ q⟩).2
  rw [sub_eq_iff_eq_add.mp sub_eq, mul_add, ← add_assoc, modByMonic_add_div _ q, add_comm]

private lemma add_divByMonic_modByMonic (q : MonicPolynomial R) (p₁ p₂ : R[X]) :
    (p₁ + p₂) /ₘ q = p₁ /ₘ q + p₂ /ₘ q ∧
    (p₁ + p₂) %ₘ q = p₁ %ₘ q + p₂ %ₘ q := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · simp [eq_iff_true_of_subsingleton]
  · exact div_modByMonic_unique (p₁ /ₘ q + p₂ /ₘ q) (p₁ %ₘ q + p₂ %ₘ q) q
      ⟨by
        rw [mul_add, add_left_comm, add_assoc, modByMonic_add_div p₂ q, ← add_assoc,
          add_comm (q.val * _), modByMonic_add_div p₁ q],
        (degree_add_le _ _).trans_lt
          (max_lt (degree_modByMonic_lt _ q) (degree_modByMonic_lt _ q))⟩

lemma add_divByMonic {q : MonicPolynomial R} (p₁ p₂ : R[X]) : (p₁ + p₂) /ₘ q = p₁ /ₘ q + p₂ /ₘ q :=
  (add_divByMonic_modByMonic q p₁ p₂).1

lemma add_modByMonic {q : MonicPolynomial R} (p₁ p₂ : R[X]) : (p₁ + p₂) %ₘ q = p₁ %ₘ q + p₂ %ₘ q :=
  (add_divByMonic_modByMonic q p₁ p₂).2

lemma neg_divByMonic (p : R[X]) (q : MonicPolynomial R) : (-p) /ₘ q = -(p /ₘ q) := by
  rw [eq_neg_iff_add_eq_zero, ← add_divByMonic, neg_add_cancel, zero_divByMonic]

lemma neg_modByMonic (p : R[X]) (q : MonicPolynomial R) : (-p) %ₘ q = -(p %ₘ q) := by
  rw [eq_neg_iff_add_eq_zero, ← add_modByMonic, neg_add_cancel, zero_modByMonic]

lemma sub_divByMonic (p₁ p₂ : R[X]) (q : MonicPolynomial R) :
    (p₁ - p₂) /ₘ q = p₁ /ₘ q - p₂ /ₘ q := by
  simp [sub_eq_add_neg, add_divByMonic, neg_divByMonic]

lemma sub_modByMonic (p₁ p₂ : R[X]) (q : MonicPolynomial R) :
    (p₁ - p₂) %ₘ q = p₁ %ₘ q - p₂ %ₘ q := by
  simp [sub_eq_add_neg, add_modByMonic, neg_modByMonic]

lemma coeff_divByMonic_X_sub_C_rec (p : R[X]) (a : R) (n : ℕ) :
    (p /ₘ MonicPolynomial.mk (X - C a)).coeff n =
      coeff p (n + 1) + a * (p /ₘ MonicPolynomial.mk (X - C a)).coeff (n + 1) := by
  nontriviality R
  set q := p /ₘ MonicPolynomial.mk (X - C a)
  rw [← p.modByMonic_add_div (MonicPolynomial.mk (X - C a))]
  have : degree (p %ₘ MonicPolynomial.mk (X - C a)) < ↑(n + 1) :=
    degree_X_sub_C a ▸ p.degree_modByMonic_lt (MonicPolynomial.mk (X - C a))
      |>.trans_le <| WithBot.coe_le_coe.mpr le_add_self
  simp [q, sub_mul, add_sub, coeff_eq_zero_of_degree_lt this]

theorem coeff_divByMonic_X_sub_C (p : R[X]) (a : R) (n : ℕ) :
    (p /ₘ MonicPolynomial.mk (X - C a)).coeff n =
      ∑ i ∈ Icc (n + 1) p.natDegree, a ^ (i ∸ (n + 1)) * p.coeff i := by
  wlog h : p.natDegree ≤ n generalizing n
  · refine Nat.decreasingInduction' (fun n hn _ ih ↦ ?_) (le_of_not_ge h) ?_
    · rw [coeff_divByMonic_X_sub_C_rec, ih, eq_comm, Icc_eq_cons_Ioc (Nat.succ_le_iff.mpr hn),
          sum_cons, Nat.monus_self, pow_zero, one_mul, mul_sum]
      congr 1; refine sum_congr ?_ fun i hi ↦ ?_
      · ext; simp
      rw [← mul_assoc, ← pow_succ', eq_comm, Nat.monus_succ, Nat.monus_add_cancel_of_le]
      apply Nat.le_monus_of_add_le
      rw [add_comm]; exact (mem_Icc.mp hi).1
    · exact this _ le_rfl
  rw [Icc_eq_empty (Nat.lt_succ_iff.mpr h).not_ge, sum_empty]
  nontriviality R
  by_cases hp : p.natDegree = 0
  · rw [(divByMonic_eq_zero_iff <| MonicPolynomial.mk (X - C a)).mpr, coeff_zero]
    apply degree_lt_degree; rw [hp, natDegree_X_sub_C]; simp
  · apply coeff_eq_zero_of_natDegree_lt
    rw [natDegree_divByMonic p (MonicPolynomial.mk (X - C a)), natDegree_X_sub_C]
    exact (Nat.monus_one_lt hp).trans_le h

section multiplicity

theorem finiteMultiplicity_X_sub_C (a : R) (h0 : p ≠ 0) : FiniteMultiplicity (X - C a) p := by
  have := Nontrivial.of_polynomial_ne h0
  refine finiteMultiplicity_of_degree_pos_of_monic ?_ (monic_X_sub_C _) h0
  rw [degree_X_sub_C]
  decide

/-- The extensible part of `nonzero_tac`: each `macro_rules` alternative for `nonzero_core` tries
one way to prove that a polynomial is nonzero. An alternative should unify only at reducible and
instance transparency, so that it fails fast on concrete polynomials. -/
syntax (name := nonzeroCore) "nonzero_core" : tactic

macro_rules
  | `(tactic| nonzero_core) => `(tactic| with_reducible_and_instances assumption)
macro_rules
  | `(tactic| nonzero_core) => `(tactic|
    ((with_reducible_and_instances apply Polynomial.Monic.ne_zero); monic_core))
macro_rules
  | `(tactic| nonzero_core) => `(tactic|
    ((with_reducible_and_instances apply mul_ne_zero) <;> nonzero_core))
macro_rules
  | `(tactic| nonzero_core) => `(tactic|
    ((with_reducible_and_instances apply pow_ne_zero); nonzero_core))
macro_rules
  | `(tactic| nonzero_core) => `(tactic|
    ((with_reducible_and_instances apply Polynomial.ne_zero_of_degree_gt);
      with_reducible_and_instances assumption))
macro_rules
  | `(tactic| nonzero_core) => `(tactic|
    ((with_reducible_and_instances apply Polynomial.ne_zero_of_natDegree_gt);
      with_reducible_and_instances assumption))
macro_rules
  | `(tactic| nonzero_core) => `(tactic|
    ((with_reducible_and_instances apply Irreducible.ne_zero);
      with_reducible_and_instances assumption))
macro_rules
  | `(tactic| nonzero_core) => `(tactic| with_reducible_and_instances exact NeZero.ne _)

open Lean Elab Tactic in
/-- The default discharger for the nonvanishing of a polynomial `p`, as in `rootMultiplicity a p`.

It closes the goal with `nonzero_core`: with a local hypothesis, a hypothesis that the polynomial
has positive degree or is irreducible, or a `NeZero p` instance, for a polynomial over a
nontrivial ring that `monic_core` proves monic, for products and powers of polynomials that it
proves nonzero over a ring without zero divisors, or by the extensions of later files. Its rules
unify only at reducible and instance transparency. Other evidence is passed explicitly. It never
chooses the polynomial: if the polynomial is not determined when the tactic runs, it fails instead
of assigning it from a hypothesis. -/
elab (name := nonzeroTac) "nonzero_tac" : tactic => do
  if (← instantiateMVars (← getMainTarget)).hasExprMVar then
    throwError "the polynomial is not determined; pass its nonvanishing explicitly"
  evalTactic (← `(tactic| first | nonzero_core | fail "the polynomial must be nonzero"))

/-- The multiplicity of `a` as a root of the nonzero polynomial `p`: the largest `n` such that
`(X - C a) ^ n` divides `p`. Every power of `X - C a` divides `0`, so the zero polynomial has no
largest one, and `emultiplicity (X - C a) 0 = ⊤`; see `emultiplicity_X_sub_C_eq_rootMultiplicity`.
The proof `hp` that `p` is nonzero can usually be omitted, see `nonzero_tac`. -/
def rootMultiplicity (a : R) (p : R[X]) (hp : p ≠ 0 := by nonzero_tac) : ℕ :=
  multiplicity (X - C a) p (finiteMultiplicity_X_sub_C a hp)

theorem rootMultiplicity_eq_natFind_of_ne_zero {p : R[X]} (p0 : p ≠ 0) {a : R}
    [DecidablePred fun n : ℕ => ¬(X - C a) ^ (n + 1) ∣ p] :
    rootMultiplicity a p = Nat.find (finiteMultiplicity_X_sub_C a p0) := by
  rw [rootMultiplicity, multiplicity]
  congr

theorem rootMultiplicity_eq_multiplicity (p : R[X]) (a : R) (hp : p ≠ 0) :
    rootMultiplicity a p = multiplicity (X - C a) p (finiteMultiplicity_X_sub_C a hp) :=
  rfl

/-- The multiplicity of a root as an extended natural number: it is `rootMultiplicity a p` for a
nonzero polynomial `p`, and `⊤` for `p = 0` (`emultiplicity_zero`). -/
theorem emultiplicity_X_sub_C_eq_rootMultiplicity (a : R) (hp : p ≠ 0) :
    emultiplicity (X - C a) p = rootMultiplicity a p :=
  (finiteMultiplicity_X_sub_C a hp).emultiplicity_eq_multiplicity

@[simp]
theorem rootMultiplicity_C (r a : R) {hr : C r ≠ 0} : rootMultiplicity a (C r) hr = 0 := by
  have : Nontrivial R := Nontrivial.of_polynomial_ne hr
  have h : natDegree (C r) < natDegree (X - C a) := by simp
  exact multiplicity_eq_zero_of_not_dvd ((monic_X_sub_C a).not_dvd_of_natDegree_lt hr h)

theorem pow_rootMultiplicity_dvd (p : R[X]) (a : R) (hp : p ≠ 0) :
    (X - C a) ^ rootMultiplicity a p ∣ p :=
  pow_multiplicity_dvd _

theorem pow_mul_divByMonic_rootMultiplicity_eq (p : R[X]) (a : R) (hp : p ≠ 0) :
    (X - C a) ^ rootMultiplicity a p *
      (p /ₘ MonicPolynomial.mk (X - C a) ^ rootMultiplicity a p) = p := by
  let q := MonicPolynomial.mk (X - C a) ^ rootMultiplicity a p
  conv_rhs =>
    rw [← modByMonic_add_div p q,
      (modByMonic_eq_zero_iff_dvd q).2 (pow_rootMultiplicity_dvd _ _ hp)]
  simp [q]

theorem exists_eq_pow_rootMultiplicity_mul_and_not_dvd (p : R[X]) (hp : p ≠ 0) (a : R) :
    ∃ q : R[X], p = (X - C a) ^ p.rootMultiplicity a * q ∧ ¬ (X - C a) ∣ q :=
  (finiteMultiplicity_X_sub_C a hp).exists_eq_pow_mul_and_not_dvd

/-- The multiplicity of `a` as root of a nonzero polynomial `p` is at least `n` iff
`(X - a) ^ n` divides `p`. -/
lemma le_rootMultiplicity_iff (p0 : p ≠ 0) {a : R} {n : ℕ} :
    n ≤ rootMultiplicity a p ↔ (X - C a) ^ n ∣ p := by
  simp_rw [rootMultiplicity, multiplicity, Nat.le_find_iff, not_not]
  refine ⟨fun h => ?_, fun h m hm => (pow_dvd_pow _ hm).trans h⟩
  rcases n with - | n
  · rw [pow_zero]
    apply one_dvd
  · exact h n n.lt_succ_self

lemma rootMultiplicity_le_iff (p0 : p ≠ 0) (a : R) (n : ℕ) :
    rootMultiplicity a p ≤ n ↔ ¬(X - C a) ^ (n + 1) ∣ p := by
  rw [← (le_rootMultiplicity_iff p0).not, not_le, Nat.lt_add_one_iff]

/-- The multiplicity of `p + q` is at least the minimum of the multiplicities. -/
lemma rootMultiplicity_add {p q : R[X]} (a : R) (hp : p ≠ 0) (hq : q ≠ 0) (hzero : p + q ≠ 0) :
    min (rootMultiplicity a p) (rootMultiplicity a q) ≤ rootMultiplicity a (p + q) := by
  rw [le_rootMultiplicity_iff hzero]
  exact min_pow_dvd_add (pow_rootMultiplicity_dvd p a hp) (pow_rootMultiplicity_dvd q a hq)

lemma pow_rootMultiplicity_not_dvd (p0 : p ≠ 0) (a : R) :
    ¬(X - C a) ^ (rootMultiplicity a p + 1) ∣ p := by rw [← rootMultiplicity_le_iff p0]

/-- See `Polynomial.rootMultiplicity_eq_natTrailingDegree` for the general case. -/
lemma rootMultiplicity_eq_natTrailingDegree' (h : p ≠ 0) :
    p.rootMultiplicity 0 = p.natTrailingDegree := by
  refine le_antisymm ?_ ?_
  · rw [rootMultiplicity_le_iff h, map_zero, sub_zero, X_pow_dvd_iff, not_forall]
    exact ⟨p.natTrailingDegree,
      fun h' ↦ coeff_natTrailingDegree_ne_zero h <| h' <| Nat.lt_add_one _⟩
  · rw [le_rootMultiplicity_iff h, map_zero, sub_zero, X_pow_dvd_iff]
    exact fun _ ↦ coeff_eq_zero_of_lt_natTrailingDegree

end multiplicity

end Ring

section CommRing

variable [CommRing R] {p p₁ p₂ q : R[X]}

@[simp]
theorem modByMonic_X_sub_C_eq_C_eval (p : R[X]) (a : R) :
    p %ₘ MonicPolynomial.mk (X - C a) = C (p.eval a) := by
  nontriviality R
  have h : (p %ₘ MonicPolynomial.mk (X - C a)).eval a = p.eval a := by
    rw [modByMonic_eq_sub_mul_div _ (MonicPolynomial.mk (X - C a)), eval_sub, eval_mul, eval_sub,
      eval_X, eval_C, sub_self, zero_mul, sub_zero]
  have : degree (p %ₘ MonicPolynomial.mk (X - C a)) < 1 :=
    degree_X_sub_C a ▸ degree_modByMonic_lt p (MonicPolynomial.mk (X - C a))
  have : degree (p %ₘ MonicPolynomial.mk (X - C a)) ≤ 0 := by
    revert this
    cases degree (p %ₘ MonicPolynomial.mk (X - C a))
    · exact fun _ => bot_le
    · exact fun h => WithBot.coe_le_coe.2 (Nat.le_of_lt_succ (WithBot.coe_lt_coe.1 h))
  rw [eq_C_of_degree_le_zero this, eval_C] at h
  rw [eq_C_of_degree_le_zero this, h]

theorem mul_divByMonic_eq_iff_isRoot :
    (X - C a) * (p /ₘ MonicPolynomial.mk (X - C a)) = p ↔ IsRoot p a :=
  .trans
    ⟨fun h => by rw [← h, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul],
    fun h => by
      conv_rhs =>
        rw [← modByMonic_add_div p (MonicPolynomial.mk (X - C a)), modByMonic_X_sub_C_eq_C_eval,
          h, C_0, zero_add]⟩
    IsRoot.def.symm

theorem dvd_iff_isRoot : X - C a ∣ p ↔ IsRoot p a :=
  ⟨fun h => by
    rwa [← modByMonic_eq_zero_iff_dvd (MonicPolynomial.mk (X - C a)), modByMonic_X_sub_C_eq_C_eval,
      ← C_0, C_inj] at h,
    fun h => ⟨p /ₘ MonicPolynomial.mk (X - C a), by rw [mul_divByMonic_eq_iff_isRoot.2 h]⟩⟩

theorem X_sub_C_dvd_sub_C_eval : X - C a ∣ p - C (p.eval a) := by
  rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_C, sub_self]

-- TODO: generalize this to Ring. In general, 0 can be replaced by any element in the center of R.
theorem modByMonic_X (p : R[X]) : p %ₘ MonicPolynomial.mk X = C (p.eval 0) := by
  simpa using modByMonic_X_sub_C_eq_C_eval p 0

theorem eval₂_modByMonic_eq_self_of_root [CommRing S] {f : R →+* S} {p : R[X]}
    {q : MonicPolynomial R} {x : S} (hx : q.val.eval₂ f x = 0) :
    (p %ₘ q).eval₂ f x = p.eval₂ f x := by
  rw [modByMonic_eq_sub_mul_div _ q, eval₂_sub, eval₂_mul, hx, zero_mul, sub_zero]

theorem sub_dvd_eval_sub (a b : R) (p : R[X]) : a - b ∣ p.eval a - p.eval b := by
  suffices X - C b ∣ p - C (p.eval b) by
    simpa only [coe_evalRingHom, eval_sub, eval_X, eval_C]
      using (_root_.map_dvd (evalRingHom a)) this
  simp [dvd_iff_isRoot]

lemma IsRoot.dvd_coeff_zero {p : R[X]} {x : R} (h : p.IsRoot x) : x ∣ p.coeff 0 := by
  simpa [h.eq_zero, coeff_zero_eq_eval_zero] using sub_dvd_eval_sub 0 x p

@[simp]
theorem rootMultiplicity_eq_zero_iff {p : R[X]} {x : R} {hp : p ≠ 0} :
    rootMultiplicity x p hp = 0 ↔ ¬IsRoot p x := by
  rw [rootMultiplicity_eq_multiplicity _ _ hp, multiplicity_eq_zero, dvd_iff_isRoot]

theorem rootMultiplicity_eq_zero {p : R[X]} {x : R} {hp : p ≠ 0} (h : ¬IsRoot p x) :
    rootMultiplicity x p hp = 0 :=
  rootMultiplicity_eq_zero_iff.2 h

@[simp]
theorem rootMultiplicity_pos {p : R[X]} (hp : p ≠ 0) {x : R} :
    0 < rootMultiplicity x p ↔ IsRoot p x := by
  rw [pos_iff_ne_zero, Ne, rootMultiplicity_eq_zero_iff, not_not]

theorem eval_divByMonic_pow_rootMultiplicity_ne_zero {p : R[X]} (a : R) (hp : p ≠ 0) :
    eval a (p /ₘ MonicPolynomial.mk (X - C a) ^ rootMultiplicity a p) ≠ 0 := by
  classical
  have : Nontrivial R := Nontrivial.of_polynomial_ne hp
  rw [Ne, ← IsRoot, ← dvd_iff_isRoot]
  rintro ⟨q, hq⟩
  have := pow_mul_divByMonic_rootMultiplicity_eq p a hp
  rw [hq, ← mul_assoc, ← pow_succ, rootMultiplicity_eq_multiplicity _ _ hp] at this
  exact
    (finiteMultiplicity_X_sub_C a hp).not_pow_dvd_of_multiplicity_lt
      (Nat.lt_succ_self _) (dvd_of_mul_right_eq _ this)

/-- See `Polynomial.self_mul_modByMonic` for the other multiplication order. This version, unlike
that one, requires commutativity. -/
@[simp]
lemma mul_self_modByMonic (q : MonicPolynomial R) : (p * q.val) %ₘ q = 0 := by
  rw [modByMonic_eq_zero_iff_dvd q]
  exact dvd_mul_left q.val p

lemma mul_divByMonic_assoc (p₁ p₂ : R[X]) (q : MonicPolynomial R) (hd : q.val ∣ p₂) :
    (p₁ * p₂) /ₘ q = p₁ * (p₂ /ₘ q) := by
  obtain ⟨k, rfl⟩ := hd
  rw [mul_left_comm]; simp only [mul_divByMonic_cancel_left _ q]

lemma mul_modByMonic (p₁ p₂ : R[X]) (q : MonicPolynomial R) :
    (p₁ * p₂) %ₘ q = (p₁ %ₘ q) * (p₂ %ₘ q) %ₘ q := by
  apply Polynomial.modByMonic_eq_of_dvd_sub q
  have : p₁ * p₂ - p₁ %ₘ q * (p₂ %ₘ q) = (p₁ %ₘ q) * (p₂ - p₂ %ₘ q) + p₂ * (p₁ - p₁ %ₘ q) := by ring
  rw [this]
  apply dvd_add
  all_goals
  · apply dvd_mul_of_dvd_right
    simp [Polynomial.modByMonic_eq_sub_mul_div _ q]

lemma eval_divByMonic_eq_trailingCoeff_comp {p : R[X]} {t : R} (hp : p ≠ 0) :
    (p /ₘ MonicPolynomial.mk (X - C t) ^ p.rootMultiplicity t).eval t =
      (p.comp (X + C t)).trailingCoeff := by
  have mul_eq := p.pow_mul_divByMonic_rootMultiplicity_eq t hp
  set m := p.rootMultiplicity t
  set g := p /ₘ MonicPolynomial.mk (X - C t) ^ m
  have : (g.comp (X + C t)).coeff 0 = g.eval t := by
    rw [coeff_zero_eq_eval_zero, eval_comp, eval_add, eval_X, eval_C, zero_add]
  rw [← congr_arg (comp · <| X + C t) mul_eq, mul_comp, pow_comp, sub_comp, X_comp, C_comp,
    add_sub_cancel_right, ← reverse_leadingCoeff, reverse_X_pow_mul, reverse_leadingCoeff,
    trailingCoeff_eq_coeff_zero (this ▸ eval_divByMonic_pow_rootMultiplicity_ne_zero t hp), this]

lemma le_rootMultiplicity_mul {p q : R[X]} (x : R) (hpq : p * q ≠ 0) :
    rootMultiplicity x p (left_ne_zero_of_mul hpq) + rootMultiplicity x q (right_ne_zero_of_mul hpq)
      ≤ rootMultiplicity x (p * q) := by
  rw [le_rootMultiplicity_iff hpq, pow_add]
  gcongr <;> apply pow_rootMultiplicity_dvd

lemma rootMultiplicity_le_rootMultiplicity_of_dvd {p q : R[X]} (hq : q ≠ 0) (hpq : p ∣ q) (x : R) :
    p.rootMultiplicity x (ne_zero_of_dvd_ne_zero hq hpq) ≤ q.rootMultiplicity x := by
  obtain ⟨_, rfl⟩ := hpq
  exact Nat.le_of_add_right_le <| le_rootMultiplicity_mul x hq

/-- Division by a monic polynomial doesn't change the leading coefficient. -/
lemma leadingCoeff_divByMonic_of_monic (q : MonicPolynomial R)
    (hdegree : q.val.degree ≤ p.degree) : (p /ₘ q).leadingCoeff = p.leadingCoeff := by
  nontriviality
  have h : q.val.leadingCoeff * (p /ₘ q).leadingCoeff ≠ 0 := by
    simpa [divByMonic_eq_zero_iff q, q.monic.leadingCoeff,
      Nat.WithBot.one_le_iff_zero_lt] using hdegree
  nth_rw 2 [← modByMonic_add_div p q]
  rw [leadingCoeff_add_of_degree_lt, leadingCoeff_monic_mul q.monic]
  rw [degree_mul' h, degree_add_divByMonic q hdegree]
  exact (degree_modByMonic_lt p q).trans_le hdegree

variable [IsDomain R]

lemma degree_eq_one_of_irreducible_of_root (hi : Irreducible p) {x : R} (hx : IsRoot p x) :
    degree p = 1 :=
  let ⟨g, hg⟩ := dvd_iff_isRoot.2 hx
  have : IsUnit (X - C x) ∨ IsUnit g := hi.isUnit_or_isUnit hg
  this.elim
    (fun h => by
      have h₁ : degree (X - C x) = 1 := degree_X_sub_C x
      have h₂ : degree (X - C x) = 0 := degree_eq_zero_of_isUnit h
      rw [h₁] at h₂; exact absurd h₂ (by decide))
    fun hgu => by rw [hg, degree_mul, degree_X_sub_C, degree_eq_zero_of_isUnit hgu, add_zero]

lemma _root_.Irreducible.not_isRoot_of_natDegree_ne_one
    (hi : Irreducible p) (hdeg : p.natDegree ≠ 1) {x : R} : ¬p.IsRoot x :=
  fun hr ↦ hdeg <| natDegree_eq_of_degree_eq_some <| degree_eq_one_of_irreducible_of_root hi hr

lemma _root_.Irreducible.isRoot_eq_bot_of_natDegree_ne_one
    (hi : Irreducible p) (hdeg : p.natDegree ≠ 1) : p.IsRoot = ⊥ :=
  le_bot_iff.mp fun _ ↦ hi.not_isRoot_of_natDegree_ne_one hdeg

lemma _root_.Irreducible.subsingleton_isRoot
    (hi : Irreducible p) : { x | p.IsRoot x }.Subsingleton :=
  fun _ hx ↦ (subsingleton_isRoot_of_natDegree_eq_one <| natDegree_eq_of_degree_eq_some <|
    degree_eq_one_of_irreducible_of_root hi hx) hx

lemma leadingCoeff_divByMonic_X_sub_C (p : R[X]) (hp : degree p ≠ 0) (a : R) :
    leadingCoeff (p /ₘ MonicPolynomial.mk (X - C a)) = leadingCoeff p := by
  nontriviality
  rcases hp.lt_or_gt with hd | hd
  · rw [degree_eq_bot.mp <| Nat.WithBot.lt_zero_iff.mp hd, zero_divByMonic]
  refine leadingCoeff_divByMonic_of_monic (MonicPolynomial.mk (X - C a)) ?_
  rwa [degree_X_sub_C, Nat.WithBot.one_le_iff_zero_lt]

lemma eq_of_dvd_of_natDegree_le_of_leadingCoeff {p q : R[X]} (hpq : p ∣ q)
    (h₁ : q.natDegree ≤ p.natDegree) (h₂ : p.leadingCoeff = q.leadingCoeff) :
    p = q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simpa using h₂
  replace h₁ := (natDegree_le_of_dvd hpq hq).antisymm h₁
  obtain ⟨u, rfl⟩ := hpq
  rw [mul_ne_zero_iff] at hq
  rw [natDegree_mul hq.1 hq.2, left_eq_add] at h₁
  rw [eq_C_of_natDegree_eq_zero h₁, leadingCoeff_mul, leadingCoeff_C,
    eq_comm, mul_eq_left₀ (leadingCoeff_ne_zero.mpr hq.1)] at h₂
  rw [eq_C_of_natDegree_eq_zero h₁, h₂, map_one, mul_one]

lemma associated_of_dvd_of_natDegree_le_of_leadingCoeff {p q : R[X]} (hpq : p ∣ q)
    (h₁ : q.natDegree ≤ p.natDegree) (h₂ : q.leadingCoeff ∣ p.leadingCoeff) :
    Associated p q :=
  have ⟨r, hr⟩ := hpq
  have ⟨u, hu⟩ := associated_of_dvd_dvd ⟨leadingCoeff r, hr ▸ leadingCoeff_mul p r⟩ h₂
  ⟨Units.map C.toMonoidHom u, eq_of_dvd_of_natDegree_le_of_leadingCoeff
    (by rwa [Units.mul_right_dvd]) (by simpa [natDegree_mul_C] using h₁) (by simpa using hu)⟩

lemma associated_of_dvd_of_natDegree_le {K} [Field K] {p q : K[X]} (hpq : p ∣ q) (hq : q ≠ 0)
    (h₁ : q.natDegree ≤ p.natDegree) : Associated p q :=
  associated_of_dvd_of_natDegree_le_of_leadingCoeff hpq h₁
    (IsUnit.dvd (by rwa [← leadingCoeff_ne_zero, ← isUnit_iff_ne_zero] at hq))

lemma associated_of_dvd_of_degree_eq {K} [Field K] {p q : K[X]} (hpq : p ∣ q)
    (h₁ : p.degree = q.degree) : Associated p q :=
  (Classical.em (q = 0)).elim (fun hq ↦ (show p = q by simpa [hq] using h₁) ▸ Associated.refl p)
    (associated_of_dvd_of_natDegree_le hpq · (natDegree_le_natDegree h₁.ge))

lemma eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le {R} [CommSemiring R] {p q : R[X]}
    (hp : p.Monic) (hdvd : p ∣ q) (hdeg : q.natDegree ≤ p.natDegree) :
    q = C q.leadingCoeff * p := by
  rw [mul_comm, ← eq_mul_leadingCoeff_of_monic_of_dvd_of_natDegree_le hp hdvd hdeg]

end CommRing

end Polynomial
