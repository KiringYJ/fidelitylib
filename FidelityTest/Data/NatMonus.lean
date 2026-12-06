/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Lean.Compiler.CSimpAttr
import Mathlib.Data.DFinsupp.Order
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Nat.Monus.Lemmas
import Mathlib.Data.Nat.PSub
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.SuccPred
import Mathlib.Data.Ordmap.Ordnode
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Monotonicity
import Mathlib.Tactic.NormNum.Basic

#guard 3 ∸ 5 = 0
#guard 5 ∸ 5 = 0
#guard 5 ∸ 3 = 2

example : (5 : ℕ) ∸ 3 = 2 := by norm_num
example : Nat.monus 3 5 = 0 := by norm_num
example : (2 : ℕ) ∸ 5 = 0 := by simp only [Nat.reduceMonus]
example : (2 ∸ 1 : ℕ) = 1 := by with_reducible_and_instances rfl
example : (2 ∸ 5 : ℕ) = 0 := by with_reducible_and_instances rfl
example : Nat.monus 5 3 = 2 := by with_reducible_and_instances rfl
example : NeZero (2 ∸ 1) := inferInstance
example : NeZero (5 ∸ 3) := inferInstance
example : OfNat (Fin (2 ∸ 1)) 0 := inferInstance
example : Nat.AtLeastTwo (3 ∸ 1) := inferInstance
#guard ((3 : ℕ) : Int) - ((5 : ℕ) : Int) = -2

/--
error: Tactic `rfl` failed: The left-hand side
  a.monus b
is not definitionally equal to the right-hand side
  a.sub b

a b : ℕ
⊢ a.monus b = Nat.monus a b
-/
#guard_msgs in
example (a b : ℕ) : Nat.monus a b = Nat.sub a b := by with_reducible rfl

/--
error: Tactic `rewrite` failed: Did not find an occurrence of the pattern
  @HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) ?n (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
in the target expression
  a ∸ 0 = a

a : ℕ
⊢ a ∸ 0 = a
-/
#guard_msgs in
example (a : ℕ) : a ∸ 0 = a := by rw [Nat.sub_zero]

/-- error: `simp` made no progress -/
#guard_msgs in
example (a : ℕ) : a ∸ 0 = a := by simp only [Nat.sub_zero]

private def monusIndexedVal (n : ℕ) : Fin (n ∸ 1 + 1) := ⟨0, Nat.zero_lt_succ _⟩
private theorem monusIndexedVal_eq (n : ℕ) : (monusIndexedVal n).val = 0 := rfl

example : (monusIndexedVal 2).val = 0 := by
  dsimp only [Nat.reduceMonus]
  rw [monusIndexedVal_eq]

example : (monusIndexedVal 2).val = 0 := by
  simp [monusIndexedVal_eq]

example {α : Type*} [LE α] [Add α] [Monus α] (a b c : α) :
    a ∸ b ≤ c ↔ a ≤ b + c := Monus.monus_le_iff a b c

example (a b c : ℕ) : a ∸ b ≤ c ↔ a ≤ b + c := Nat.monus_le_iff
example (a : ℕ) : Nat.monus a 0 = a := by simp

example (a b c : ℕ) (h : a ∸ b ≤ c) : a ≤ c + b := by
  simp at h
  exact h

example (a b : ℕ) : a ∸ b ≤ a := by simp
example (a b : ℕ) (h : b ≤ a) : a ∸ b + b = a := by simp [h]
example (a b : ℕ) (h : b ≤ a) : b + (a ∸ b) = a := by simp [h]
example (a b : ℕ) : 0 < a ∸ b ↔ b < a := by simp
example (a b : ℕ) : a ∸ b < a ↔ 0 < a ∧ 0 < b := by simp
example (a b c : ℕ) (h : c ≤ b) : a + c + (b ∸ c) = a + b := by simp [h]
example (a b c : ℕ) (h : c ≤ a) : a + b ∸ (a ∸ c) = b + c := by simp [h]
example (a b : ℕ) (h : a ≤ b) : a ∸ b + b = b := by simp [h]
example (a b : ℕ) : 0 ∸ b = 0 ∧ (a + b) ∸ b = a := by simp
example (a b : ℕ) : a + b.succ ∸ 1 = a + b ∧ a.succ + b ∸ 1 = a + b := by simp
example (a b : ℕ) [NeZero a] : a ∸ b % a + b % a = a := by simp
example (a b : ℕ) (h : b ≤ a) : (a ∸ b).gcd a = b.gcd a ∧ a.gcd (a ∸ b) = a.gcd b := by simp [h]

example (a b : ℕ) : a ∸ b ≤ a := by lia
example (a b : ℕ) : Nat.monus a b ∸ 1 ≤ a := by lia
example (a b : ℕ) : Nat.monus a b ≤ a := by grind

section

variable {a b c d : ℕ}

example (h : a < b) : 0 < b ∸ a := by bound
example (h : a < b) : 0 < Nat.monus b a := by bound
example (h : a ≤ b) : Nat.monus a c ≤ Nat.monus b c := by bound

example (hab : a ≤ b) (hcd : c ≤ d) : a ∸ d ≤ b ∸ c := by mono
example (hab : a ≤ b) (hcd : c ≤ d) : Nat.monus a d ≤ Nat.monus b c := by mono

example (hab : a < b) (hca : c ≤ a) : a ∸ c < b ∸ c := by gcongr
example (hab : a < b) (hac : a < c) : Nat.monus c b < Nat.monus c a := by gcongr

end

example (a b : ℕ) (h : b ≤ a) : ((a ∸ b : ℕ) : Int) = (a : Int) - (b : Int) :=
  Nat.intCast_monus_of_le h

#guard Nat.ppred 0 = none
#guard Nat.ppred 1 = some 0

example (n k : ℕ) : Nat.ppred n = some k ↔ k.succ = n := Nat.ppred_eq_some

#guard Nat.psub 3 5 = none
#guard Nat.psub 5 5 = some 0
#guard Nat.psub 7 5 = some 2

example (m n : ℕ) : Nat.psub m (n + 1) = (Nat.psub m n >>= Nat.ppred) := rfl

open Lean Elab Command in
run_cmd do
  let replacement ← liftCoreM <| Compiler.CSimp.replaceConstant (← getEnv) (mkConst ``Nat.psub)
  unless replacement.isConstOf ``Nat.Internal.psubFast do
    throwError "Nat.psub must use its monus implementation when compiled"

example (m n : ℕ) : m ∸ n = (Nat.psub m n).getD 0 := Nat.monus_eq_psub_getD m n

example (n : ℕ) : Order.pred n = n ∸ 1 := Nat.pred_eq_monus n

example : CanonicallyOrderedAdd (Bool →₀ ℕ) := inferInstance
example : CanonicallyOrderedAdd (Π₀ _ : Bool, ℕ) := inferInstance

#guard Nat.unpair 4 = (0, 2)
#guard Nat.unpair 6 = (2, 0)

private def sample : Ordnode ℕ :=
  .node 3 (.node 1 .nil 1 .nil) 2 (.node 1 .nil 3 .nil)

#guard sample.nth 0 = some 1
#guard sample.nth 1 = some 2
#guard sample.nth 2 = some 3
#guard sample.nth 3 = none
