/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Lean.Compiler.CSimpAttr
import Mathlib.Data.Nat.Monus.Lemmas
import Mathlib.Data.Nat.PSub
import Mathlib.Data.Ordmap.Ordnode

#guard (3 : ℕ) ∸ 5 = 0
#guard (5 : ℕ) ∸ 5 = 0
#guard (5 : ℕ) ∸ 3 = 2

example : (2 : ℕ) ∸ 5 = 0 := by simp only [Nat.reduceMonus]
#guard ((3 : ℕ) : Int) - ((5 : ℕ) : Int) = -2

example {α : Type*} [LE α] [Add α] [Monus α] (a b c : α) :
    a ∸ b ≤ c ↔ a ≤ b + c := Monus.monus_le_iff a b c

example (a b c : ℕ) : a ∸ b ≤ c ↔ a ≤ b + c := Nat.monus_le_iff
example (a : ℕ) : Nat.monus a 0 = a := by simp

example (a b : ℕ) : a ∸ b ≤ a := by lia
example (a b : ℕ) : Nat.monus a b ∸ 1 ≤ a := by lia
example (a b : ℕ) : Nat.monus a b ≤ a := by grind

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

private def sample : Ordnode ℕ :=
  .node 3 (.node 1 .nil 1 .nil) 2 (.node 1 .nil 3 .nil)

#guard sample.nth 0 = some 1
#guard sample.nth 1 = some 2
#guard sample.nth 2 = some 3
#guard sample.nth 3 = none
