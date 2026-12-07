/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import FidelityTest.OperatorPolicy.Import
import Lean.Elab.GuardMsgs
/-- error: failed to synthesize
  Inv Rat

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs in
#synth Inv Rat
/-- error: failed to synthesize
  Div Rat

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs in
#synth Div Rat
/-- error: failed to synthesize
  Pow Rat Int

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs in
#synth Pow Rat Int
/-- error: failed to synthesize
  Lean.Grind.Field Rat

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs in
#synth Lean.Grind.Field Rat
/-- error: failed to synthesize
  Union (List Nat)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs in
#synth Union (List Nat)
/-- error: failed to synthesize
  Inter (List Nat)

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command. -/
#guard_msgs in
#synth Inter (List Nat)

#guard_msgs (drop info) in
#check_failure (inferInstance : Inv Rat)

#guard_msgs (drop info) in
#check_failure (inferInstance : Div Rat)

#guard_msgs (drop info) in
#check_failure (inferInstance : Union (List Nat))

#guard_msgs (drop info) in
#check_failure (inferInstance : Inter (List Nat))

/-- info: failed to synthesize instance of type class
  Inter (List Nat)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
#check_failure ([1, 1] : List Nat) ∩ [1]

/-- info: failed to synthesize instance of type class
  Union (List Bool)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
#check_failure ([true] : List Bool) ∪ [false]

example (a b : Rat) : Rat := a + b * a
example (a : Rat) : Rat := a ^ (3 : Nat)
/-- info: 9 -/
#guard_msgs in
#eval (4 : Nat) + 5
/-- info: [1, 1] -/
#guard_msgs in
#eval ([1, 1] : List Nat).inter [1]
/-- info: [true, false] -/
#guard_msgs in
#eval ([true] : List Bool).union [false]

-- Verify across the import-only hop that Batteries' four retired List `∪`/`∩` rules are present
-- in the environment yet erased from both the default `simp` and `grind` rule sets.
open Lean Meta in
run_meta do
  let env ← getEnv
  let retired := #[`List.nil_union, `List.cons_union, `List.mem_union_iff, `List.mem_inter_iff]
  let simpThms ← getSimpTheorems
  let grindState := Grind.grindExt.getState env
  for name in retired do
    unless env.contains name do
      throwError "expected {name} to be imported via FidelityTest.OperatorPolicy.Import"
    if simpThms.isLemma (.decl name) then
      throwError "expected {name} to be erased from the default simp rule set"
    unless simpThms.erased.contains (.decl name) do
      throwError "expected {name} to be recorded as erased in the default simp rule set"
    if grindState.ematch.contains (.decl name) then
      throwError "expected {name} to be erased from the default grind ematch rule set"
    unless grindState.ematch.isErased (.decl name) do
      throwError "expected {name} to be recorded as erased in the default grind ematch rule set"
