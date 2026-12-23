/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import ProofPolicyFingerprint
import Lean.Elab.Command

/-! # Regression checks for canonical proof-policy statements -/

open Lean Elab Command ProofPolicy

universe u v

/-- A reference claim. -/
theorem alpha (α : Sort u) (x : α) : x = x := rfl

/-- Different documentation, universe name, binder names, and proof. -/
theorem beta (T : Sort v) (a : T) : a = a := Eq.trans rfl rfl

theorem gamma (T : Sort v) (a : T) : a = a ∧ True := ⟨rfl, trivial⟩

run_cmd do
  let getFingerprint (n : Name) : CommandElabM String := do
    match statementFingerprint (← getEnv) n with
    | .ok s => return s
    | .error e => throwError "{e}"
  let a ← getFingerprint ``alpha
  unless a == (← getFingerprint ``beta) do throwError "cosmetic edit changed the fingerprint"
  if a == (← getFingerprint ``gamma) then throwError "missed a changed theorem type"
  for n in [`noSuchTheorem, ``Nat] do
    if let .ok _ := statementFingerprint (← getEnv) n then
      throwError "accepted an absent or non-theorem declaration"
  -- Compare the same theorem over different definitions with identical names and types.
  let value := mkIdent `testValue
  let alias := mkIdent `testAlias
  let claim := mkIdent `testClaim
  let snapshot (cmd : TSyntax `command) : CommandElabM String := withoutModifyingEnv do
    elabCommand cmd
    elabCommand (← `(def $alias : Nat := $value))
    elabCommand (← `(theorem $claim : $alias = $alias := rfl))
    getFingerprint claim.getId
  let zero ← snapshot (← `(def $value : Nat := 0))
  let one ← snapshot (← `(def $value : Nat := 1))
  if zero == one then throwError "missed transitive definition drift"
  let opaqueZero ← snapshot (← `(opaque $value : Nat := 0))
  let opaqueOne ← snapshot (← `(opaque $value : Nat := 1))
  if opaqueZero == opaqueOne then throwError "missed opaque definition drift"
  if opaqueZero == zero then throwError "missed change in declaration kind"
  let shape := mkIdent `TestShape
  let inductiveSnapshot (cmd : String) : CommandElabM String := withoutModifyingEnv do
    let .ok stx := Parser.runParserCategory (← getEnv) `command cmd
      | throwError "invalid inductive fixture"
    elabCommand stx
    elabCommand (← `(theorem $claim (x : $shape) : x = x := rfl))
    getFingerprint claim.getId
  let plain ← inductiveSnapshot "inductive TestShape where | leaf"
  let recursive ← inductiveSnapshot
    "inductive TestShape where | leaf | branch : TestShape → TestShape"
  if plain == recursive then throwError "missed a change in inductive constructors"
