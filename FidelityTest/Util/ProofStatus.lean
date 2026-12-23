/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Util.ProofStatus
import FidelityTest.Util.ProofStatus.Fixture

/-! # Admission checks on fully imported theorems and isolated negative examples -/

open Lean Elab Command AdmissionFixture

run_cmd do
  let roots := openTheorems (← getEnv)
  unless roots.contains ``a && roots.contains ``b do
    throwError "missing imported unproved theorems"
  let check (n : Name) (expected : ProofStatus) : CommandElabM Unit := do
    unless (← liftCoreM <| proofStatus n) == expected do
      throwError "unexpected status for {n}"
  check ``a .unproved
  check ``b .unproved
  check ``c .conditional
  check ``d .conditional
  check ``e .conditional
  check ``closedProof .unconditional
  let .arr rows ← liftCoreM <| proofStatusDocs #[`FidelityTest.Util.ProofStatus.Fixture]
    | throwError "expected documentation rows"
  let field (r : Json) (key : String) := (r.getObjVal? key).toOption
  let some row := rows.find? (fun r => field r "name" == some (toJson "AdmissionFixture.e"))
    | throwError "missing downstream theorem"
  let .ok (.arr deps) := row.getObjVal? "roots" | throwError "missing dependency list"
  unless field row "status" == some (toJson "Conditional") &&
      deps == #[toJson "AdmissionFixture.a",
        toJson "AdmissionFixture.b"] do
    throwError "documentation disagrees with the stored proof"
  let value := (← getConstInfo ``a).value! (allowOpaque := true)
  unless isWholeProofSorry value do throwError "expected a quantified gap"
  let hole := mkApp2 (mkConst ``sorryAx [.zero]) (mkConst ``True) (mkConst ``Bool.false)
  for invalid in #[mkConst ``sorryAx, hole.appFn!, mkApp hole (mkConst ``True.intro),
      mkApp hole.appFn! (mkConst ``Bool.true), mkLambda `x .default hole hole] do
    if isWholeProofSorry invalid then throwError "accepted a malformed or synthetic gap"

/--
info: e — Conditional
  e → d → c → a
  e → d → b
-/
#guard_msgs in
#status e +paths

/-- info: b — Unproved -/
#guard_msgs in
#status b

/-- info: closedProof — Unconditional -/
#guard_msgs in
#status closedProof

/-- error: unproved requires a theorem with proof `by sorry` -/
#guard_msgs in
@[unproved] theorem alreadyProved : True := by trivial

/-- error: unproved requires a theorem with proof `by sorry` -/
#guard_msgs in
@[unproved] theorem partialProof : True ∧ True := by exact ⟨True.intro, by sorry⟩

/-- error: unproved requires a theorem with proof `by sorry` -/
#guard_msgs in
@[unproved] def badDefinition : Prop := True

/-- error: unproved requires a complete type and a single whole-proof gap -/
#guard_msgs in
@[unproved] theorem badType : (by sorry : Prop) := by sorry

set_option warn.sorry false in
private theorem copiedGap (P : Prop) (_h : P) : P := by sorry

/-- error: apply unproved directly to the theorem declaration -/
#guard_msgs in
attribute [unproved] copiedGap

theorem viaCopy : True := copiedGap True True.intro

/-- error: unregistered proof gap in '_private.FidelityTest.Util.ProofStatus.0.copiedGap' -/
#guard_msgs in
run_cmd do discard <| liftCoreM <| proofStatus ``viaCopy

set_option warn.sorry false in
theorem nestedGap : True ∧ True := ⟨True.intro, by sorry⟩

/-- error: unregistered proof gap in 'nestedGap' -/
#guard_msgs in
run_cmd do discard <| liftCoreM <| proofStatus ``nestedGap

/-- An axiom outside the production trust base. -/
axiom unapproved : True

/-- error: unapproved axiom 'unapproved' -/
#guard_msgs in
run_cmd do liftCoreM <| auditProofs #[``unapproved]

/-- error: unapproved axiom 'Lean.ofReduceBool' -/
#guard_msgs in
run_cmd do liftCoreM <| auditProofs #[``Lean.ofReduceBool]

/-- error: missing declaration 'AdmissionFixture.missing' -/
#guard_msgs in
run_cmd do liftCoreM <| auditProofs #[`AdmissionFixture.missing]
