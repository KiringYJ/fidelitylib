/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Mathlib.Lean.Elab.PriorityIndependent.Postponed

/-! # Independently constrained postponed instance choices -/

open Lean Meta Elab Term Command Mathlib.Elab.PriorityIndependent.Postponed

private class LaterChoice (α : Type) where
  count : Nat

private def readLater {α : Type} [choice : LaterChoice α] (_ : α) : Nat := choice.count

@[implicit_reducible] private def firstLater : LaterChoice Nat := ⟨7⟩
@[implicit_reducible] private def secondLater : LaterChoice Nat := ⟨8⟩

attribute [local instance] firstLater

private def writtenNat : Nat := 4

private def ordinaryLater : Nat := readLater writtenNat

#check_postponed_definition checkedLater : Nat := readLater writtenNat

example : checkedLater = ordinaryLater := rfl

run_cmd do
  let #[entry] := checkedDefinitions (← getEnv) | throwError "expected one checked definition"
  let #[receipt] := checkedPostponements (← getEnv) | throwError "missing postponement evidence"
  let .defnInfo info ← getConstInfo entry.declaration | throwError "expected a definition"
  unless privateToUserName entry.declaration == `checkedLater &&
      entry.type == info.type && entry.value == info.value &&
      String.Pos.Raw.extract (← getFileMap).source ⟨entry.startByte⟩ ⟨entry.endByte⟩ ==
        "readLater writtenNat" do
    throwError "receipt did not match the original application"
  let app := receipt.application
  let #[later] := app.laterArguments | throwError "expected one written input"
  let file := (← getFileMap).source
  let some span := app.site.ref.getRange? (canonicalOnly := true) | throwError "missing occurrence"
  unless receipt.definition.declaration == entry.declaration && app.dictionaryIndex == 1 &&
      span.start.byteIdx == entry.startByte && span.stop.byteIdx == entry.endByte &&
      later.parameterIndex == 0 && later.value.isConstOf ``writtenNat &&
      later.type.isConstOf ``Nat &&
      String.Pos.Raw.extract file ⟨later.startByte⟩ ⟨later.endByte⟩ == "writtenNat" &&
      app.original.type.getAppFn.isConstOf ``LaterChoice &&
      app.original.type.getArg! 0 == mkMVar later.hole &&
      app.goal.getArg! 0 == later.type &&
      receipt.definitionDictionary.equal (info.value.consumeMData.getArg! app.dictionaryIndex) do
    throwError "missing original hole, native dictionary, or later source argument"
  liftTermElabM <| withMCtx app.originalMCtx do
    let original ← app.mvarId.getDecl
    unless (original.kind matches .synthetic) && original.type.equal app.original.type &&
        !(← app.mvarId.isAssignedOrDelayedAssigned) && !(← later.hole.isAssignedOrDelayedAssigned) do
      throwError "the saved state is not the pending dictionary's creation state"

-- This other head has an output that would be filled by a dictionary if the caller did not
-- supply its own constraint. The second written value fixes that output independently.
private class LaterOutput (α : Type) (β : outParam Type) where
  count : Nat

private instance : LaterOutput Unit Bool := ⟨19⟩
private instance : LaterOutput Unit Nat := ⟨20⟩

private def readOutput {α β : Type} [choice : LaterOutput α β] (_ : α) (_ : β) : Nat :=
  choice.count

private def writtenUnit : Unit := ()
private def writtenBool : Bool := true

#check_postponed_definition checkedOutput : Nat := readOutput writtenUnit writtenBool

example : checkedOutput = 19 := rfl

private def readPermuted {β α : Type} [choice : LaterOutput α β] (_ : α) (_ : β) : Nat :=
  choice.count

#check_postponed_definition permutedOutput : Nat := readPermuted writtenUnit writtenBool

run_cmd do
  let some receipt := (checkedPostponements (← getEnv)).back? | throwError "missing receipt"
  let app := receipt.application
  let #[first, second] := app.laterArguments | throwError "missing later arguments"
  let file := (← getFileMap).source
  unless app.dictionaryIndex == 2 && first.parameterIndex == 1 && second.parameterIndex == 0 &&
      String.Pos.Raw.extract file ⟨first.startByte⟩ ⟨first.endByte⟩ == "writtenUnit" &&
      String.Pos.Raw.extract file ⟨second.startByte⟩ ⟨second.endByte⟩ == "writtenBool" do
    throwError "the source arguments must fix their own implicit parameters"
  liftTermElabM <| withMCtx app.originalMCtx do
    first.hole.assign first.type
    second.hole.assign second.type
    unless (← instantiateMVars (← app.mvarId.getType)).equal app.goal &&
        (← isDefEq (← inferType app.dictionary) app.goal) &&
        (← isDefEq app.dictionary app.nativeDictionary) &&
        (← isDefEq app.dictionary receipt.definitionDictionary) do
      throwError "the checked and native dictionaries do not complete the original goal"

-- The observer runs inside the goal and must use the actual local instance, even though it
-- cannot reconstruct that array just by reading names from a native query trace.
local elab "localPostponed%" e:term : term => do
  let caller ← mkFreshExprMVar (Lean.mkConst ``Nat)
  let pending := (← getThe Term.State).pendingMVars
  let checked ← checkApplication e (Lean.mkConst ``Nat)
  unless checked.dictionary.isFVar &&
      checked.original.localInstances.any (fun inst => inst.fvar == checked.dictionary) &&
      checked.original.lctx.contains checked.dictionary.fvarId! &&
      !(← caller.mvarId!.isAssignedOrDelayedAssigned) &&
      (← getThe Term.State).pendingMVars == pending do
    throwError "expected the local dictionary and an untouched caller metavariable"
  return checked.value

example [choice : LaterChoice Bool] (b : Bool) : Nat := localPostponed% readLater b

section

attribute [local instance] secondLater

/-- error: priority-independent postponement: distinct dictionaries -/
#guard_msgs (substring := true) in
#check_postponed_definition ambiguousLater : Nat := readLater writtenNat

assert_not_exists ambiguousLater

-- Even a rejected attempt must leave the surrounding elaborator's assignment unknown.
local elab "rejectPostponed%" e:term : term => do
  let caller ← mkFreshExprMVar (Lean.mkConst ``Nat)
  let pending := (← getThe Term.State).pendingMVars
  let result ← try
    discard <| checkApplication e (Lean.mkConst ``Nat)
    pure none
  catch ex => pure (some ex)
  let some ex := result | throwError "expected distinct dictionaries"
  unless (← ex.toMessageData.toString).startsWith
      "priority-independent postponement: distinct dictionaries" do
    throw ex
  unless !(← caller.mvarId!.isAssignedOrDelayedAssigned) &&
      (← getThe Term.State).pendingMVars == pending do
    throwError "a rejected replay left an assignment"
  return mkNatLit 0

example : Nat := rejectPostponed% readLater writtenNat

end

/-- The instance search can select different premises even though `fixedOuter` ignores them. -/
private class LaterOuter (α : Type) where
  count : Nat

private instance fixedOuter {α : Type} [LaterChoice α] : LaterOuter α := ⟨5⟩

private def readOuter {α : Type} [choice : LaterOuter α] (_ : α) : Nat := choice.count

section

attribute [local instance] secondLater

/-- error: priority-independent postponement: distinct prerequisite dictionaries -/
#guard_msgs (substring := true) in
#check_postponed_definition ambiguousPremise : Nat := readOuter writtenNat

assert_not_exists ambiguousPremise

end

/-- error: priority-independent postponement: expected an independently resolved identifier -/
#guard_msgs (substring := true) in
#check_postponed_definition unresolvedLater : Nat := readLater unboundLaterArgument

assert_not_exists unresolvedLater

/-- error: priority-independent postponement: the later argument is not independently rigid -/
#guard_msgs (substring := true) in
#check_postponed_definition implicitArgument : Nat := readLater default

assert_not_exists implicitArgument

private def independentResult : Nat := 3

private def noLaterConstraint {α : Type} [LaterChoice α] (_ : Nat) : Nat := independentResult

/-- error: priority-independent postponement: later argument does not fix a type hole -/
#guard_msgs (substring := true) in
#check_postponed_definition missingConstraint : Nat := noLaterConstraint writtenNat

assert_not_exists missingConstraint

private def readType {α : Type} [LaterChoice α] (a : α) : α := a

/-- error: priority-independent postponement: result type constrains the instance inputs -/
#guard_msgs (substring := true) in
#check_postponed_definition constrainedEarly : Nat := readType writtenNat

assert_not_exists constrainedEarly

local elab "unresolvedResultPostponed%" e:term : term => do
  let caller ← mkFreshExprMVar (mkSort (.succ .zero))
  let result ← try
    discard <| checkApplication e caller
    pure none
  catch ex => pure (some ex)
  let some ex := result | throwError "expected an unresolved result type"
  unless (← ex.toMessageData.toString).startsWith
      "priority-independent postponement: expected a fixed non-propositional result type" do
    throw ex
  if ← caller.mvarId!.isAssignedOrDelayedAssigned then
    throwError "the observer assigned the caller's result type"
  return mkNatLit 0

example : Nat := unresolvedResultPostponed% readLater writtenNat

private class EarlyOutput (α : outParam Type) where
  count : Nat

private instance : EarlyOutput Nat := ⟨5⟩

private def readEarly {α : Type} [choice : EarlyOutput α] (_ : α) : Nat := choice.count

/-- error: priority-independent postponement: the instance did not genuinely postpone -/
#guard_msgs (substring := true) in
#check_postponed_definition completedEarly : Nat := readEarly writtenNat

assert_not_exists completedEarly

private class FallbackLater (α : Type) where
  count : Nat

@[default_instance] private instance : FallbackLater Nat := ⟨6⟩

private def readFallback {α : Type} [choice : FallbackLater α] (_ : α) : Nat := choice.count

/-- error: priority-independent postponement: unsupported default instance route -/
#guard_msgs (substring := true) in
#check_postponed_definition fallbackLater : Nat := readFallback writtenNat

assert_not_exists fallbackLater

public class VisibleLater (α : Type) where
  count : Nat

public def hiddenCountOne : Nat := 7
public def hiddenCountTwo : Nat := 7

@[expose, implicit_reducible] public def visibleLaterOne : VisibleLater Nat := ⟨hiddenCountOne⟩
@[expose, implicit_reducible] public def visibleLaterTwo : VisibleLater Nat := ⟨hiddenCountTwo⟩

attribute [local instance] visibleLaterOne visibleLaterTwo

public def readVisibleLater {α : Type} [choice : VisibleLater α] (_ : α) : Nat := choice.count
public def visibleNat : Nat := 0

#check_postponed_definition privateVisibleLater : Nat := readVisibleLater visibleNat

public section

/-- error: priority-independent postponement: distinct dictionaries -/
#guard_msgs (substring := true) in
#check_postponed_definition publicVisibleLater : Nat := readVisibleLater visibleNat

end

assert_not_exists publicVisibleLater

-- The replay can succeed even when the native declaration itself is rejected.
/-- error: private declaration `checkedLater` has already been declared -/
#guard_msgs in
#check_postponed_definition checkedLater : Nat := readLater writtenNat

run_cmd do
  let env ← getEnv
  let published := (checkedPostponements env).map (privateToUserName ·.definition.declaration)
  unless published == #[`checkedLater, `checkedOutput, `permutedOutput, `privateVisibleLater] &&
      (checkedDefinitions env).map (privateToUserName ·.declaration) == published do
    throwError "a rejected command published or changed postponement evidence"
