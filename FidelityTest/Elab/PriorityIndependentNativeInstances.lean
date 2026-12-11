/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Mathlib.Lean.Elab.PriorityIndependent.NativeInstances
meta import Lean.Elab.Frontend

/-! # Native instance synthesis in an ordinary definition body -/

open Lean Elab Command Mathlib.Elab.PriorityIndependent.NativeInstances

local elab "#audit_native " cmd:command : command => elabCheckedDefinition cmd

public class NativeChoice where
  tag : Nat

public def readChoice [choice : NativeChoice] : Nat := choice.tag

public def hiddenOne : Nat := 7
public def hiddenTwo : Nat := 7

@[expose, implicit_reducible] public def choiceOne : NativeChoice := ⟨hiddenOne⟩
@[expose, implicit_reducible] public def choiceTwo : NativeChoice := ⟨hiddenTwo⟩

attribute [local instance] choiceOne choiceTwo

-- The same dictionaries coincide when the original elaborator can see both definition bodies.
#audit_native private def privateRead : Nat := readChoice

example : privateRead = 7 := by with_unfolding_all rfl

/-- error: priority-independent native instance: distinct dictionaries -/
#guard_msgs in
#audit_native @[expose] public def publicRead : Nat := readChoice

assert_not_exists publicRead

private def noChoice : Nat := 7

/-- error: priority-independent native instance: expected one query at the identifier, found 0 -/
#guard_msgs in
#audit_native private def noQuery : Nat := noChoice

-- Both queries have the same class and source span; the second can be a native cache hit.
set_option linter.overlappingInstances false in
private def readTwo [a : NativeChoice] [b : NativeChoice] : Nat × Nat := (a.tag, b.tag)

/-- error: priority-independent native instance: expected one query at the identifier, found 2 -/
#guard_msgs in
#audit_native private def twoQueries : Nat × Nat := readTwo

/-- error: priority-independent native instance: local instance context is unavailable -/
#guard_msgs in
#audit_native private def withLocal [NativeChoice] : Nat := readChoice

public class PilotChoice where
  value : Nat

public instance : PilotChoice := ⟨7⟩

public def readPilot [choice : PilotChoice] : Nat := choice.value

#check_instance_definition checkedFixture : Nat := readPilot

example : checkedFixture = 7 := rfl

private abbrev PilotNat := Nat

/-- error: priority-independent native instance: callee has a different result type -/
#guard_msgs in
#check_instance_definition differentResult : PilotNat := readPilot

assert_not_exists differentResult

run_cmd
  let #[entry] := checkedDefinitions (← getEnv) | throwError "expected one checked definition"
  let .defnInfo info ← getConstInfo entry.declaration | throwError "expected a definition"
  unless entry.declaration == (← resolveGlobalConstNoOverload (← `(checkedFixture))) &&
      entry.type == info.type && entry.value == info.value &&
      String.Pos.Raw.extract (← getFileMap).source ⟨entry.startByte⟩ ⟨entry.endByte⟩ ==
        "readPilot" do
    throwError "expected the checkedFixture declaration and its source range"

section

@[local command_elab Lean.Parser.Command.declaration]
private meta def alternativeDeclaration : CommandElab := fun _ => throwUnsupportedSyntax

/-- error: priority-independent native instance: unsupported command dispatch -/
#guard_msgs in
#check_instance_definition uncheckedDispatch : Nat := readPilot

end

assert_not_exists uncheckedDispatch

public structure WrittenNumeralCarrier where
  tag : Nat

@[expose, instance_reducible] public def writtenNumeralOne : OfNat WrittenNumeralCarrier 17 := ⟨⟨1⟩⟩
@[expose, instance_reducible] public def writtenNumeralTwo : OfNat WrittenNumeralCarrier 17 := ⟨⟨2⟩⟩

attribute [local instance] writtenNumeralOne

-- Elaborate an ordinary source command and check the receipt inside the test command.
private meta def replayNumeral (source : String) (traceQuery := true)
    (check : CheckedDefinition → CommandElabM Unit := fun _ => pure ()) : CommandElabM Unit := do
  let env ← getEnv
  let input := Parser.mkInputContext source "<ordinary numeral definition>"
  let opts := (Elab.async.set (← getOptions) false).setBool
    `trace.Meta.synthInstance.cache traceQuery
  let pmctx : Parser.ParserModuleContext := ⟨env, opts, .anonymous, []⟩
  let (cmd, _, errors) := Parser.parseCommand input pmctx {} {}
  if errors.hasErrors then throwError "invalid fixture syntax"
  let action : Frontend.FrontendM CheckedDefinition := do
    Frontend.elabCommandAtFrontend cmd
    Frontend.runCommandElabM addTraceAsMessages
    let after ← Frontend.getCommandState
    Frontend.runCommandElabM (verifyNumeralDefinition input pmctx {} cmd after)
  let (receipt, _) ← action.run { inputCtx := input } |>.run {
    commandState := Command.mkState env {} opts, parserState := {}, cmdPos := 0 }
  check receipt

run_cmd do
  let source := "def ordinaryNumeral : WrittenNumeralCarrier := 17"
  replayNumeral source (check := fun receipt => do
    unless (privateToUserName receipt.declaration) == `ordinaryNumeral &&
        receipt.type.isConstOf ``WrittenNumeralCarrier &&
        receipt.value.getAppArgs.back!.isConstOf ``writtenNumeralOne &&
        String.Pos.Raw.extract source ⟨receipt.startByte⟩ ⟨receipt.endByte⟩ == "17" do
      throwError "numeral receipt does not match native definition and source position")

/--
error: unexpected internal error: priority-independent numeral: explicit closed carrier required
-/
#guard_msgs in
run_cmd replayNumeral "def defaultedNumeral := 17"

/-- error: unexpected internal error: priority-independent numeral: missing unique literal query -/
#guard_msgs in
run_cmd replayNumeral "def unobservedNumeral : WrittenNumeralCarrier := 17" false

section

attribute [local instance] writtenNumeralTwo

/-- error: unexpected internal error: priority-independent numeral: distinct dictionaries -/
#guard_msgs in
run_cmd replayNumeral "def ambiguousNumeral : WrittenNumeralCarrier := 17"

end

section

local syntax (priority := low) num : term

/-- error: unexpected internal error: priority-independent numeral: unsupported source dispatch -/
#guard_msgs in
run_cmd replayNumeral "def shadowedNumeral : WrittenNumeralCarrier := 17"

end
