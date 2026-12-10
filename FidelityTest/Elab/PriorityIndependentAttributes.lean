/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.CategoryTheory.Functor.Basic
public meta import Mathlib.Lean.Elab.PriorityIndependent.Attributes
meta import Lean.Elab.Frontend

/-! # Source receipts for native simp registrations -/

open Lean Elab Command Frontend Mathlib.Elab.PriorityIndependent

public theorem AttrFixture.equality (n : Nat) : Nat.succ n = n + 1 := rfl
public def AttrFixture.data : Nat := 5
public theorem AttrFixture.conjunction (n : Nat) :
    Nat.succ n = n + 1 ∧ Nat.succ n + 1 = Nat.succ (Nat.succ n) := ⟨rfl, rfl⟩

private meta def inspectCurrent (input : Parser.InputContext) (expected : Bool) :
    FrontendM Unit := do
  let before ← getCommandState
  if ← processCommand then throw <| IO.userError "missing attribute fixture command"
  let stx := (← get).commands.back!
  let after ← getCommandState
  if let some error := (Producer.commandErrors after)[0]? then
    throw <| IO.userError (← error.toString)
  unless (← Attributes.isCheckedSimpAttribute input before after stx) == expected do
    throw <| IO.userError s!"unexpected simp attribute classification for {stx}"
  if expected then
    let missingInfo := { after with infoState := { enabled := true } }
    if ← Attributes.isCheckedSimpAttribute input before missingInfo stx then
      throw <| IO.userError "accepted missing native command evidence"
    let missingDelta := { after with env := before.env }
    if ← Attributes.isCheckedSimpAttribute input before missingDelta stx then
      throw <| IO.userError "accepted missing native simp registration"

private meta def inspect (source : String) (expected : Bool) (child := false) : CommandElabM Unit := do
  let input := Parser.mkInputContext source "<attribute fixture>"
  let opts := Elab.async.set (← getOptions) false
  let initial := { Command.mkState (← getEnv) {} opts with infoState := { enabled := true } }
  let replay : FrontendM Unit := do
    inspectCurrent input expected
    if child then
      let state ← getCommandState
      unless state.env.contains `AttrFixture.child do
        throw <| IO.userError "lost the declaration supplied by the child command"
  discard <| replay.run ⟨input⟩ |>.run { commandState := initial, parserState := {}, cmdPos := 0 }

run_cmd do
  inspect "attribute [simp] AttrFixture.equality" true
  inspect "attribute [simp] AttrFixture.data" false
  inspect "attribute [simp] AttrFixture.conjunction" false
  inspect "attribute [local simp] AttrFixture.equality" false
  inspect "attribute [local simp] AttrFixture.equality in public def AttrFixture.child : Nat := 5"
    false true

private meta def declineAttribute : CommandElab := fun _ => throwUnsupportedSyntax

section

attribute [local command_elab Lean.Parser.Command.attribute] declineAttribute

run_cmd inspect "attribute [simp] AttrFixture.equality" false

end

section

local elab (priority := low) "attribute " "[" "simp" "]" ident : command => pure ()

run_cmd inspect "attribute [simp] AttrFixture.equality" false

end

-- Use a fresh process to initialize the source environment and its native callbacks.
private meta def functorReplay : String := r#"
import Mathlib.Lean.Elab.PriorityIndependent.Attributes
import Lean.Elab.Frontend

open Lean Elab Command Frontend Mathlib.Elab.PriorityIndependent

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let setup ← ModuleSetup.load ".lake/build/ir/Mathlib/CategoryTheory/Functor/Basic.setup.json"
  unless setup.name == `Mathlib.CategoryTheory.Functor.Basic do
    throw <| IO.userError "wrong Lake setup for the Functor source"
  let path := "Mathlib/CategoryTheory/Functor/Basic.lean"
  let input := Parser.mkInputContext (← IO.FS.readFile path) path
  let (header, parserState, messages) ← Parser.parseHeader input
  let header : HeaderSyntax := header
  let opts := setup.options.toOptions
  setup.dynlibs.forM Lean.loadDynlib
  let (env, messages) ← processHeaderCore header.startPos (setup.imports?.getD header.imports)
    (setup.isModule || header.isModule) opts messages input
    (mainModule := setup.name) (package? := setup.package?) (arts := setup.importArts)
    (plugins := setup.plugins) (headerStx? := header) (leakEnv := true)
  if let some error := messages.toArray.find? (·.severity == .error) then
    throw <| IO.userError (← error.toString)
  let opts := Elab.async.set (← Language.Lean.reparseOptions opts) false
  let initial := { Command.mkState env messages opts with infoState := { enabled := true } }
  let visit : FrontendM Unit := do
    repeat
      let before ← getCommandState
      if ← processCommand then throw <| IO.userError "missing the Functor source attribute command"
      let stx := (← get).commands.back!
      let after ← getCommandState
      if let some error := (Producer.commandErrors after)[0]? then
        throw <| IO.userError (← error.toString)
      if let some r := stx.getRange? then
        if String.Pos.Raw.extract input.inputString r.start r.stop ==
            "attribute [simp] Functor.map_id Functor.map_comp" then
          unless ← Attributes.isCheckedSimpAttribute input before after stx do
            throw <| IO.userError "the actual Functor simp command lacked a receipt"
          return
  discard <| visit.run ⟨input⟩ |>.run { commandState := initial, parserState, cmdPos := parserState.pos }
"#

run_cmd do
  let setup ← IO.getEnv "FIDELITY_ATTRIBUTE_FIXTURE_SETUP"
  let setupArgs := setup.toArray.map fun path => s!"--setup={path}"
  let result ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #["-j1"] ++ setupArgs ++ #["--stdin", "--run", "AttributeReplay.lean"]
  } (some functorReplay)
  unless result.exitCode == 0 do
    throwError "Functor source replay failed\n{result.stdout}{result.stderr}"
