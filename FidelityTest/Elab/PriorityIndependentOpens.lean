/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.Order.Filter.Basic
public meta import Mathlib.Lean.Elab.PriorityIndependent.Opens

/-! # Native namespace activation and the limits of the registration-only check -/

open Lean Elab Command Frontend Mathlib.Elab.PriorityIndependent

public structure OpenFixture.Carrier where
  value : Nat

namespace OpenFixture.Callback

scoped instance activated : Inhabited OpenFixture.Carrier := ⟨⟨3⟩⟩

end OpenFixture.Callback

namespace OpenFixture.Function

public def token : Nat := 1

end OpenFixture.Function

private meta def checkCommands (source : String) (expected : Array Bool)
    (instanceActivates := false) : CommandElabM Unit := do
  let input := Parser.mkInputContext source "<namespace activation>"
  -- The shadowing controls deliberately trigger the native ambiguity warning.
  let opts := (Elab.async.set (← getOptions) false).setBool `warningAsError false
  let visit : FrontendM Unit := do
    for expect in expected, ordinal in *...expected.size do
      let before ← getCommandState
      if ← processCommand then throw <| IO.userError "missing fixture command"
      let cmd := (← get).commands.back!
      let after ← getCommandState
      if let some msg := (Producer.commandErrors after)[0]? then
        throw <| IO.userError (← msg.toString)
      let obs ← IO.ofExcept <| Producer.observe cmd before.env after.env
      let actual := Opens.isPureExport input before after cmd ||
        (← Opens.isPureNamespaceDirective input before after cmd)
      unless obs.outputs.isEmpty && actual == expect do
        throw <| IO.userError s!"unexpected namespace classification for {cmd}"
      if expect then
        let missing := { after with infoState := { enabled := true } }
        if Opens.isPureExport input before missing cmd ||
            (← Opens.isPureNamespaceDirective input before missing cmd) then
          throw <| IO.userError "accepted missing native command evidence"
        if Opens.isPureExport input before { after with env := before.env } cmd then
          throw <| IO.userError "accepted missing export alias update"
      if instanceActivates && ordinal == 0 then
        unless !Meta.isInstanceCore before.env ``OpenFixture.Callback.activated &&
            Meta.isInstanceCore after.env ``OpenFixture.Callback.activated do
          throw <| IO.userError "expected the scoped instance callback to update the native index"
    unless ← processCommand do throw <| IO.userError "unexpected extra command"
  let state := { Command.mkState (← getEnv) {} opts with infoState := { enabled := true } }
  discard <| visit.run ⟨input⟩ |>.run { commandState := state, parserState := {}, cmdPos := 0 }

run_cmd do
  checkCommands "open Function Set\nopen scoped symmDiff\nopen OpenFixture.Function"
    #[true, true, true]
  checkCommands "open scoped OpenFixture.Callback\nopen scoped OpenFixture.Callback"
    #[false, true] true
  checkCommands "namespace OpenFixture.Callback.Nested" #[false] true
  checkCommands "namespace OpenFixture.NewNamespace.Nested" #[true]
  checkCommands "namespace OpenFixture\nopen Function" #[true, false]
  checkCommands "open Function in #synth Inhabited Nat" #[false]
  checkCommands "export OpenFixture.Function (token)" #[true]
  checkCommands "namespace ExportFixture\nexport OpenFixture.Function (token)\nend ExportFixture"
    #[true, true, false]
  checkCommands "namespace OpenFixture\nexport Function (token)" #[true, false]

private meta def declineOpen : CommandElab := fun _ => throwUnsupportedSyntax

section

attribute [local command_elab Lean.Parser.Command.open] declineOpen
run_cmd checkCommands "open Function" #[false]

end
