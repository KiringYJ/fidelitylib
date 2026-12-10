/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Mathlib.Lean.Elab.PriorityIndependent.Options
public import Mathlib.CategoryTheory.Functor.Basic

/-! # Native literal option updates -/

open Lean Elab Command Frontend
open Mathlib.Elab.PriorityIndependent

private meta def checkOption (source : String) (expected : Option (Name × Bool × Bool)) :
    CommandElabM Unit := do
  let input := Parser.mkInputContext source "<option update>"
  let opts := Elab.async.set (← getOptions) false
  let run : FrontendM Unit := do
    let before ← getCommandState
    let initial := (← get).parserState
    if ← processCommand then throw <| IO.userError "missing option fixture"
    let after ← getCommandState
    let stx := (← get).commands.back!
    if let some err := (Producer.commandErrors after)[0]? then
      throw <| IO.userError (← err.toString)
    let obs ← IO.ofExcept <| Producer.observe stx before.env after.env
    let verify := fun after obs => runCommandElabM <|
      Mathlib.Elab.PriorityIndependent.Options.verifyOption? input initial stx before after obs
    let receipt ← verify after obs
    unless receipt.map (fun r => (r.name, r.value, r.child?.isSome)) == expected do
      throw <| IO.userError s!"unexpected verification for {source}"
    if let some receipt := receipt then
      if let some child := receipt.child? then
        unless child == stx[2] && child.getRange? == stx[2].getRange? && !obs.outputs.isEmpty do
          throw <| IO.userError "accepted scoped update lost its authored declaration"
      let badScopes := after.scopes.modifyHead fun scope =>
        { scope with opts := scope.opts.setBool receipt.name (!receipt.value) }
      let extraOpts := after.scopes.modifyHead fun scope =>
        { scope with opts := scope.opts.setBool `pp.universes true }
      let missing := { after with infoState := { after.infoState with trees := {} } }
      for bad in #[{ after with scopes := badScopes }, { after with scopes := extraOpts },
          missing] do
        if (← verify bad obs).isSome then throw <| IO.userError "accepted a forged scope transition"
      let shifted := { obs with site := { obs.site with startByte := obs.site.startByte + 1 } }
      if (← verify after shifted).isSome then throw <| IO.userError "accepted a forged site"
  let state := { Command.mkState (← getEnv) {} opts with infoState := { enabled := true } }
  discard <| run.run ⟨input⟩ |>.run { commandState := state, parserState := {}, cmdPos := 0 }

run_cmd do
  checkOption "set_option mathlib.tactic.category.grind true"
    (some (`mathlib.tactic.category.grind, true, false))
  checkOption "set_option mathlib.tactic.category.grind false"
    (some (`mathlib.tactic.category.grind, false, false))
  checkOption "set_option linter.docPrime false in\nprivate def optionFixtureValue : Nat := 0"
    (some (`linter.docPrime, false, true))
  checkOption "set_option linter.unusedVariables false -- a comment containing in"
    (some (`linter.unusedVariables, false, false))
  checkOption "set_option maxRecDepth 42" none
  checkOption "set_option pp.universes true" none

section

local syntax (priority := low) "set_option " ident " true" : command

run_cmd checkOption "set_option mathlib.tactic.category.grind true" none

end

private meta def declineSetOption : CommandElab := fun _ => throwUnsupportedSyntax

section

attribute [local command_elab Lean.Parser.Command.set_option] declineSetOption

run_cmd checkOption "set_option mathlib.tactic.category.grind true" none

end
