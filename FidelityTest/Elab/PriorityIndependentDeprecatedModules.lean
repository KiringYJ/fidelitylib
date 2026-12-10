/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Lean.Elab.Command
meta import all Mathlib.Lean.Elab.PriorityIndependent.DeprecatedModules

/-! # Native forwarding module deprecation receipts -/

open Lean Elab Command Frontend
open Mathlib.Elab.PriorityIndependent

private meta def checkDirectives (source : String)
    (expected : Array (Option (Option String × String))) : CommandElabM Unit := do
  let input := Parser.mkInputContext source "<deprecation producer>"
  let opts := (Elab.async.set (← getOptions) false).setBool `warningAsError false
  let run : FrontendM Unit := do
    for entry in expected do
      let before ← getCommandState
      let initial := (← get).parserState
      if ← processCommand then throw <| IO.userError "missing test directive"
      let after ← getCommandState
      let stx := (← get).commands.back!
      if let some err := (Producer.commandErrors after)[0]? then
        throw <| IO.userError (← err.toString)
      let obs ← IO.ofExcept (Producer.observe stx before.env after.env)
      let verify := fun after obs => DeprecatedModules.verifyDirective? input initial stx
        before after obs
      let actual := (verify after obs).map fun e => (e.message?, e.since?.getD "")
      unless actual == entry do throw <| IO.userError s!"unexpected verification: {repr actual}"
      if let some (message?, since) := entry then
        let noInfo := { after with infoState := { after.infoState with trees := {} } }
        let noWrite := { after with env := after.env.setDeprecatedModule none }
        let wrongDate := { after with
          env := after.env.setDeprecatedModule (some { message?, since? := some "2099-01-01" }) }
        let wrongMessage := { after with
          env := after.env.setDeprecatedModule
            (some { message? := some "wrong", since? := some since }) }
        let wrongModule := { after with env := after.env.setMainModule `WrongForwardingModule }
        let wrongScope := { after with scopes := [] }
        let extraOutput ← runCommandElabM <| withEnv after.env do
          liftCoreM <| addDecl <| .thmDecl {
            name := `unexpectedForwardingBody
            levelParams := []
            type := mkConst ``True
            value := mkConst ``True.intro }
          getEnv
        for bad in #[noInfo, noWrite, wrongDate, wrongMessage, wrongModule, wrongScope,
            { after with env := extraOutput }] do
          if (verify bad obs).isSome then throw <| IO.userError "accepted a forged transition"
        let moved := { obs with site := { obs.site with startByte := obs.site.startByte + 1 } }
        if (verify after moved).isSome then throw <| IO.userError "accepted a forged location"
    unless ← processCommand do throw <| IO.userError "unexpected extra test command"
  let state := { Command.mkState (← getEnv) {} opts with infoState := { enabled := true } }
  discard <| run.run ⟨input⟩ |>.run { commandState := state, parserState := {}, cmdPos := 0 }

run_cmd do
  checkDirectives "deprecated_module (since := \"2026-08-13\")" #[some (none, "2026-08-13")]
  checkDirectives r#"deprecated_module "use New\nModule" (since := "v2.1")"#
    #[some (some "use New\nModule", "v2.1")]
  checkDirectives "deprecated_module \"missing date\"" #[none]
  checkDirectives "deprecated_module (since := \"\")" #[none]
  checkDirectives "set_option pp.universes true in deprecated_module (since := \"v2.1\")" #[none]
  checkDirectives "deprecated_module (since := \"v2.1\")\ndeprecated_module (since := \"v2.2\")"
    #[some (none, "v2.1"), none]
  checkDirectives "deprecated_module (since := \"v2.1\") -- in a comment"
    #[some (none, "v2.1")]

local elab "insideForwarder" : command => pure ()

run_cmd do
  checkDirectives "deprecated_module (since := \"v2.1\")\ninsideForwarder"
    #[some (none, "v2.1"), none]

-- Supply the same native leading syntax when varying the following source lexeme. This checks
-- the dispatch guard itself before the independent top-level command-info check can reject `in`.
run_cmd do
  let sourceStart := "deprecated_module (since := \"v2.1\")\n"
  let input := Parser.mkInputContext sourceStart "<deprecation continuation>"
  let opts := Elab.async.set (← getOptions) false
  let env ← getEnv
  let state := { Command.mkState env {} opts with infoState := { enabled := true } }
  let run : FrontendM Syntax := do
    if ← processCommand then throw <| IO.userError "expected a native command"
    return (← get).commands.back!
  let (stx, _) ← run.run ⟨input⟩ |>.run { commandState := state, parserState := {}, cmdPos := 0 }
  let some range := stx.getRange? (canonicalOnly := true) | throwError "missing native range"
  let pmctx : Parser.ParserModuleContext := ⟨env, opts, .anonymous, []⟩
  for (suffix, expected) in #[
      ("", true), ("-- in a comment", true), ("insideForwarder", true), ("«in»", true),
      ("in.foo", true), ("in\nsection", false), ("/- trivia -/ in\nsection", false)] do
    let input := Parser.mkInputContext (sourceStart ++ suffix) "<deprecation continuation>"
    unless DeprecatedModules.trustedDispatch input pmctx {} stx range == expected do
      throwError "unexpected continuation classification for {suffix}"

section

local syntax (priority := low) "deprecated_module" (" (" "since" " := " str ")") : command

run_cmd checkDirectives "deprecated_module (since := \"2026-08-13\")" #[none]

end

private meta def declineDeprecation : CommandElab := fun _ => throwUnsupportedSyntax

section

attribute [local command_elab Lean.Parser.Command.deprecated_module] declineDeprecation

run_cmd checkDirectives "deprecated_module (since := \"2026-08-13\")" #[none]

end

run_cmd do
  for (source, expected) in #[
      ("module\npublic import Mathlib.Order.Basic", some #[`Mathlib.Order.Basic]),
      ("module\nimport Mathlib.Order.Basic", none),
      ("module\npublic meta import Mathlib.Order.Basic", none),
      ("public import Mathlib.Order.Basic", none),
      ("module", none)] do
    let input := Parser.mkInputContext source "<forwarding header>"
    let (header, _, errors) ← Parser.parseHeader input
    let actual := if errors.hasErrors then none else DeprecatedModules.forwardingImports? ⟨header⟩
    unless actual == expected do
      throwError "wrong forwarding header classification for {source}"
