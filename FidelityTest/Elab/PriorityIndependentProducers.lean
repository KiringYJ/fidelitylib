/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.Order.Basic
public meta import Mathlib.Lean.Elab.PriorityIndependent.Producers

/-! # Source-command and generated-declaration provenance -/

open Lean Elab Command Mathlib.Elab.PriorityIndependent.Producer

private meta def checkScopeCommand (source : String) (expected : Bool) : CommandElabM Unit := do
  let env ← getEnv
  let cmd ← ofExcept <| Parser.runParserCategory env `command source
  unless isBuiltinScopeCommand env cmd == expected do
    throwError "unexpected scope-command classification for {source}"

private meta def checkPublicSection (source : String) (expected : Bool) : CommandElabM Unit := do
  let input := Parser.mkInputContext source "<public section>"
  let pmctx : Parser.ParserModuleContext :=
    ⟨← getEnv, ← getOptions, ← getCurrNamespace, ← getOpenDecls⟩
  let (cmd, _, errors) := Parser.parseCommand input pmctx {} {}
  unless !errors.hasErrors && isBuiltinPublicSection input pmctx {} cmd == expected do
    throwError "unexpected public-section classification for {source}"

run_cmd do
  for source in ["section", "section Example", "namespace Example", "end", "end Example",
      "/-! Plain module documentation. -/"] do
    checkScopeCommand source true
  for source in ["def test := 0", "section Example in def test := 0", "variable (x : Nat)",
      "public section", "set_option pp.all true"] do
    checkScopeCommand source false
  let env ← getEnv
  let doc ← ofExcept <| Parser.runParserCategory env `command "/-! Documentation. -/"
  let verso := doc.setArg 1 (.node .none ``Parser.Command.versoCommentBody #[])
  if isBuiltinScopeCommand env verso then throwError "unexpectedly accepted executable documentation"
  checkPublicSection "public section\n\ntheorem test : True := True.intro" true
  checkPublicSection "public section Example" false
  checkPublicSection "@[expose] public section" false
  checkPublicSection "public section in def test := 0" false

private meta def declineNamespace : CommandElab := fun _ => throwUnsupportedSyntax
private meta def declineNamespaceMacro : Macro := fun _ => Macro.throwUnsupported

section

attribute [local command_elab Lean.Parser.Command.namespace] declineNamespace
run_cmd checkScopeCommand "namespace Example" false

end

section

attribute [local macro Lean.Parser.Command.namespace] declineNamespaceMacro
run_cmd checkScopeCommand "namespace Example" false

end

section

local syntax (priority := low) "namespace" ident : command
run_cmd checkScopeCommand "namespace Example" false

end

section

local syntax (priority := low) "public " "section" : command
run_cmd checkPublicSection "public section" false

end

local elab "reenter_command " name:ident : command => do
  elabCommand (← `(theorem $name : True := True.intro))

local elab "insert_declaration " name:ident : command => do
  liftCoreM <| addDecl <| .thmDecl {
    name := name.getId
    levelParams := []
    type := mkConst ``True
    value := mkConst ``True.intro }

local elab "#check_outputs " "[" names:ident,* "]" " in " cmd:command : command => do
  let before ← getEnv
  elabCommand cmd
  let after ← getEnv
  let obs ← ofExcept <| observe cmd before after
  ofExcept <| obs.checkRecords (names.getElems.map (⟨obs.site, ·.getId⟩))

public section

#check_outputs [reenteredOutput] in
reenter_command reenteredOutput

#check_outputs [insertedOutput] in
insert_declaration insertedOutput

/-- error: missing producer record for omittedOutput -/
#guard_msgs in
#check_outputs [] in
insert_declaration omittedOutput

end

/- A fresh Lean process initializes the owning imports before elaborating the original file.
Running module initializers again in the compiler that is building this fixture is unsafe. -/
private meta def orderReplay : String := r#"
import Mathlib.Lean.Elab.PriorityIndependent.Producers
open Lean Elab Frontend Mathlib.Elab.PriorityIndependent.Producer

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let setup ← ModuleSetup.load ".lake/build/ir/Mathlib/Order/Basic.setup.json"
  unless setup.name == `Mathlib.Order.Basic do throw <| IO.userError "wrong Lake module setup"
  let path ← findLean ("." :: (← getSrcSearchPath)) setup.name
  let ctx := Parser.mkInputContext (← IO.FS.readFile path) path.toString
  let (header, parserState, messages) ← Parser.parseHeader ctx
  let header : HeaderSyntax := header
  let opts := setup.options.toOptions
  let (env, messages) ← processHeaderCore header.startPos (setup.imports?.getD header.imports)
    (setup.isModule || header.isModule) opts messages ctx (leakEnv := true)
    (mainModule := setup.name) (package? := setup.package?) (arts := setup.importArts)
    (plugins := setup.plugins) (headerStx? := header)
  let opts := Elab.async.set (← Language.Lean.reparseOptions opts) false
  let visit : FrontendM (Array Observation) := do
    let mut observations := #[]
    repeat
      let before := (← getCommandState).env
      let done ← processCommand
      let state ← getCommandState
      if let some msg := (commandErrors state)[0]? then throw <| IO.userError (← msg.toString)
      let stx := (← get).commands.back!
      if stx.isOfKind ``Parser.Command.eoi then break
      if done then throw <| IO.userError "producer observation terminated before end of input"
      let obs ← IO.ofExcept (observe stx before state.env)
      if obs.outputs.contains `Pi.instCompl || obs.outputs.contains `LinearOrder.lift then
        observations := observations.push obs
        if observations.size == 2 then break
    return observations
  let (observations, _) ← visit.run {inputCtx := ctx} |>.run {
    commandState := Command.mkState env messages opts, parserState, cmdPos := 0 }
  let bad := Parser.mkInputContext "theorem asyncFailure : False := True.intro" "<async control>"
  let (_, failed) ← processCommand.run {inputCtx := bad} |>.run {
    commandState := Command.mkState env {} (Elab.async.set opts true)
    parserState := {}, cmdPos := 0 }
  if (commandErrors failed.commandState).isEmpty then throw <| IO.userError "lost elaboration error"
  IO.println (toJson observations).compress
"#

run_cmd do
  let env ← getEnv
  unless env.isImportedConst ``Pi.instHNot do throwError "expected an imported downstream candidate"
  let result ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #["-j1", "--stdin", "--run", "ProducerReplay.lean"] } (some orderReplay)
  unless result.exitCode == 0 do
    throwError "Order.Basic replay failed\n{result.stdout}{result.stderr}"
  let observations : Array Observation ← ofExcept <| Json.parse result.stdout >>= fromJson?
  let #[compl, lift] := observations | throwError "missing source commands in Order.Basic"
  let path ← findLean ("." :: (← getSrcSearchPath)) `Mathlib.Order.Basic
  let input := Parser.mkInputContext (← IO.FS.readFile path) path.toString
  for (obs, attr, outputs) in #[
      (compl, "to_dual instHNot",
        #[`Pi.instCompl, `Pi.instHNot, `Pi.instCompl.eq_1, `Pi.instHNot.eq_1]),
      (lift, "to_dual self", #[`LinearOrder.lift, `LinearOrder.lift._proof_1,
        `LinearOrder.lift._proof_2, `LinearOrder.lift._proof_3])] do
    let site := obs.site
    unless site.moduleName == `Mathlib.Order.Basic &&
        site.commandKind == ``Parser.Command.declaration do
      throwError "unexpected producer {site.moduleName} / {site.commandKind}"
    let source := String.Pos.Raw.extract input.inputString ⟨site.startByte⟩ ⟨site.endByte⟩
    unless source.contains attr do throwError "producer span omits {attr}"
    ofExcept <| obs.checkRecords (outputs.map (⟨site, ·⟩))
  -- Removing the direct-insertion record must still fail when the imported candidate is available.
  let records := compl.outputKeys.filter (·.declName != `Pi.instHNot)
  unless compl.checkRecords records == .error "missing producer record for Pi.instHNot" do
    throwError "missing producer record incorrectly accepted"
