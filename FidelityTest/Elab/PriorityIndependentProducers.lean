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
  for source in ["section", "section Example", "end", "end Example",
      "/-! Plain module documentation. -/"] do
    checkScopeCommand source true
  for source in ["def test := 0", "section Example in def test := 0", "variable (x : Nat)",
      "public section", "namespace Example", "set_option pp.all true"] do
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

attribute [local command_elab Lean.Parser.Command.section] declineNamespace
run_cmd checkScopeCommand "section Example" false

end

section

attribute [local macro Lean.Parser.Command.section] declineNamespaceMacro
run_cmd checkScopeCommand "section Example" false

end

section

local syntax (priority := low) "section" ident : command
run_cmd checkScopeCommand "section Example" false

end

section

local syntax (priority := low) "public " "section" : command
run_cmd checkPublicSection "public section" false

end

private meta def checkScopeChanges (source : String) (expected : Array Bool)
    (classify : Parser.InputContext → Command.State → Command.State →
      Parser.ModuleParserState → Syntax → Bool) : CommandElabM Unit := do
  let input := Parser.mkInputContext source "<sort binders>"
  let opts := Elab.async.set (← getOptions) false
  let visit : Frontend.FrontendM Unit := do
    for expect in expected do
      let before ← Frontend.getCommandState
      let ps ← Frontend.getParserState
      if ← Frontend.processCommand then throw <| IO.userError "missing binder command"
      let cmd := (← get).commands.back!
      let after ← Frontend.getCommandState
      if let some msg := (commandErrors after)[0]? then throw <| IO.userError (← msg.toString)
      let obs ← IO.ofExcept <| observe cmd before.env after.env
      unless obs.outputs.isEmpty && classify input before after ps cmd == expect do
        throw <| IO.userError s!"wrong directive classification for {cmd}"
      if expect then
        let erased := { after with infoState := { after.infoState with trees := {} } }
        let reverted := { after with scopes := before.scopes, env := before.env }
        if classify input before erased ps cmd || classify input before reverted ps cmd then
          throw <| IO.userError "accepted missing elaboration info or state update"
    unless ← Frontend.processCommand do throw <| IO.userError "unexpected extra binder command"
  let state := { Command.mkState (← getEnv) {} opts with infoState := { enabled := true } }
  discard <| visit.run ⟨input⟩ |>.run { commandState := state, parserState := {}, cmdPos := 0 }

private meta def checkBinderCommands (source : String) (expected : Array Bool) :=
  checkScopeChanges source expected fun input before after _ stx =>
    isPureBinderCommand input before after stx

public class BinderDependency (A : Type*) where
  tag : Nat

public class UsesBinderDictionary (A : Type*) [BinderDependency A] where
  tag : Nat

public abbrev ForgetBinderDictionary (A : Type*) [BinderDependency A] := A

public class RankedBinder.{v, u} (A : Type u) where
  data : Type v

public def BinderFamily (A : Type*) := A → Prop

public def BinderDictionaryFamily (A : Type*) [BinderDependency A] := A

run_cmd do
  checkBinderCommands "universe u_1 u\nvariable {A B : Type*} (C D : Type u)" #[true, true]
  checkBinderCommands "variable {A : Type*} [Inhabited A]\nvariable {B : Type*}" #[true, true]
  checkBinderCommands "variable {A : Type*}\nuniverse u_1\nvariable {B : Type*}" #[true, true, true]
  checkBinderCommands "universe u v\nvariable {A : Type u} [RankedBinder.{v} A]\nvariable (a : A)"
    #[true, true, true]
  checkBinderCommands "variable {A B : Type*}\nvariable [d : BinderDependency A] [SMul A B]"
    #[true, true]
  checkBinderCommands
    ("variable {A B : Type*}\nvariable [BinderDependency A] [UsesBinderDictionary A]\n" ++
      "variable [SMul A B]")
    #[true, false, false]
  checkBinderCommands
    "variable {A B : Type*} [BinderDependency A]\nvariable [SMul (ForgetBinderDictionary A) B]"
    #[true, false]
  checkBinderCommands "variable {A : Type _}" #[false]
  checkBinderCommands
    ("section\nuniverse u v\nvariable (A B C : Type u) [RankedBinder.{v} A] (a : A)\n" ++
      "variable {C A}\nvariable (A) {B}\nvariable (C B)\nend")
    #[false, true, true, true, true, true, false]
  checkBinderCommands
    "variable {A : Type*} [BinderDependency A] [UsesBinderDictionary A]\nvariable (A)"
    #[false, false]
  checkBinderCommands "variable {A : Type*}\nvariable {A : Type*}\nvariable (A)"
    #[true, false, false]
  checkBinderCommands "variable (A : Type*)\nvariable {A} (a : A)" #[true, false]
  checkBinderCommands
    ("universe u\nvariable {A : Type u} {X : Sort u} {f g : A → Type*} {p : X → Prop}\n" ++
      "variable {B : Type*} {h : A → B} {s t : BinderFamily A} {U : BinderFamily (BinderFamily A)}\n" ++
      "variable (f U)")
    #[true, true, true, true]
  checkBinderCommands
    "variable {A : Type*} [BinderDependency A]\nvariable {B : BinderDictionaryFamily A}"
    #[true, false]
  checkBinderCommands
    "variable {A : Type*} [BinderDependency A]\nvariable {B : BinderFamily A}" #[true, true]

section

local syntax (priority := low) "(" term ")" : term
run_cmd do
  checkBinderCommands "variable {A : Type*} {x : BinderFamily (BinderFamily A)}" #[false]

end

section

local syntax:25 (priority := low) term:26 " → " term:25 : term
run_cmd checkBinderCommands "variable {A B : Type*}\nvariable {f : A → B}" #[true, false]

end

section

attribute [local command_elab Lean.Parser.Command.variable] declineNamespace
run_cmd checkBinderCommands "variable (A : Type*)\nvariable {A}" #[false, false]

end

section

local syntax (priority := low) "variable" "{" ident "}" : command
run_cmd checkBinderCommands "variable (A : Type*)\nvariable {A}" #[false, false]

end

section

attribute [local command_elab Lean.Parser.Command.universe] declineNamespace
run_cmd checkBinderCommands "universe u" #[false]

end

section

local syntax (priority := low) "Type*" : term
run_cmd checkBinderCommands "variable {A : Type*}" #[false]

end

section

local notation:max "BinderAlias" => _root_.SMul
run_cmd checkBinderCommands "variable {A B : Type*} [BinderAlias A B]" #[false]

end

namespace DirectiveLeft
public def ambiguousTestName : Nat := 1
end DirectiveLeft

namespace DirectiveRight
public def ambiguousTestName : Nat := 2
end DirectiveRight

run_cmd do
  checkScopeChanges "@[expose] public section\n@[expose] public noncomputable section"
    #[true, true] isPureDirective
  checkScopeChanges "noncomputable section\nnoncomputable section" #[true, true] isPureDirective
  checkScopeChanges "@[expose] public section\nnoncomputable section" #[true, true] isPureDirective
  checkScopeChanges "noncomputable section Named" #[false] isPureDirective
  checkScopeChanges "noncomputable section in set_option pp.all true" #[false] isPureDirective
  checkScopeChanges "@[expose] public section Named" #[false] isPureDirective
  checkScopeChanges "@[expose] public section in set_option pp.all true" #[false] isPureDirective
  checkScopeChanges "assert_not_exists UnavailableDirectiveName Nat.unavailableProjection"
    #[true] isPureDirective
  -- Native Lean catches ambiguity too. Its extension records the command although the name exists.
  checkScopeChanges "open DirectiveLeft DirectiveRight\nassert_not_exists ambiguousTestName"
    #[false, false] isPureDirective

section

local syntax (priority := low) "@[" "expose" "]" "public" "section" : command
run_cmd checkScopeChanges "@[expose] public section" #[false] isPureDirective

end

section

local syntax (priority := low) "noncomputable" "section" : command
run_cmd checkScopeChanges "noncomputable section" #[false] isPureDirective

end

section

attribute [local command_elab Lean.Parser.Command.assertNotExists] declineNamespace
run_cmd checkScopeChanges "assert_not_exists UnavailableDirectiveName" #[false] isPureDirective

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

-- Use the real command frontend: the consumer receives the command info and kernel environment
-- that Lean actually produced while processing this source, including namespace/visibility.
private meta def checkAuthored (source : String) (expected : Option Name)
    (hasAux := false) : CommandElabM Unit := do
  let input := Parser.mkInputContext source "<declaration producer>"
  let opts := Elab.async.set (← getOptions) false
  let run : Frontend.FrontendM Unit := do
    repeat
      let state ← Frontend.getCommandState
      let scope := state.scopes.head!
      let pmctx : Parser.ParserModuleContext :=
        ⟨state.env, scope.opts, scope.currNamespace, scope.openDecls⟩
      let done ← Frontend.processCommand
      let stx := (← get).commands.back!
      let after ← Frontend.getCommandState
      if let some msg := (commandErrors after)[0]? then throw <| IO.userError (← msg.toString)
      if done then throw <| IO.userError "missing fixture command"
      unless stx.isOfKind ``Parser.Command.declaration || stx.isOfKind ``Parser.Command.mutual ||
          stx.isOfKind `lemma do
        continue
      let obs ← IO.ofExcept <| observe stx state.env after.env
      let key ← Frontend.runCommandElabM <| authoredDeclarationOutput? input pmctx stx after obs
      unless key.map (·.declName) == expected do
        throw <| IO.userError s!"wrong producer for {source}: {toJson key}"
      if let some key := key then
        unless key.site == obs.site do throw <| IO.userError "wrong source site"
        if hasAux && !obs.outputs.any (· != key.declName) then
          throw <| IO.userError "expected auxiliary"
        let wrong := { obs with site := { obs.site with startByte := obs.site.startByte + 1 } }
        let missing := { after with infoState := { after.infoState with trees := {} } }
        let ranges? ← Frontend.runCommandElabM (Lean.findDeclarationRanges? key.declName)
        let some ranges := ranges? | throw <| IO.userError "missing test declaration ranges"
        let wrongRanges := { ranges with selectionRange := ranges.range }
        let copied := { after with env := declRangeExt.insert after.env key.declName wrongRanges }
        for (state', obs') in #[(after, wrong), (missing, obs), (copied, obs)] do
          let falseKey ← Frontend.runCommandElabM <|
            authoredDeclarationOutput? input pmctx stx state' obs'
          if falseKey.isSome then throw <| IO.userError "accepted mismatched producer evidence"
      break
  let initial := { Command.mkState (← getEnv) {} opts with infoState := { enabled := true } }
  discard <| run.run ⟨input⟩ |>.run { commandState := initial, parserState := {}, cmdPos := 0 }

public class ProducerFlag : Prop where
  given : True

public structure ProducerChoice where
  value : Nat

run_cmd do
  checkAuthored "public theorem ScopedProducer.ok : True := True.intro" (some `ScopedProducer.ok)
  checkAuthored "public lemma ScopedProducer.synonym : True := True.intro"
    (some `ScopedProducer.synonym)
  checkAuthored "public instance namedPropProducer : ProducerFlag := ⟨True.intro⟩"
    (some `namedPropProducer)
  checkAuthored "public instance namedDataProducer : Inhabited ProducerChoice := ⟨⟨1⟩⟩"
    (some `namedDataProducer)
  checkAuthored "namespace ScopedProducer\npublic theorem _root_.RootProducer.ok : True := True.intro"
    (some `RootProducer.ok)
  checkAuthored
    "namespace ScopedProducer\npublic instance _root_.RootProducer.flag : ProducerFlag := ⟨True.intro⟩"
    (some `RootProducer.flag)
  let name := mkPrivateName (← getEnv) `ScopedProducer.secret
  checkAuthored "namespace ScopedProducer\nprivate def secret : Nat := 1" (some name)
  checkAuthored "public def withHelper : Nat := localHelper where\n  localHelper := 1"
    (some `withHelper) true
  checkAuthored "mutual\n def notCovered : Nat := 0\nend" none

private meta def declineDeclarationProducer : CommandElab := fun _ => throwUnsupportedSyntax

section

attribute [local command_elab Lean.Parser.Command.declaration] declineDeclarationProducer
run_cmd checkAuthored "public theorem unsupportedDispatch : True := True.intro" none

end

run_cmd do
  let env ← getEnv
  unless env.isImportedConst ``LinearOrder.lift do throwError "missing test import"
  let input := Parser.mkInputContext "abbrev LinearOrder.lift : Nat := 0" "<imported>"
  let pmctx : Parser.ParserModuleContext := ⟨env, ← getOptions, .anonymous, []⟩
  let (stx, _, _) := Parser.parseCommand input pmctx {} {}
  let obs ← ofExcept (observe stx env env)
  let claimed := { obs with outputs := #[``LinearOrder.lift] }
  if (← authoredDeclarationOutput? input pmctx stx (← get) claimed).isSome then
    throwError "accepted existing imported declaration as current output"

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
    let mut authored := #[]
    repeat
      let stateBefore ← getCommandState
      let before := stateBefore.env
      let done ← processCommand
      let state ← getCommandState
      if let some msg := (commandErrors state)[0]? then throw <| IO.userError (← msg.toString)
      let stx := (← get).commands.back!
      if stx.isOfKind ``Parser.Command.eoi then break
      if done then throw <| IO.userError "producer observation terminated before end of input"
      let obs ← IO.ofExcept (observe stx before state.env)
      for name in [`Order.Preimage, `not_lt_iff_not_le_or_ge, `not_lt_iff_le_imp_ge,
          `LinearOrder.lift] do
        if obs.outputs.contains name then
          let sc := stateBefore.scopes.head!
          let pmctx : Parser.ParserModuleContext :=
            ⟨before, sc.opts, sc.currNamespace, sc.openDecls⟩
          let key ← runCommandElabM (authoredDeclarationOutput? ctx pmctx stx state obs)
          unless key.map (·.declName) == some name do
            throw <| IO.userError s!"missing producer {name}"
          authored := authored.push name
      if obs.outputs.contains `Pi.instCompl || obs.outputs.contains `LinearOrder.lift then
        observations := observations.push obs
        if observations.size == 2 then break
    unless authored == #[`Order.Preimage, `not_lt_iff_not_le_or_ge, `not_lt_iff_le_imp_ge,
        `LinearOrder.lift] do
      throw <| IO.userError "missing authored Order.Basic declarations"
    return observations
  let initial := { Command.mkState env messages opts with infoState := {enabled := true} }
  let (observations, _) ← visit.run {inputCtx := ctx} |>.run {
    commandState := initial, parserState, cmdPos := 0 }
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
