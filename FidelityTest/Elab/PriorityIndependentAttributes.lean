/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.CategoryTheory.Functor.Basic
public meta import Mathlib.Lean.Elab.PriorityIndependent.Attributes
public meta import Mathlib.Tactic.Simps.PriorityIndependent
meta import Lean.Elab.Frontend
meta import Mathlib.Tactic.ScopedNS

/-! # Source receipts for native simp and scoped notation registrations -/

open Lean Elab Command Frontend Mathlib.Elab.PriorityIndependent

public theorem AttrFixture.equality (n : Nat) : Nat.succ n = n + 1 := rfl
public def AttrFixture.data : Nat := 5
public theorem AttrFixture.conjunction (n : Nat) :
    Nat.succ n = n + 1 ∧ Nat.succ n + 1 = Nat.succ (Nat.succ n) := ⟨rfl, rfl⟩

public class AttrFixture.Registered where
  value : Nat

public instance AttrFixture.candidate : AttrFixture.Registered := ⟨5⟩

public structure AttrFixture.Pair where
  first : Nat
  second : Nat
  same : first = second

@[expose] public def AttrFixture.frozen (n : Nat) := Nat.succ n

private meta abbrev Checker :=
  Parser.InputContext → Command.State → Command.State → Syntax → IO Bool

private meta def inspect (source : String) (expected : Bool) (child := false)
    (classify : Checker := Attributes.isCheckedSimpAttribute) : CommandElabM Unit := do
  let input := Parser.mkInputContext source "<attribute fixture>"
  let opts := Elab.async.set (← getOptions) false
  let initial := { Command.mkState (← getEnv) {} opts with infoState := { enabled := true } }
  let replay : FrontendM Unit := do
    let before ← getCommandState
    if ← processCommand then throw <| IO.userError "missing attribute fixture command"
    let stx := (← get).commands.back!
    let after ← getCommandState
    if let some error := (Producer.commandErrors after)[0]? then
      throw <| IO.userError (← error.toString)
    unless (← classify input before after stx) == expected do
      throw <| IO.userError s!"unexpected attribute classification for {stx}"
    if expected then
      let missingInfo := { after with infoState := { enabled := true } }
      if ← classify input before missingInfo stx then
        throw <| IO.userError "accepted missing native command evidence"
      let missingDelta := { after with env := before.env }
      if ← classify input before missingDelta stx then
        throw <| IO.userError "accepted missing native registration"
    if child && !after.env.contains `AttrFixture.child then
      throw <| IO.userError "lost the declaration supplied by the child command"
  discard <| replay.run ⟨input⟩ |>.run { commandState := initial, parserState := {}, cmdPos := 0 }

run_cmd do
  inspect "attribute [simp] AttrFixture.equality" true
  inspect "attribute [simp] AttrFixture.data" false
  inspect "attribute [simp] AttrFixture.conjunction" false
  inspect "attribute [local simp] AttrFixture.equality" false
  inspect "attribute [local simp] AttrFixture.equality in public def AttrFixture.child : Nat := 5"
    false true
  inspect "attribute [grind =] AttrFixture.equality" true
    (classify := Attributes.isCheckedGrindAttribute)
  inspect "attribute [grind _=_] AttrFixture.equality" true
    (classify := Attributes.isCheckedGrindAttribute)
  inspect "attribute [local grind =] AttrFixture.equality" false
    (classify := Attributes.isCheckedGrindAttribute)
  inspect "attribute [instance 10] AttrFixture.candidate" true
    (classify := Attributes.isCheckedInstanceAttribute)
  inspect "attribute [instance] AttrFixture.candidate" true
    (classify := Attributes.isCheckedInstanceAttribute)
  inspect "attribute [local instance 10] AttrFixture.candidate" false
    (classify := Attributes.isCheckedInstanceAttribute)
  inspect "attribute [instance high] AttrFixture.candidate" false
    (classify := Attributes.isCheckedInstanceAttribute)

run_cmd do
  let check : Checker := fun i b a s => pure (Attributes.isCheckedReducibilityAttribute i b a s)
  inspect "attribute [implicit_reducible] AttrFixture.frozen" true (classify := check)
  inspect "attribute [instance_reducible] AttrFixture.frozen" true (classify := check)
  inspect "attribute [local instance_reducible] AttrFixture.frozen" false (classify := check)
  inspect "attribute [reducible] AttrFixture.frozen" false (classify := check)
  inspect "initialize_simps_projections AttrFixture.Pair" true
    (classify := SimpsEvidence.isCheckedProjectionInit)
  inspect "initialize_simps_projections AttrFixture.Pair (first → projected)" false
    (classify := SimpsEvidence.isCheckedProjectionInit)

private meta def projectionEquations (modifier : String) (expect : Bool) : CommandElabM Unit := do
  let source := "public section\ninitialize_simps_projections AttrFixture.Pair\n" ++
    "@[expose] def duplicate (x : Nat) : AttrFixture.Pair := ⟨x, x, rfl⟩\n" ++
    s!"attribute [{modifier}] duplicate"
  let input := Parser.mkInputContext source "<generated equations>"
  let opts := Elab.async.set (← getOptions) false
  let initial := { Command.mkState (← getEnv) {} opts with infoState := { enabled := true } }
  let visit : FrontendM Unit := do
    for _ in [0:2] do
      if ← processCommand then throw <| IO.userError "missing projection setup"
      if let some msg := (Producer.commandErrors (← getCommandState))[0]? then
        throw <| IO.userError (← msg.toString)
    let initial ← getCommandState
    if ← processCommand then throw <| IO.userError "missing native definition"
    let decl := (← get).commands.back!
    let before ← getCommandState
    let producer ← IO.ofExcept <| Producer.observe decl initial.env before.env
    let record := SimpsEvidence.recordDefinition? input initial
    let some receipt ← Frontend.runCommandElabM (record before decl producer) |
      throw <| IO.userError "missing native definition producer"
    unless receipt.site == producer.site do
      throw <| IO.userError "definition receipt belongs to a different source command"
    let noInfo := { before with infoState := { enabled := true } }
    if (← Frontend.runCommandElabM (record noInfo decl producer)).isSome then
      throw <| IO.userError "accepted a definition without native command evidence"
    if ← processCommand then throw <| IO.userError "missing simps registration"
    let stx := (← get).commands.back!
    let after ← getCommandState
    if let some msg := (Producer.commandErrors after)[0]? then throw <| IO.userError (← msg.toString)
    let obs ← IO.ofExcept <| Producer.observe stx before.env after.env
    let check := SimpsEvidence.checkedOutputs? input before
    let result ← check after stx obs #[receipt]
    unless result.isSome == expect && !obs.outputs.isEmpty do
      throw <| IO.userError s!"unexpected simps evidence for {modifier}"
    if expect then
      let registered := { before with env := after.env }
      if (← Frontend.runCommandElabM (record registered decl producer)).isSome then
        throw <| IO.userError "accepted a fresh definition receipt after simps registration"
      let missing := { after with infoState := { enabled := true } }
      unless result == some obs.outputs && (← check missing stx obs #[receipt]).isNone &&
          (← check after stx obs #[]).isNone &&
          (← check after stx obs #[receipt, receipt]).isNone &&
          (← check after stx { obs with outputs := obs.outputs.pop } #[receipt]).isNone do
        throw <| IO.userError "incomplete projection registration was accepted"
  discard <| visit.run ⟨input⟩ |>.run { commandState := initial, parserState := {}, cmdPos := 0 }

run_cmd do
  projectionEquations "simps" true
  projectionEquations "simps (attr := grind =) first" true
  projectionEquations "simps!" false

private meta def declineAttribute : CommandElab := fun _ => throwUnsupportedSyntax

section

attribute [local command_elab Lean.Parser.Command.attribute] declineAttribute

run_cmd inspect "attribute [simp] AttrFixture.equality" false

end

section

local elab (priority := low) "attribute " "[" "simp" "]" ident : command => pure ()

run_cmd inspect "attribute [simp] AttrFixture.equality" false

end

/-- An operation with two explicit arguments. -/
public def AttrFixture.operation (n m : Nat) : Nat := n + m

/-- Encode the argument order in the result. -/
public def AttrFixture.encode (r m n : Nat) : Nat := 100 * r + 10 * m + n

/-- A pair whose type parameter can be recovered from the two entries. -/
public def AttrFixture.pairOf (α : Type) (x y : α) : α × α := (x, y)

private meta def inspectNotation (source : String) (expected : Bool) (count := 3) :
    CommandElabM Unit := do
  let input := Parser.mkInputContext source "<notation fixture>"
  let opts := Elab.async.set (← getOptions) false
  let initial := { Command.mkState (← getEnv) {} opts with infoState := { enabled := true } }
  let replay : FrontendM Unit := do
    let before ← getCommandState
    if ← processCommand then throw <| IO.userError "missing notation fixture command"
    let stx := (← get).commands.back!
    let after ← getCommandState
    if let some error := (Producer.commandErrors after)[0]? then
      throw <| IO.userError (← error.toString)
    let .ok obs := Producer.observe stx before.env after.env |
      throw <| IO.userError "missing notation observation"
    let receipt ← Attributes.checkedScopedNotationOutputs? input before after stx obs
    unless receipt.isSome == expected do
      throw <| IO.userError s!"unexpected notation receipt for {stx}"
    if let some outputs := receipt then
      unless outputs.size == count && outputs == obs.outputs do
        throw <| IO.userError "notation receipt did not cover all generated declarations"
      let missingInfo := { after with infoState := { enabled := true } }
      let missingDelta := { after with env := before.env }
      let missingProducer := { obs with outputs := obs.outputs.pop }
      let otherSource := Parser.mkInputContext (source.replace "=>" "~>") input.fileName
      for (source, result, observation) in [(input, missingInfo, obs), (input, missingDelta, obs),
          (input, after, missingProducer), (otherSource, after, obs)] do
        let receipt ← Attributes.checkedScopedNotationOutputs? source before result stx observation
        if receipt.isSome then
          throw <| IO.userError "accepted incomplete notation evidence"
  discard <| replay.run ⟨input⟩ |>.run { commandState := initial, parserState := {}, cmdPos := 0 }

private meta def notationSource : String :=
  "@[inherit_doc] scoped[AttrFixture.Notation] notation \"fixture|[\" y \"]\" => " ++
    "AttrFixture.operation y _"

run_cmd do
  inspectNotation ("@[inherit_doc] scoped[AttrFixture.Notation] notation \"fixture|\" => " ++
    "AttrFixture.operation _ _") true
  inspectNotation notationSource true
  inspectNotation ("/-- A documented notation. -/ scoped[AttrFixture.Notation] " ++
    "notation \"fixture|\" => AttrFixture.operation") true
  inspectNotation "scoped[AttrFixture.Notation] infixr:26 \" ⊰ \" => AttrFixture.operation" true
  inspectNotation "scoped[AttrFixture.Notation] infixl:26 \" ⊰ \" => AttrFixture.operation" true
  inspectNotation (notationSource.replace " y _" " y y") false
  inspectNotation (notationSource.replace "inherit_doc" "inherit_doc AttrFixture.encode") false

private meta def tensorNotationSource : String :=
  "notation:100 x:100 \" ⊛[\" R \"] \" y:101 => AttrFixture.encode R x y"

run_cmd do
  inspectNotation ("@[inherit_doc] scoped[AttrFixture.Notation] " ++ tensorNotationSource) true
  inspectNotation ("/-- A documented notation. -/ " ++ tensorNotationSource) true
  inspectNotation ("@[inherit_doc AttrFixture.pairOf] scoped[AttrFixture.Notation] " ++
    "infixl:100 \" ⊛ₚ \" => AttrFixture.pairOf _") true 2
  inspectNotation ("/-- A documented notation. -/ " ++
    "infixl:100 \" ⊛ₚ \" => AttrFixture.pairOf _") true 2
  inspectNotation (tensorNotationSource.replace " R x y" " R x y y") false
  inspectNotation (tensorNotationSource.replace " R x y" " R x (Nat.succ y)") false
  inspectNotation (tensorNotationSource.replace "x:100" "x:max") false
  inspectNotation ("local " ++ tensorNotationSource) false

section

local elab (priority := low) "@[" "inherit_doc" "]" "scoped" "[" ident "]"
  "notation" str ident str "=>" term : command => pure ()

run_cmd inspectNotation notationSource false

end

section

local elab (priority := low) "_" : term => return Lean.mkNatLit 0

run_cmd inspectNotation notationSource false

end

section

@[inherit_doc AttrFixture.pairOf] scoped[AttrFixture.Notation] infixl:100 " ⊛ₚ " =>
  AttrFixture.pairOf _
@[inherit_doc] scoped[AttrFixture.Notation] notation:100 x:100 " ⊛[" R "] " y:101 =>
  AttrFixture.encode R x y

open scoped AttrFixture.Notation

example : 1 ⊛[2] 3 = 213 := rfl
example : (1 ⊛ₚ 2) = (1, 2) := rfl

end

/-- Subtraction with precedence 100 and left associativity. -/
infixl:100 " ⊛ₛ " => Nat.sub

/-- Encode the middle operand before the two outer operands. -/
notation:100 x:100 " ⊛ₛ[" R "] " y:101 => AttrFixture.encode R x y

example : 10 ⊛ₛ 3 ⊛ₛ 2 = 5 := rfl
example : 1 ⊛ₛ[2] 3 = 213 := rfl

-- Use a fresh process to initialize the source environment and its native callbacks.
private meta def functorReplay : String := r#"
import Mathlib.Lean.Elab.PriorityIndependent.Attributes
import Mathlib.Tactic.Simps.PriorityIndependent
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
    let mut simp := false
    let mut grind := 0
    let mut notations := 0
    let mut definitions := #[]
    let mut projections := #[]
    repeat
      let before ← getCommandState
      if ← processCommand then
        unless simp && grind == 2 && notations == 3 &&
            projections.size == 3 && [`CategoryTheory.Functor.toPrefunctor_obj,
              `CategoryTheory.Functor.toPrefunctor_map, `CategoryTheory.Functor.comp_obj].all
                projections.contains do
          throw <| IO.userError "missing a Functor source registration"
        return
      let stx := (← get).commands.back!
      let after ← getCommandState
      if let some error := (Producer.commandErrors after)[0]? then
        throw <| IO.userError (← error.toString)
      let obs ← IO.ofExcept <| Producer.observe stx before.env after.env
      if let some receipt ← Frontend.runCommandElabM <|
          SimpsEvidence.recordDefinition? input before after stx obs then
        definitions := definitions.push receipt
      if let some names ← SimpsEvidence.checkedOutputs? input before after stx obs definitions then
        projections := projections ++ names
      if let some r := stx.getRange? then
        if String.Pos.Raw.extract input.inputString r.start r.stop ==
            "attribute [simp] Functor.map_id Functor.map_comp" then
          unless ← Attributes.isCheckedSimpAttribute input before after stx do
            throw <| IO.userError "the actual Functor simp command lacked a receipt"
          simp := true
        if ["attribute [grind =] Functor.map_id", "attribute [grind _=_] Functor.map_comp"].contains
            (String.Pos.Raw.extract input.inputString r.start r.stop) then
          unless ← Attributes.isCheckedGrindAttribute input before after stx do
            throw <| IO.userError "an actual Functor grind command lacked a receipt"
          grind := grind + 1
      if stx.getKind == `Mathlib.Tactic.scopedNS then
        unless (← Attributes.checkedScopedNotationOutputs? input before after stx obs) ==
            some obs.outputs do
          throw <| IO.userError "an actual Functor notation lacked its producer receipts"
        notations := notations + 1
  discard <| visit.run ⟨input⟩ |>.run {
    commandState := initial, parserState, cmdPos := parserState.pos }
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

public inductive AttrFixture.Step where
  | zero
  | next (step : Step)

public theorem AttrFixture.stepInduction {motive : Step → Prop} (step : Step)
    (zero : motive .zero) (next : ∀ step, motive step → motive (.next step)) : motive step :=
  Step.rec zero next step

private meta def eliminatorSource : String :=
  "attribute [elab_as_elim, induction_eliminator] AttrFixture.stepInduction"

private meta def deprecationSource : String :=
  "attribute [deprecated \"Use the replacement\" (since := \"2026-12-13\")] AttrFixture.equality"

run_cmd do
  let check := Attributes.isCheckedEliminatorAttribute
  inspect eliminatorSource true (classify := check)
  inspect deprecationSource true (classify := check)
  inspect "attribute [induction_eliminator] AttrFixture.stepInduction" false (classify := check)
  inspect "attribute [local induction_eliminator] AttrFixture.stepInduction" false
    (classify := check)
  inspect "attribute [deprecated AttrFixture.conjunction (since := \"2026-12-13\")] \
    AttrFixture.equality" false (classify := check)

private meta def inspectAttributeDelta (source : String) (change : Environment → Environment →
    Environment) : CommandElabM Unit := do
  let input := Parser.mkInputContext source "<custom eliminator or deprecation>"
  let opts := Elab.async.set (← getOptions) false
  let initial := { Command.mkState (← getEnv) {} opts with infoState := { enabled := true } }
  let replay : FrontendM Unit := do
    let before ← getCommandState
    if ← processCommand then throw <| IO.userError "missing attribute fixture command"
    let stx := (← get).commands.back!
    let after ← getCommandState
    let check := Attributes.isCheckedEliminatorAttribute input before
    unless ← check after stx do throw <| IO.userError "missing original attribute receipt"
    if ← check { after with env := change before.env after.env } stx then
      throw <| IO.userError "accepted a different registration with the original command evidence"
  discard <| replay.run ⟨input⟩ |>.run { commandState := initial, parserState := {}, cmdPos := 0 }

run_cmd do
  let ext := Lean.Meta.customEliminatorExt.ext
  inspectAttributeDelta eliminatorSource (fun before after =>
    ext.setState after (ext.getState before))
  inspectAttributeDelta eliminatorSource (fun before after =>
    ext.addEntry (ext.setState after (ext.getState before))
      (.global ⟨true, #[`Nat], `AttrFixture.stepInduction⟩))
  let tags := Elab.Term.elabAsElim.ext
  inspectAttributeDelta eliminatorSource (fun before after =>
    tags.setState after (tags.getState before))
  let deprecations := Linter.deprecatedAttr.ext
  inspectAttributeDelta deprecationSource (fun before after =>
    deprecations.addEntry (deprecations.setState after (deprecations.getState before))
      (`AttrFixture.equality, { text? := some "Different message", since? := some "2026-12-13" }))

section

attribute [local command_elab Lean.Parser.Command.attribute] declineAttribute

run_cmd do
  inspect eliminatorSource false (classify := Attributes.isCheckedEliminatorAttribute)
  inspect deprecationSource false (classify := Attributes.isCheckedEliminatorAttribute)

end

section

local elab (priority := low) "attribute " "[" ident "," ident "]" ident : command => pure ()

run_cmd inspect eliminatorSource false (classify := Attributes.isCheckedEliminatorAttribute)

end
