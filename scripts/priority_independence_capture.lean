/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Lean.Elab.Frontend
import Mathlib.Lean.Elab.PriorityIndependent.CastEvidence
import Mathlib.Lean.Elab.PriorityIndependent.NativeInstances
import Mathlib.Lean.Elab.PriorityIndependent.Producers

/-!
# Source-command inventory for priority-independence evidence

Replay a source file with its Lake module setup and record the commands and declarations seen in
their original scopes. The header and verified scope commands get no-choice dispositions.
Commands without separate coverage evidence stay unknown.
-/

open Lean Elab Mathlib.Elab.PriorityIndependent

namespace PriorityIndependenceCapture

/-- Information obtained from the actual parsing and elaboration of one source command. -/
structure CommandRecord where
  key : String
  coverage : String
  reason : Option String
  deriving ToJson

/-- An observed output, identified independently of any supplied producer evidence. -/
structure ProducerRecord where
  key : String
  command : String
  declaration : String
  deriving ToJson

/-- A checkable obligation or a verdict at its original term occurrence. -/
structure SiteRecord where
  key : String
  command : String
  kind : String
  outcome : String
  diagnostic : Option String
  producer : Option String
  deriving ToJson

private structure CastSiteRecord where
  key : String
  command : String
  start : Nat
  «end» : Nat
  deriving ToJson

private structure CastRecord (α : Type) where
  key : String
  command : String
  evidence : α
  deriving ToJson

private structure Inventory where
  commands : Array CommandRecord := #[]
  commandVerdicts : Array CommandRecord := #[]
  producers : Array ProducerRecord := #[]
  producerVerdicts : Array ProducerRecord := #[]
  sites : Array SiteRecord := #[]
  siteVerdicts : Array SiteRecord := #[]
  castSites : Array CastSiteRecord := #[]
  castCaptures : Array (CastRecord CastCaptureEvidence) := #[]
  castVerdicts : Array (CastRecord CastVerdictEvidence) := #[]
  errors : Array String := #[]
  queries : Array (Position × Option Position × Nat) := #[]

private def commandKey (inventory : Inventory) (obs : Producer.Observation) : String :=
  s!"{obs.site.startByte}:{obs.site.endByte}:{inventory.commands.size}"

private def record (inventory : Inventory) (stx : Syntax) (obs : Producer.Observation)
    (before after : Environment) (publicSection : Bool)
    (numeral : Option NativeInstances.CheckedDefinition) : Inventory := Id.run do
  let key := commandKey inventory obs
  let outputs : Array ProducerRecord := obs.outputs.map fun name =>
    ⟨s!"{key}/{name}", key, name.toString⟩
  let inventory := { inventory with producers := inventory.producers ++ outputs }
  let unknown : CommandRecord :=
    ⟨key, "unknown", some "No complete choice coverage was established."⟩
  if outputs.isEmpty && (publicSection || Producer.isBuiltinScopeCommand before stx) then
    let command : CommandRecord := ⟨key, "no-choice",
      some "A native scope or documentation command produced no mathematical declarations."⟩
    return { inventory with
      commands := inventory.commands.push command
      commandVerdicts := inventory.commandVerdicts.push command }
  let wrapped := NativeInstances.hasTrustedDefinitionDispatch before stx
  let rhs? := if wrapped then NativeInstances.checkedDefinitionSite? stx
    else numeral.bind fun _ => NativeInstances.numeralDefinitionSite? stx
  let some rhs := rhs? |
    return { inventory with
      commands := inventory.commands.push unknown
      commandVerdicts := inventory.commandVerdicts.push unknown }
  let some range := rhs.getRange? (canonicalOnly := true) |
    return { inventory with
      commands := inventory.commands.push unknown
      commandVerdicts := inventory.commandVerdicts.push unknown }
  let command : CommandRecord := ⟨key, "sites", none⟩
  let siteKey := s!"{range.start.byteIdx}:{range.stop.byteIdx}:0"
  let kind := if wrapped then "native-instance" else "native-numeral"
  let site : SiteRecord :=
    ⟨siteKey, key, kind, "accepted", none, outputs[0]?.map (·.key)⟩
  let inventory := { inventory with
    commands := inventory.commands.push command
    sites := inventory.sites.push site }
  let #[output] := obs.outputs |
    return { inventory with commandVerdicts := inventory.commandVerdicts.push unknown }
  let actual := if wrapped then
      let prior := NativeInstances.checkedDefinitions before
      (NativeInstances.checkedDefinitions after)[prior.size:].toArray
    else numeral.toArray
  return match actual with
  | #[entry] =>
    let sameDeclaration := match after.find? output with
      | some (.defnInfo info) => info.type == entry.type && info.value == entry.value
      | _ => false
    if sameDeclaration && entry.declaration == output &&
        entry.startByte == range.start.byteIdx && entry.endByte == range.stop.byteIdx then
      let checkedProducer : ProducerRecord :=
        ⟨s!"{key}/{entry.declaration}", key, entry.declaration.toString⟩
      { inventory with
        commandVerdicts := inventory.commandVerdicts.push command
        producerVerdicts := inventory.producerVerdicts.push checkedProducer
        siteVerdicts := inventory.siteVerdicts.push site }
    else { inventory with commandVerdicts := inventory.commandVerdicts.push unknown }
  | _ => { inventory with commandVerdicts := inventory.commandVerdicts.push unknown }

private partial def castLeaves (found : Array (Syntax × CastHandoff)) :
    InfoTree → Array (Syntax × CastHandoff)
  | .hole _ => found
  | .context _ child => castLeaves found child
  | .node info children =>
    let found := match info with
      | .ofCustomInfo i => match i.value.get? CastHandoff with
        | some handoff => found.push (i.stx, handoff)
        | none => found
      | _ => found
    children.foldl castLeaves found

private def recordCasts (inventory : Inventory) (obs : Producer.Observation)
    (info : InfoState) : Except String Inventory := do
  let command := commandKey inventory obs
  let mut inventory := inventory
  let mut ordinal : Nat := 0
  for (stx, handoff) in info.trees.foldl castLeaves #[] do
    let some range := stx.getRange? (canonicalOnly := true) |
      throw "rational cast handoff has no original source span"
    let start := range.start.byteIdx
    let stop := range.stop.byteIdx
    unless obs.site.startByte ≤ start && start < stop && stop ≤ obs.site.endByte do
      throw "rational cast handoff lies outside its original command"
    unless handoff.capture.occurrence == handoff.verdict.occurrence do
      throw "rational cast handoff has mismatched occurrences"
    let key := s!"{start}:{stop}:{ordinal}"
    ordinal := ordinal + 1
    inventory := { inventory with
      castSites := inventory.castSites.push ⟨key, command, start, stop⟩
      castCaptures := inventory.castCaptures.push ⟨key, command, handoff.capture⟩
      castVerdicts := inventory.castVerdicts.push ⟨key, command, handoff.verdict⟩ }
  return inventory

/-- Replay the commands, independently of any later verdict records. -/
private partial def collect (inventory : Inventory) : Frontend.FrontendM (Inventory × Bool) := do
  -- The top-level elaborator resets the message log for each command. Preserve parse
  -- diagnostics and collect elaboration traces before the next command or EOF resets them.
  Frontend.updateCmdPos
  let state ← Frontend.getCommandState
  let ctx ← Frontend.getInputContext
  let parserState ← Frontend.getParserState
  let scope := state.scopes.head!
  let moduleContext : Parser.ParserModuleContext :=
    ⟨state.env, scope.opts, scope.currNamespace, scope.openDecls⟩
  let (stx, nextState, parseMessages) := Parser.parseCommand ctx moduleContext parserState {}
  Frontend.setParserState nextState
  let traceNumeral := (NativeInstances.numeralDefinitionSite? stx).isSome
  if traceNumeral then
    Frontend.runCommandElabM <|
      Command.withScope (fun s => { s with opts := s.opts.setBool `trace.Meta.synthInstance.cache true }) <|
        Command.elabCommandTopLevel stx #[]
  else
    Frontend.elabCommandAtFrontend stx
  Frontend.runCommandElabM addTraceAsMessages
  let afterState ← Frontend.getCommandState
  let errors ← ((parseMessages.toArray.filter (·.severity == .error)) ++
    Producer.commandErrors afterState).mapM fun msg => do
      return ← msg.toString
  let queries := NativeInstances.queryCountsAt afterState.messages ctx.fileName
  let inventory := { inventory with
    errors := inventory.errors ++ errors
    queries := inventory.queries ++ queries }
  if stx.isOfKind ``Parser.Command.eoi then return (inventory, true)
  let obs ← match Producer.observe stx state.env afterState.env with
    | .ok obs => pure obs
    | .error msg => throw (IO.userError msg)
  let inventory ← IO.ofExcept (recordCasts inventory obs afterState.infoState)
  let numeral ← if traceNumeral then Frontend.runCommandElabM do
      try return some (← NativeInstances.verifyNumeralDefinition ctx moduleContext parserState stx afterState)
      catch ex =>
        if ex.isInterrupt then throw ex
        return none
    else pure none
  let publicSection := Producer.isBuiltinPublicSection ctx moduleContext parserState stx
  let inventory := record inventory stx obs state.env afterState.env publicSection numeral
  if Parser.isTerminalCommand stx then
    return (inventory, false)
  collect inventory

private def jsonPosition (position : Position) : Json :=
  Json.mkObj [("line", toJson position.line), ("column", toJson position.column)]

/-- Replay against the actual source and Lake-resolved direct and transitive imports. -/
unsafe def capture (file : String) (setup : ModuleSetup) : IO Json := do
  let text ← IO.FS.readFile file
  let inputCtx := Parser.mkInputContext text file
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let header : HeaderSyntax := header
  let opts := setup.options.toOptions
  setup.dynlibs.forM Lean.loadDynlib
  let (env, messages) ← processHeaderCore header.startPos (setup.imports?.getD header.imports)
    (strictOr setup.isModule header.isModule) opts messages inputCtx
    (plugins := setup.plugins) (mainModule := setup.name) (package? := setup.package?)
    (arts := setup.importArts) (headerStx? := some header)
  if messages.hasErrors then
    let descriptions ← messages.toList.mapM fun msg => do
      return ← msg.toString
    throw <| IO.userError ("\n".intercalate descriptions)
  let headerEnd := parserState.pos.byteIdx
  let headerRecords : Array CommandRecord := if headerEnd == 0 then #[] else #[
    { key := s!"0:{headerEnd}:0"
      coverage := "no-choice"
      reason := some "The header initializes imports and module visibility." }]
  let opts := Elab.async.set (← Language.Lean.reparseOptions opts) false
  let commandState := { Command.mkState env messages opts with infoState := { enabled := true } }
  let initial : Frontend.State := { commandState, parserState, cmdPos := parserState.pos }
  let initialInventory : Inventory :=
    { commands := headerRecords, commandVerdicts := headerRecords }
  let ((inventory, reachedEnd), _) ← ((collect initialInventory).run ⟨inputCtx⟩).run initial
  let queryRows := inventory.queries.map fun (start, stop, count) => Json.mkObj [
    ("start", jsonPosition start),
    ("end", (stop.map jsonPosition).getD Json.null),
    ("count", toJson count)]
  return Json.mkObj [
    ("schema_version", toJson (1 : Nat)),
    ("module", toJson setup.name.toString),
    ("path", toJson file),
    ("reached_end", toJson reachedEnd),
    ("errors", toJson inventory.errors),
    ("commands", toJson inventory.commands),
    ("command_verdicts", toJson inventory.commandVerdicts),
    ("producers", toJson inventory.producers),
    ("producer_verdicts", toJson inventory.producerVerdicts),
    ("sites", toJson inventory.sites),
    ("site_verdicts", toJson inventory.siteVerdicts),
    ("cast_sites", toJson inventory.castSites),
    ("cast_captures", toJson inventory.castCaptures),
    ("cast_verdicts", toJson inventory.castVerdicts),
    ("native_queries", Json.arr queryRows)]

end PriorityIndependenceCapture

unsafe def main (args : List String) : IO UInt32 := do
  let [file, setupFile, output] := args | do
    IO.eprintln "usage: priority_independence_capture.lean SOURCE LAKE_SETUP_JSON OUTPUT_JSON"
    return 2
  Lean.initSearchPath (← Lean.findSysroot)
  Lean.enableInitializersExecution
  let setup ← ModuleSetup.load setupFile
  let report ← PriorityIndependenceCapture.capture file setup
  IO.FS.writeFile output (report.compress ++ "\n")
  return 0
