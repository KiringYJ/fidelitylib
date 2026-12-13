/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Lean.Elab.Frontend
import Lean.Elab.GuardMsgs
import Lake.DSL.Extensions
import Lake.Load.Lean.Elab
import Lake.Load.Lean.Eval
import Mathlib.Lean.Elab.PriorityIndependent.Aliases
import Mathlib.Lean.Elab.PriorityIndependent.Attributes
import Mathlib.Lean.Elab.PriorityIndependent.CastEvidence
import Mathlib.Lean.Elab.PriorityIndependent.DeprecatedModules
import Mathlib.Lean.Elab.PriorityIndependent.ExplicitTheorems
import Mathlib.Lean.Elab.PriorityIndependent.Inductives
import Mathlib.Lean.Elab.PriorityIndependent.NativeApplications
import Mathlib.Lean.Elab.PriorityIndependent.NativeInstances
import Mathlib.Lean.Elab.PriorityIndependent.Opens
import Mathlib.Lean.Elab.PriorityIndependent.Options
import Mathlib.Lean.Elab.PriorityIndependent.Postponed
import Mathlib.Lean.Elab.PriorityIndependent.Producers
import Mathlib.Tactic.Translate.PriorityIndependent
import Mathlib.Tactic.Simps.PriorityIndependent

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

private structure EvidenceRecord (α : Type) where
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
  castCaptures : Array (EvidenceRecord CastCaptureEvidence) := #[]
  castVerdicts : Array (EvidenceRecord Json) := #[]
  postponed : Array (EvidenceRecord Json) := #[]
  applications : Array (EvidenceRecord Json) := #[]
  errors : Array String := #[]
  queries : Array (Position × Option Position × Nat) := #[]

private def commandKey (inventory : Inventory) (obs : Producer.Observation) : String :=
  s!"{obs.site.startByte}:{obs.site.endByte}:{inventory.commands.size}"

private def checkedTheoremOutputs? (stx : Syntax) (before after : Environment) :
    Option (Array Name) := do
  guard <| ExplicitTheorems.hasTrustedTheoremDispatch before stx
  let id ← ExplicitTheorems.checkedTheoremSite? stx
  let range ← id.getRange? (canonicalOnly := true)
  let start := (ExplicitTheorems.checkedTheorems before).size
  let #[receipt] := (ExplicitTheorems.checkedTheorems after)[start:].toArray | none
  guard <| !before.contains receipt.declaration && receipt.startByte == range.start.byteIdx &&
    receipt.endByte == range.stop.byteIdx
  let actual ← after.checked.get.find? receipt.declaration
  guard <| some receipt.kind == ExplicitTheorems.declarationKind? stx
  guard <| isProtected after receipt.declaration == ExplicitTheorems.requestsProtection stx
  guard <| if receipt.kind != .proof then
    (actual matches .defnInfo _) &&
      isNoncomputable after receipt.declaration == receipt.kind.noncomputableData
    else actual matches .thmInfo _
  let value ← actual.value? (allowOpaque := true)
  guard <| actual.levelParams == receipt.levelParams && actual.type.equal receipt.type &&
    value.equal receipt.value &&
    receipt.registration?.map (·.attributeName) == ExplicitTheorems.expectedAttribute? stx &&
    receipt.registration?.map (·.priority) == ExplicitTheorems.registrationPriority? stx
  let outputs ← ExplicitTheorems.registrationOutputs? after receipt
  if let #[_, helper] := outputs then
    let gen : DeclNameGenerator := { namePrefix := receipt.declaration }
    let visible := before.setExporting (!isPrivateName receipt.declaration)
    guard <| helper == (gen.mkUniqueName visible `_simp).1
    guard <| !(before.setExporting false).contains helper
  return outputs

private def definitionSite? (stx : Syntax) (before after : Environment)
    (numeral : Option NativeInstances.CheckedDefinition) :
    Option (Syntax × String × Array NativeInstances.CheckedDefinition) := do
  if NativeInstances.hasTrustedDefinitionDispatch before stx then
    let site ← NativeInstances.checkedDefinitionSite? stx
    let start := (NativeInstances.checkedDefinitions before).size
    return (site, "native-instance", (NativeInstances.checkedDefinitions after)[start:].toArray)
  if Postponed.hasTrustedDefinitionDispatch before stx then
    let site ← Postponed.checkedDefinitionSite? stx
    let start := (Postponed.checkedDefinitions before).size
    return (site, "postponed-instance", (Postponed.checkedDefinitions after)[start:].toArray)
  let receipt ← numeral
  let site ← NativeInstances.numeralDefinitionSite? stx
  return (site, "native-numeral", #[receipt])

-- Reopen the local SizeOf dictionaries retained in the verified size function.
-- The acceptance route admits only unindexed structures, so the last argument is
-- the major premise, preceded by the size dictionaries for the parameters.
-- A parameter can produce a type only after application, so its dictionary
-- can itself take arguments.
private def withSizeParams (sizeType : Expr) (params : Array Expr)
    (k : MetaM α) : MetaM α := do
  let mut rest := sizeType
  for param in params do
    let .forallE _ _ body _ := rest | failure
    rest := body.instantiate1 param
  let count := rest.getNumHeadForalls.pred
  Meta.forallBoundedTelescope rest count fun locals body => do
    unless body.isForall && body.bindingBody!.isConstOf ``Nat do failure
    for x in locals do
      let decl ← x.fvarId!.getDecl
      unless decl.binderInfo.isInstImplicit &&
          decl.type.getForallBody.isAppOfArity ``SizeOf 1 do failure
    k

-- The native size function opens *two* minor telescopes before building the
-- numeral. Scanning its finished body without these binders misses local instances
-- provided by function-valued fields. The specification instead opens the constructor.
private def withSizeContext (owner : Name) (spec : Bool) (k : MetaM α) : MetaM α := do
  let fn ← getConstInfo (owner.str "_sizeOf_1")
  let ctor ← getConstInfoCtor (owner ++ `mk)
  if spec then
    return ← Meta.forallTelescopeReducing ctor.type fun xs _ =>
      withSizeParams fn.type (xs.extract 0 ctor.numParams) k
  let recInfo ← getConstInfoRec (mkRecName owner)
  unless recInfo.numMotives == 1 && recInfo.numMinors == 1 && recInfo.numIndices == 0 do failure
  Meta.forallTelescopeReducing recInfo.type fun xs _ => do
    let params := xs.extract 0 recInfo.numParams
    let some minor := xs[recInfo.getFirstMinorIdx]? | failure
    let some motive := xs[recInfo.numParams]? | failure
    withSizeParams fn.type params do
      let toNat ← Meta.forallTelescopeReducing (← Meta.inferType motive) fun args _ =>
        Meta.mkLambdaFVars args (mkConst ``Nat)
      let recursor := mkConst recInfo.name (.one :: ctor.levelParams.map Level.param)
      let applied := mkAppN recursor (params.push toNat)
      Meta.forallBoundedTelescope (← Meta.inferType applied) (some 1) fun minors _ => do
        let #[specialized] := minors | failure
        Meta.forallTelescopeReducing (← Meta.inferType minor) fun fields _ => do
          unless fields.size == ctor.numFields do failure
          Meta.forallBoundedTelescope (← Meta.inferType specialized) fields.size fun _ _ => k

-- For a nonrecursive structure with only unmeasured fields Lean builds a single numeral
-- in its size function and one in its specification. The function and theorem receipts
-- alone cannot certify that the dictionary for either numeral is unambiguous.
private def checkSizeNumeral (ci : ConstantInfo) (stx : Syntax) :
    MetaM (String × Option String) := do
  let unknown := ("unknown", some "Missing or incomplete SizeOf numeral evidence.")
  let expr ← match ci with
    | .defnInfo d => pure d.value
    | .thmInfo t => pure t.type
    | _ => return unknown
  let check : Expr → MetaM (String × Option String) := fun body => do
    let collect : StateRefT (Array Expr) MetaM Unit := body.forEach fun e => do
      if e.isAppOfArity ``OfNat.ofNat 3 then modify (·.push e)
    let (_, numerals) ← collect.run #[]
    let some num := numerals.find? (fun e => e.appFn!.appArg! == mkRawNatLit 1 &&
      e.appFn!.appFn!.appArg!.isConstOf ``Nat) | return unknown
    let #[ty, n, dict] := num.getAppArgs | return unknown
    unless ty.isConstOf ``Nat && n == mkRawNatLit 1 && !dict.hasMVar && !dict.hasFVar &&
        !dict.hasSorry do return unknown
    let goal := mkApp2 (mkConst ``OfNat [.zero]) ty n
    let site : ChoiceSite := ⟨← mkFreshId, stx⟩
    let verdict ← Mathlib.Elab.PriorityIndependent.decide (← captureRigidInstance site goal)
    match verdict.decision with
    | .coherent witness =>
      unless numerals.size == 1 && !dict.hasLooseBVars do return unknown
      if ← withoutModifyingState <| Meta.withNewMCtxDepth <| Meta.withTransparency .all <|
          Meta.isDefEq witness dict then return ("accepted", none)
      return unknown
    | .ambiguous .. => return ("ambiguous", some "Distinct dictionaries for the SizeOf numeral.")
    | .noInterpretation => return ("no-interpretation", some "No dictionary for the SizeOf numeral.")
    | .unknown why => return ("unknown", some (← why.toString))
  check (if expr.isLambda then expr.getLambdaBody else expr.getForallBody)

private def sizeSites (command : String) (stx : Syntax) (before after : Command.State)
    (names : Array Name) : Command.CommandElabM (Array SiteRecord) := do
  let id := stx[1][1][0]
  let some span := id.getRange? (canonicalOnly := true) | return #[]
  let owner := before.scopes.head!.currNamespace ++ id.getId
  let sizeFn := owner.str "_sizeOf_1"
  let sizeSpec := Meta.mkSizeOfSpecLemmaName (owner ++ `mk)
  let mut sites := #[]
  for name in #[sizeFn, sizeSpec], i in [:2] do
    let (outcome, diagnostic) ← try
      let some ci := after.env.checked.get.find? name | return #[]
      unless names.contains name do return #[]
      withEnv after.env <| Command.liftCoreM <| withExporting (isExporting := true) <|
        Meta.MetaM.run' (withSizeContext owner (name == sizeSpec) (checkSizeNumeral ci id))
    catch e =>
      if e.isInterrupt then throw e
      pure ("unknown", some "Could not check a generated SizeOf numeral.")
    let key := s!"{span.start.byteIdx}:{span.stop.byteIdx}:{i}"
    sites := sites.push ⟨key, command, "generated-sizeof-numeral", outcome, diagnostic,
      some s!"{command}/{name}"⟩
  return sites

private def record (inventory : Inventory) (stx : Syntax) (obs : Producer.Observation)
    (before after : Environment) (choiceFree : Option (String × Array Name))
    (numeral : Option NativeInstances.CheckedDefinition) (witnessed : Array Name)
    (generated : Array SiteRecord) :
    Inventory := Id.run do
  let key := commandKey inventory obs
  let producer (name : Name) : ProducerRecord := ⟨s!"{key}/{name}", key, name.toString⟩
  let outputs := obs.outputs.map producer
  let inventory := { inventory with
    producers := inventory.producers ++ outputs
    producerVerdicts := inventory.producerVerdicts ++ witnessed.map producer }
  let addReceipts (inv : Inventory) (names : Array Name) : Inventory := { inv with
    producerVerdicts := inv.producerVerdicts ++
      ((names.filter fun n => !witnessed.contains n).map producer) }
  let unknown : CommandRecord :=
    ⟨key, "unknown", some s!"Incomplete choice coverage for {obs.site.commandKind}."⟩
  if !generated.isEmpty then
    let command : CommandRecord := ⟨key, "sites", none⟩
    return { inventory with
      commands := inventory.commands.push command
      commandVerdicts := inventory.commandVerdicts.push command
      sites := inventory.sites ++ generated
      siteVerdicts := inventory.siteVerdicts ++ generated }
  if let some (reason, names) := choiceFree then
    if names.size == obs.outputs.size && obs.outputs.all (names.contains ·) then
      let command : CommandRecord := ⟨key, "no-choice", some reason⟩
      return { (addReceipts inventory names) with
        commands := inventory.commands.push command
        commandVerdicts := inventory.commandVerdicts.push command }
  let some (rhs, kind, actual) := definitionSite? stx before after numeral |
    return { inventory with
      commands := inventory.commands.push unknown
      commandVerdicts := inventory.commandVerdicts.push unknown }
  let some range := rhs.getRange? (canonicalOnly := true) |
    return { inventory with
      commands := inventory.commands.push unknown
      commandVerdicts := inventory.commandVerdicts.push unknown }
  let command : CommandRecord := ⟨key, "sites", none⟩
  let siteKey := s!"{range.start.byteIdx}:{range.stop.byteIdx}:0"
  let owner? := match outputs with | #[output] => some output.key | _ => none
  let site : SiteRecord :=
    ⟨siteKey, key, kind, "accepted", none, owner?⟩
  let inventory := { inventory with
    commands := inventory.commands.push command
    sites := inventory.sites.push site }
  let #[output] := obs.outputs |
    return { inventory with commandVerdicts := inventory.commandVerdicts.push unknown }
  return match actual with
  | #[entry] =>
    let sameDeclaration := match after.checked.get.find? output with
      | some (.defnInfo info) => info.type.equal entry.type && info.value.equal entry.value
      | _ => false
    if sameDeclaration && entry.declaration == output &&
        entry.startByte == range.start.byteIdx && entry.endByte == range.stop.byteIdx then
      { (addReceipts inventory #[entry.declaration]) with
        commandVerdicts := inventory.commandVerdicts.push command
        siteVerdicts := inventory.siteVerdicts.push site }
    else { inventory with commandVerdicts := inventory.commandVerdicts.push unknown }
  | _ => { inventory with commandVerdicts := inventory.commandVerdicts.push unknown }

private structure CastAssertion where
  commandRange : Syntax.Range
  docRange : Syntax.Range
  expected : String
  substring : Bool
  rhs : Syntax

private def guardAssertion? (stx : Syntax) : Option CastAssertion := do
  let `(command| $doc:docComment #guard_msgs $(spec?)? in $child) := stx | none
  let substring ← match spec? with
    | none => some false
    | some spec =>
      match spec with
      | `(guardMsgsSpec| (substring := true)) => some true
      | _ => none
  let child := if child.raw.isOfKind ``Parser.Command.«in» &&
      child.raw[0].isOfKind ``Parser.Command.attribute then child.raw[2] else child.raw
  -- A diagnostic from another branch does not assert a failure of this cast.
  -- Only a direct example RHS can use this narrow fixture form.
  guard <| child.isOfKind ``Parser.Command.declaration && child[1].isOfKind ``Parser.Command.example
  let body ← child[1].getArgs.find? (·.isOfKind ``Parser.Command.declValSimple)
  let rhs := body[1]
  guard <| rhs.isOfKind ``Parser.Term.typeAscription
  let .atom _ text := doc.raw[1] | none
  let commandRange ← stx.getRange? (canonicalOnly := true)
  let docRange ← doc.raw.getRange? (canonicalOnly := true)
  let expected := (text.dropEnd 2).trimAscii.toString
  guard <| !expected.isEmpty
  return ⟨commandRange, docRange, expected, substring, rhs⟩

private structure CastAttempt where
  stx : Syntax
  completed : Bool
  handoff : Option CastHandoff := none
  assertion : Option CastAssertion := none

-- Native dispatch identifies the required occurrence even when the checker emits no evidence.
private def castFrame? (info : Info) : Option CastAttempt := do
  let (elabInfo, completed) ← match info with
    | .ofTermInfo i => some (i.toElabInfo, !i.expr.hasSorry)
    | .ofPartialTermInfo i => some (i.toElabInfo, false)
    | _ => none
  guard <| elabInfo.elaborator == ``elabRecordedRationalCast &&
    elabInfo.stx.isOfKind ``Parser.Term.typeAscription
  return ⟨elabInfo.stx, completed, none, none⟩

private partial def castAttempts (owner : Option Nat) (assertion : Option CastAssertion)
    (found : Array CastAttempt) :
    InfoTree → Except String (Array CastAttempt)
  | .hole _ => do
    if owner.isSome then throw "unresolved info tree at a rational cast"
    return found
  | .context _ child => castAttempts owner assertion found child
  | .node info children => do
    let assertion := match info with
      | .ofCommandInfo cmd =>
        if cmd.elaborator == ``Lean.Elab.Tactic.GuardMsgs.elabGuardMsgs then guardAssertion? cmd.stx
        else assertion
      | _ => assertion
    let (owner, found) := match castFrame? info with
      | some frame =>
        let assertion := assertion.filter fun (a : CastAssertion) => a.rhs == frame.stx
        (some found.size, found.push { frame with assertion })
      | none => (owner, found)
    let mut found := found
    if let .ofCustomInfo leaf := info then
      if let some handoff := leaf.value.get? CastHandoff then
        let some i := owner | throw "rational cast handoff has no native dispatch"
        let some frame := found[i]? | throw "missing rational cast dispatch frame"
        let originalRange := frame.stx.getRange? (canonicalOnly := true)
        unless frame.stx == leaf.stx &&
            originalRange == leaf.stx.getRange? (canonicalOnly := true) do
          throw "rational cast handoff belongs to a different source occurrence"
        if frame.handoff.isSome then throw "duplicate handoff for a rational cast"
        unless frame.completed == (handoff.verdict.outcome == "coherent") do
          throw "rational cast handoff disagrees with the native dispatch result"
        found := found.modify i fun f => { f with handoff := some handoff }
    children.foldlM (castAttempts owner assertion) found

private def castAssertionEvidence? (frame : CastAttempt) (site : Producer.Site)
    (verdict : CastVerdictEvidence) : Option Json := do
  guard <| !frame.completed && verdict.ambient == "ambiguous"
  let assertion ← frame.assertion
  guard <| assertion.commandRange.start.byteIdx == site.startByte &&
    assertion.commandRange.stop.byteIdx == site.endByte
  let diagnostic ← verdict.diagnostic
  let actual := "error: " ++ diagnostic
  let normalize (s : String) := s.replace "\n" " "
  let expected := normalize assertion.expected
  if assertion.substring then
    let firstLine := (actual.splitOn "\n").head!
    guard <| expected.startsWith firstLine && (normalize actual).startsWith expected
  else
    guard <| expected == normalize actual
  return Json.mkObj [
    ("occurrence", toJson verdict.occurrence),
    ("start", toJson assertion.docRange.start.byteIdx), ("end", toJson assertion.docRange.stop.byteIdx),
    ("expected", toJson assertion.expected), ("substring", toJson assertion.substring)]

private def recordCasts (inventory : Inventory) (obs : Producer.Observation)
    (info : InfoState) : Except String Inventory := do
  let command := commandKey inventory obs
  let mut inventory := inventory
  let mut ordinal : Nat := 0
  let attempts ← info.trees.foldlM
    (fun acc t => castAttempts none none acc (t.substitute info.assignment)) #[]
  let failed := attempts.countP (! ·.completed)
  for frame in attempts do
    let some range := frame.stx.getRange? (canonicalOnly := true) |
      throw "rational cast dispatch has no original source span"
    let start := range.start.byteIdx
    let stop := range.stop.byteIdx
    unless obs.site.startByte ≤ start && start < stop && stop ≤ obs.site.endByte do
      throw "rational cast handoff lies outside its original command"
    let key := s!"{start}:{stop}:{ordinal}"
    ordinal := ordinal + 1
    let uncertain := frame.handoff.all (fun h => h.verdict.ambient == "unknown")
    let assertion := if failed == 1 then
      frame.handoff.bind (castAssertionEvidence? frame obs.site ·.verdict)
      else none
    let outcome := if uncertain then "unknown" else if frame.completed then "accepted"
      else if assertion.isSome then "rejected" else "ambiguous"
    let diagnostic := frame.handoff.bind fun h =>
      if uncertain then h.verdict.ambientDiagnostic else h.verdict.diagnostic
    let site : SiteRecord :=
      ⟨key, command, "rational-cast", outcome, diagnostic, none⟩
    inventory := { inventory with
      sites := inventory.sites.push site
      castSites := inventory.castSites.push ⟨key, command, start, stop⟩ }
    let some handoff := frame.handoff | continue
    unless handoff.capture.occurrence == handoff.verdict.occurrence do
      throw "rational cast handoff has mismatched occurrences"
    let verdict := toJson handoff.verdict
    let verdict := assertion.elim verdict (verdict.setObjVal! "assertion")
    inventory := { inventory with
      siteVerdicts := inventory.siteVerdicts.push site
      castCaptures := inventory.castCaptures.push ⟨key, command, handoff.capture⟩
      castVerdicts := inventory.castVerdicts.push ⟨key, command, verdict⟩ }
  return inventory

-- Render the open goal in its creation state. Pretty-printing the dictionary after ordinary
-- synthesis alone would lose the input holes and the local instances used by this replay.
open Lean.Meta in
private def postponedEvidence (input : Parser.InputContext)
    (entry : Postponed.CheckedPostponement) :
    Command.CommandElabM Json := Command.liftCoreM <| MetaM.run' do
  let app := entry.application
  withExporting (isExporting := app.isExporting) <| withMCtx app.originalMCtx <|
    withLCtx app.original.lctx app.original.localInstances do
    let showExpr (e : Expr) : MetaM String := do return (← ppExpr e).pretty
    let instanceDecls ← app.original.localInstances.mapM fun inst => do
      return Json.mkObj [("class", toJson inst.className.toString),
        ("value", toJson (← showExpr inst.fvar))]
    let locals ← app.original.lctx.getFVarIds.mapM fun id => do
      let decl ← id.getDecl
      return Json.mkObj [("name", toJson decl.userName.toString),
        ("type", toJson (← showExpr decl.type))]
    let inputs ← app.laterArguments.mapM fun arg => do
      let written := String.Pos.Raw.extract input.inputString ⟨arg.startByte⟩ ⟨arg.endByte⟩
      return Json.mkObj [("start", toJson arg.startByte), ("end", toJson arg.endByte),
        ("written", toJson written), ("parameter", toJson arg.parameterIndex),
        ("hole", toJson arg.hole.name.toString), ("type", toJson (← showExpr arg.type))]
    return Json.mkObj [("occurrence", toJson app.site.key.toString),
      ("instance_hole", toJson app.mvarId.name.toString), ("exporting", toJson app.isExporting),
      ("original_goal", toJson (← showExpr app.original.type)), ("locals", toJson locals),
      ("local_instances", toJson instanceDecls), ("later_arguments", toJson inputs),
      ("dictionary_index", toJson app.dictionaryIndex),
      ("fixed_goal", toJson (← showExpr app.goal)),
      ("checked_dictionary", toJson (← showExpr app.dictionary)),
      ("native_dictionary", toJson (← showExpr app.nativeDictionary)),
      ("definition_dictionary", toJson (← showExpr entry.definitionDictionary))]

private def recordApplications (inventory : Inventory) (file : FileMap) (command : String)
    (report : NativeApplications.Report) : Command.CommandElabM Inventory := do
  let mut inventory := inventory
  for slot in report.slots do
    let key := s!"{slot.startByte}:{slot.endByte}:{slot.slot}"
    let creation := report.observations.filter fun row =>
      row.slot == slot.slot && row.site.ref.getRange? == slot.ref.getRange? &&
      row.parentDecl? == slot.parentDecl? && some row.mvarId == slot.mvarId?
    let owner := inventory.producers.find? fun p =>
      p.command == command && some p.declaration == slot.parentDecl?.map Name.toString
    let absent : SiteRecord := ⟨key, command, "native-application-instance", "unknown",
      some "Missing or non-unique creation for the native instance argument.", owner.map (·.key)⟩
    let #[row] := creation | do
      inventory := { inventory with sites := inventory.sites.push absent }
      continue
    let (outcome, diagnostic) ← match row.decision with
      | .coherent _ => pure ("accepted", none)
      | .ambiguous .. => pure ("ambiguous", some "Distinct native instance interpretations.")
      | .noInterpretation => pure ("no-interpretation", some "No admissible instance.")
      | .unknown why => do pure ("unknown", some (← why.toString))
    let site : SiteRecord := { absent with outcome, diagnostic }
    let data ← NativeApplications.evidence file row
    inventory := { inventory with
      sites := inventory.sites.push site, siteVerdicts := inventory.siteVerdicts.push site
      applications := inventory.applications.push ⟨key, command, data⟩ }
  for (ref, reason) in report.unresolved do
    let some span := ref.getRange? (canonicalOnly := true) |
      throwError "native application has no source range"
    unless report.slots.any (fun s => s.startByte == span.start.byteIdx &&
        s.endByte == span.stop.byteIdx) do
      let key := s!"{span.start.byteIdx}:{span.stop.byteIdx}:0"
      unless inventory.sites.any (fun s => s.command == command && s.key == key) do
        let site : SiteRecord := ⟨key, command, "native-application", "unknown", some reason, none⟩
        inventory := { inventory with sites := inventory.sites.push site }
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
  let traceApp := NativeApplications.needsTrace stx
  if traceNumeral || traceApp then
    let traceOpts := fun (opts : Lean.Options) =>
      let opts := if traceNumeral then opts.setBool `trace.Meta.synthInstance.cache true else opts
      if traceApp then opts.setBool `trace.Elab.app.args true else opts
    Frontend.runCommandElabM <|
      Command.withScope (fun s => { s with opts := traceOpts s.opts }) <|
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
      try
        return some (← NativeInstances.verifyNumeralDefinition
          ctx moduleContext parserState stx afterState)
      catch ex =>
        if ex.isInterrupt then throw ex
        return none
    else pure none
  let authored ← Frontend.runCommandElabM <|
    Producer.authoredDeclarationOutput? ctx moduleContext stx afterState obs
  let inductives := obs.receipts (← Frontend.runCommandElabM <|
    Producer.authoredInductiveNames ctx moduleContext stx afterState obs)
  let dual ← Frontend.runCommandElabM <|
    Translations.verifyToDual? ctx parserState stx state afterState obs
  let anonymousDual ← Frontend.runCommandElabM <|
    Translations.verifyToDualNoneAttribute? ctx parserState stx state afterState obs
  let mut witnessed := #[]
  for receipt in authored.toArray ++ inductives ++ dual.getD #[] do
    unless receipt.site == obs.site && obs.outputs.contains receipt.declName do
      throw (IO.userError "producer receipt does not belong to an output of this command")
    unless witnessed.contains receipt.declName do witnessed := witnessed.push receipt.declName
  let aliases ← Frontend.runCommandElabM do
    if let some entries ← Aliases.verifyAlias? ctx parserState stx state afterState obs then
      return some entries
    Translations.verifyDualAlias? ctx parserState stx state afterState obs
  let deprecated := DeprecatedModules.verifyDirective? ctx parserState stx state afterState obs
  let opening ← Opens.isPureNamespaceDirective ctx state afterState stx
  let exported := Opens.isPureExport ctx state afterState stx
  let registeredSimp ← Attributes.isCheckedSimpAttribute ctx state afterState stx
  let registeredGrind ← Attributes.isCheckedGrindAttribute ctx state afterState stx
  let registeredInstance ← Attributes.isCheckedInstanceAttribute ctx state afterState stx
  let eliminator ← Attributes.isCheckedEliminatorAttribute ctx state afterState stx
  let reducible := Attributes.isCheckedReducibilityAttribute ctx state afterState stx
  let initialized ← SimpsEvidence.isCheckedProjectionInit ctx state afterState stx
  let generatedSimps ← SimpsEvidence.checkedOutputs? ctx state afterState stx obs
  let notationNames ← Attributes.checkedScopedNotationOutputs? ctx state afterState stx obs
  let registeredDual ← Frontend.runCommandElabM <|
    Translations.isCheckedToDualSelfAttribute ctx parserState stx state afterState obs
  let setting ← Frontend.runCommandElabM <|
    Options.verifyOption? ctx parserState stx state afterState obs
  let optionOnly := setting.any (·.child?.isNone)
  let command := commandKey inventory obs
  let checkedStructure := Producer.checkedStructureOutputs? ctx state afterState parserState stx obs
    inductives
  let generated ← if let some names := checkedStructure then
      if stx[1][0][0].isToken "structure" then
        Frontend.runCommandElabM <| sizeSites command stx state afterState names
      else pure #[]
    else pure #[]
  let choiceFree := if obs.outputs.isEmpty && (opening ||
      Producer.isBuiltinScopeCommand state.env stx ||
      Producer.isBuiltinPublicSection ctx moduleContext parserState stx ||
      Producer.isPureBinderCommand ctx state afterState stx ||
      Producer.isPureDirective ctx state afterState parserState stx || deprecated.isSome ||
      exported || registeredSimp || registeredGrind || registeredInstance || registeredDual ||
      reducible || eliminator || initialized || optionOnly) then
      some ("The native command performed a verified scope, binder or directive update.", #[])
    else if let some keys := aliases then
      if keys.all (·.site == obs.site) then
        some ("The alias targets determine the checked declaration outputs.", keys.map (·.declName))
      else none
    else if let some keys := anonymousDual then
      if keys.all (·.site == obs.site) then
        some ("The checked translation determines its anonymous dual theorem.", keys.map (·.declName))
      else none
    else if let some names := Attributes.verifiedNonzeroRules? ctx state afterState stx then
      some ("The named equivalences determine the registered nonzero tactic.", names)
    else if let some names := notationNames then
      some ("The scoped notation determines its parser, macro and unexpander.", names)
    else if let some names := generatedSimps then
      some ("The constructor application and direct projections determine the simp lemmas.", names)
    else if let some names :=
        ExplicitTheorems.verifiedLawOutputs? ctx moduleContext stx afterState.env then
      some ("The written predicate class determines its field and kernel outputs.", names)
    else if let some names :=
        ExplicitTheorems.verifiedNatFixOutputs? state.env afterState.env stx then
      some ("The checked natural-number fixpoint determines both unfolding equations.", names)
    else if let some names :=
        Producer.checkedPredicateOutputs? ctx state afterState parserState stx obs inductives then
      some ("The written predicate and constructor types determine the kernel outputs.", names)
    else if let some names := checkedStructure.filter (fun _ => stx[1][0][0].isToken "class") then
      some ("The parameters, parents and explicit fields determine the constructor.", names)
    else
      (checkedTheoremOutputs? stx state.env afterState.env).map fun names =>
        ("The written telescope, type and value determine the checked declarations.", names)
  let mut inventory :=
    record inventory stx obs state.env afterState.env choiceFree numeral witnessed generated
  if traceApp then
    inventory ← Frontend.runCommandElabM do
      let report ← NativeApplications.observe ctx.fileName ctx.fileMap stx afterState
      recordApplications inventory ctx.fileMap command report
  if Postponed.hasTrustedDefinitionDispatch state.env stx then
    let start := (Postponed.checkedPostponements state.env).size
    if let #[entry] := (Postponed.checkedPostponements afterState.env)[start:].toArray then
      let key := s!"{entry.definition.startByte}:{entry.definition.endByte}:0"
      if inventory.siteVerdicts.back?.any (fun s => s.command == command && s.key == key &&
          s.kind == "postponed-instance") then
        let evidence ← Frontend.runCommandElabM <| postponedEvidence ctx entry
        inventory := { inventory with
          postponed := inventory.postponed.push ⟨key, command, evidence⟩ }
  if Parser.isTerminalCommand stx then
    return (inventory, false)
  collect inventory

private def jsonPosition (position : Position) : Json :=
  Json.mkObj [("line", toJson position.line), ("column", toJson position.column)]

private unsafe def captureCommands (inputCtx : Parser.InputContext)
    (parserState : Parser.ModuleParserState) (env : Environment)
    (messages : MessageLog) (opts : Options) : IO (Json × Environment) := do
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
  let ((inventory, reachedEnd), final) ← ((collect initialInventory).run ⟨inputCtx⟩).run initial
  let queryRows := inventory.queries.map fun (start, stop, count) => Json.mkObj [
    ("start", jsonPosition start),
    ("end", (stop.map jsonPosition).getD Json.null),
    ("count", toJson count)]
  let report := Json.mkObj [
    ("schema_version", toJson (1 : Nat)),
    ("module", toJson env.mainModule.toString),
    ("path", toJson inputCtx.fileName),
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
    ("postponed_evidence", toJson inventory.postponed),
    ("application_evidence", toJson inventory.applications),
    ("native_queries", Json.arr queryRows)]
  return (report, final.commandState.env)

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
  return (← captureCommands inputCtx parserState env messages opts).1

private structure LakeConfigSetup where
  options : LeanOptions
  lake_package_directory : System.FilePath
  lake_package_index : Nat
  lake_package_name : Name
  lake_options : NameMap String
  deriving FromJson

/-- Replay the configuration language with the environment of Lake's native loader. -/
private unsafe def captureLakeConfig (file : String) (setupFile : String) : IO Json := do
  let setupJson ← IO.ofExcept <| Json.parse (← IO.FS.readFile setupFile)
  let setup : LakeConfigSetup ← IO.ofExcept <| fromJson? setupJson
  let inputCtx := Parser.mkInputContext (← IO.FS.readFile file) file
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let opts := setup.options.toOptions
  -- Lake.Load.Lean.Elab.elabConfigFile installs these extensions before the first command.
  let env ← Lake.importModulesUsingCache (Elab.headerToImports header) opts 1024
  let env := env.setMainModule Lake.configModuleName
  let env := Lake.nameExt.setState env (setup.lake_package_index, setup.lake_package_name)
  let env := Lake.dirExt.setState env setup.lake_package_directory
  let env := Lake.optsExt.setState env setup.lake_options
  let (report, env) ← captureCommands inputCtx parserState env messages opts
  let some cfg ← (Lake.LakefileConfig.loadFromEnv env opts).toBaseIO
    | throw <| IO.userError "the replayed configuration could not be extracted by Lake"
  return report.setObjVal! "lake_package" (toJson (cfg.pkgDecl.baseName.toString (escape := false)))

end PriorityIndependenceCapture

unsafe def main (args : List String) : IO UInt32 := do
  Lean.initSearchPath (← Lean.findSysroot)
  Lean.enableInitializersExecution
  let action : Option (String × IO Json) := match args with
    | ["--lake-config", file, setupFile, output] =>
      some (output, PriorityIndependenceCapture.captureLakeConfig file setupFile)
    | [file, setupFile, output] =>
      some (output, do PriorityIndependenceCapture.capture file (← ModuleSetup.load setupFile))
    | _ => none
  let some (output, capture) := action | do
    IO.eprintln "usage: priority_independence_capture.lean [--lake-config] SOURCE LAKE_SETUP_JSON OUTPUT_JSON"
    return 2
  let report ← capture
  IO.FS.writeFile output (report.compress ++ "\n")
  return 0
