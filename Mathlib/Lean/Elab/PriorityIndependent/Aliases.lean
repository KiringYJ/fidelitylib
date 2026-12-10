/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Batteries.Tactic.Alias
public meta import Mathlib.Lean.Elab.PriorityIndependent.Producers

/-!
# Source evidence for Batteries aliases

The verifier follows the two pinned Batteries commands for plain aliases and aliases of
the directions of an iff. It checks the original parser dispatch and source target, then
reconstructs the complete declaration delta and compares the direct Batteries alias metadata.
The supported modifiers are the stock date-only deprecation and selected `to_dual` forms on
theorem aliases with a single named output.
-/

public meta section

namespace Mathlib.Elab.PriorityIndependent.Aliases

open Lean Elab Command
open Batteries.Tactic.Alias

private def plainKind := `Batteries.Tactic.Alias.alias
private def iffKind := `Batteries.Tactic.Alias.aliasLR
private def plainHandler :=
  `Batteries.Tactic.Alias._aux_Batteries_Tactic_Alias___elabRules_Batteries_Tactic_Alias_alias_1
private def iffHandler :=
  `Batteries.Tactic.Alias._aux_Batteries_Tactic_Alias___elabRules_Batteries_Tactic_Alias_aliasLR_1

private def originalAtom (input : Parser.InputContext) (stx : Syntax) (token : String) : Bool :=
  match stx with
  | .atom (.original ..) value =>
    value == token && stx.getRange?.any fun range =>
      String.Pos.Raw.extract input.inputString range.start range.stop == token
  | _ => false

private def originalIdentifier (input : Parser.InputContext) (stx : Syntax) : Bool :=
  match stx with
  | .ident (.original ..) raw name [] =>
    !name.hasMacroScopes && stx.getRange?.any fun range =>
      String.Pos.Raw.extract input.inputString range.start range.stop == raw.toString
  | _ => false

private def binder? (input : Parser.InputContext) (stx : Syntax) : Option (Option Syntax) := do
  guard <| stx.isOfKind ``Lean.binderIdent && stx.getNumArgs == 1
  let id := stx[0]
  if originalIdentifier input id then return some id
  guard <| id.isOfKind ``Parser.Term.hole && id.getNumArgs == 1 &&
    originalAtom input id[0] "_"
  return none

private inductive Side where
  | plain
  | forward
  | reverse
  deriving BEq

private structure Deprecation where
  attr : Syntax
  since : String

/-- The original attribute and its explicit target. An omitted target denotes `self`. -/
structure Dual where
  /-- The original `to_dual` attribute syntax with its UTF-8 byte range in the command. -/
  attr : Syntax
  /-- The original target identifier and its byte range, when the attribute names a new theorem. -/
  target : Option Syntax

private inductive Modifier where
  | plain
  | deprecated (info : Deprecation)
  | dual (info : Dual)

private def isEmptyOptional (stx : Syntax) : Bool :=
  stx.isOfKind nullKind && stx.getNumArgs == 0

private def dateOnlyDeprecation? (input : Parser.InputContext) (stx : Syntax) :
    Option Deprecation := do
  guard <| stx.isOfKind ``Parser.Term.attributes && stx.getNumArgs == 3 &&
    originalAtom input stx[0] "@[" && originalAtom input stx[2] "]"
  let #[attrInstance] := stx[1].getArgs | none
  guard <| stx[1].isOfKind nullKind && attrInstance.isOfKind ``Parser.Term.attrInstance &&
    attrInstance.getNumArgs == 2 && attrInstance[0].isOfKind ``Parser.Term.attrKind &&
    attrInstance[0].getNumArgs == 1 && isEmptyOptional attrInstance[0][0]
  let attr := attrInstance[1]
  guard <| attr.isOfKind `Lean.deprecated && attr.getNumArgs == 5 &&
    originalAtom input attr[0] "deprecated" &&
    #[attr[1], attr[2], attr[3]].all isEmptyOptional &&
    attr[4].isOfKind nullKind && attr[4].getNumArgs == 5
  let tokens := attr[4]
  let since ← tokens[3].isStrLit?
  let [y₁, y₂, y₃, y₄, '-', m₁, m₂, '-', d₁, d₂] := since.toList | none
  guard <| [y₁, y₂, y₃, y₄, m₁, m₂, d₁, d₂].all Char.isDigit &&
    originalAtom input tokens[0] "(" && originalAtom input tokens[1] "since" &&
    originalAtom input tokens[2] ":=" && tokens[3].getNumArgs == 1 &&
    originalAtom input tokens[3][0] s!"\"{since}\"" && originalAtom input tokens[4] ")"
  return ⟨attr, since⟩

private def toDual? (input : Parser.InputContext) (attr : Syntax) : Option Dual := do
  guard <| attr.isOfKind `Mathlib.Tactic.ToDual.to_dual && attr.getNumArgs == 3 &&
    originalAtom input attr[0] "to_dual" && isEmptyOptional attr[1]
  let args := attr[2]
  guard <| args.isOfKind `Mathlib.Tactic.Translate.attrArgs && args.getNumArgs == 4 &&
    isEmptyOptional args[3] && args[1].getNumArgs ≤ 1 &&
    args[1].getArgs.all (fun opt => opt[1].isOfKind `Mathlib.Tactic.Translate.reorderOption)
  if originalAtom input args[0][0][0][0] "self" then
    guard <| isEmptyOptional args[2]
    return ⟨attr, none⟩
  guard <| isEmptyOptional args[0][0] && args[2].getNumArgs == 1 &&
    originalIdentifier input args[2][0]
  return ⟨attr, some args[2][0]⟩

private def modifier? (input : Parser.InputContext) (stx : Syntax) : Option Modifier := do
  if let some dep := dateOnlyDeprecation? input stx then return .deprecated dep
  guard <| stx.isOfKind ``Parser.Term.attributes && stx.getNumArgs == 3 &&
    originalAtom input stx[0] "@[" && originalAtom input stx[2] "]" &&
    stx[1].isOfKind nullKind
  let #[entry] := stx[1].getArgs | none
  guard <| entry.isOfKind ``Parser.Term.attrInstance && entry.getNumArgs == 2 &&
    entry[0].isOfKind ``Parser.Term.attrKind && entry[0].getNumArgs == 1 &&
    isEmptyOptional entry[0][0]
  return .dual (← toDual? input entry[1])

private def aliasParts? (input : Parser.InputContext) (stx : Syntax) :
    Option (Syntax × Array (Syntax × Side) × Modifier) := do
  let modifiers := stx[0]
  guard <| modifiers.isOfKind ``Parser.Command.declModifiers && modifiers.getNumArgs == 7 &&
    #[modifiers[0], modifiers[2], modifiers[3], modifiers[4], modifiers[5], modifiers[6]].all
      isEmptyOptional &&
    modifiers[1].isOfKind nullKind && originalAtom input stx[1] "alias"
  let (start, modifier) ← match modifiers[1].getArgs with
    | #[] => pure (stx[1], Modifier.plain)
    | #[attrs] => do pure (attrs[0], ← modifier? input attrs)
    | _ => none
  let some span := stx.getRange? (canonicalOnly := true) | none
  guard <| start.getPos? (canonicalOnly := true) == some span.start
  let (target, outputs) ← if stx.isOfKind plainKind then do
    guard <| stx.getNumArgs == 5 && originalIdentifier input stx[2] &&
      originalAtom input stx[3] ":="
    pure (stx[4], #[(stx[2], Side.plain)])
  else do
    guard <| stx.isOfKind iffKind && stx.getNumArgs == 9 &&
      originalAtom input stx[2] "⟨" && originalAtom input stx[4] "," &&
      originalAtom input stx[6] "⟩" && originalAtom input stx[7] ":="
    let forward ← binder? input stx[3]
    let reverse ← binder? input stx[5]
    let outputs := #[(forward, Side.forward), (reverse, Side.reverse)]
    pure (stx[8], outputs.filterMap fun (id, side) => id.map (·, side))
  guard <| originalIdentifier input target &&
    target.getTailPos? (canonicalOnly := true) == some span.stop
  return (target, outputs, modifier)

private def replay (input : Parser.InputContext) (pmctx : Parser.ParserModuleContext)
    (initial : Parser.ModuleParserState) (stx : Syntax) (parsers : List Parser.ParserFn) : Bool :=
  let check : Parser.ParserFn := fun ctx state => Id.run do
    let mut found := false
    for parser in parsers do
      let candidate := parser ctx { state with lhsPrec := Parser.maxPrec }
      if !candidate.recoveredErrors.isEmpty then return state.mkError "recovered alias parser"
      if candidate.hasError then continue
      let #[parsed] := candidate.stxStack.extract 0 2 |
        return state.mkError "invalid alias parser stack"
      unless !found && parsed == stx && parsed.getRange? == stx.getRange? do
        return state.mkError "competing alias parser"
      found := true
    return if found then state else state.mkError "missing alias parser"
  let result := (Parser.withPosition { fn := check }).fn.run input pmctx
    (Parser.getTokenTable pmctx.env) {
      cache := Parser.initCacheForInput input.inputString
      pos := initial.pos }
  !result.hasError

private def trustedDispatch (input : Parser.InputContext) (pmctx : Parser.ParserModuleContext)
    (initial : Parser.ModuleParserState) (stx : Syntax) : Bool := Id.run do
  let env := pmctx.env
  let some stockModule := env.getModuleIdx? `Batteries.Tactic.Alias | return false
  let registrations := (Parser.parserExtension.ext.getModuleEntries env stockModule).filterMap
    fun entry => match entry with
      | .global (.parser `command name _) => some name
      | _ => none
  unless registrations.countP (· == plainKind) == 1 &&
      registrations.countP (· == iffKind) == 1 do return false
  let enabled := fun kind handler =>
    (macroAttribute.getEntries env kind).isEmpty &&
    (commandElabAttribute.getEntries env kind).map (·.declName) == [handler]
  unless !initial.recovering &&
      enabled plainKind plainHandler && enabled iffKind iffHandler do
    return false
  let some category := Parser.getParserCategory? env `command | return false
  unless category.tables.leadingParsers.isEmpty && category.tables.trailingParsers.isEmpty &&
      category.kinds.contains plainKind && category.kinds.contains iffKind do return false
  for (token, parsers) in category.tables.trailingTable do
    unless token == `in && parsers.length == 1 do return false
  let candidates := category.tables.leadingTable.getD `alias []
  let stock := [Parser.evalParserConst plainKind, Parser.evalParserConst iffKind]
  return candidates.length == 2 &&
    replay input pmctx initial stx stock &&
    replay input pmctx initial stx (candidates.map (·.1.fn))

private def trustedAttributeParser (input : Parser.InputContext)
    (pmctx : Parser.ParserModuleContext) (token : Name) (attr : Syntax) : Bool := Id.run do
  unless (macroAttribute.getEntries pmctx.env attr.getKind).isEmpty do return false
  let some cat := Parser.getParserCategory? pmctx.env `attr | return false
  unless cat.kinds.contains attr.getKind && cat.tables.trailingParsers.isEmpty &&
      cat.tables.trailingTable.isEmpty do return false
  let [(active, _)] := cat.tables.leadingTable.getD token [] | return false
  let some pos := attr.getPos? (canonicalOnly := true) | return false
  let initial : Parser.ModuleParserState := { pos }
  return replay input pmctx initial attr [Parser.evalParserConst attr.getKind] &&
    replay input pmctx initial attr (active.fn :: cat.tables.leadingParsers.map (·.1.fn))

-- The initializer of the attribute in the pinned Mathlib source.
private def dualHandler : String :=
  "_private.Mathlib.Tactic.Translate.ToDual.0.Mathlib.Tactic.ToDual." ++
  "initFn._@.Mathlib.Tactic.Translate.ToDual.1319075495._hygCtx._hyg.2"

private def trustedModifier (input : Parser.InputContext) (pmctx : Parser.ParserModuleContext) :
    Modifier → Bool
  | .plain => true
  | .deprecated dep => Id.run do
    let .ok handler := getAttributeImpl pmctx.env `deprecated | return false
    return handler.name == `deprecated && handler.ref == ``Linter.deprecatedAttr &&
      handler.applicationTime == .afterTypeChecking &&
      trustedAttributeParser input pmctx `deprecated dep.attr
  | .dual dual => Id.run do
    let .ok handler := getAttributeImpl pmctx.env `to_dual | return false
    return handler.name == `to_dual && handler.ref.toString == dualHandler &&
      handler.applicationTime == .afterCompilation &&
      trustedAttributeParser input pmctx `to_dual dual.attr

private partial def handlerWitness (input : Parser.InputContext) (site : Producer.Site)
    (scope : Scope) (stx : Syntax) (context? : Option CommandContextInfo := none) : InfoTree → Bool
  | .context (.commandCtx ctx) tree => handlerWitness input site scope stx (some ctx) tree
  | .context _ tree => handlerWitness input site scope stx context? tree
  | .node (.ofMacroExpansionInfo _) _ => false
  | .node (.ofCommandInfo info) _ =>
    context?.any fun ctx =>
      ctx.env.mainModule == site.moduleName && ctx.fileMap.source == input.inputString &&
      ctx.currNamespace == scope.currNamespace &&
      info.stx == stx && info.stx.getRange? == stx.getRange? &&
      info.elaborator == (if stx.isOfKind plainKind then plainHandler else iffHandler)
  | _ => false

private def Side.metadata (side : Side) (target : Name) : AliasInfo :=
  match side with
  | .plain => .plain target
  | .forward => .forward target
  | .reverse => .reverse target

private def sameAliasInfo (a b : AliasInfo) : Bool :=
  match a, b with
  | .plain x, .plain y | .forward x, .forward y | .reverse x, .reverse y => x == y
  | _, _ => false

-- The stock handler realizes every name candidate before rejecting field notation. Require
-- already present constants so the independent resolution also excludes reserved-name actions.
private def existingTarget? (target : Syntax) : Term.TermElabM (Option Name) := do
  let candidates ← resolveGlobalName target.getId (enableLog := false)
  let env ← getEnv
  unless candidates.all (fun (name, _) => env.contains name) do return none
  match candidates.filter (·.2.isEmpty) with
  | [(name, _)] => return some name
  | _ => return none

private def checkAliasOutput (after : Environment) (name : Name)
    (target : ConstantInfo) (isTheorem : Bool) (side : Side) (dep : Option Deprecation) :
    Term.TermElabM Bool := do
  let const := mkConst target.name (target.levelParams.map mkLevelParam)
  let value ← if side == .plain then pure const
    else mkIffMpApp (side == .forward) target.type const
  let type ← if side == .plain then pure target.type else Meta.inferType value
  let some actual := after.checked.get.find? name | return false
  if after.isImportedConst name || type.hasSorry || value.hasSorry then return false
  let correctKind := match actual with
    | .thmInfo _ => isTheorem || side != .plain
    | .defnInfo info => !isTheorem && side == .plain && info.hints == .regular 0 &&
      info.safety == (if target.isUnsafe then .unsafe else .safe) && info.all == [name]
    | _ => false
  let metadata ← withEnv after (getAliasInfo? name : Term.TermElabM _)
  let deprecation := Linter.deprecatedAttr.getParam? after name
  let machineApplicable := Batteries.machineApplicableDeprecated.isTagged after name
  match dep with
  | none => if deprecation.isSome || machineApplicable then return false
  | some dep =>
    let some entry := deprecation | return false
    unless entry.newName? == some target.name && entry.text?.isNone &&
        entry.since? == some dep.since && machineApplicable == (side == .plain) do return false
  return correctKind && actual.levelParams == target.levelParams && actual.type.equal type &&
    (actual.value? (allowOpaque := true)).any (·.equal value) &&
    metadata.any (sameAliasInfo (side.metadata target.name))

/-- Independent verification of the translation, performed after the primary alias has been
checked. The two names are the primary alias and its existing referent, in that order. -/
abbrev DualVerifier :=
  Parser.InputContext → Command.State → Producer.Observation → Dual → Name → Name →
    Term.TermElabM (Option (Array Producer.OutputKey))

private def verify (input : Parser.InputContext) (initial : Parser.ModuleParserState) (stx : Syntax)
    (before after : Command.State) (obs : Producer.Observation)
    (dualVerifier : Option DualVerifier) : CommandElabM (Option (Array Producer.OutputKey)) := do
  let some (target, outputs, modifier) := aliasParts? input stx | return none
  match modifier with
  | .dual _ => if dualVerifier.isNone then return none
  | _ => if dualVerifier.isSome then return none
  let some scope := before.scopes.head? | return none
  let pmctx : Parser.ParserModuleContext :=
    ⟨before.env, scope.opts, scope.currNamespace, scope.openDecls⟩
  unless !Elab.async.get scope.opts && trustedDispatch input pmctx initial stx &&
      trustedModifier input pmctx modifier &&
      (Producer.commandErrors after).isEmpty do return none
  let .ok actual := Producer.observe stx before.env after.env | return none
  unless obs.site == actual.site && obs.outputs == actual.outputs && after.infoState.enabled &&
      after.infoState.trees.any (handlerWitness input obs.site scope stx) do return none
  try
    withScope (fun _ => scope) <| withEnv before.env <| liftTermElabM do
      Lean.withExporting (isExporting := scope.isPublic) do
        let some name ← withoutExporting <| existingTarget? target | return none
        let some info := before.env.checked.get.find? name | return none
        let isTheorem := wasOriginallyTheorem (← getEnv) name
        if stx.isOfKind plainKind && !isTheorem then
          unless (← existingTarget? target) == some name do return none
        let mut keys := #[]
        let dep := match modifier with
          | .deprecated dep => some dep
          | _ => none
        for (id, side) in outputs do
          let (declName, _) ← mkDeclName scope.currNamespace {} id.getId
          if (← getAliasInfo? declName).isSome ||
              !(← checkAliasOutput after.env declName info isTheorem side dep) then return none
          keys := keys.push { site := obs.site, declName }
        if let .dual dual := modifier then
          let #[(_, .plain)] := outputs | return none
          let #[primary] := keys | return none
          let some checkDual := dualVerifier | return none
          unless isTheorem do return none
          let some translated ← checkDual input after obs dual primary.declName name | return none
          keys := keys ++ translated
        match obs.checkRecords keys with
        | .ok () => return some keys
        | .error _ => return none
  catch ex =>
    if ex.isInterrupt then throw ex
    return none

/-- Check an original Batteries alias, including any supported date-only deprecation metadata.
An empty successful result records a verified iff command with both names omitted. -/
def verifyAlias? (input : Parser.InputContext) (initial : Parser.ModuleParserState) (stx : Syntax)
    (before after : Command.State) (obs : Producer.Observation) :
    CommandElabM (Option (Array Producer.OutputKey)) :=
  verify input initial stx before after obs none

/-- Check a theorem alias with `to_dual` using the independent tactic-layer verifier. -/
def verifyDualAliasWith? (checkDual : DualVerifier) (input : Parser.InputContext)
    (initial : Parser.ModuleParserState) (stx : Syntax) (before after : Command.State)
    (obs : Producer.Observation) : CommandElabM (Option (Array Producer.OutputKey)) :=
  verify input initial stx before after obs (some checkDual)

end Mathlib.Elab.PriorityIndependent.Aliases
