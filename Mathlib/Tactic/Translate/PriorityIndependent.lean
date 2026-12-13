/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Mathlib.Lean.Elab.PriorityIndependent.Aliases
public meta import Mathlib.Lean.Elab.PriorityIndependent.Producers
public meta import Mathlib.Tactic.Translate.ToDual
meta import Lean.Elab.Declaration
meta import Lean.Util.Sorry

/-!
# Producer evidence for selected dual translations

A producer receipt identifies an actual kernel output of the original frontend command. The
bounded reader supports one plain `to_dual` attribute on a named instance, definition or
abbreviation. The attribute must name its new target explicitly or say `self`. A `self` command
can record the primary declaration but has no translated declaration to record. Neither kind of
receipt certifies coverage of choices inside the declaration or the translation.

The standalone `attribute [to_dual self]` check verifies registrations on named existing
declarations, including nested named reorders. It checks the dictionary entries and native
frontend evidence without certifying later uses of the translation.

A standalone `attribute [to_dual none]` on a single theorem can supply a receipt for its
anonymous translated theorem when the pre-command dictionary determines its type and proof.
-/

public meta section

namespace Mathlib.Elab.PriorityIndependent.Translations

open Lean Elab Command Meta
open Mathlib.Tactic

private structure Written where
  source : Syntax
  attr : Syntax
  target : Option Syntax

private def declarationId? (stx : Syntax) : Option Syntax := do
  guard <| stx.isOfKind ``Parser.Command.declaration
  let decl := stx[1]
  let declId ← if decl.isOfKind ``Parser.Command.instance then do
    guard <| decl[0][0].isNone && decl[1].isToken "instance" && decl[2].isNone &&
      decl[3].getNumArgs == 1
    pure decl[3][0]
  else do
    guard <| decl.isOfKind ``Parser.Command.definition || decl.isOfKind ``Parser.Command.abbrev
    pure decl[1]
  guard <| declId.isOfKind ``Parser.Command.declId && declId[1].isNone && declId[0].isIdent
  return declId[0]

private def writtenTranslation? (stx : Syntax) : Option Written := do
  let source ← declarationId? stx
  let modifiers := stx[0]
  guard <| (modifiers.getArgs.extract 2 modifiers.getNumArgs).all Syntax.isNone
  let #[attrs] := modifiers[1].getArgs | none
  guard <| attrs.isOfKind ``Parser.Term.attributes
  let #[entry] := attrs[1].getArgs | none
  guard <| entry.isOfKind ``Parser.Term.attrInstance && entry[0][0].isNone
  let attr := entry[1]
  guard <| attr.isOfKind ``ToDual.to_dual && attr[0].isToken "to_dual" && attr[1].isNone
  let args := attr[2]
  guard <| args.isOfKind ``Translate.attrArgs && args[3].isNone
  if args[0][0][0][0].isToken "self" then
    guard <| args[2].isNone && args[1].getNumArgs ≤ 1 &&
      args[1].getArgs.all (fun opt => opt[1].isOfKind ``Translate.reorderOption)
    return ⟨source, attr, none⟩
  guard <| args[0][0].isNone && args[1].isNone && args[2].getNumArgs == 1
  guard <| args[2][0].isIdent && args[2][0].getId.isAtomic
  return ⟨source, attr, some args[2][0]⟩

private def sourceRange? (input : Parser.InputContext) (stx : Syntax) : Option Syntax.Range := do
  let range ← stx.getRange? (canonicalOnly := true)
  guard <| range.start < range.stop && range.stop.byteIdx ≤ input.inputString.utf8ByteSize
  return range

private def writtenIdent? (input : Parser.InputContext) (stx : Syntax) :
    Option (Name × Syntax.Range) := do
  let .ident (.original ..) spelling name [] := stx | none
  let range ← sourceRange? input stx
  guard <| !name.hasMacroScopes && !(`_root_).isPrefixOf name &&
    String.Pos.Raw.extract input.inputString range.start range.stop == spelling.toString
  return (name, range)

private def trustedHandlers (env : Environment) : Bool :=
  let command := (commandElabAttribute.getEntries env ``Parser.Command.declaration).map (·.declName)
  let native := [`Lean.Elab.Command.elabDeclaration]
  (command == native || command == `Mathlib.OperatorPolicy.elabDeclaration :: native) &&
    (macroAttribute.getEntries env ``Parser.Command.declaration).map (·.declName) ==
      [`Lean.Elab.Tactic.Do.expandDefContract, `Lean.Elab.Command.expandNamespacedDeclaration]

private def handlerRef : String :=
  "_private.Mathlib.Tactic.Translate.ToDual.0.Mathlib.Tactic.ToDual." ++
    "initFn._@.Mathlib.Tactic.Translate.ToDual.1319075495._hygCtx._hyg.2"

private def leadingReplay (input : Parser.InputContext) (pmctx : Parser.ParserModuleContext)
    (extent : Syntax.Range) (p : Parser.ParserFn) : Parser.ParserState :=
  (Parser.withPosition { fn := p }).fn.run input pmctx (Parser.getTokenTable pmctx.env)
    { cache := Parser.initCacheForInput input.inputString, pos := extent.start,
      lhsPrec := Parser.maxPrec }

-- A category can have unindexed leading parsers that do not accept this occurrence.
private def uniqueLeadingSyntax (input : Parser.InputContext) (pmctx : Parser.ParserModuleContext)
    (candidates : List (Parser.Parser × Nat)) (stx : Syntax) (extent : Syntax.Range) : Bool :=
  !(leadingReplay input pmctx extent fun c s => Id.run do
    let mut found := false
    for (parser, _) in candidates do
      let parsed := parser.fn c { s with lhsPrec := Parser.maxPrec }
      unless parsed.recoveredErrors.isEmpty do return s.mkError "recovered parser"
      if parsed.hasError then continue
      let #[candidate] := parsed.stxStack.extract 0 2 | return s.mkError "invalid syntax stack"
      unless !found && candidate.eqWithInfo stx && candidate.getRange? == some extent do
        return s.mkError "competing parser"
      found := true
    return if found then s else s.mkError "missing parser").hasError

private def trustedAttribute (input : Parser.InputContext) (pmctx : Parser.ParserModuleContext)
    (attr : Syntax) : Bool := Id.run do
  let env := pmctx.env
  let .ok impl := getAttributeImpl env `to_dual | return false
  -- This is the initializer in the pinned source, not just a matching attribute spelling.
  unless impl.name == `to_dual && impl.applicationTime == .afterCompilation &&
      impl.ref.toString == handlerRef &&
      (macroAttribute.getEntries env ``ToDual.to_dual).isEmpty do return false
  let some category := Parser.getParserCategory? env `attr | return false
  unless category.tables.trailingParsers.isEmpty && category.tables.trailingTable.isEmpty &&
      category.kinds.contains ``ToDual.to_dual do
    return false
  let candidates := category.tables.leadingParsers ++ category.tables.leadingTable.getD `to_dual []
  let some range := sourceRange? input attr | return false
  unless uniqueLeadingSyntax input pmctx candidates attr range do return false
  let native := leadingReplay input pmctx range (Parser.evalParserConst ``ToDual.to_dual)
  return !native.hasError && native.recoveredErrors.isEmpty &&
    native.stxStack.extract 0 2 == #[attr] &&
    (native.stxStack.extract 0 2)[0]?.bind Syntax.getRange? == some range

private def sameConstant (a b : ConstantInfo) : Bool :=
  a.name == b.name && a.levelParams == b.levelParams && a.type.equal b.type &&
    a.value? (allowOpaque := true) == b.value? (allowOpaque := true)

private def accounted (before after : Environment) (obs : Producer.Observation)
    (name : Name) : Option ConstantInfo := do
  guard <| !before.contains name && !after.isImportedConst name && obs.outputs.contains name
  let ci ← after.checked.get.find? name
  let value ← ci.value? (allowOpaque := true)
  guard <| !ci.type.hasSorry && !ci.type.hasMVar && !value.hasSorry && !value.hasMVar
  return ci

private def translation? (env : Environment) (n : Name) : Option Translate.TranslationInfo :=
  Translate.findTranslation? env ToDual.data n

private def reversePair (env : Environment) (src tgt : Name) : Bool := Id.run do
  let some a := translation? env src | return false
  let some b := translation? env tgt | return false
  return a.translation == tgt && b.translation == src && a.relevantArg == b.relevantArg &&
    a.reorder.reverse.reorder == b.reorder.reorder &&
    Translate.Permutation.beq a.reorder.reverse.univReorder b.reorder.univReorder

private def sameMetadata (a b : Translate.TranslationInfo) : Bool :=
  a.translation == b.translation && a.relevantArg == b.relevantArg &&
    a.reorder.reorder == b.reorder.reorder &&
    Translate.Permutation.beq a.reorder.univReorder b.reorder.univReorder

private def matchesRange (input : Parser.InputContext) (actual : DeclarationRange)
    (written : Syntax.Range) : Bool :=
  actual.pos == input.fileMap.toPosition written.start &&
    actual.endPos == input.fileMap.toPosition written.stop

private def freshRanges (input : Parser.InputContext) (before after : Environment) (name : Name)
    (extent selection : Syntax.Range) : CommandElabM Bool := do
  if (← withEnv before (findDeclarationRanges? name : CommandElabM _)).isSome then return false
  let some ranges ← withEnv after (findDeclarationRanges? name : CommandElabM _) | return false
  return matchesRange input ranges.range extent &&
    matchesRange input ranges.selectionRange selection

private structure Witness where
  input : Parser.InputContext
  site : Producer.Site
  original : Syntax
  selection : Syntax.Range
  source : ConstantInfo
  target : ConstantInfo
  attr : Syntax
  targetRef : Syntax
  metadata : Translate.TranslationInfo
  self : Bool

private def originalContext (w : Witness) (ctx : CommandContextInfo) : Bool :=
  ctx.env.mainModule == w.site.moduleName && ctx.fileMap.source == w.input.inputString

private partial def attributeWitness (w : Witness) (ctx? : Option CommandContextInfo)
    (invoked := false) :
    InfoTree → Bool
  | .context (.commandCtx ctx) tree => attributeWitness w (some ctx) invoked tree
  | .context _ tree => attributeWitness w ctx? invoked tree
  | .node (.ofCommandInfo info) children => Id.run do
    if info.stx == w.attr && info.stx.getRange? == w.attr.getRange? &&
        info.elaborator.toString == handlerRef then
      let some ctx := ctx? | return false
      return originalContext w ctx && children.any (attributeWitness w ctx? true)
    return children.any (attributeWitness w ctx? invoked)
  | .node (.ofTermInfo term) children => Id.run do
    if invoked && term.stx == w.targetRef && term.stx.getRange? == w.targetRef.getRange? &&
        term.isBinder == !w.self && term.expr.isConstOf w.target.name then
      if let some ctx := ctx? then
        if originalContext w ctx &&
            (ctx.env.checked.get.find? w.source.name).any (sameConstant w.source) &&
            (ctx.env.checked.get.find? w.target.name).any (sameConstant w.target) &&
            (translation? ctx.env w.source.name).any (sameMetadata w.metadata) then return true
    return children.any (attributeWitness w ctx? invoked)
  | .node _ children => children.any (attributeWitness w ctx? invoked)
  | .hole _ => false

private partial def commandWitness (w : Witness) (expanded := false)
    (ctx? : Option CommandContextInfo := none) : InfoTree → Bool
  | .context (.commandCtx ctx) tree => commandWitness w expanded (some ctx) tree
  | .context _ tree => commandWitness w expanded ctx? tree
  | .node (.ofMacroExpansionInfo _) children =>
    expanded && children.any (commandWitness w true ctx?)
  | .node (.ofCommandInfo info) children => Id.run do
    let some ctx := ctx? | return false
    unless originalContext w ctx && info.stx.getKind == w.site.commandKind &&
        info.stx.getRange? == w.original.getRange? && (expanded || info.stx == w.original) do
      return false
    if !expanded && info.elaborator == `Lean.Elab.Command.expandNamespacedDeclaration then
      return children.any (commandWitness w true ctx?)
    let some id := declarationId? info.stx | return false
    unless (info.elaborator == `Lean.Elab.Command.elabDeclaration ||
        info.elaborator == `Mathlib.OperatorPolicy.elabDeclaration) && trustedHandlers ctx.env &&
        info.stx[1].getKind == w.original[1].getKind && id.getRange? == some w.selection &&
        ctx.currNamespace ++ id.getId == privateToUserName w.source.name &&
        (ctx.env.checked.get.find? w.source.name).any (sameConstant w.source) do return false
    return children.any (attributeWitness w ctx?)
  | _ => false

private def equationReceipts (before after : Environment) (obs : Producer.Observation)
    (src tgt : Name) (cfg : Translate.Config) : CommandElabM (Option (Array Producer.OutputKey)) :=
    withEnv after <| liftTermElabM do
  if (eqnsAttribute.find? after src).isSome || (eqnsAttribute.find? after tgt).isSome then
    return none
  let sources ← obs.outputs.filterM fun n => return (← isEqnThm? n) == some src
  let targets ← obs.outputs.filterM fun n => return (← isEqnThm? n) == some tgt
  if sources.size != targets.size then return none
  let mut checked : Array Name := #[]
  for eqn in sources do
    let some translated := translation? after eqn | return none
    let dual := translated.translation
    unless targets.contains dual && !checked.contains dual && reversePair after eqn dual &&
        (translation? before eqn).isNone && (translation? before dual).isNone do return none
    let some (.thmInfo a) := accounted before after obs eqn | return none
    let some (.thmInfo b) := accounted before after obs dual | return none
    let isEquationFor := fun (type : Expr) (owner : Name) =>
      let body := type.getForallBody
      body.isAppOfArity ``Eq 3 && (body.getArg! 1).getAppFn.isConstOf owner
    unless isEquationFor a.type src && isEquationFor b.type tgt do return none
    let (reorder, relevant) ← Translate.checkExistingType ToDual.data eqn dual cfg
      (isMainTranslation := false)
    unless sameMetadata translated ⟨dual, reorder, relevant⟩ do return none
    checked := (checked.push eqn).push dual
  return some (checked.map (⟨obs.site, ·⟩))

/-- Verify producer identities from the actual before and after frontend states. An unsupported
attribute, missing source witness, or contradictory metadata supplies no receipts. Proof helpers
of an abbreviation are not covered by a `self` receipt. -/
def verifyToDual? (input : Parser.InputContext) (initial : Parser.ModuleParserState) (stx : Syntax)
    (before after : Command.State) (obs : Producer.Observation) :
    CommandElabM (Option (Array Producer.OutputKey)) := do
  let some written := writtenTranslation? stx | return none
  let some scope := before.scopes.head? | return none
  let pmctx : Parser.ParserModuleContext :=
    ⟨before.env, scope.opts, scope.currNamespace, scope.openDecls⟩
  let some extent := sourceRange? input stx | return none
  let some attrExtent := sourceRange? input written.attr | return none
  let some (name, selection) := writtenIdent? input written.source | return none
  unless !initial.recovering && initial.pos ≤ extent.start && !Elab.async.get scope.opts &&
      extent.start ≤ attrExtent.start && attrExtent.stop ≤ selection.start &&
      selection.stop ≤ extent.stop && trustedHandlers before.env &&
      trustedAttribute input pmctx written.attr && after.infoState.enabled &&
      (Producer.commandErrors after).isEmpty do return none
  let .ok actual := Producer.observe stx before.env after.env | return none
  unless obs.site == actual.site && obs.outputs == actual.outputs do return none
  let name := scope.currNamespace ++ name
  let #[src] := #[name, mkPrivateName before.env name].filter (obs.outputs.contains ·) | return none
  let some source@(.defnInfo _) := accounted before.env after.env obs src | return none
  unless (translation? before.env src).isNone &&
      (← freshRanges input before.env after.env src extent selection) do return none
  try
    withScope (fun _ => scope) <| withEnv after.env do
      let cfg ← liftCoreM <| Translate.elabTranslationAttr src written.attr
      unless !cfg.trace && !cfg.none && cfg.attrs.isEmpty && cfg.doc.isNone &&
          cfg.dontTranslate.isEmpty && cfg.rename.isEmpty && cfg.relevantArg?.isNone &&
          cfg.self == written.target.isNone && cfg.existing == cfg.self do return none
      let tgt ← liftCoreM <| Translate.targetName ToDual.data { cfg with allowAutoName := true } src
      let some metadata := translation? after.env src | return none
      unless metadata.translation == tgt do return none
      let isInstance := stx[1].isOfKind ``Parser.Command.instance
      unless isInstance == isInstanceCore after.env src do return none
      let target ← if let some target := written.target then do
        let some (spelling, targetRange) := writtenIdent? input target | return none
        let .str _ suffix := tgt | return none
        unless cfg.target == spelling && cfg.ref == target && .mkSimple suffix == spelling &&
            (translation? before.env tgt).isNone && reversePair after.env src tgt &&
            attrExtent.start ≤ targetRange.start && targetRange.stop ≤ attrExtent.stop &&
            (← freshRanges input before.env after.env tgt attrExtent targetRange) &&
            isInstance == isInstanceCore after.env tgt do return none
        let some target@(.defnInfo _) := accounted before.env after.env obs tgt | return none
        pure target
      else do
        unless tgt == src && cfg.target.isAnonymous && cfg.ref == written.attr[0] &&
            !(obs.outputs.any fun n => n != src && (translation? after.env n).isSome) do
          return none
        let (reorder, relevant) ← liftTermElabM <|
          withOptions (fun opts => opts.setBool `linter.translateReorder false) <|
            Translate.checkExistingType ToDual.data src src cfg
        unless sameMetadata metadata ⟨src, reorder, relevant⟩ do return none
        pure source
      let witness :=
        ⟨input, obs.site, stx, selection, source, target, written.attr, cfg.ref, metadata, cfg.self⟩
      unless after.infoState.trees.any (commandWitness witness) do return none
      if cfg.self then return some #[⟨obs.site, src⟩]
      let some eqns ← equationReceipts before.env after.env obs src tgt cfg | return none
      return some (#[⟨obs.site, src⟩, ⟨obs.site, tgt⟩] ++ eqns)
  catch ex =>
    if ex.isInterrupt then throw ex
    return none

private partial def dualWitness (input : Parser.InputContext) (site : Producer.Site)
    (attr ref : Syntax) (tgt : Name) (fresh : Bool) (agrees : Environment → Bool)
    (ctx? : Option CommandContextInfo := none) (invoked := false)
    (scopeWitness : CommandContextInfo → Bool := fun _ => true) : InfoTree → Bool
  | .context (.commandCtx ctx) tree =>
    scopeWitness ctx && dualWitness input site attr ref tgt fresh agrees (some ctx)
      invoked scopeWitness tree
  | .context _ tree =>
    dualWitness input site attr ref tgt fresh agrees ctx? invoked scopeWitness tree
  | .node info children =>
    let original := ctx?.any fun ctx =>
      ctx.env.mainModule == site.moduleName && ctx.fileMap.source == input.inputString
    let invoked := invoked || (original && match info with
      | .ofCommandInfo ci =>
        ci.stx == attr && ci.stx.getRange? == attr.getRange? && ci.elaborator.toString == handlerRef
      | _ => false)
    (invoked && original && (match info with
      | .ofTermInfo term =>
        term.stx == ref && term.stx.getRange? == ref.getRange? &&
          term.isBinder == fresh && term.expr.isConstOf tgt && ctx?.any (agrees ·.env)
      | _ => false)) ||
      children.any (dualWitness input site attr ref tgt fresh agrees ctx? invoked scopeWitness)
  | .hole _ => false

private def preservesTranslationsExcept (before after : Environment) (skip : Name → Bool) : Bool :=
  let unchanged := fun env (name, metadata) =>
    skip name || (translation? env name).any (sameMetadata metadata)
  (ToDual.translations.getState before).get.toList.all (unchanged after) &&
    (ToDual.translations.getState after).get.toList.all (unchanged before)

private def preservesOtherTranslations (before after : Environment) (src tgt : Name) : Bool :=
  preservesTranslationsExcept before after (fun name => name == src || name == tgt)

private def writtenToken (input : Parser.InputContext) (stx : Syntax) (token : String) : Bool :=
  stx.isToken token && (stx.getHeadInfo matches .original ..) &&
    (sourceRange? input stx).any fun r =>
      String.Pos.Raw.extract input.inputString r.start r.stop == token

private def standaloneSelf? (input : Parser.InputContext) (stx : Syntax) :
    Option (Syntax × Option (TSyntax `translateReorder) × Array Syntax) := do
  guard <| stx.isOfKind ``Parser.Command.«attribute» && stx.getNumArgs == 5 &&
    writtenToken input stx[0] "attribute" && writtenToken input stx[1] "[" &&
    writtenToken input stx[3] "]"
  let #[entry] := stx[2].getSepArgs | none
  guard <| entry.isOfKind ``Parser.Term.attrInstance && entry[0][0].isNone
  let attr := entry[1]
  guard <| attr.isOfKind ``ToDual.to_dual && writtenToken input attr[0] "to_dual" && attr[1].isNone
  let args := attr[2]
  guard <| args.isOfKind ``Translate.attrArgs && writtenToken input args[0][0][0][0] "self" &&
    args[2].isNone && args[3].isNone
  let reorder ← match args[1].getArgs with
    | #[] => pure none
    | #[item] =>
      if let `(Translate.bracketedOption| (reorder := $reorder)) := item then
        some (some reorder)
      else none
    | _ => none
  let names := stx[4].getArgs
  guard <| !names.isEmpty
  return (attr, reorder, names)

private def nativeAttributeCommand (input : Parser.InputContext)
    (pmctx : Parser.ParserModuleContext) (stx : Syntax) (extent : Syntax.Range) : Bool := Id.run do
  let env := pmctx.env
  let kind := ``Parser.Command.«attribute»
  let some cat := Parser.getParserCategory? env `command | return false
  unless cat.kinds.contains ``Parser.Command.«in» && cat.tables.trailingParsers.isEmpty &&
      (macroAttribute.getEntries env kind).isEmpty do return false
  for (key, parsers) in cat.tables.trailingTable do
    unless key == `in && parsers.length == 1 do return false
  let [handler] := commandElabAttribute.getEntries env kind | return false
  unless handler.isBuiltin && handler.declName == ``Command.elabAttr do return false
  let candidates := cat.tables.leadingParsers ++ cat.tables.leadingTable.getD `attribute []
  return uniqueLeadingSyntax input pmctx candidates stx extent

private initialize stockToDual : AttributeImpl ← getBuiltinAttributeImpl `to_dual

private unsafe def stockImplementationImpl (impl : AttributeImpl) : Bool :=
  impl.ref == stockToDual.ref && ptrAddrUnsafe impl.add == ptrAddrUnsafe stockToDual.add &&
    ptrAddrUnsafe impl.erase == ptrAddrUnsafe stockToDual.erase

@[implemented_by stockImplementationImpl]
private opaque stockImplementation (impl : AttributeImpl) : Bool

private def sameAttributeScope (a b : Command.Scope) : Bool :=
  a.header == b.header && a.opts == b.opts && a.currNamespace == b.currNamespace &&
  a.openDecls == b.openDecls && a.levelNames == b.levelNames && a.varUIds == b.varUIds &&
  a.varDecls == b.varDecls && a.attrs == b.attrs && a.isPublic == b.isPublic &&
  a.isMeta == b.isMeta && a.isNoncomputable == b.isNoncomputable

private partial def standaloneDualWitness (input : Parser.InputContext) (site : Producer.Site)
    (scope : Command.Scope) (stx attr : Syntax) (target : Name) (fresh : Bool)
    (agrees : Environment → Bool) :
    InfoTree → Bool
  | .context (.commandCtx ctx) (.node (.ofCommandInfo ci) children) =>
    let scopeWitness := fun (ctx : CommandContextInfo) =>
      ctx.currNamespace == scope.currNamespace && ctx.openDecls == scope.openDecls &&
        ctx.options == scope.opts
    ctx.env.mainModule == site.moduleName && ctx.fileMap.source == input.inputString &&
      scopeWitness ctx && ci.elaborator == ``Command.elabAttr && ci.stx == stx &&
      ci.stx.getRange? == stx.getRange? &&
      children.any (dualWitness input site attr attr[0] target fresh agrees (some ctx)
        (scopeWitness := scopeWitness))
  | .context _ child => standaloneDualWitness input site scope stx attr target fresh agrees child
  | _ => false

-- Native argument elaboration uses the first matching telescope name. Require a unique binding
-- at every written level before replaying the same typed reorder computation.
private partial def unambiguousNamedReorder (input : Parser.InputContext)
    (reordering : TSyntax `translateReorder) (xs : Array Expr) : MetaM Bool := do
  let `(translateReorder| $[$parts],*) := reordering | return false
  let argNames ← xs.mapM (·.fvarId!.getUserName)
  for part in parts do
    let `(Translate.reorderPart| $[$cycle]* $[($inside?)]?) := part | return false
    for raw in cycle do
      let some (name, _) := writtenIdent? input raw | return false
      let #[j] := (Array.range argNames.size).filter (fun i => argNames[i]! == name) | return false
      if let some inside := inside? then
        let type ← inferType xs[j]!
        let okay ← withReducible <| forallTelescopeReducing type fun ys _ =>
          unambiguousNamedReorder input inside ys
        unless okay do return false
  return true

/-- Check a standalone native `attribute [to_dual self]` registration. A successful check covers
only the metadata added for the named existing declarations. In particular, there are no kernel
outputs and no receipt for future uses of the translation or a child under `in`. -/
def isCheckedToDualSelfAttribute (input : Parser.InputContext) (initial : Parser.ModuleParserState)
    (stx : Syntax) (before after : Command.State) (obs : Producer.Observation) :
    CommandElabM Bool := do
  let some (attr, writtenReorder, names) := standaloneSelf? input stx | return false
  let some scope := before.scopes.head? | return false
  let some extent := sourceRange? input stx | return false
  let pmctx : Parser.ParserModuleContext :=
    ⟨before.env, scope.opts, scope.currNamespace, scope.openDecls⟩
  unless !initial.recovering && initial.pos ≤ extent.start && !Elab.async.get scope.opts &&
      after.infoState.enabled && (Producer.commandErrors after).isEmpty &&
      before.scopes.length == after.scopes.length &&
      (before.scopes.zip after.scopes).all (fun (a, b) => sameAttributeScope a b) &&
      nativeAttributeCommand input pmctx stx extent && trustedAttribute input pmctx attr do
    return false
  let .ok priorImpl := getAttributeImpl before.env `to_dual | return false
  let .ok laterImpl := getAttributeImpl after.env `to_dual | return false
  unless stockImplementation priorImpl && stockImplementation laterImpl do return false
  let .ok actual := Producer.observe stx before.env after.env | return false
  unless obs.site == actual.site && obs.outputs.isEmpty && actual.outputs.isEmpty do return false
  try
    let mut predicted := before.env
    let mut checked : Array Name := #[]
    for id in names do
      let some (name, _) := writtenIdent? input id | return false
      let [(src, [])] := ResolveName.resolveGlobalName before.env scope.opts scope.currNamespace
        scope.openDecls name | return false
      let some ci := before.env.checked.get.find? src | return false
      unless !isPrivateName src && !checked.contains src && (translation? before.env src).isNone &&
          !(ci matches .inductInfo _) && !isStructure before.env src && !ci.type.hasMVar &&
          !ci.type.hasSorry && (after.env.checked.get.find? src).any (sameConstant ci) do
        return false
      let computed ← withScope (fun _ => scope) <| withEnv predicted do
        let cfg ← liftCoreM <| Translate.elabTranslationAttr src attr
        unless cfg.self && cfg.existing && !cfg.none && !cfg.trace && cfg.attrs.isEmpty &&
            cfg.doc.isNone && cfg.rename.isEmpty && cfg.dontTranslate.isEmpty &&
            cfg.relevantArg?.isNone && cfg.target.isAnonymous && cfg.ref == attr[0] do
          return none
        let tgt ← liftCoreM <| Translate.targetName ToDual.data cfg src
        unless tgt == src do return none
        liftTermElabM do
          if let some reorder := writtenReorder then
            let unique ← forallTelescope ci.type fun xs _ =>
              unambiguousNamedReorder input reorder xs
            unless unique do
              return none
          let options := fun (opts : Lean.Options) => opts
            |>.setBool `linter.translateReorder false |>.setBool `linter.translateRedundant false
          let (reorder, relevant) ← withOptions options <|
            Translate.checkExistingType ToDual.data src src cfg
          return some (⟨src, reorder, relevant⟩ : Translate.TranslationInfo)
      let some metadata := computed | return false
      unless (translation? after.env src).any (sameMetadata metadata) do return false
      let agrees := fun env => (env.checked.get.find? src).any (sameConstant ci) &&
        (translation? env src).any (sameMetadata metadata)
      let witness := standaloneDualWitness input obs.site scope stx attr src false agrees
      unless after.infoState.trees.any witness do
        return false
      predicted := ToDual.translations.addEntry predicted (src, metadata)
      checked := checked.push src
    return preservesTranslationsExcept predicted after.env (fun _ => false)
  catch ex =>
    if ex.isInterrupt then throw ex
    return false

private def standaloneNone? (input : Parser.InputContext) (stx : Syntax) :
    Option (Syntax × Syntax) := do
  guard <| stx.isOfKind ``Parser.Command.«attribute» && stx.getNumArgs == 5 &&
    writtenToken input stx[0] "attribute" && writtenToken input stx[1] "[" &&
    writtenToken input stx[3] "]"
  let #[entry] := stx[2].getSepArgs | none
  let #[subject] := stx[4].getArgs | none
  guard <| entry.isOfKind ``Parser.Term.attrInstance && entry[0][0].isNone
  let attr := entry[1]
  guard <| attr.isOfKind ``ToDual.to_dual && writtenToken input attr[0] "to_dual" && attr[1].isNone
  let args := attr[2]
  guard <| args.isOfKind ``Translate.attrArgs && writtenToken input args[0][0][0][0] "none" &&
    args[1].isNone && args[2].isNone && args[3].isNone
  return (attr, subject)

-- Keep the direct theorem path, which performs no extra work for these registrations.
private def plainTranslationTheorem (env : Environment) (n : Name) : Bool :=
  !isPrivateName n && !isProtected env n && !isNoncomputable env n && !isMarkedMeta env n &&
    !defeqAttr.hasTag env n && !backwardDefeqAttr.hasTag env n &&
    (eqnsAttribute.find? env n).isNone

private def sameTheorem (a : TheoremVal) : ConstantInfo → Bool
  | .thmInfo b =>
    a.name == b.name && a.all == b.all && a.levelParams == b.levelParams &&
    a.type.equal b.type && a.value.equal b.value
  | _ => false

/-- Verify the sole helper of a standalone native `attribute [to_dual none]` on an earlier theorem.
The receipt covers the generated theorem and translation entries at this command. The earlier
theorem's authored type and proof are checked at their own source command. -/
def verifyToDualNoneAttribute? (input : Parser.InputContext) (initial : Parser.ModuleParserState)
    (stx : Syntax) (before after : Command.State) (obs : Producer.Observation) :
    CommandElabM (Option (Array Producer.OutputKey)) := do
  let some (attr, subject) := standaloneNone? input stx | return none
  let some scope := before.scopes.head? | return none
  let some extent := sourceRange? input stx | return none
  let some attrExtent := sourceRange? input attr | return none
  let some selection := sourceRange? input attr[0] | return none
  let some (writtenName, subjectExtent) := writtenIdent? input subject | return none
  let pmctx : Parser.ParserModuleContext :=
    ⟨before.env, scope.opts, scope.currNamespace, scope.openDecls⟩
  unless !initial.recovering && initial.pos ≤ extent.start && !Elab.async.get scope.opts &&
      !debug.skipKernelTC.get scope.opts && after.infoState.enabled &&
      (Producer.commandErrors after).isEmpty &&
      extent.start ≤ attrExtent.start && attrExtent.stop ≤ subjectExtent.start &&
      subjectExtent.stop ≤ extent.stop && before.scopes.length == after.scopes.length &&
      (before.scopes.zip after.scopes).all (fun (a, b) =>
        sameAttributeScope a b && a.includedVars == b.includedVars &&
          a.omittedVars == b.omittedVars) &&
      nativeAttributeCommand input pmctx stx extent && trustedAttribute input pmctx attr do
    return none
  -- The leading replay above checks the complete syntax, including source information.
  -- Recheck its boundaries from the original cursor. Only the native trailing `in` rule
  -- is installed, and it must not turn this command into a scoped modification.
  let tokens := Parser.getTokenTable before.env
  let skip := fun pos => Parser.whitespace.run input pmctx tokens
    { cache := Parser.initCacheForInput input.inputString, pos }
  let start := skip initial.pos
  let tail := skip extent.stop
  unless !start.hasError && start.pos == extent.start && !tail.hasError do return none
  let next := (Parser.rawIdentFn (includeWhitespace := false)).run input pmctx tokens tail
  unless next.hasError do
    let #[.ident _ raw ..] := next.stxStack.extract 0 2 | return none
    if raw.toString == "in" then return none
  let .ok priorImpl := getAttributeImpl before.env `to_dual | return none
  let .ok laterImpl := getAttributeImpl after.env `to_dual | return none
  unless stockImplementation priorImpl && stockImplementation laterImpl do return none
  let .ok actual := Producer.observe stx before.env after.env | return none
  let #[target] := actual.outputs | return none
  unless obs.site == actual.site && obs.outputs == actual.outputs do return none
  let [(src, [])] := ResolveName.resolveGlobalName before.env scope.opts scope.currNamespace
    scope.openDecls writtenName | return none
  let some source@(.thmInfo sourceVal) := before.env.checked.get.find? src | return none
  let some (.thmInfo targetVal) := accounted (before.env.setExporting false) after.env obs
    target | return none
  let publicSource := (before.env.setExporting true).find? src
  let publicTarget := (after.env.setExporting true).find? target
  let exposesProof := publicSource.any (·.hasValue)
  unless !before.env.isImportedConst src && plainTranslationTheorem before.env src &&
      plainTranslationTheorem after.env src && plainTranslationTheorem after.env target &&
      publicSource.isSome && publicTarget.isSome &&
      exposesProof == publicTarget.any (·.hasValue) &&
      !sourceVal.type.hasMVar && !sourceVal.type.hasSorry &&
      !sourceVal.value.hasMVar && !sourceVal.value.hasSorry &&
      (after.env.checked.get.find? src).any (sameTheorem sourceVal) &&
      (translation? before.env src).isNone && (translation? before.env target).isNone &&
      (← freshRanges input before.env after.env target attrExtent selection) do return none
  try
    let publicEnv := before.env.setExporting true
    let result ← withScope (fun _ => scope) <| withEnv publicEnv do
      let cfg ← liftCoreM <| Translate.elabTranslationAttr src attr
      unless cfg.none && !cfg.self && !cfg.existing && !cfg.trace && cfg.attrs.isEmpty &&
          cfg.doc.isNone && cfg.reorder?.isNone && cfg.relevantArg?.isNone &&
          cfg.dontTranslate.isEmpty && cfg.rename.isEmpty && cfg.target.isAnonymous &&
          cfg.ref == attr[0] do return none
      -- The global attribute enters the source declaration's name scope before choosing a name.
      let generator : DeclNameGenerator := { namePrefix := src }
      let (predictedTarget, _) := generator.mkUniqueName publicEnv `_to_dual
      unless predictedTarget == target do return none
      let prepared ← liftTermElabM <| withoutExporting <| Translate.declUnfoldSimpAuxLemmas source
      let dependencies ← liftCoreM <| Translate.findAuxDecls prepared src
      unless sameTheorem sourceVal prepared && dependencies.isEmpty do return none
      let relevant ← liftTermElabM <| withExporting (isExporting := exposesProof) do
        let (expected, relevant?) ← Translate.updateDecl ToDual.data target prepared {} [] none {}
        let .thmInfo expectedVal := expected | return none
        unless sameTheorem targetVal expected do return none
        addDecl (.thmDecl expectedVal)
        return some relevant?
      let some relevant? := relevant | return none
      let relevant ← liftCoreM <| Translate.getRelevantArg ToDual.data cfg relevant? src
      return some relevant
    let some relevant := result | return none
    let forward : Translate.TranslationInfo := ⟨target, {}, relevant⟩
    let reverse : Translate.TranslationInfo := ⟨src, {}, relevant⟩
    let agrees := fun env =>
      (env.checked.get.find? src).any (sameTheorem sourceVal) &&
      (env.checked.get.find? target).any (sameTheorem targetVal) &&
      (translation? env src).any (sameMetadata forward) &&
      (translation? env target).any (sameMetadata reverse) &&
      preservesOtherTranslations before.env env src target
    unless agrees after.env && after.infoState.trees.any
          (standaloneDualWitness input obs.site scope stx attr target true agrees) do return none
    return some #[⟨obs.site, target⟩]
  catch ex =>
    if ex.isInterrupt then throw ex
    return none

-- Reconstruct only the data of a theorem alias and its translation. This does not run a
-- translation attribute, elaborate a term, or accept auxiliary declarations from it.
private def checkDual (input : Parser.InputContext) (after : Command.State)
    (obs : Producer.Observation) (written : Aliases.Dual) (source : Name) (aliased : Name) :
    Term.TermElabM (Option (Array Producer.OutputKey)) := do
  let before ← withoutExporting getEnv
  let some sourceInfo@(.thmInfo _) := after.env.checked.get.find? source | return none
  unless (translation? before source).isNone &&
      (eqnsAttribute.find? after.env source).isNone do return none
  liftM <| withOptions (debug.skipKernelTC.set · false) <|
    addDecl sourceInfo.toDeclaration!
  let cfg ← liftM <| Translate.elabTranslationAttr source written.attr
  unless !cfg.trace && !cfg.none && cfg.attrs.isEmpty && cfg.doc.isNone &&
      cfg.dontTranslate.isEmpty && cfg.rename.isEmpty && cfg.relevantArg?.isNone &&
      cfg.self == written.target.isNone && cfg.existing == cfg.self &&
      cfg.target == (written.target.map Syntax.getId).getD .anonymous do return none
  let tgt ← liftM <| Translate.targetName ToDual.data { cfg with allowAutoName := true } source
  let some recorded := translation? after.env source | return none
  let some recordedTarget := after.env.checked.get.find? tgt | return none
  let agrees := fun (env : Environment) =>
    (env.checked.get.find? source).any (sameConstant sourceInfo) &&
    (env.checked.get.find? tgt).any (sameConstant recordedTarget) &&
    (translation? env source).any (sameMetadata recorded)
  let witness := dualWitness input obs.site written.attr cfg.ref tgt (!cfg.self) agrees
  unless preservesOtherTranslations before after.env source tgt &&
      after.infoState.trees.any witness do return none
  if cfg.self then
    unless tgt == source && cfg.ref == written.attr[0] do return none
    let (reorder, relevant) ← liftM <|
      withOptions (fun opts => opts.setBool `linter.translateReorder false) <|
        Translate.checkExistingType ToDual.data source source cfg
    unless (translation? after.env source).any (sameMetadata · ⟨source, reorder, relevant⟩) do
      return none
    return some #[]
  let some targetRef := written.target | return none
  unless cfg.ref == targetRef && !before.contains tgt && (translation? before tgt).isNone &&
      obs.outputs.contains tgt && !after.env.isImportedConst tgt &&
      (eqnsAttribute.find? after.env tgt).isNone do return none
  let some (.thmInfo actual) := after.env.checked.get.find? tgt | return none
  let some dualAlias := Translate.findTranslationName? before ToDual.data aliased | return none
  let metadata ← withEnv after.env (Batteries.Tactic.Alias.getAliasInfo? tgt : Term.TermElabM _)
  let some (.plain aliasTarget) := metadata | return none
  unless before.contains dualAlias && aliasTarget == dualAlias do return none
  let auxiliary ← liftM <| Translate.findAuxDecls sourceInfo source
  unless auxiliary.isEmpty do return none
  let reorder : Translate.Reorder := { reorder := cfg.reorder?.getD {} }
  let (expected, relevant?) ← liftM <| withoutExporting <|
    Translate.updateDecl ToDual.data tgt sourceInfo reorder.reorder [] none {}
  let some (.thmInfo expected) := some expected | return none
  let relevant ← liftM <| Translate.getRelevantArg ToDual.data cfg relevant? source
  unless expected.levelParams == actual.levelParams && expected.type.equal actual.type &&
      expected.value.equal actual.value && !actual.type.hasSorry && !actual.value.hasSorry &&
      (translation? after.env source).any (sameMetadata · ⟨tgt, reorder, relevant⟩) &&
      (translation? after.env tgt).any (sameMetadata · ⟨source, reorder.reverse, relevant⟩) do
    return none
  return some #[⟨obs.site, tgt⟩]

/-- Account for every kernel output of a theorem alias bearing one bounded `to_dual` attribute. -/
def verifyDualAlias? (input : Parser.InputContext) (initial : Parser.ModuleParserState)
    (stx : Syntax) (before after : Command.State) (obs : Producer.Observation) :
    CommandElabM (Option (Array Producer.OutputKey)) :=
  Aliases.verifyDualAliasWith? checkDual input initial stx before after obs

end Mathlib.Elab.PriorityIndependent.Translations
