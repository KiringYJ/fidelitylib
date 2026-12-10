/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Mathlib.Lean.Elab.PriorityIndependent.Producers
public meta import Lean.DeprecatedModule
public meta import Lean.Elab.BuiltinCommand

/-!
# Import-forwarding module headers and deprecation directives

The signature reader recognizes a module header consisting of ordinary public imports. A
signature can identify candidates for a replay. The evidence for a deprecation directive comes
from the actual frontend transition. It requires the native parser, the unique stock handler,
its command info, no new kernel declarations, and the written update of the current module's
deprecation entry.
-/

public meta section

namespace Mathlib.Elab.PriorityIndependent.DeprecatedModules

open Lean Elab Command

/-- The imports in a plain forwarding header. This classifies the parsed header only. -/
def forwardingImports? (header : HeaderSyntax) : Option (Array Name) := do
  guard <| header.isModule && header.raw[1].isNone
  guard <| header.raw[0][0].getHeadInfo matches .original ..
  let imports := header.imports (includeInit := false)
  guard <| !imports.isEmpty && imports.all (fun i => i.isExported && !i.isMeta && !i.importAll)
  return imports.map (·.module)

/-- Confirm that the processed forwarding header preserved exactly the written imports. -/
def verifyForwardingImports? (header : HeaderSyntax) (env : Environment) : Option (Array Name) := do
  let imports ← forwardingImports? header
  guard <| env.header.isModule && !env.mainModule.isAnonymous &&
    env.header.imports == header.imports
  return imports

/-- Read the stock directive with a written date or version and an optional literal message. -/
def directiveEntry? (stx : Syntax) : Option DeprecatedModuleEntry := do
  let `(Parser.Command.deprecated_module| deprecated_module $[$message?]? (since := $since)) :=
    stx | none
  guard <| stx.isOfKind ``Parser.Command.deprecated_module && stx[0].isToken "deprecated_module" &&
    (stx[0].getHeadInfo matches .original ..) && (since.raw.getHeadInfo matches .original ..) &&
    message?.all (fun msg => msg.raw.getHeadInfo matches .original ..) && !since.getString.isEmpty
  return { message? := message?.map TSyntax.getString, since? := some since.getString }

private def sameEntry (expected actual : DeprecatedModuleEntry) : Bool :=
  expected.message? == actual.message? && expected.since? == actual.since?

private def sameScope (before after : Scope) : Bool :=
  before.header == after.header && before.opts == after.opts &&
    before.currNamespace == after.currNamespace && before.openDecls == after.openDecls &&
    before.levelNames == after.levelNames && before.varDecls == after.varDecls &&
    before.varUIds == after.varUIds && before.includedVars == after.includedVars &&
    before.omittedVars == after.omittedVars && before.isNoncomputable == after.isNoncomputable &&
    before.isPublic == after.isPublic && before.isMeta == after.isMeta &&
    before.attrs == after.attrs

private def trustedDispatch (input : Parser.InputContext) (pmctx : Parser.ParserModuleContext)
    (initial : Parser.ModuleParserState) (stx : Syntax) (range : Syntax.Range) : Bool := Id.run do
  let env := pmctx.env
  let kind := ``Parser.Command.deprecated_module
  let [entry] := commandElabAttribute.getEntries env kind | return false
  unless entry.isBuiltin && entry.declName == ``elabDeprecatedModule &&
      (macroAttribute.getEntries env kind).isEmpty &&
      !initial.recovering && initial.pos ≤ range.start do return false
  let some cat := Parser.getParserCategory? env `command | return false
  unless cat.tables.leadingParsers.isEmpty && cat.tables.trailingParsers.isEmpty &&
      cat.kinds.contains kind && cat.kinds.contains ``Parser.Command.«in» do return false
  for (key, rules) in cat.tables.trailingTable do
    unless key == `in && rules.length == 1 do return false
  let [(active, _)] := cat.tables.leadingTable.getD `deprecated_module [] | return false
  let tokens := Parser.getTokenTable env
  let cache := Parser.initCacheForInput input.inputString
  let replay := fun (p : Parser.ParserFn) =>
    let leading := Parser.andthenFn Parser.whitespace (Parser.withPosition { fn := p }).fn
    let result := leading.run input pmctx tokens {
      cache := cache, pos := initial.pos, lhsPrec := Parser.maxPrec }
    if result.hasError || !result.recoveredErrors.isEmpty then none else do
      let #[parsed] := result.stxStack.extract 0 2 | none
      guard (parsed == stx && parsed.getRange? == some range)
      return result
  -- This is the nonrecovering leading pass of the frontend parser. Its only possible trailing
  -- dispatch key is `in`. Lean selects that keyword only when it spans the entire identifier.
  -- Scan the raw identifier to distinguish `in` from `inside`, `in.foo`, and `«in»`.
  let some stock := replay (Parser.evalParserConst kind) | return false
  let some parsed := replay active.fn | return false
  unless parsed.pos == stock.pos do return false
  let next := Parser.whitespace.run input pmctx tokens { cache := parsed.cache, pos := parsed.pos }
  unless !next.hasError && next.recoveredErrors.isEmpty do return false
  let lexed := (Parser.rawIdentFn (includeWhitespace := false)).run input pmctx tokens next
  if lexed.hasError then return true
  let #[.ident _ spelling _ _] := lexed.stxStack.extract 0 2 | return false
  return spelling.toString != "in"

private partial def handlerWitnessCount (input : Parser.InputContext) (moduleName : Name)
    (stx : Syntax) (entry : DeprecatedModuleEntry) (ctx? : Option CommandContextInfo := none) :
    InfoTree → Nat
  | .context (.commandCtx ctx) tree =>
    handlerWitnessCount input moduleName stx entry (some ctx) tree
  | .context _ tree => handlerWitnessCount input moduleName stx entry ctx? tree
  | .node (.ofCommandInfo info) children =>
    if let some ctx := ctx? then
      if info.stx == stx && info.stx.getRange? == stx.getRange? &&
          info.elaborator == ``elabDeprecatedModule && ctx.env.mainModule == moduleName &&
          ctx.env.header.isModule && ctx.fileMap.source == input.inputString &&
          (deprecatedModuleExt.getState ctx.env).any (sameEntry entry) && children.isEmpty then
        1
      else 0
    else 0
  | _ => 0

/-- Witness the native command's written update to the current module's deprecation metadata. -/
def verifyDirective? (input : Parser.InputContext) (initial : Parser.ModuleParserState)
    (stx : Syntax) (before after : Command.State) (obs : Producer.Observation) :
    Option DeprecatedModuleEntry := do
  let entry ← directiveEntry? stx
  let range ← stx.getRange? (canonicalOnly := true)
  guard <| range.start < range.stop && range.stop.byteIdx ≤ input.inputString.utf8ByteSize
  let scope ← before.scopes.head?
  let prev := before.env
  let next := after.env
  let name := prev.mainModule
  guard <| prev.header.isModule && next.header.isModule && !name.isAnonymous &&
    name == next.mainModule && prev.header.imports == next.header.imports &&
    prev.header.moduleNames == next.header.moduleNames && !Elab.async.get scope.opts
  guard <| before.scopes.length == after.scopes.length &&
    (before.scopes.zip after.scopes).all (fun (prior, current) => sameScope prior current)
  guard <| (deprecatedModuleExt.getState prev).isNone &&
    (deprecatedModuleExt.getState next).any (sameEntry entry)
  let .ok actual := Producer.observe stx prev next | none
  guard <| actual.site == obs.site && actual.outputs.isEmpty && obs.outputs.isEmpty &&
    (Producer.commandErrors after).isEmpty && after.infoState.enabled
  let pmctx : Parser.ParserModuleContext := ⟨prev, scope.opts, scope.currNamespace, scope.openDecls⟩
  guard <| trustedDispatch input pmctx initial stx range
  let witnesses := after.infoState.trees.foldl (fun n tree =>
    n + handlerWitnessCount input name stx entry none tree) 0
  guard <| witnesses == 1
  return entry

end Mathlib.Elab.PriorityIndependent.DeprecatedModules
