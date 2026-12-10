/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Mathlib.Lean.Elab.PriorityIndependent.Producers
public meta import Lean.Elab.BuiltinCommand

/-!
# Source evidence for literal option updates

This reader checks the native Bool setters used in the first-wave sources. A standalone setter
has only the verified option update. A scoped setter retains its authored child and the child
must still be audited under the changed options. Arbitrary options, including audit and runtime
controls, are outside this route.
-/

public meta section

namespace Mathlib.Elab.PriorityIndependent.Options

open Lean Elab Command

/-- The literal update and any command to which the updated options apply locally. -/
structure CheckedOption where
  /-- The written option name. -/
  name : Name
  /-- The written value, including explicit `false` when it equals the default. -/
  value : Bool
  /-- The original child of a scoped setter, which still needs a command verdict. -/
  child? : Option Syntax

private def optionDeclaration? : Name → Option (Name × Bool)
  | `mathlib.tactic.category.grind => some (`mathlib.tactic.category.grind, false)
  | `linter.docPrime => some (`Mathlib.Linter.linter.docPrime, false)
  | `linter.unusedVariables => some (`Lean.Linter.linter.unusedVariables, true)
  | `quotPrecheck => some (`Lean.Elab.Term.Quotation.quotPrecheck, true)
  | `backward.isDefEq.respectTransparency =>
    some (`Lean.Meta.backward.isDefEq.respectTransparency, true)
  | `backward.privateInPublic => some (`Lean.ResolveName.backward.privateInPublic, false)
  | _ => none

private structure Written where
  setter : Syntax
  id : Syntax
  checked : CheckedOption

private def sourceRange? (input : Parser.InputContext) (stx : Syntax) : Option Syntax.Range := do
  let .original .. := stx.getHeadInfo | none
  let span ← stx.getRange? (canonicalOnly := true)
  guard <| span.start < span.stop && span.stop.byteIdx ≤ input.inputString.utf8ByteSize
  return span

private def writtenToken (input : Parser.InputContext) (stx : Syntax) (text : String) : Bool :=
  stx.isToken text && (sourceRange? input stx).any fun span =>
    String.Pos.Raw.extract input.inputString span.start span.stop == text

private def parts? (input : Parser.InputContext) (stx : Syntax) : Option Written := do
  let (setter, child?) ← if stx.isOfKind ``Parser.Command.«in» then do
    guard <| stx.getNumArgs == 3 && writtenToken input stx[1] "in" &&
      (sourceRange? input stx[2]).isSome
    pure (stx[0], some stx[2])
  else pure (stx, none)
  guard <| setter.isOfKind ``Parser.Command.«set_option» && setter.getNumArgs == 4 &&
    writtenToken input setter[0] "set_option" && setter[2].isNone
  let id := setter[1]
  let .ident (.original ..) raw name [] := id | none
  let span ← sourceRange? input id
  guard <| !name.hasMacroScopes &&
    String.Pos.Raw.extract input.inputString span.start span.stop == raw.toString
  let value ← if writtenToken input setter[3] "true" then pure true
    else if writtenToken input setter[3] "false" then pure false else none
  return ⟨setter, id, ⟨name, value, child?⟩⟩

private def trustedDispatch (input : Parser.InputContext) (pmctx : Parser.ParserModuleContext)
    (initial : Parser.ModuleParserState) (stx : Syntax) (written : Written) : Bool := Id.run do
  let some range := sourceRange? input stx | return false
  let env := pmctx.env
  let kind := ``Parser.Command.«set_option»
  let [entry] := commandElabAttribute.getEntries env kind | return false
  unless entry.isBuiltin && entry.declName == ``Command.elabSetOption &&
      (macroAttribute.getEntries env kind).isEmpty &&
      !initial.recovering && initial.pos ≤ range.start do return false
  if written.checked.child?.isSome then
    let [expander] := macroAttribute.getEntries env ``Parser.Command.«in» | return false
    unless expander.isBuiltin && expander.declName == ``Command.expandInCmd &&
        (commandElabAttribute.getEntries env ``Parser.Command.«in»).isEmpty do return false
  let some cat := Parser.getParserCategory? env `command | return false
  unless cat.tables.leadingParsers.isEmpty && cat.tables.trailingParsers.isEmpty &&
      cat.kinds.contains kind && cat.kinds.contains ``Parser.Command.«in» do return false
  for (key, rules) in cat.tables.trailingTable do
    unless key == `in && rules.length == 1 do return false
  let [(active, _)] := cat.tables.leadingTable.getD `set_option [] | return false
  let tokens := Parser.getTokenTable env
  let cache := Parser.initCacheForInput input.inputString
  let replay := fun (p : Parser.ParserFn) =>
    let leading := Parser.andthenFn Parser.whitespace (Parser.withPosition { fn := p }).fn
    let result := leading.run input pmctx tokens {
      cache := cache, pos := initial.pos, lhsPrec := Parser.maxPrec }
    if result.hasError || !result.recoveredErrors.isEmpty then none else do
      let #[parsed] := result.stxStack.extract 0 2 | none
      guard (parsed == written.setter && parsed.getRange? == written.setter.getRange?)
      return result
  let some stock := replay (Parser.evalParserConst kind) | return false
  let some parsed := replay active.fn | return false
  unless parsed.pos == stock.pos do return false
  -- `in` is the only possible trailing dispatch key. Lean's native lexer chooses that
  -- keyword only if it spans the whole identifier. Longer or escaped names do not match.
  let next := Parser.whitespace.run input pmctx tokens { cache := parsed.cache, pos := parsed.pos }
  unless !next.hasError && next.recoveredErrors.isEmpty do return false
  let lexed := (Parser.rawIdentFn (includeWhitespace := false)).run input pmctx tokens next
  if lexed.hasError then return written.checked.child?.isNone
  let #[ident@(.ident _ spelling _ _)] := lexed.stxStack.extract 0 2 | return false
  if written.checked.child?.isSome then
    return spelling.toString == "in" && ident.getRange? == stx[1].getRange?
  else
    return spelling.toString != "in"

private def sameScopeFields (a b : Scope) : Bool :=
  a.header == b.header && a.currNamespace == b.currNamespace && a.openDecls == b.openDecls &&
    a.levelNames == b.levelNames && a.varDecls == b.varDecls && a.varUIds == b.varUIds &&
    a.includedVars == b.includedVars && a.omittedVars == b.omittedVars &&
    a.isNoncomputable == b.isNoncomputable && a.isPublic == b.isPublic &&
    a.isMeta == b.isMeta && a.attrs == b.attrs

private def sameScopes (before after : List Scope) : Bool :=
  before.length == after.length && (before.zip after).all fun (a, b) =>
    sameScopeFields a b && a.opts == b.opts

private def sameSyntax (a b : Syntax) : Bool := a == b && a.getRange? == b.getRange?

private structure Witness where
  input : Parser.InputContext
  moduleName : Name
  written : Written
  declName : Name
  expected : Lean.Options
  outer : Lean.Options

private def sourceContext (w : Witness) (ctx : CommandContextInfo) (opts : Lean.Options) : Bool :=
  ctx.env.mainModule == w.moduleName && ctx.fileMap.source == w.input.inputString &&
    ctx.options == opts

private partial def optionLeaves (w : Witness) : InfoTree → Nat
  | .context _ tree => optionLeaves w tree
  | .node (.ofOptionInfo info) children =>
    if children.isEmpty && sameSyntax info.stx w.written.id &&
        info.optionName == w.written.checked.name && info.declName == w.declName then 1 else 0
  | _ => 0

private partial def setOptionWitness (w : Witness) (ctx? : Option CommandContextInfo := none) :
    InfoTree → Bool
  | .context (.commandCtx ctx) t => setOptionWitness w (some ctx) t
  | .context _ t => setOptionWitness w ctx? t
  | .node (.ofCommandInfo info) children =>
    (ctx?.any fun ctx => sourceContext w ctx w.expected) &&
      info.elaborator == ``Command.elabSetOption && sameSyntax info.stx w.written.setter &&
      children.foldl (fun n tree => n + optionLeaves w tree) 0 == 1
  | _ => false

private partial def childWitness (w : Witness) (child : Syntax)
    (ctx? : Option CommandContextInfo := none) : InfoTree → Bool
  | .context (.commandCtx ctx) t => childWitness w child (some ctx) t
  | .context _ t => childWitness w child ctx? t
  | .node (.ofCommandInfo info) _ =>
    sameSyntax info.stx child && (ctx?.any fun ctx => sourceContext w ctx w.expected)
  | _ => false

private partial def scopedWitness (w : Witness) (stx child : Syntax)
    (ctx? : Option CommandContextInfo := none) : InfoTree → Bool
  | .context (.commandCtx ctx) t => scopedWitness w stx child (some ctx) t
  | .context _ t => scopedWitness w stx child ctx? t
  | .node (.ofCommandInfo info) children =>
    info.elaborator == ``Command.expandInCmd && sameSyntax info.stx stx &&
      (ctx?.any fun ctx => sourceContext w ctx w.outer) &&
      children.any fun tree => match tree with
      | .node (.ofMacroExpansionInfo m) inner =>
        sameSyntax m.stx stx && inner.any (setOptionWitness w ctx?) &&
          inner.any (childWitness w child ctx?)
      | _ => false
  | _ => false

/-- Verify the native option write and the resulting scope transition. The returned child, when
present, remains a separate audit obligation. -/
def verifyOption? (input : Parser.InputContext) (initial : Parser.ModuleParserState) (stx : Syntax)
    (before after : Command.State) (obs : Producer.Observation) :
    CommandElabM (Option CheckedOption) := do
  let some written := parts? input stx | return none
  let checked := written.checked
  let some (declName, defaultValue) := optionDeclaration? checked.name | return none
  let scope :: rest := before.scopes | return none
  let current :: tail := after.scopes | return none
  let env := before.env
  unless !Elab.async.get scope.opts && after.infoState.enabled &&
      (Producer.commandErrors after).isEmpty && before.maxRecDepth == after.maxRecDepth &&
      env.mainModule == after.env.mainModule && env.header.imports == after.env.header.imports &&
      env.header.moduleNames == after.env.header.moduleNames do return none
  let pmctx : Parser.ParserModuleContext := ⟨env, scope.opts, scope.currNamespace, scope.openDecls⟩
  unless trustedDispatch input pmctx initial stx written do return none
  let .ok actual := Producer.observe stx env after.env | return none
  unless actual.site == obs.site && actual.outputs == obs.outputs do return none
  let decl ← try getOptionDecl checked.name catch _ => return none
  unless decl.name == checked.name && decl.declName == declName && decl.deprecation?.isNone do
    return none
  let .ofBool default := decl.defValue | return none
  unless default == defaultValue do return none
  let boolOption := mkApp (mkConst ``Lean.Option) (mkConst ``Bool)
  if let some actualType := (env.find? declName).map (·.type) then
    unless actualType == boolOption do return none
  else
    -- The imported meta option may have a registration in the native option table without a
    -- visible `Option Bool` constant. Its pinned registration and native OptionInfo still agree.
    unless checked.name == `backward.isDefEq.respectTransparency do return none
  let opts := scope.opts.setBool checked.name checked.value
  let witness := ⟨input, env.mainModule, written, declName, opts, scope.opts⟩
  if let some child := checked.child? then
    unless sameScopes before.scopes after.scopes &&
        after.infoState.trees.any (scopedWitness witness stx child) do return none
  else
    unless obs.outputs.isEmpty && sameScopeFields scope current && current.opts == opts &&
        sameScopes rest tail && after.infoState.trees.any (setOptionWitness witness) do return none
  return some checked

end Mathlib.Elab.PriorityIndependent.Options
