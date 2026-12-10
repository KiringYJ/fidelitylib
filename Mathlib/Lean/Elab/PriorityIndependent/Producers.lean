/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Lean.Elab.Frontend
public meta import Lean.Data.Json.FromToJson.Basic
public meta import Mathlib.Data.Nat.Monus.Defs
public meta import Mathlib.Tactic.TypeStar
meta import Lean.Elab.BuiltinCommand
meta import Lean.Elab.AssertExists
meta import Lean.DeclarationRange
meta import Lean.Util.Sorry
import Mathlib.Init

/-!
# Observing declarations produced by a source command

The kernel environments immediately before and after elaboration identify new local constants,
including definitions inserted by attributes and commands that call `addDecl` directly. Each
output belongs to the span and syntax kind of its enclosing source command. This inventory
provides provenance for subsequent checks of the choices made by a producer.
-/

public meta section

namespace Mathlib.Elab.PriorityIndependent.Producer

open Lean Elab

/-- Recognize section delimiters and text-only module documentation with a single stock parser
and elaborator. Opening a namespace requires a separate check of its scoped callbacks. -/
def isBuiltinScopeCommand (env : Environment) (stx : Syntax) : Bool := Id.run do
  let .original .. := stx.getHeadInfo | return false
  let (token, native) ← match stx with
    | `(command| section $[$_:ident]?) => pure ("section", ``Command.elabSection)
    | `(command| end) | `(command| end $_:ident) => pure ("end", ``Command.elabEnd)
    | _ =>
      if stx.isOfKind ``Parser.Command.moduleDoc && stx.getNumArgs == 2 &&
          stx[0].isToken "/-!" && stx[1].isAtom then
        pure ("/-!", ``Command.elabModuleDoc)
      else
        return false
  let some cat := Parser.getParserCategory? env `command | return false
  unless cat.tables.leadingParsers.isEmpty && cat.tables.trailingParsers.isEmpty &&
      (cat.tables.leadingTable.getD (.mkSimple token) []).length == 1 do return false
  for (key, parsers) in cat.tables.trailingTable do
    unless key == `in && parsers.length == 1 do return false
  unless (macroAttribute.getEntries env stx.getKind).isEmpty do return false
  let [entry] := Command.commandElabAttribute.getEntries env stx.getKind | return false
  return entry.isBuiltin && entry.declName == native

-- A modified section shares its first token with many declaration parsers.
private def uniqueNativeSection (first : Name) (input : Parser.InputContext)
    (pmctx : Parser.ParserModuleContext)
    (initial : Parser.ModuleParserState) (stx : Syntax) : Bool := Id.run do
  let .original .. := stx.getHeadInfo | return false
  let some pos := stx.getPos? | return false
  let env := pmctx.env
  let some cat := Parser.getParserCategory? env `command | return false
  unless !initial.recovering && initial.pos ≤ pos && cat.tables.trailingParsers.isEmpty &&
      (macroAttribute.getEntries env stx.getKind).isEmpty do return false
  -- Native `in` would produce a different outer syntax kind. Any other trailing rule is unknown.
  unless cat.kinds.contains ``Parser.Command.«in» do return false
  for (key, parsers) in cat.tables.trailingTable do
    unless key == `in && parsers.length == 1 do return false
  let [handler] := Command.commandElabAttribute.getEntries env stx.getKind | return false
  unless handler.isBuiltin && handler.declName == ``Command.elabSection do return false
  let replay : Parser.Parser := { fn := fun c s => Id.run do
    let mut found := false
    for (parser, _) in cat.tables.leadingParsers ++ cat.tables.leadingTable.getD first [] do
      -- As in Lean's longest-match step, a leading parser starts at maximum left precedence
      -- and must push exactly one node. The command's initial syntax stack is empty.
      let attempt := parser.fn c { s with lhsPrec := Parser.maxPrec }
      unless attempt.recoveredErrors.isEmpty do return s.mkError "recovered command parser"
      if attempt.hasError then continue
      let #[parsed] := attempt.stxStack.extract 0 2 |
        return s.mkError "invalid command parser stack"
      unless !found && parsed == stx &&
          parsed.getRange? == stx.getRange? do return s.mkError "competing command parser"
      found := true
    return if found then s else s.mkError "missing section parser" }
  let result := (Parser.withPosition replay).fn.run input pmctx (Parser.getTokenTable env)
    { cache := Parser.initCacheForInput input.inputString, pos }
  return !result.hasError

/-- Recognize a standalone `public section` by replaying all active leading parsers. -/
def isBuiltinPublicSection (input : Parser.InputContext) (pmctx : Parser.ParserModuleContext)
    (initial : Parser.ModuleParserState) (stx : Syntax) : Bool := Id.run do
  let `(command| public section) := stx | return false
  return uniqueNativeSection `public input pmctx initial stx

/-- The original command span, in UTF-8 bytes of the frontend input. -/
structure Site where
  /-- Module whose source contains the command. -/
  moduleName : Name
  /-- Inclusive byte offset of the command in the frontend input. -/
  startByte : Nat
  /-- Exclusive byte offset of the command in the frontend input. -/
  endByte : Nat
  /-- Syntax kind of the parsed source command. -/
  commandKind : Name
  deriving BEq, FromJson, ToJson

/-- The owner and name of a declaration generated by a source command. -/
structure OutputKey where
  /-- Source command that produced the declaration. -/
  site : Site
  /-- Kernel name of the produced declaration. -/
  declName : Name
  deriving BEq, FromJson, ToJson

/-- All newly added kernel declarations, sorted by name for reproducible reports. -/
structure Observation where
  /-- Source command at which the kernel environments were compared. -/
  site : Site
  /-- Names added to the local kernel declaration table, sorted by name. -/
  outputs : Array Name
  deriving FromJson, ToJson

/-- Compare the two local kernel declaration tables at an authored command. -/
def observe (stx : Syntax) (before after : Environment) : Except String Observation := do
  unless before.mainModule == after.mainModule do
    throw "producer observation crosses a module boundary"
  let .original .. := stx.getHeadInfo | throw "producer observation needs original source syntax"
  let some range := stx.getRange? | throw "missing source range for producer observation"
  let previous := before.checked.get.constants.map₂
  let outputs := after.checked.get.constants.map₂.foldl (init := #[]) fun names name _ =>
    if previous.contains name then names else names.push name
  return {
    site := ⟨after.mainModule, range.start.byteIdx, range.stop.byteIdx, stx.getKind⟩
    outputs := outputs.qsort Name.quickLt (hi := outputs.size ∸ 1) }

/-- All errors, including already-reported errors and diagnostics produced by async elaborators. -/
def commandErrors (state : Command.State) : Array Message :=
  let tree := Language.SnapshotTree.mk { diagnostics := .empty } state.snapshotTasks
  let log := tree.getAll.foldl (fun log snap => log ++ snap.diagnostics.msgLog) state.messages
  (log.reported.toArray ++ log.unreported.toArray).filter (·.severity == .error)

private def trustedDeclarationHandlers (env : Environment) : Bool :=
  let handlers := (Command.commandElabAttribute.getEntries env ``Parser.Command.declaration).map
    (·.declName)
  let native := [`Lean.Elab.Command.elabDeclaration]
  (handlers == native || handlers == `Mathlib.OperatorPolicy.elabDeclaration :: native) &&
    (macroAttribute.getEntries env ``Parser.Command.declaration).map (·.declName) ==
      [`Lean.Elab.Tactic.Do.expandDefContract, `Lean.Elab.Command.expandNamespacedDeclaration]

private def primaryDeclarationId (stx : Syntax) : Syntax :=
  let decl := stx[1]
  if decl.isOfKind ``Parser.Command.instance then decl[3][0][0] else decl[1][0]

-- Only descend through the native namespace expansion, never through another producer's command.
private partial def commandWitness (input : Parser.InputContext) (site : Site) (original : Syntax)
    (name : Name) (selection : Syntax.Range) (output : ConstantInfo) (insideExpansion := false)
    (context? : Option CommandContextInfo := none) : InfoTree → Bool
  | .context (.commandCtx ctx) tree =>
    commandWitness input site original name selection output insideExpansion (some ctx) tree
  | .context _ tree =>
    commandWitness input site original name selection output insideExpansion context? tree
  | .node (.ofMacroExpansionInfo _) children =>
    insideExpansion &&
      children.any (commandWitness input site original name selection output true context?)
  | .node (.ofCommandInfo info) children => Id.run do
    let some ctx := context? | return false
    let cmd := info.stx
    unless ctx.env.mainModule == site.moduleName && ctx.fileMap.source == input.inputString &&
        cmd.getKind == site.commandKind && cmd.getRange? == original.getRange? do return false
    unless insideExpansion || cmd == original do return false
    if !insideExpansion && info.elaborator == `Lean.Elab.Command.expandNamespacedDeclaration then
      return children.any (commandWitness input site original name selection output true context?)
    let id := primaryDeclarationId cmd
    let some produced := ctx.env.checked.get.find? output.name | return false
    unless produced.type == output.type && produced.levelParams == output.levelParams &&
        produced.value? (allowOpaque := true) == output.value? (allowOpaque := true) do return false
    return (info.elaborator == `Lean.Elab.Command.elabDeclaration ||
        info.elaborator == `Mathlib.OperatorPolicy.elabDeclaration) &&
      trustedDeclarationHandlers ctx.env && cmd[1].getKind == original[1].getKind &&
      id.isIdent && id.getRange? == some selection && ctx.currNamespace ++ id.getId == name
  | _ => false

-- Match the actual expansion of Mathlib's declaration synonym, before looking for the native
-- declaration. A different nested command with the same name and range does not suffice.
private def lemmaDeclaration? (env : Environment) (stx : Syntax) : Option Syntax := do
  guard <| stx.isOfKind `lemma && stx[1][0].isToken "lemma" &&
    (stx[1][0].getHeadInfo matches .original ..) &&
    (macroAttribute.getEntries env stx.getKind).map (·.declName) == [`expandLemma] &&
    (Command.commandElabAttribute.getEntries env stx.getKind).isEmpty
  return (stx.modifyArg 1 fun body =>
    (body.modifyArg 0 fun token => mkAtomFrom token "theorem" (canonical := true))
      |>.setKind ``Parser.Command.«theorem»).setKind ``Parser.Command.declaration

private partial def lemmaExpansionWitness (original expanded : Syntax) (accept : InfoTree → Bool) :
    InfoTree → Bool
  | .context _ tree => lemmaExpansionWitness original expanded accept tree
  | .node (.ofMacroExpansionInfo info) children =>
    info.stx == original && info.stx.getRange? == original.getRange? &&
    info.output == expanded && info.output.getRange? == expanded.getRange? && children.any accept
  | _ => false

private partial def lemmaWitness (input : Parser.InputContext) (moduleName : Name)
    (original expanded : Syntax) (accept : InfoTree → Bool)
    (context? : Option CommandContextInfo := none) : InfoTree → Bool
  | .context (.commandCtx ctx) tree => lemmaWitness input moduleName original expanded accept
      (some ctx) tree
  | .context _ tree => lemmaWitness input moduleName original expanded accept context? tree
  | .node (.ofCommandInfo info) children =>
    (context?.any (fun ctx => ctx.env.mainModule == moduleName &&
      ctx.fileMap.source == input.inputString)) &&
    info.elaborator == `expandLemma && info.stx == original &&
    info.stx.getRange? == original.getRange? &&
    children.any (lemmaExpansionWitness original expanded accept)
  | _ => false

/-- Witness the named primary theorem, definition, abbreviation or instance from its native
command info and declaration ranges. The stock `lemma` synonym also needs its expansion
witness. Other outputs of this command need their own producer evidence. -/
def authoredDeclarationOutput? (input : Parser.InputContext) (pmctx : Parser.ParserModuleContext)
    (stx : Syntax) (after : Command.State) (obs : Observation) :
    Command.CommandElabM (Option OutputKey) := do
  let site := obs.site
  let before := pmctx.env
  unless site.commandKind == stx.getKind &&
      before.mainModule == site.moduleName && after.env.mainModule == site.moduleName &&
      trustedDeclarationHandlers before && after.infoState.enabled do return none
  let expansion := lemmaDeclaration? before stx
  let declaration := expansion.getD stx
  unless declaration.isOfKind ``Parser.Command.declaration do return none
  let kind := declaration[1].getKind
  let theoremDecl := kind == ``Parser.Command.«theorem»
  let instanceDecl := kind == ``Parser.Command.instance
  unless theoremDecl || instanceDecl || kind == ``Parser.Command.definition ||
      kind == ``Parser.Command.abbrev do return none
  let id := primaryDeclarationId declaration
  let .ident (.original ..) raw written [] := id | return none
  if written.hasMacroScopes || (`_root_).isPrefixOf written then return none
  let some span := stx.getRange? (canonicalOnly := true) | return none
  let some selection := id.getRange? (canonicalOnly := true) | return none
  unless site.startByte == span.start.byteIdx && site.endByte == span.stop.byteIdx &&
      span.start ≤ selection.start && selection.stop ≤ span.stop &&
      String.Pos.Raw.extract input.inputString selection.start selection.stop == raw.toString do
    return none
  let name := pmctx.currNamespace ++ written
  let fullNames := #[name, mkPrivateName before name]
  let #[decl] := fullNames.filter (fun n => !before.contains n && obs.outputs.contains n) |
    return none
  if after.env.isImportedConst decl || !(commandErrors after).isEmpty then return none
  if instanceDecl && !Lean.Meta.isInstanceCore after.env decl then return none
  let some ci := after.env.checked.get.find? decl | return none
  if ci.type.hasSorry then return none
  match ci with
  | .thmInfo info => unless (theoremDecl || instanceDecl) && !info.value.hasSorry do return none
  | .defnInfo info => unless !theoremDecl && !info.value.hasSorry do return none
  | _ => return none
  if (← withEnv before (Lean.findDeclarationRanges? decl : Command.CommandElabM _)).isSome then
    return none
  let some ranges ← withEnv after.env (Lean.findDeclarationRanges? decl : Command.CommandElabM _) |
    return none
  let matchesRange := fun (r : DeclarationRange) (s : Syntax.Range) =>
    r.pos == input.fileMap.toPosition s.start && r.endPos == input.fileMap.toPosition s.stop
  let nativeSite := { site with commandKind := declaration.getKind }
  let witness := commandWitness input nativeSite declaration name selection ci
  let witness := if expansion.isSome then
    lemmaWitness input site.moduleName stx declaration witness else witness
  unless matchesRange ranges.range span && matchesRange ranges.selectionRange selection &&
      after.infoState.trees.any witness do return none
  return some ⟨site, decl⟩

private def sourceName? (input : Parser.InputContext) (stx : Syntax) (atomic := true) :
    Option Name := do
  let .ident (.original ..) raw name [] := stx | none
  let span ← stx.getRange? (canonicalOnly := true)
  guard <| (!atomic || name.isAtomic) && !name.hasMacroScopes &&
    String.Pos.Raw.extract input.inputString span.start span.stop == raw.toString
  return name

private partial def binderTermInfos (acc : Array TermInfo) : InfoTree → Option (Array TermInfo)
  | .context _ child => binderTermInfos acc child
  | .hole _ => none
  | .node info children => do
    let acc ← match info with
      | .ofTermInfo term => pure (acc.push term)
      | .ofCommandInfo _ | .ofMacroExpansionInfo _ | .ofPartialTermInfo _ | .ofTacticInfo _ => none
      | _ => pure acc
    children.foldlM binderTermInfos acc

private partial def commandTerms? (input : Parser.InputContext) (moduleName handler : Name)
    (stx : Syntax) : InfoTree → Option (Array TermInfo)
  | .context (.commandCtx ctx) (.node (.ofCommandInfo info) children) => do
    guard <| ctx.env.mainModule == moduleName && ctx.fileMap.source == input.inputString &&
      info.elaborator == handler && info.stx == stx && info.stx.getRange? == stx.getRange?
    children.foldlM binderTermInfos #[]
  | .context _ child => commandTerms? input moduleName handler stx child
  | _ => none

private def sortHandler? (env : Environment) (sort : Syntax) : Option Name := do
  let terms ← Parser.getParserCategory? env `term
  guard <| terms.tables.leadingParsers.isEmpty && terms.tables.trailingParsers.length == 1 &&
    terms.kinds.contains ``Parser.Term.app
  let kind := sort.getKind
  let (token, handler) ←
    if kind == ``Parser.Term.type then pure ("Type", `Lean.Elab.Term.elabTypeStx)
    else if kind == `Lean.Elab.Term.«termType*» then
      pure ("Type*",
        `Lean.Elab.Term.«_aux_Mathlib_Tactic_TypeStar___elabRules_Lean_Elab_Term_termType*_1»)
    else none
  guard <| sort[0].isToken token &&
    (terms.tables.leadingTable.getD (.mkSimple token) []).length == 1
  guard <| (macroAttribute.getEntries env kind).isEmpty &&
    (Term.termElabAttribute.getEntries env kind).map (·.declName) == [handler]
  return handler

private structure ExpectedBinderInfo where
  stx : Syntax
  value : Expr
  elaborator : Name
  binder? : Option BinderInfo := none

private def ExpectedBinderInfo.matches (expect : ExpectedBinderInfo) (actual : TermInfo) : Bool :=
  actual.stx == expect.stx && actual.stx.getRange? == expect.stx.getRange? &&
    actual.elaborator == expect.elaborator && match expect.binder? with
    | none => !actual.isBinder && actual.expr == expect.value
    | some bi => Id.run do
      let some id := actual.expr.fvarId? | return false
      let some decl := actual.lctx.find? id | return false
      return actual.isBinder && !decl.isLet && decl.userName == expect.stx.getId &&
        decl.binderInfo == bi && decl.type == expect.value

private def checkSortBinders (input : Parser.InputContext) (env : Environment)
    (before after : Command.Scope) (stx : Syntax) (wrapped : Bool) (infos : Array TermInfo) :
    Option Unit := do
  -- runTermElabM re-elaborates the previous scope's binders before checking the new ones.
  guard <| before.varDecls.isEmpty && before.varUIds.isEmpty &&
    before.levelNames == after.levelNames
  let binders := stx[1].getArgs
  guard <| !binders.isEmpty && binders.size == after.varDecls.size
  let mut used := before.levelNames
  let mut ids := #[]
  let mut expected : Array ExpectedBinderInfo := #[]
  for b in binders, stored in after.varDecls do
    let bi ←
      if b.isOfKind ``Parser.Term.implicitBinder && b.getNumArgs == 4 then pure BinderInfo.implicit
      else if b.isOfKind ``Parser.Term.explicitBinder && b.getNumArgs == 5 && b[3].isNone then
        pure BinderInfo.default
      else none
    let sort := b[2][1]
    guard <| b[2].getNumArgs == 2 && b[2][0].isToken ":" && !b[1].getArgs.isEmpty
    let elaborator ← sortHandler? env sort
    let storedSort := stored.raw[2][1]
    guard <| stored.raw.modifyArg 2 (·.setArg 1 sort) == b
    if wrapped then
      guard <| storedSort.isOfKind ``Parser.Term.explicit && storedSort.getNumArgs == 2 &&
        storedSort[0].isToken "@" &&
        storedSort[1].isOfKind `Mathlib.Elab.OperatorTree.checkedSubRoot &&
        storedSort[1].getArgs == #[sort, .missing]
    else guard <| storedSort == sort
    let terms ← Parser.getParserCategory? env `term
    let closeTk := if bi.isImplicit then "}" else ")"
    guard <| (terms.tables.leadingTable.getD (.mkSimple closeTk) []).isEmpty &&
      (terms.tables.trailingTable.getD (.mkSimple closeTk) []).isEmpty
    for id in b[1].getArgs do
      let name ← sourceName? input id
      guard <| !ids.contains name
      ids := ids.push name
      let level ← if sort.isOfKind ``Parser.Term.type then do
        guard <| sort.getNumArgs == 2 && sort[1].getNumArgs == 1
        let u ← sourceName? input sort[1][0]
        let levels ← Parser.getParserCategory? env `level
        -- The native identifier parsers are ident, max and imax.
        let levelParsers := [``Parser.Level.ident, ``Parser.Level.max, ``Parser.Level.imax]
        guard <| before.levelNames.contains u && u != `max && u != `imax &&
          levels.tables.leadingParsers.isEmpty && levels.tables.trailingParsers.isEmpty &&
          levelParsers.all levels.kinds.contains &&
          (levels.tables.leadingTable.getD identKind []).length == 3 &&
          (levels.tables.leadingTable.getD u []).isEmpty &&
          (levels.tables.trailingTable.getD (.mkSimple closeTk) []).isEmpty
        pure u
      else do
        guard <| sort.getNumArgs == 1
        pure (Term.mkFreshLevelName used)
      unless sort.isOfKind ``Parser.Term.type do used := level :: used
      let value := mkSort (.succ (.param level))
      if wrapped then
        expected := expected.push ⟨storedSort, value, `Lean.Elab.Term.elabExplicit, none⟩
        expected := expected.push
          ⟨storedSort[1], value, `Mathlib.Elab.OperatorTree.elabCheckedSubRoot, none⟩
      expected := expected.push ⟨sort, value, elaborator, none⟩
      expected := expected.push ⟨id, value, .anonymous, some bi⟩
  guard <| after.varUIds.all Name.hasMacroScopes &&
    after.varUIds.map Name.eraseMacroScopes == ids && expected.size == infos.size
  for e in expected, i in infos do guard (e.matches i)

/-- Verify native universe declarations and simple sort binders from the original command, scopes,
and actual elaboration info. The caller checks that the command produced no declarations. -/
def isPureBinderCommand (input : Parser.InputContext) (before after : Command.State)
    (stx : Syntax) : Bool := (Option.isSome <| do
      let isUniverse := stx.isOfKind ``Parser.Command.«universe»
      guard <| isUniverse || stx.isOfKind ``Parser.Command.«variable»
      let env := before.env
      let cat ← Parser.getParserCategory? env `command
      let keyword := if isUniverse then "universe" else "variable"
      guard <| (stx.getHeadInfo matches .original ..) && stx.getNumArgs == 2 &&
        stx[0].isToken keyword && stx[1].isOfKind nullKind &&
        cat.tables.leadingParsers.isEmpty && cat.tables.trailingParsers.isEmpty &&
        (cat.tables.leadingTable.getD (.mkSimple keyword) []).length == 1 &&
        after.infoState.enabled && env.mainModule == after.env.mainModule &&
        (macroAttribute.getEntries env stx.getKind).isEmpty && (commandErrors after).isEmpty
      for (key, entries) in cat.tables.trailingTable do guard (key == `in && entries.length == 1)
      let handlers := (Command.commandElabAttribute.getEntries env stx.getKind).map (·.declName)
      let wrapped := handlers == [`Mathlib.OperatorPolicy.elabVariable, ``Command.elabVariable]
      let handler ← if isUniverse then do
          guard (handlers == [``Command.elabUniverse])
          pure ``Command.elabUniverse
        else if wrapped then pure `Mathlib.OperatorPolicy.elabVariable
        else do
          guard (handlers == [``Command.elabVariable])
          pure ``Command.elabVariable
      let #[infos] := after.infoState.trees.toArray.filterMap
        (commandTerms? input env.mainModule handler stx) | none
      let b ← before.scopes.head?
      let a ← after.scopes.head?
      guard <| b.currNamespace == a.currNamespace && before.scopes.length == after.scopes.length
      if isUniverse then
        let mut levels := b.levelNames
        guard <| !stx[1].getArgs.isEmpty && infos.isEmpty
        for id in stx[1].getArgs do
          let name ← sourceName? input id
          guard <| !levels.contains name
          levels := name :: levels
        guard <| levels == a.levelNames && b.varUIds == a.varUIds
      else
        if wrapped then
          let macros := fun kind => (macroAttribute.getEntries env kind).map (·.declName)
          let terms := fun kind => (Term.termElabAttribute.getEntries env kind).map (·.declName)
          guard <| macros ``Parser.Term.explicit == [`Lean.Elab.Term.expandExplicitFun] &&
            terms ``Parser.Term.explicit == [`Lean.Elab.Term.elabExplicit] &&
            (macros `Mathlib.Elab.OperatorTree.checkedSubRoot).isEmpty &&
            terms `Mathlib.Elab.OperatorTree.checkedSubRoot ==
              [`Mathlib.Elab.OperatorTree.elabCheckedSubRoot]
        checkSortBinders input env b a stx wrapped infos)

private partial def originalTokens (input : Parser.InputContext) : Syntax → Bool
  | .node _ _ args => args.all (originalTokens input)
  | stx@(.atom (.original ..) text) =>
    stx.getRange?.any fun span =>
      String.Pos.Raw.extract input.inputString span.start span.stop == text
  | stx@(.ident ..) => (sourceName? input stx false).isSome
  | _ => false

private def storedExpose (attr : Syntax) : Bool :=
  attr.isOfKind ``Parser.Term.attrInstance && attr.getNumArgs == 2 &&
    attr[0].isOfKind ``Parser.Term.attrKind && attr[0].getNumArgs == 1 && attr[0][0].isNone &&
    attr[1].isOfKind ``Parser.Attr.simple && attr[1].getNumArgs == 2 &&
    attr[1][0].isIdent && attr[1][0].getId.eraseMacroScopes == `expose && attr[1][1].isNone

private def exposedSectionTransition (before after : Command.Scope) (nc : Bool) : Bool := Id.run do
  let some attr := after.attrs.getLast? | return false
  return after.attrs == before.attrs ++ [attr] && storedExpose attr.raw &&
    after.header.isEmpty && after.currNamespace == before.currNamespace &&
    after.openDecls == before.openDecls && after.opts == before.opts &&
    after.isPublic && after.isMeta == before.isMeta &&
    after.isNoncomputable == (before.isNoncomputable || nc) &&
    after.levelNames == before.levelNames && after.varUIds == before.varUIds &&
    after.varDecls == before.varDecls

-- The native assertion catches any exception. Only an empty exact-name resolution, reached
-- before any reserved-name realization can run, establishes absence here.
private def checkedAbsences (input : Parser.InputContext) (before after : Command.State)
    (scope : Command.Scope) (stx : Syntax) : Bool := Id.run do
  unless stx.isOfKind ``Parser.Command.assertNotExists && stx.getNumArgs == 2 &&
      stx[0].isToken "assert_not_exists" && stx[1].isOfKind nullKind &&
      !stx[1].getArgs.isEmpty do return false
  let env := before.env
  let some cat := Parser.getParserCategory? env `command | return false
  unless cat.tables.leadingParsers.isEmpty && cat.tables.trailingParsers.isEmpty &&
      (cat.tables.leadingTable.getD `assert_not_exists []).length == 1 &&
      (macroAttribute.getEntries env stx.getKind).isEmpty do return false
  for (key, entries) in cat.tables.trailingTable do
    unless key == `in && entries.length == 1 do return false
  let [handler] := Command.commandElabAttribute.getEntries env stx.getKind | return false
  unless handler.isBuiltin && handler.declName == ``Command.elabAssertNotExists do return false
  let mut expected := Command.assertExistsExt.getState env
  for id in stx[1].getArgs do
    let some name := sourceName? input id false | return false
    let candidates :=
      ResolveName.resolveGlobalName env scope.opts scope.currNamespace scope.openDecls name
    -- An existing head plus a nonempty projection tail (e.g. Module.someMissing) is discarded
    -- by filterFieldList. A missing head might invoke a reserved-name action.
    unless candidates.all (fun (head, fields) =>
      env.contains head && !isPrivateName head && !fields.isEmpty) do return false
    let entry : Command.AssertExists := ⟨true, name, env.mainModule⟩
    if expected.contains entry then return false
    expected := expected.insert entry
  return expected == Command.assertExistsExt.getState after.env

/-- Recognize bare `@[expose] public [noncomputable] section` and successful stock
`assert_not_exists` directives. The caller also checks the declaration delta. -/
def isPureDirective (input : Parser.InputContext) (before after : Command.State)
    (initial : Parser.ModuleParserState) (stx : Syntax) : Bool := Id.run do
  let assertion := stx.isOfKind ``Parser.Command.assertNotExists
  unless assertion || stx.isOfKind ``Parser.Command.«section» do return false
  let some pos := stx.getPos? (canonicalOnly := true) | return false
  unless !initial.recovering && initial.pos ≤ pos && after.infoState.enabled &&
      before.env.mainModule == after.env.mainModule && (commandErrors after).isEmpty &&
      originalTokens input stx do
    return false
  let some prior := before.scopes.head? | return false
  let some current := after.scopes.head? | return false
  let handler := if assertion then ``Command.elabAssertNotExists else ``Command.elabSection
  let #[infos] := after.infoState.trees.toArray.filterMap
    (commandTerms? input before.env.mainModule handler stx) | return false
  unless infos.isEmpty do return false
  if assertion then
    return before.scopes.length == after.scopes.length &&
      prior.currNamespace == current.currNamespace && prior.openDecls == current.openDecls &&
      prior.opts == current.opts && prior.attrs == current.attrs &&
      prior.isPublic == current.isPublic && prior.isMeta == current.isMeta &&
      prior.isNoncomputable == current.isNoncomputable &&
      checkedAbsences input before after prior stx
  let nc ← match stx with
    | `(command| @[expose] public section) => pure false
    | `(command| @[expose] public noncomputable section) => pure true
    | _ => return false
  let pmctx : Parser.ParserModuleContext :=
    ⟨before.env, prior.opts, prior.currNamespace, prior.openDecls⟩
  return after.scopes.length == before.scopes.length + 1 &&
    uniqueNativeSection (.mkSimple "@[") input pmctx initial stx &&
    exposedSectionTransition prior current nc

/-- The expected producer records for all outputs at this occurrence. -/
def Observation.outputKeys (obs : Observation) : Array OutputKey :=
  obs.outputs.map (⟨obs.site, ·⟩)

/-- Match independently supplied records against the observed local declaration delta. -/
def Observation.checkRecords (obs : Observation) (records : Array OutputKey) :
    Except String Unit := do
  for key in obs.outputKeys do
    unless records.contains key do throw s!"missing producer record for {key.declName}"
  for key in records do
    unless key.site == obs.site && obs.outputs.contains key.declName do
      throw s!"unexpected producer record for {key.declName}"
  unless records.size == obs.outputs.size do throw "duplicate producer records"

end Mathlib.Elab.PriorityIndependent.Producer
