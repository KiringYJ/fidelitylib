/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Lean.Elab.Frontend
public meta import Lean.Elab.MutualInductive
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

/-- Read the dispatch token at a fresh replay position. Use the same token trie and native
lexers as Lean, but take the single result from an empty stack. Quoted names, characters and
raw strings are outside the supported declaration syntax. -/
def dispatchToken? (c : Parser.ParserContext) (s : Parser.ParserState) :
    Option Parser.TokenCacheEntry := do
  let i := s.pos
  guard (!c.atEnd i)
  let ch := c.get i
  guard <| ch != '\'' && ch != '`' && !(ch == 'r' && Parser.isRawStrLitStart c (c.next i))
  let result := if ch == '"' then Parser.strLitFnAux i true c (s.next c i)
    else if ch.isDigit then Parser.numberFnAux true c s
    else
      let tk := c.tokens.matchPrefix c.inputString i c.endPos.byteIdx <| by
        have := c.endPos_valid
        rw [String.rawEndPos] at this
        omega
      Parser.identFnAux i tk .anonymous true c s
  guard <| !result.hasError && result.recoveredErrors.isEmpty
  let #[token] := result.stxStack.extract 0 2 | none
  return { startPos := i, stopPos := result.pos, token }

/-- Match Lean's keyword and identifier dispatch, including grammars which try both. -/
def indexedParsers? (table : Parser.TokenMap (Parser.Parser × Nat))
    (behavior : Parser.LeadingIdentBehavior) (token : Syntax) :
    Option (List (Parser.Parser × Nat)) := do
  match token with
  | .atom _ sym => return table.getD (.mkSimple sym) []
  | .ident _ _ val _ =>
    let ids := table.getD identKind []
    match behavior with
    | .default => return ids
    | .symbol => return table.getD val ids
    | .both => return if val == identKind then ids else table.getD val [] ++ ids
  | .node _ kind _ => return table.getD kind []
  | .missing => none

/-- Replay every active leading parser at the source position. Callers check separately
that no trailing rule can change the command or expression under consideration. -/
def uniqueLeadingParse (input : Parser.InputContext) (pmctx : Parser.ParserModuleContext)
    (catName : Name) (stx : Syntax) : Bool := Id.run do
  let some cat := Parser.getParserCategory? pmctx.env catName | return false
  let some pos := stx.getPos? (canonicalOnly := true) | return false
  let replay : Parser.Parser := { fn := fun c s => Id.run do
    let some token := dispatchToken? c s | return s.mkError "unverified source token"
    let some indexed := indexedParsers? cat.tables.leadingTable cat.behavior token.token |
      return s.mkError "invalid source token"
    let s := { s with cache.tokenCache := token }
    let mut found := false
    for (parser, _) in cat.tables.leadingParsers ++ indexed do
      let attempt := parser.fn c { s with lhsPrec := Parser.maxPrec }
      unless attempt.recoveredErrors.isEmpty do return s.mkError "recovered source parser"
      if attempt.hasError then continue
      let #[parsed] := attempt.stxStack.extract 0 2 |
        return s.mkError "invalid source parser stack"
      unless !found && parsed == stx && parsed.getRange? == stx.getRange? do
        return s.mkError "competing source parser"
      found := true
    return if found then s else s.mkError "missing source parser" }
  let result := (Parser.withPosition replay).fn.run input pmctx (Parser.getTokenTable pmctx.env)
    { cache := Parser.initCacheForInput input.inputString, pos }
  return !result.hasError

-- Modified sections and declarations can share a leading token with other commands.
private def uniqueCommandParse (first : Name) (input : Parser.InputContext)
    (pmctx : Parser.ParserModuleContext)
    (initial : Parser.ModuleParserState) (stx : Syntax) : Bool := Id.run do
  let .original .. := stx.getHeadInfo | return false
  let some pos := stx.getPos? | return false
  let env := pmctx.env
  let some cat := Parser.getParserCategory? env `command | return false
  unless !initial.recovering && initial.pos ≤ pos && cat.tables.trailingParsers.isEmpty do
    return false
  -- Native `in` would produce a different outer syntax kind. Any other trailing rule is unknown.
  unless cat.kinds.contains ``Parser.Command.«in» do return false
  for (key, parsers) in cat.tables.trailingTable do
    unless key == `in && parsers.length == 1 do return false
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
    return if found then s else s.mkError "missing command parser" }
  let result := (Parser.withPosition replay).fn.run input pmctx (Parser.getTokenTable env)
    { cache := Parser.initCacheForInput input.inputString, pos }
  return !result.hasError

private def uniqueNativeSection (first : Name) (input : Parser.InputContext)
    (pmctx : Parser.ParserModuleContext)
    (initial : Parser.ModuleParserState) (stx : Syntax) : Bool := Id.run do
  let env := pmctx.env
  let [handler] := Command.commandElabAttribute.getEntries env stx.getKind | return false
  return handler.isBuiltin && handler.declName == ``Command.elabSection &&
    (macroAttribute.getEntries env stx.getKind).isEmpty &&
    uniqueCommandParse first input pmctx initial stx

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

private def explicitDeclarationName (ns written : Name) : Name :=
  if rootNamespace.isPrefixOf written then removeRoot written else ns ++ written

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
      id.isIdent && id.getRange? == some selection &&
        explicitDeclarationName ctx.currNamespace id.getId == name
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
  if written.hasMacroScopes || written == rootNamespace then return none
  let some span := stx.getRange? (canonicalOnly := true) | return none
  let some selection := id.getRange? (canonicalOnly := true) | return none
  unless site.startByte == span.start.byteIdx && site.endByte == span.stop.byteIdx &&
      span.start ≤ selection.start && selection.stop ≤ span.stop &&
      String.Pos.Raw.extract input.inputString selection.start selection.stop == raw.toString do
    return none
  let name := explicitDeclarationName pmctx.currNamespace written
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

private partial def originalTokens (input : Parser.InputContext) : Syntax → Bool
  | .node _ _ args => args.all (originalTokens input)
  | stx@(.atom (.original ..) text) =>
    stx.getRange?.any fun span =>
      String.Pos.Raw.extract input.inputString span.start span.stop == text
  | stx@(.ident ..) => (sourceName? input stx false).isSome
  | _ => false

-- A native application can record its universe metavariables before the binder checkpoint.
-- Read only existing level assignments. Never complete a missing term or dictionary from them.
private partial def binderLevel? (mctx : MetavarContext) (u : Level) : Option Level := do
  if !u.hasMVar then return u
  match u with
  | .mvar id => binderLevel? mctx (← mctx.lAssignment.find? id)
  | .succ v => return .succ (← binderLevel? mctx v)
  | .max u v => return .max (← binderLevel? mctx u) (← binderLevel? mctx v)
  | .imax u v => return .imax (← binderLevel? mctx u) (← binderLevel? mctx v)
  | _ => none

private partial def binderExpr? (mctx : MetavarContext) (e : Expr) : Option Expr := do
  guard (!e.hasExprMVar)
  if !e.hasLevelMVar then return e
  match e with
  | .const n us => return mkConst n (← us.mapM (binderLevel? mctx))
  | .sort u => return mkSort (← binderLevel? mctx u)
  | .app f a => return mkApp (← binderExpr? mctx f) (← binderExpr? mctx a)
  | .forallE n d r bi => return mkForall n bi (← binderExpr? mctx d) (← binderExpr? mctx r)
  | _ => none

private partial def binderTermInfos (mctx : MetavarContext) (acc : Array TermInfo) :
    InfoTree → Option (Array TermInfo)
  | .context (.commandCtx ctx) child => binderTermInfos ctx.mctx acc child
  | .context _ child => binderTermInfos mctx acc child
  | .hole _ => none
  | .node info children => do
    let acc ← match info with
      | .ofTermInfo term => pure (acc.push { term with expr := ← binderExpr? mctx term.expr })
      | .ofMacroExpansionInfo m => do
        guard <| m.stx.isOfKind ``Parser.Term.paren && m.output.eqWithInfo m.stx[1]
        pure acc
      | .ofCommandInfo _ | .ofPartialTermInfo _ | .ofTacticInfo _ => none
      | _ => pure acc
    children.foldlM (binderTermInfos mctx) acc

private partial def commandTerms? (input : Parser.InputContext) (moduleName handler : Name)
    (stx : Syntax) : InfoTree → Option (Array TermInfo)
  | .context (.commandCtx ctx) (.node (.ofCommandInfo info) children) => do
    guard <| ctx.env.mainModule == moduleName && ctx.fileMap.source == input.inputString &&
      info.elaborator == handler && info.stx == stx && info.stx.getRange? == stx.getRange?
    children.foldlM (binderTermInfos ctx.mctx) #[]
  | .context _ child => commandTerms? input moduleName handler stx child
  | _ => none

private def sortHandler? (env : Environment) (sort : Syntax) : Option Name := do
  let terms ← Parser.getParserCategory? env `term
  guard <| terms.tables.leadingParsers.isEmpty && terms.tables.trailingParsers.length == 1 &&
    terms.kinds.contains ``Parser.Term.app
  let kind := sort.getKind
  let (token, handler) ←
    if kind == ``Parser.Term.type then pure ("Type", `Lean.Elab.Term.elabTypeStx)
    else if kind == ``Parser.Term.sort then pure ("Sort", `Lean.Elab.Term.elabSort)
    else if kind == ``Parser.Term.prop then pure ("Prop", `Lean.Elab.Term.elabProp)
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

private def mapBinderType (b : Syntax) (f : Syntax → Syntax) : Syntax :=
  if b.isOfKind ``Parser.Term.instBinder then b.modifyArg 2 f
  else b.modifyArg 2 (·.modifyArg 1 f)

private def wrapBinderInfos (acc : Array ExpectedBinderInfo) (stored : Syntax)
    (wrapped : Bool) (value : Expr) : Array ExpectedBinderInfo :=
  if wrapped then
    (acc.push ⟨stored, value, `Lean.Elab.Term.elabExplicit, none⟩).push
      ⟨stored[1], value, `Mathlib.Elab.OperatorTree.elabCheckedSubRoot, none⟩
  else acc

private def rigidIdentGrammar (env : Environment) (id : Name) : Bool := Id.run do
  let some cat := Parser.getParserCategory? env `term | return false
  return cat.tables.leadingParsers.isEmpty && cat.tables.trailingParsers.length == 1 &&
    cat.kinds.contains ``Parser.Term.app &&
    (cat.tables.leadingTable.getD identKind []).length == 1 &&
    (cat.tables.leadingTable.getD id []).isEmpty && (cat.tables.trailingTable.getD id []).isEmpty &&
    (macroAttribute.getEntries env identKind).isEmpty &&
    (Term.termElabAttribute.getEntries env identKind).map (·.declName) ==
      [`Lean.Elab.Term.elabIdent]

private def writtenLevel? (input : Parser.InputContext) (env : Environment) (scope : Command.Scope)
    (stx : Syntax) (closeTk : String) : Option Name := do
  let u ← sourceName? input stx
  let levels ← Parser.getParserCategory? env `level
  let native := [``Parser.Level.ident, ``Parser.Level.max, ``Parser.Level.imax]
  guard <| scope.levelNames.contains u && u != `max && u != `imax &&
    levels.tables.leadingParsers.isEmpty && levels.tables.trailingParsers.isEmpty &&
    native.all levels.kinds.contains &&
    (levels.tables.leadingTable.getD identKind []).length == 3 &&
    (levels.tables.leadingTable.getD u []).isEmpty &&
    (levels.tables.trailingTable.getD (.mkSimple closeTk) []).isEmpty
  return u

-- Build the class application from the declaration telescope and independently checked local types.
-- Every term argument must be written, every universe must be supplied or determined by a sort,
-- and the result must already be a sort. In particular no instance can be inserted here.
private def explicitClassApp (input : Parser.InputContext) (env : Environment)
    (scope : Command.Scope) (locals : NameMap (Expr × Level)) (bound : Array Name) (app : Syntax) :
    Option (Expr × Array ExpectedBinderInfo) := do
  guard <| app.isOfKind ``Parser.Term.app && app.getNumArgs == 2 && !app[1].getArgs.isEmpty &&
    (macroAttribute.getEntries env app.getKind).isEmpty &&
    (Term.termElabAttribute.getEntries env app.getKind).map (·.declName) ==
      [`Lean.Elab.Term.elabApp]
  let head := app[0]
  let explicit := head.isOfKind ``Parser.Term.explicitUniv
  let id := if explicit then head[0] else head
  let written ← sourceName? input id false
  guard <| !bound.contains written && rigidIdentGrammar env written
  let [(name, [])] := ResolveName.resolveGlobalName env scope.opts scope.currNamespace
    scope.openDecls written | none
  let some (.inductInfo ci) := env.find? name | none
  guard (isClass env name)
  let mut levels : NameMap Level := {}
  let grammar ← Parser.getParserCategory? env `term
  guard <| (grammar.tables.leadingTable.getD (.mkSimple "]") []).isEmpty &&
    (grammar.tables.trailingTable.getD (.mkSimple "]") []).isEmpty
  if explicit then
    guard <| head.getNumArgs == 4 && head[1].isToken ".{" && head[3].isToken "}" &&
      head[2].getNumArgs == 1 &&
      (grammar.tables.trailingTable.getD (.mkSimple ".{") []).length == 1 &&
      grammar.kinds.contains ``Parser.Term.explicitUniv &&
      (macroAttribute.getEntries env head.getKind).isEmpty &&
      (Term.termElabAttribute.getEntries env head.getKind).map (·.declName) ==
        [`Lean.Elab.Term.elabExplicitUniv]
    let level ← writtenLevel? input env scope head[2][0] "}"
    let param ← ci.levelParams.head?
    levels := levels.insert param (.param level)
  let mut type := ci.type
  let mut args := #[]
  let mut argInfos := #[]
  for arg in app[1].getArgs do
    let argName ← sourceName? input arg
    guard (rigidIdentGrammar env argName)
    let (localValue, carrierUniverse) ← locals.find? argName
    let .forallE _ (.sort level) body .default := type | none
    let (param, actual) ← match level with
      | .succ (.param p) => pure (p, carrierUniverse)
      | .param p => pure (p, .succ carrierUniverse)
      | _ => none
    guard <| (levels.find? param).all (· == actual)
    levels := levels.insert param actual
    args := args.push localValue
    argInfos := argInfos.push ⟨arg, localValue, `Lean.Elab.Term.elabIdent, none⟩
    argInfos := argInfos.push ⟨arg, localValue, .anonymous, none⟩
    type := body.instantiate1 localValue
  guard type.isSort
  let fn := mkConst name (← ci.levelParams.mapM levels.find?)
  let value := mkAppN fn args
  let headInfos : Array ExpectedBinderInfo :=
    #[⟨app, value, `Lean.Elab.Term.elabApp, none⟩, ⟨id, fn, .anonymous, none⟩]
  return (value, headInfos ++ argInfos)

private def namedBinderInfo? (stx : Syntax) : Option BinderInfo := do
  if stx.isOfKind ``Parser.Term.explicitBinder && stx.getNumArgs == 5 && stx[3].isNone &&
      stx[0].isToken "(" && stx[4].isToken ")" then return .default
  if stx.isOfKind ``Parser.Term.implicitBinder && stx.getNumArgs == 4 &&
      stx[0].isToken "{" && stx[3].isToken "}" then return .implicit
  none

/-- The native declaration event with the original source, namespace and command range. -/
partial def inductiveSnapshot? (input : Parser.InputContext) (moduleName ns : Name)
    (stx : Syntax) (ctx? : Option CommandContextInfo := none) :
    InfoTree → Option (Environment × PersistentArray InfoTree)
  | .context (.commandCtx ctx) tree => inductiveSnapshot? input moduleName ns stx (some ctx) tree
  | .context _ tree => inductiveSnapshot? input moduleName ns stx ctx? tree
  | .node (.ofCommandInfo info) children => do
    let ctx ← ctx?
    guard (ctx.env.mainModule == moduleName && ctx.currNamespace == ns &&
      ctx.fileMap.source == input.inputString && info.stx == stx &&
      info.stx.getRange? == stx.getRange? &&
      (info.elaborator == `Lean.Elab.Command.elabDeclaration ||
        info.elaborator == `Mathlib.OperatorPolicy.elabDeclaration))
    return (ctx.env, children)
  | _ => none

private def storedExpose (attr : Syntax) : Bool :=
  attr.isOfKind ``Parser.Term.attrInstance && attr.getNumArgs == 2 &&
    attr[0].isOfKind ``Parser.Term.attrKind && attr[0].getNumArgs == 1 && attr[0][0].isNone &&
    attr[1].isOfKind ``Parser.Attr.simple && attr[1].getNumArgs == 2 &&
    attr[1][0].isIdent && attr[1][0].getId.eraseMacroScopes == `expose && attr[1][1].isNone

-- Only plain, non-executable documentation may accompany these declarations and fields.
private def plainModifiers (mods : Syntax) : Bool := Id.run do
  unless mods.isOfKind ``Parser.Command.declModifiers && mods.getNumArgs == 7 &&
      (mods.getArgs.extract 1 7).all Syntax.isNone do return false
  if mods[0].isNone then return true
  let #[doc] := mods[0].getArgs | return false
  return doc.isOfKind ``Parser.Command.docComment && doc.getNumArgs == 2 && doc[1].isAtom

-- The stock cross-reference handlers only attach a literal database tag to the
-- declaration's documentation. No user expression is elaborated by either handler.
private def structureModifiers (input : Parser.InputContext) (pmctx : Parser.ParserModuleContext)
    (mods : Syntax) : Bool := Id.run do
  if plainModifiers mods then return true
  unless plainModifiers (mods.setArg 1 (mkNullNode #[])) do return false
  let #[list] := mods[1].getArgs | return false
  let some cat := Parser.getParserCategory? pmctx.env `attr | return false
  unless cat.tables.trailingParsers.isEmpty && cat.tables.trailingTable.isEmpty &&
      list.isOfKind ``Parser.Term.attributes && !list[1].getSepArgs.isEmpty do return false
  for entry in list[1].getSepArgs do
    let attr := entry[1]
    unless entry.isOfKind ``Parser.Term.attrInstance && entry[0][0].isNone &&
        attr.getNumArgs == 3 && attr[2].isNone && uniqueLeadingParse input pmctx `attr attr &&
        (macroAttribute.getEntries pmctx.env attr.getKind).isEmpty do return false
    let name ← if attr.isOfKind `Mathlib.CrossRef.stacksTag then do
        let some db := Parser.getParserCategory? pmctx.env `stacksTagDB | return false
        unless attr[0][0].isToken "stacks" && attr[1].isOfKind `stacksTag &&
            db.tables.leadingParsers.isEmpty &&
            (db.tables.leadingTable.getD `stacks []).length == 1 do return false
        pure `stacksTag
      else if attr.isOfKind `Mathlib.CrossRef.wikidataTag && attr[0].isToken "wikidata" &&
          attr[1].isOfKind `wikidataId then pure `wikidataTag
      else return false
    let .ok impl := getAttributeImpl pmctx.env name | return false
    let some idx := pmctx.env.getModuleIdxFor? impl.ref | return false
    unless pmctx.env.header.moduleNames[idx]! == `Mathlib.Tactic.CrossRefAttribute &&
        privateToUserName impl.ref.eraseMacroScopes == `Mathlib.CrossRef.initFn &&
        impl.applicationTime == .beforeElaboration do return false
  return true

private def uniqueBinderParen (input : Parser.InputContext) (env : Environment)
    (scope : Command.Scope) (stx : Syntax) : Bool := Id.run do
  let some pos := stx.getPos? (canonicalOnly := true) | return false
  let some cat := Parser.getParserCategory? env `term | return false
  unless cat.tables.leadingParsers.isEmpty &&
      (cat.tables.trailingTable.getD (.mkSimple ")") []).isEmpty do return false
  let parsers := cat.tables.leadingTable.getD (.mkSimple "(") []
  let replay : Parser.Parser := { fn := fun c s => Id.run do
    let mut found := false
    for (parser, _) in parsers do
      let attempt := parser.fn c { s with lhsPrec := Parser.maxPrec }
      unless attempt.recoveredErrors.isEmpty do return s.mkError "recovered parenthesis parser"
      if attempt.hasError then continue
      let #[parsed] := attempt.stxStack.extract 0 2 |
        return s.mkError "invalid parenthesis parser stack"
      unless !found && parsed.eqWithInfo stx do return s.mkError "competing parenthesis parser"
      found := true
    return if found then s else s.mkError "missing parenthesis parser" }
  let pmctx : Parser.ParserModuleContext := ⟨env, scope.opts, scope.currNamespace, scope.openDecls⟩
  let result := (Parser.withPosition replay).fn.run input pmctx (Parser.getTokenTable env)
    { cache := Parser.initCacheForInput input.inputString, pos }
  return !result.hasError

private structure CheckedBinderType where
  value : Expr
  sort : Level
  terms : Array ExpectedBinderInfo
  usedLevels : List Name

-- Reconstruct only types whose written application spine consumes a telescope of explicit
-- sorts. Level parameters are fixed by direct equations against the checked argument sorts.
-- The matcher separately compares the resulting expression with the native elaboration.
private partial def checkedBinderType (input : Parser.InputContext) (env : Environment)
    (scope : Command.Scope) (locals : NameMap (Expr × Level)) (bound : Array Name)
    (used : List Name) (closeTk : String) (stx : Syntax) : Option CheckedBinderType := do
  let cat ← Parser.getParserCategory? env `term
  let kind := stx.getKind
  if stx.isIdent then
    let name ← sourceName? input stx
    guard (rigidIdentGrammar env name)
    let (value, sort) ← locals.find? name
    return ⟨value, sort, #[⟨stx, value, `Lean.Elab.Term.elabIdent, none⟩,
      ⟨stx, value, .anonymous, none⟩], used⟩
  if kind == ``Parser.Term.paren then
    let handler := `Lean.Elab.Term.expandParen
    guard <| stx.getNumArgs == 3 &&
      (macroAttribute.getEntries env kind).map (·.declName) == [handler] &&
      (Term.termElabAttribute.getEntries env kind).isEmpty && uniqueBinderParen input env scope stx
    let body ← checkedBinderType input env scope locals bound used ")" stx[1]
    return { body with terms := #[⟨stx, body.value, handler, none⟩] ++ body.terms }
  if kind == ``Parser.Term.arrow then
    let handler := `Lean.Elab.Term.elabArrow
    let arrow := stx[1].getAtomVal
    guard <| stx.getNumArgs == 3 && (arrow == "→" || arrow == "->") &&
      originalTokens input stx[1] && cat.kinds.contains kind &&
      (cat.tables.leadingTable.getD (.mkSimple arrow) []).isEmpty &&
      (cat.tables.trailingTable.getD (.mkSimple arrow) []).length == 1 &&
      (macroAttribute.getEntries env kind).isEmpty &&
      (Term.termElabAttribute.getEntries env kind).map (·.declName) == [handler]
    let dom ← checkedBinderType input env scope locals bound used arrow stx[0]
    let rng ← checkedBinderType input env scope locals bound dom.usedLevels closeTk stx[2]
    let value :=
      mkForall (addMacroScope `_internal `a reservedMacroScope) .default dom.value rng.value
    let terms := #[⟨stx, value, handler, none⟩] ++ dom.terms ++ rng.terms
    return ⟨value, mkLevelIMax dom.sort rng.sort, terms, rng.usedLevels⟩
  if kind == ``Parser.Term.app then
    let handler := `Lean.Elab.Term.elabApp
    guard <| stx.getNumArgs == 2 && !stx[1].getArgs.isEmpty &&
      (macroAttribute.getEntries env kind).isEmpty &&
      (Term.termElabAttribute.getEntries env kind).map (·.declName) == [handler]
    let head := stx[0]
    let written ← sourceName? input head false
    guard <| !bound.any (fun n => !n.isAnonymous && n.isPrefixOf written) &&
      rigidIdentGrammar env written
    let [(name, [])] := ResolveName.resolveGlobalName env scope.opts scope.currNamespace
      scope.openDecls written | none
    let ci ← env.find? name
    let supported : Bool := match ci with
      | .inductInfo _ | .defnInfo _ => true
      | _ => false
    guard supported
    let mut type := ci.type
    let mut levels : NameMap Level := {}
    let mut args := #[]
    let mut terms := #[]
    let mut used := used
    for arg in stx[1].getArgs do
      let .forallE _ (.sort formal) body .default := type | none
      let actual ← checkedBinderType input env scope locals bound used closeTk arg
      match formal with
      | .param p =>
        guard <| (levels.find? p).all (· == actual.sort)
        levels := levels.insert p actual.sort
      | .succ (.param p) =>
        let .succ level := actual.sort | none
        guard <| (levels.find? p).all (· == level)
        levels := levels.insert p level
      | other => guard <| !other.hasParam && other == actual.sort
      type := body.instantiate1 actual.value
      args := args.push actual.value
      terms := terms ++ actual.terms
      used := actual.usedLevels
    let us ← ci.levelParams.mapM levels.find?
    let .sort result := type.instantiateLevelParams ci.levelParams us | none
    let fn := mkConst name us
    let value := mkAppN fn args
    let headInfos := #[⟨stx, value, handler, none⟩, ⟨head, fn, .anonymous, none⟩]
    return ⟨value, result, headInfos ++ terms, used⟩
  let handler ← sortHandler? env stx
  guard (originalTokens input stx)
  let (sort, used) ←
    if kind == `Lean.Elab.Term.«termType*» then do
      guard (stx.getNumArgs == 1)
      let u := Term.mkFreshLevelName used
      pure (.succ (.param u), u :: used)
    else if kind == ``Parser.Term.prop then do
      guard (stx.getNumArgs == 1)
      pure (.zero, used)
    else do
      guard (stx.getNumArgs == 2)
      let u ← if stx[1].isNone then pure Level.zero else do
        guard (stx[1].getNumArgs == 1)
        pure (.param (← writtenLevel? input env scope stx[1][0] closeTk))
      pure ((if kind == ``Parser.Term.type then .succ u else u), used)
  let value := mkSort sort
  return ⟨value, .succ sort, #[⟨stx, value, handler, none⟩], used⟩

private structure StructureParams where
  names : Array Name := #[]
  values : Array Expr := #[]
  carriers : NameMap (Expr × Level) := {}
  ctorBody : Expr

-- Reconstruct ordinary field types without instance synthesis or defaulting. Type-valued
-- parameters determine universe arguments, and a written dependent binder introduces a fresh
-- placeholder. A reference to the inductive under construction uses its fixed universe levels.
private partial def sourceFieldType? (input : Parser.InputContext) (env : Environment)
    (scope : Command.Scope) (carriers : NameMap (Expr × Level)) (locals : Array (Name × Expr))
    (stx : Syntax) : Option Expr := do
  let names := locals.map (·.1)
  let mut sorts : NameMap (Expr × Level) := {}
  for n in names do
    if let some (x, u) := carriers.find? n then sorts := sorts.insert n (x, .succ u)
  if let some ty := checkedBinderType input env scope sorts names scope.levelNames ")" stx then
    guard (ty.usedLevels == scope.levelNames)
    return ty.value
  if stx.isOfKind ``Parser.Term.forall then
    let pmctx : Parser.ParserModuleContext :=
      ⟨env, scope.opts, scope.currNamespace, scope.openDecls⟩
    guard <| stx.getNumArgs == 5 && stx[0].isToken "∀" && stx[3].isToken "," &&
      uniqueLeadingParse input pmctx `term stx &&
      (macroAttribute.getEntries env stx.getKind).map (·.declName) ==
        [`Lean.Elab.Term.expandForall] &&
      (Term.termElabAttribute.getEntries env stx.getKind).map (·.declName) ==
        [`Lean.Elab.Term.elabForall]
    let #[id] := stx[1].getArgs | none
    let name ← sourceName? input id
    let #[spec] := stx[2].getArgs | none
    guard <| !names.contains name && spec.isOfKind ``Parser.Term.typeSpec && spec[0].isToken ":"
    let dom ← sourceFieldType? input env scope carriers locals spec[1]
    let x := mkFVar ⟨.num `bound locals.size⟩
    let body ← sourceFieldType? input env scope carriers (locals.push (name, x)) stx[4]
    return mkForall name .default dom (body.abstract #[x])
  let app := stx.isOfKind ``Parser.Term.app
  if app then
    guard <| (macroAttribute.getEntries env stx.getKind).isEmpty &&
      (Term.termElabAttribute.getEntries env stx.getKind).map (·.declName) ==
        [`Lean.Elab.Term.elabApp]
  let head := if app then stx[0] else stx
  let explicit := head.isOfKind ``Parser.Term.explicit
  if explicit then
    let grammar ← Parser.getParserCategory? env `term
    guard <| head[0].isToken "@" &&
      (grammar.tables.leadingTable.getD (.mkSimple "@") []).length == 1 &&
      (macroAttribute.getEntries env head.getKind).map (·.declName) ==
        [`Lean.Elab.Term.expandExplicitFun] &&
      (Term.termElabAttribute.getEntries env head.getKind).map (·.declName) ==
        [`Lean.Elab.Term.elabExplicit]
  let id ← sourceName? input (if explicit then head[1] else head) false
  guard (rigidIdentGrammar env id)
  let refs := if app then stx[1].getArgs else #[]
  let args ← refs.mapM fun ref => do
    let n ← sourceName? input ref
    guard (rigidIdentGrammar env n)
    let #[(_, value)] := locals.filter (·.1 == n) | none
    return value
  if names.contains id then
    let #[(_, value)] := locals.filter (·.1 == id) | none
    guard <| args.isEmpty || (explicit && value.isConst)
    return mkAppN value args
  guard <| !names.any (·.isPrefixOf id)
  let [(name, [])] := ResolveName.resolveGlobalName env scope.opts scope.currNamespace
    scope.openDecls id | none
  let some (.inductInfo info) := env.find? name | none
  let mut levels : NameMap Level := {}
  let mut result := info.type
  for arg in args, ref in refs do
    let .forallE _ domain body bi := result | none
    guard <| (explicit || bi == .default) && !domain.isOptParam && !domain.isAutoParam
    if let .sort level := domain then
      let (_, u) ← carriers.find? ref.getId
      let (p, value) ← match level with
        | .param p => pure (p, Level.succ u)
        | .succ (.param p) => pure (p, u)
        | _ => none
      guard <| (levels.find? p).all (· == value)
      levels := levels.insert p value
    result := body.instantiate1 arg
  guard result.isSort
  return mkAppN (mkConst name (← info.levelParams.mapM levels.find?)) args

private def instanceBinder (input : Parser.InputContext) (name : Name) (stx : Syntax) : Bool :=
  stx.isOfKind ``Parser.Term.instBinder && stx.getNumArgs == 4 &&
    stx[0].isToken "[" && stx[3].isToken "]" &&
    (if stx[1].isNone then name.hasMacroScopes && name.eraseMacroScopes == `inst
     else stx[1][1].isToken ":" && sourceName? input stx[1][0] == some name)

private def writtenParameterType? (input : Parser.InputContext) (name : Name)
    (binder : Syntax) : Option Syntax := do
  guard <| namedBinderInfo? binder == some .default && binder[1].getNumArgs == 1 &&
    binder[2].getNumArgs == 2 && binder[2][0].isToken ":" &&
    sourceName? input binder[1][0] == some name
  return binder[2][1]

private def writtenCarrierLevel? (input : Parser.InputContext) (env : Environment)
    (scope : Command.Scope) (type : Expr) (sort : Syntax) : Option Name := do
  guard <| sort.isOfKind ``Parser.Term.type && (sortHandler? env sort).isSome &&
    sort[1].getNumArgs == 1
  let level ← writtenLevel? input env scope sort[1][0] ")"
  guard <| type.equal (mkSort (.succ (.param level)))
  return level

private def writtenClassType? (input : Parser.InputContext) (env : Environment)
    (scope : Command.Scope) (carriers : NameMap (Expr × Level)) (names : Array Name)
    (params : Array Expr) (stx : Syntax) : Option Expr := do
  if let some (app, _) := explicitClassApp input env scope carriers names stx then return app
  let type ← sourceFieldType? input env scope carriers (names.zip params) stx
  let .const cls _ := type.getAppFn | none
  guard (isClass env cls)
  return type

-- The fresh placeholders are never unified. They serve only to compare the two written
-- telescopes with the kernel's parameter and constructor types, including dependencies.
private def structureParams? (input : Parser.InputContext) (env : Environment)
    (scope : Command.Scope)
    (binders : Array Syntax) (ind : InductiveVal) (ctor : ConstructorVal) :
    Option StructureParams := do
  guard <| binders.size == ind.numParams && ind.levelParams == ctor.levelParams
  let mut cls := ind.type
  let mut params : StructureParams := { ctorBody := ctor.type }
  for b in binders do
    let .forallE n ty body bi := cls | none
    let .forallE _ cty cbody _ := params.ctorBody | none
    guard <| ty.equal cty
    let x := mkFVar ⟨.num `param params.values.size⟩
    if bi.isInstImplicit then
      guard <| instanceBinder input n b && !params.names.contains n
      let expected ← writtenClassType? input env scope params.carriers
        params.names params.values b[2]
      guard <| ty.equal expected
    else
      guard <| bi == .default && !params.names.contains n
      let written ← writtenParameterType? input n b
      if let some level := writtenCarrierLevel? input env scope ty written then
        params := { params with carriers := params.carriers.insert n (x, .param level) }
      else
        let expected ← sourceFieldType? input env scope params.carriers
          (params.names.zip params.values) written
        guard (ty.equal expected)
    cls := body.instantiate1 x
    params := { params with
      names := params.names.push n
      values := params.values.push x
      ctorBody := cbody.instantiate1 x }
  guard cls.isSort
  return params

-- A projection may change the visibility of a class parameter, but may not introduce
-- more arguments or defaults here. The field expression supplies the whole domain.
private def checkedField? (input : Parser.InputContext) (env after : Environment)
    (scope : Command.Scope) (owner : Name)
    (params : StructureParams) (fields : Array (Name × Expr)) (field : Syntax) :
    Option (Name × Expr) := do
  guard <| field.isOfKind ``Parser.Command.structSimpleBinder && field.getNumArgs == 4
  let modifiers := field[0]
  let protectedField := !modifiers[3].isNone
  if protectedField then
    let #[visibility] := modifiers[3].getArgs | none
    guard <| visibility.isOfKind ``Parser.Command.«protected» &&
      visibility.getNumArgs == 1 && visibility[0].isToken "protected" &&
      plainModifiers (modifiers.setArg 3 (mkNullNode #[]))
  else guard (plainModifiers modifiers)
  unless field[3].isNone do
    let #[tac] := field[3].getArgs | none
    guard <| tac.isOfKind ``Parser.Term.binderTactic
  let name ← sourceName? input field[1]
  let sig := field[2]
  guard <| sig.isOfKind ``Parser.Command.optDeclSig && sig.getNumArgs == 2
  let mut changed := #[]
  for b in sig[0].getArgs do
    guard <| namedBinderInfo? b == some .default && b[1].getNumArgs == 1 && b[2].isNone
    let n ← sourceName? input b[1][0]
    guard <| !changed.contains n && params.carriers.contains n
    changed := changed.push n
  let some projection := after.checked.get.find? (owner ++ name) | none
  guard <| isProtected after projection.name == protectedField
  let mut projectionType := projection.type
  for n in params.names do
    let .forallE _ _ rest bi := projectionType | none
    -- In a class projection Lean makes dictionary parameters ordinary implicits.
    -- Only the final self binder supplies the instance being projected.
    let expected := if changed.contains n then BinderInfo.default
      else if n.hasMacroScopes && !isClass after owner then .instImplicit else .implicit
    guard (bi == expected)
    projectionType := rest
  let .forallE _ self _ selfInfo := projectionType | none
  guard <| self.isAppOf owner &&
    selfInfo == (if isClass after owner then .instImplicit else .default)
  let #[spec] := sig[1].getArgs | none
  guard <| spec.isOfKind ``Parser.Term.typeSpec && spec[0].isToken ":"
  let expected ← sourceFieldType? input env scope params.carriers
    (params.names.zip params.values ++ fields) spec[1]
  return (name, expected)

private def classResultMatches (input : Parser.InputContext) (env : Environment)
    (scope : Command.Scope) (spec : Syntax) (ind : InductiveVal) : Bool :=
  Id.run do
    if spec.isNone then return true
    let #[ty] := spec.getArgs | return false
    unless ty.isOfKind ``Parser.Term.typeSpec && ty[0].isToken ":" do return false
    if ty[1].isOfKind ``Parser.Term.type then
      unless (sortHandler? env ty[1]).isSome do return false
      let #[level] := ty[1][1].getArgs | return false
      let some levels := Parser.getParserCategory? env `level | return false
      unless level.isOfKind ``Parser.Level.max && level[0].isToken "max" &&
          (levels.tables.leadingTable.getD `max []).length == 1 &&
          (macroAttribute.getEntries env level.getKind).isEmpty do return false
      let mut result : Option Level := none
      for u in level[1].getArgs.reverse do
        let some n := writtenLevel? input env scope u "where" | return false
        result := some (result.elim (.param n) (.max (.param n) ·))
      return result.any fun u => ind.type.getForallBody == mkSort (.succ u)
    let some terms := Parser.getParserCategory? env `term | return false
    let kind := ``Parser.Term.prop
    return ind.type.getForallBody.isProp && ty.isOfKind ``Parser.Term.typeSpec &&
      ty[0].isToken ":" && ty[1].isOfKind kind && ty[1][0].isToken "Prop" &&
      (terms.tables.leadingTable.getD `Prop []).length == 1 &&
      (macroAttribute.getEntries env kind).isEmpty &&
      (Term.termElabAttribute.getEntries env kind).map (·.declName) == [`Lean.Elab.Term.elabProp]

-- A copied parent has no single constructor binder. Its independently checked projection
-- reconstructs all of its fields. Check that its result is precisely the written parent,
-- with the child's parameters in the correct positions, before admitting any copied field.
private def parentProjectionMatches (env : Environment) (ind : InductiveVal)
    (params : StructureParams) (parent : StructureParentInfo) (expected : Expr) : Bool := Id.run do
  let some ci := env.checked.get.find? parent.projFn | return false
  unless ci.levelParams == ind.levelParams do return false
  let mut ty := ci.type
  for x in params.values do
    let .forallE _ _ rest _ := ty | return false
    ty := rest.instantiate1 x
  let .forallE _ self result .instImplicit := ty | return false
  return self.equal (mkAppN (mkConst ind.name (ind.levelParams.map Level.param)) params.values) &&
    result.equal expected

/-- Certify a structure or class with fully applied class parents and explicitly typed fields.
The caller supplies the independent native inductive receipts for this very command. A
missing generated declaration or an unverified directive keeps the whole command open. -/
def checkedStructureOutputs? (input : Parser.InputContext) (before after : Command.State)
    (initial : Parser.ModuleParserState) (stx : Syntax) (obs : Observation)
    (receipts : Array OutputKey) : Option (Array Name) := do
  guard <| stx.isOfKind ``Parser.Command.declaration && stx.getNumArgs == 2 &&
    stx[1].isOfKind ``Parser.Command.«structure» &&
    !receipts.isEmpty && receipts.size == obs.outputs.size &&
    receipts.all (·.site == obs.site) && obs.outputs.all (fun n =>
      receipts.any fun key => key.declName == n)
  let decl := stx[1]
  let env := before.env
  let scope ← before.scopes.head?
  let pmctx : Parser.ParserModuleContext := ⟨env, scope.opts, scope.currNamespace, scope.openDecls⟩
  let asClass := decl[0][0].isToken "class"
  guard <| asClass || (decl[0][0].isToken "structure" && decl[3].isNone)
  guard <| after.infoState.enabled && (commandErrors after).isEmpty
  let #[(snapshot, _)] := after.infoState.trees.toArray.filterMap
    (inductiveSnapshot? input env.mainModule scope.currNamespace stx) | none
  let .ok delta := observe stx env after.env | none
  guard <| obs.site == delta.site && obs.outputs == delta.outputs
  guard <| scope.isPublic && !scope.isMeta && scope.varDecls.isEmpty &&
    scope.attrs.all (storedExpose ·.raw) && decl.getNumArgs == 6 && decl[1][1].isNone &&
    decl[5][0].isNone && structureModifiers input pmctx stx[0] && originalTokens input stx &&
    trustedDeclarationHandlers env
  let first := if !stx[0][0].isNone then Name.mkSimple "/--"
    else if !stx[0][1].isNone then Name.mkSimple "@[" else if asClass then `class else `structure
  guard <| uniqueCommandParse first input pmctx initial stx
  let name := scope.currNamespace ++ (← sourceName? input decl[1][0])
  guard <| obs.outputs.contains name && isClass after.env name == asClass &&
    isClass snapshot name == asClass
  let some (.inductInfo ind) := after.env.checked.get.find? name | none
  let some (.ctorInfo ctor) := after.env.checked.get.find? (name ++ `mk) | none
  guard <| ind.ctors == [ctor.name] && !ind.isRec && ind.numIndices == 0 &&
    classResultMatches input env scope decl[2][1] ind
  let params ← structureParams? input env scope decl[2][0].getArgs ind ctor
  let info ← getStructureInfo? after.env name
  let bases ← if decl[3].isNone then pure #[] else do
    let #[parents] := decl[3].getArgs | none
    guard <| parents.isOfKind ``Parser.Command.extends && parents[2].isNone
    pure parents[1].getSepArgs
  guard <| bases.size == info.parentInfo.size
  let mut fields := #[]
  let mut body := params.ctorBody
  let mut copied := false
  for base in bases, parent in info.parentInfo do
    guard <| base.isOfKind ``Parser.Command.structParent && base[0].isNone &&
      isClass env parent.structName && obs.outputs.contains parent.projFn
    let expected ← writtenClassType? input env scope params.carriers
      params.names params.values base[1]
    guard <| expected.isAppOf parent.structName
    unless parent.subobject do
      guard <| decl[4].isNone && parentProjectionMatches after.env ind params parent expected
      copied := true
      continue
    guard (!copied)
    let .forallE n ty rest .instImplicit := body | none
    guard <| ty.equal expected && parent.projFn == name ++ n
    let x := mkFVar ⟨.num `field fields.size⟩
    fields := fields.push (n, x)
    body := rest.instantiate1 x
  let whereStx := decl[4]
  if copied then
    for field in info.fieldNames[fields.size:] do
      let .forallE n _ rest _ := body | none
      guard <| field == n && obs.outputs.contains (name ++ n) &&
        info.parentInfo.any (fun p => !p.subobject && (findField? env p.structName n).isSome)
      let x := mkFVar ⟨.num `field fields.size⟩
      fields := fields.push (n, x)
      body := rest.instantiate1 x
  unless whereStx.isNone do
    guard <| whereStx[0].isToken "where" && whereStx[1].isNone &&
      whereStx[2].isOfKind ``Parser.Command.structFields
    for field in whereStx[2][0].getArgs do
      let (fieldName, expected) ← checkedField? input env after.env scope name params fields field
      -- SizeOf ignores function-valued fields, except for Unit arrows. Other fields
      -- introduce further SizeOf and addition queries, not handled by this route.
      unless asClass do
        guard <| expected.isForall &&
          !(expected.isArrow && expected.bindingDomain!.isConstOf ``Unit)
      let .forallE n ty rest .default := body | none
      guard <| fieldName == n
      if field[3].isNone then guard (ty.equal expected)
      else
        -- The tactic here is quoted, not run. The inductive producer must have
        -- witnessed the quotation itself. Each later invocation has its own obligations.
        let payload := mkAutoParamFnOfProjFn (name ++ n)
        guard <| obs.outputs.contains payload && ty.isAppOfArity ``autoParam 2 &&
          ty.appArg!.isConstOf payload && ty.appFn!.appArg!.equal expected
      let x := mkFVar ⟨.num `field fields.size⟩
      fields := fields.push (n, x)
      body := rest.instantiate1 x
  guard <| fields.map (·.1) == info.fieldNames &&
    body.equal (mkAppN (mkConst name (ind.levelParams.map Level.param)) params.values)
  return obs.outputs

private structure PredicateParams where
  names : Array Name := #[]
  values : Array Expr := #[]
  carriers : NameMap (Expr × Level) := {}
  domains : Array Expr := #[]
  modes : Array BinderInfo := #[]
  result : Expr

-- Instantiate each kernel binder with a distinct placeholder so that its
-- dependencies can be compared with the closed source telescope.
private def predicateParams? (input : Parser.InputContext) (env : Environment)
    (scope : Command.Scope) (binders : Array Syntax) (ind : InductiveVal) :
    Option PredicateParams := do
  guard <| binders.size == ind.numParams
  let mut params : PredicateParams := { result := ind.type }
  for binder in binders do
    let .forallE name domain rest mode := params.result | none
    let x := mkFVar ⟨.num `param params.values.size⟩
    let mut carriers := params.carriers
    if mode == .instImplicit then
      guard <| instanceBinder input name binder && !params.names.contains name
      let expected ← writtenClassType? input env scope carriers params.names params.values binder[2]
      guard <| domain.equal expected
    else
      guard <| mode == .default && !params.names.contains name
      let written ← writtenParameterType? input name binder
      let u ← writtenCarrierLevel? input env scope domain written
      carriers := carriers.insert name (x, .param u)
    params := {
      carriers
      names := params.names.push name
      values := params.values.push x
      domains := params.domains.push domain
      modes := params.modes.push mode
      result := rest.instantiate1 x }
  return params

private def predicateType? (input : Parser.InputContext) (env : Environment) (scope : Command.Scope)
    (params : PredicateParams) (sig : Syntax) : Option Expr := do
  guard <| sig.isOfKind ``Parser.Command.optDeclSig && sig.getNumArgs == 2
  let #[spec] := sig[1].getArgs | none
  guard <| spec.isOfKind ``Parser.Term.typeSpec && spec.getNumArgs == 2 && spec[0].isToken ":"
  sourceFieldType? input env scope params.carriers (params.names.zip params.values) spec[1]

private def predicateConstructor? (input : Parser.InputContext) (env : Environment)
    (scope : Command.Scope)
    (ind : InductiveVal) (params : PredicateParams) (actual : ConstructorVal)
    (written : Syntax) : Option Unit := do
  guard <| written.isOfKind ``Parser.Command.ctor && written.getNumArgs == 5 &&
    written[0].isNone && written[1].isToken "|" && plainModifiers written[2]
  let short ← sourceName? input written[3]
  guard <| actual.induct == ind.name && actual.name == ind.name ++ short &&
    actual.levelParams == ind.levelParams && actual.numParams == ind.numParams
  let sig := written[4]
  -- The type contains the entire constructor telescope. Native binders can carry
  -- defaults or change how an existing header parameter is bound.
  guard sig[0].isNone
  let self := mkConst ind.name (ind.levelParams.map Level.param)
  let ctorParams := { params with
    names := params.names.push (.mkSimple ind.name.getString!)
    values := params.values.push self }
  let expected ← predicateType? input env scope ctorParams sig
  guard <| expected.getNumHeadForalls == actual.numFields &&
    (expected.find? fun e => e.isConstOf ``optParam || e.isConstOf ``autoParam).isNone
  let result := expected.getForallBody
  guard <| result.getAppFn.equal self && result.getAppNumArgs == ind.numParams + ind.numIndices &&
    result.getAppArgs.extract 0 ind.numParams == params.values
  let mut ty := actual.type
  for name in params.names, x in params.values, domain in params.domains, mode in params.modes do
    let .forallE n d rest bi := ty | none
    guard <| n == name && d.equal domain &&
      bi == (if mode == .instImplicit then .instImplicit else .implicit)
    ty := rest.instantiate1 x
  guard <| ty.equal expected

/-- Certify a native nonrecursive indexed proposition with fully specified constructor types.
The caller supplies the independent native inductive receipts for this command. -/
def checkedPredicateOutputs? (input : Parser.InputContext) (before after : Command.State)
    (initial : Parser.ModuleParserState) (stx : Syntax) (obs : Observation)
    (receipts : Array OutputKey) : Option (Array Name) := do
  let kind := ``Parser.Command.«inductive»
  guard <| stx.isOfKind ``Parser.Command.declaration && stx.getNumArgs == 2 &&
    stx[1].isOfKind kind && receipts.size == obs.outputs.size &&
    receipts.all (·.site == obs.site) && obs.outputs.all (fun n =>
      receipts.any fun key => key.declName == n)
  let decl := stx[1]
  let env := before.env
  let scope ← before.scopes.head?
  let pmctx : Parser.ParserModuleContext := ⟨env, scope.opts, scope.currNamespace, scope.openDecls⟩
  guard <| after.infoState.enabled && (commandErrors after).isEmpty
  let #[(snapshot, _)] := after.infoState.trees.toArray.filterMap
    (inductiveSnapshot? input env.mainModule scope.currNamespace stx) | none
  let .ok delta := observe stx env after.env | none
  guard <| obs.site == delta.site && obs.outputs == delta.outputs
  guard <| scope.isPublic && !scope.isMeta && scope.varDecls.isEmpty &&
    scope.attrs.all (storedExpose ·.raw) && plainModifiers stx[0] && originalTokens input stx &&
    decl.getNumArgs == 7 && decl[0].isToken "inductive" && decl[1][1].isNone &&
    decl[3][0].isToken "where" && decl[5].isNone &&
    decl[6].isOfKind ``Parser.Command.optDeriving && decl[6][0].isNone &&
    trustedDeclarationHandlers env && (macroAttribute.getEntries env kind).isEmpty
  let [handler] := Command.inductiveElabAttr.getEntries env kind | none
  guard <| handler.isBuiltin && handler.declName == `Lean.Elab.Command.elabInductiveCommand
  let first := if stx[0][0].isNone then `inductive else Name.mkSimple "/--"
  guard <| uniqueCommandParse first input pmctx initial stx
  let name := scope.currNamespace ++ (← sourceName? input decl[1][0])
  guard <| obs.outputs.contains name && !isClass after.env name && !isClass snapshot name
  let some (.inductInfo ind) := after.env.checked.get.find? name | none
  guard <| !ind.isUnsafe && !ind.isNested && !ind.isRec && ind.numIndices > 0 &&
    ind.type.getForallBody.isProp && !ind.ctors.isEmpty &&
    ind.ctors.length == decl[4].getArgs.size && ind.levelParams.all scope.levelNames.contains
  let sig := decl[2]
  let params ← predicateParams? input env scope sig[0].getArgs ind
  let expected ← predicateType? input env scope params sig
  guard <| expected.equal params.result
  for ctor in ind.ctors.toArray, written in decl[4].getArgs do
    let some (.ctorInfo actual) := after.env.checked.get.find? ctor | none
    predicateConstructor? input env scope ind params actual written
  return obs.outputs

private def checkTelescope (input : Parser.InputContext) (env : Environment)
    (before after : Command.Scope) (binders : Array Syntax) (wrapped : Bool)
    (infos : Array TermInfo) : Option Unit := do
  guard <| binders.size == after.varDecls.size
  let mut used := before.levelNames
  let mut ids := #[]
  let mut locals : NameMap (Expr × Level) := {}
  let mut carriers : NameMap (Expr × Level) := {}
  let mut expected : Array ExpectedBinderInfo := #[]
  for b in binders, stored in after.varDecls do
    let bi ←
      if b.isOfKind ``Parser.Term.instBinder && b.getNumArgs == 4 then pure BinderInfo.instImplicit
      else namedBinderInfo? b
    let sort := if bi.isInstImplicit then b[2] else b[2][1]
    let storedSort := if bi.isInstImplicit then stored.raw[2] else stored.raw[2][1]
    guard <| mapBinderType stored.raw (fun _ => sort) == b
    if wrapped then
      guard <| storedSort.isOfKind ``Parser.Term.explicit && storedSort.getNumArgs == 2 &&
        storedSort[0].isToken "@" &&
        storedSort[1].isOfKind `Mathlib.Elab.OperatorTree.checkedSubRoot &&
        storedSort[1].getArgs == #[sort, .missing]
    else guard <| storedSort == sort
    if bi.isInstImplicit then
      let (value, terms) ← explicitClassApp input env before carriers ids sort
      expected := wrapBinderInfos expected storedSort wrapped value ++ terms
      let binderInfo ← infos[expected.size]?
      let id ← if b[1].isNone then do
          guard <| binderInfo.stx.isIdent && binderInfo.stx.getId.hasMacroScopes &&
            binderInfo.stx.getId.eraseMacroScopes == `inst && binderInfo.stx.getRange?.isNone
          pure binderInfo.stx
        else do
          guard <| b[1].getNumArgs == 2 && b[1][1].isToken ":"
          let name ← sourceName? input b[1][0]
          guard (!ids.contains name)
          pure b[1][0]
      ids := ids.push (if b[1].isNone then .anonymous else id.getId)
      expected := expected.push ⟨id, value, .anonymous, some bi⟩
      continue
    guard <| b[2].getNumArgs == 2 && b[2][0].isToken ":" && !b[1].getArgs.isEmpty
    let terms ← Parser.getParserCategory? env `term
    let closeTk := if bi.isImplicit then "}" else ")"
    guard <| (terms.tables.leadingTable.getD (.mkSimple closeTk) []).isEmpty &&
      (terms.tables.trailingTable.getD (.mkSimple closeTk) []).isEmpty
    for id in b[1].getArgs do
      let name ← sourceName? input id
      guard <| !ids.contains name
      let checked ← checkedBinderType input env before locals ids used closeTk sort
      ids := ids.push name
      used := checked.usedLevels
      expected := wrapBinderInfos expected storedSort wrapped checked.value ++ checked.terms
      let binder : ExpectedBinderInfo := ⟨id, checked.value, .anonymous, some bi⟩
      let actual ← infos[expected.size]?
      guard (binder.matches actual)
      if let .sort level := checked.value then
        locals := locals.insert name (actual.expr, level)
        if let .succ u := level then
          carriers := carriers.insert name (actual.expr, u)
      expected := expected.push binder
  guard <| after.varUIds.all Name.hasMacroScopes &&
    after.varUIds.map Name.eraseMacroScopes == ids && expected.size == infos.size
  for e in expected, i in infos do guard (e.matches i)

private def sameScopeExceptVarDecls (before after : Command.Scope) : Bool :=
  before.header == after.header && before.opts == after.opts &&
    before.currNamespace == after.currNamespace && before.openDecls == after.openDecls &&
    before.levelNames == after.levelNames && before.varUIds == after.varUIds &&
    before.includedVars == after.includedVars && before.omittedVars == after.omittedVars &&
    before.isNoncomputable == after.isNoncomputable && before.isPublic == after.isPublic &&
    before.isMeta == after.isMeta && before.attrs == after.attrs

-- Native reclassification splits each affected binder group into singleton binders. The old
-- identifiers and type syntax are spliced into them, retaining the order and internal IDs.
private def checkReclassification (input : Parser.InputContext) (before after : Command.Scope)
    (stx : Syntax) : Option Unit := do
  let updates := stx[1].getArgs
  guard <| !updates.isEmpty && sameScopeExceptVarDecls before after
  let mut changes : NameMap BinderInfo := {}
  for update in updates do
    let bi ← namedBinderInfo? update
    -- With no type or default, the operator policy has no subterm to wrap.
    guard <| originalTokens input update && update[2].isNone && !update[1].getArgs.isEmpty
    for id in update[1].getArgs do
      let name ← sourceName? input id
      guard (!(changes.contains name))
      changes := changes.insert name bi
  let mut idx := 0
  for stored in before.varDecls do
    let b := stored.raw
    let ids := b[1].getArgs
    if (namedBinderInfo? b).isSome && ids.any (fun id => changes.contains id.getId) then
      let bi ← namedBinderInfo? b
      guard <| b[2].getNumArgs == 2 && b[2][0].isToken ":"
      for id in ids do
        let name ← sourceName? input id
        let newBi := (changes.find? name).getD bi
        if changes.contains name then
          guard (newBi != bi)
          changes := changes.erase name
        let updated ← after.varDecls[idx]?
        let b' := updated.raw
        guard <| namedBinderInfo? b' == some newBi &&
          b'[1].getNumArgs == 1 && b'[1][0].eqWithInfo id &&
          b'[2].getNumArgs == 2 && b'[2][0].isToken ":" && b'[2][1].eqWithInfo b[2][1]
        idx := idx + 1
    else
      let updated ← after.varDecls[idx]?
      guard (updated.raw.eqWithInfo b)
      idx := idx + 1
  guard <| changes.isEmpty && idx == after.varDecls.size

/-- Verify native universe declarations and variable commands with a fully determined telescope:
sort binders, values of earlier carrier types, nondependent arrows, and explicit applications
whose arguments and universes determine the result. Instance binders require class heads with
all carrier arguments written.
This includes explicit/implicit reclassification of previously declared named variables. Earlier
stored binders are checked again against the present scope's actual elaboration. A receipt for this
command gives no verdict for a subsequent declaration using its variables. -/
def isPureBinderCommand (input : Parser.InputContext) (before after : Command.State)
    (stx : Syntax) : Bool := (Option.isSome <| do
      let isUniverse := stx.isOfKind ``Parser.Command.«universe»
      guard <| isUniverse || stx.isOfKind ``Parser.Command.«variable»
      let env := before.env
      let cat ← Parser.getParserCategory? env `command
      let keyword := if isUniverse then "universe" else "variable"
      guard <| (stx.getHeadInfo matches .original ..) && stx.getNumArgs == 2 &&
        stx[0].isToken keyword && originalTokens input stx[0] && stx[1].isOfKind nullKind &&
        cat.tables.leadingParsers.isEmpty && cat.tables.trailingParsers.isEmpty &&
        (cat.tables.leadingTable.getD (.mkSimple keyword) []).length == 1 &&
        after.infoState.enabled && env.mainModule == after.env.mainModule &&
        (macroAttribute.getEntries env stx.getKind).isEmpty && (commandErrors after).isEmpty
      for (key, entries) in cat.tables.trailingTable do guard (key == `in && entries.length == 1)
      let handlers := (Command.commandElabAttribute.getEntries env stx.getKind).map fun handler =>
        (handler.declName, handler.isBuiltin)
      let wrapped := handlers ==
        [(`Mathlib.OperatorPolicy.elabVariable, false), (``Command.elabVariable, true)]
      let handler ← if isUniverse then do
          guard (handlers == [(``Command.elabUniverse, true)])
          pure ``Command.elabUniverse
        else if wrapped then pure `Mathlib.OperatorPolicy.elabVariable
        else do
          guard (handlers == [(``Command.elabVariable, true)])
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
        let unwrapped := fun (scope : Command.Scope) =>
          scope.varDecls.map fun binder =>
            if wrapped then mapBinderType binder.raw (·[1][0]) else binder.raw
        -- runTermElabM re-elaborates the inherited telescope after applying annotation updates.
        let binders ← if b.varUIds == a.varUIds then do
            checkReclassification input b a stx
            guard <| (before.scopes.tail.zip after.scopes.tail).all (fun (prior, current) =>
              sameScopeExceptVarDecls prior current &&
              prior.varDecls.size == current.varDecls.size &&
              (prior.varDecls.zip current.varDecls).all (fun (p, c) => p.raw.eqWithInfo c.raw))
            pure (unwrapped a)
          else do
            guard <| b.levelNames == a.levelNames && !stx[1].getArgs.isEmpty &&
              a.varDecls.extract 0 b.varDecls.size == b.varDecls &&
              a.varUIds.extract 0 b.varUIds.size == b.varUIds
            pure (unwrapped b ++ stx[1].getArgs)
        checkTelescope input env b a binders wrapped infos)

private def sectionTransition (before after : Command.Scope) (nc expose : Bool) : Bool := Id.run do
  let attrsMatch := if expose then
    after.attrs.getLast?.any fun attr =>
      after.attrs == before.attrs ++ [attr] && storedExpose attr.raw
  else after.attrs == before.attrs
  return attrsMatch &&
    after.header.isEmpty && after.currNamespace == before.currNamespace &&
    after.openDecls == before.openDecls && after.opts == before.opts &&
    after.isPublic == (before.isPublic || expose) && after.isMeta == before.isMeta &&
    after.isNoncomputable == (before.isNoncomputable || nc) &&
    after.levelNames == before.levelNames && after.varUIds == before.varUIds &&
    after.varDecls == before.varDecls && after.includedVars == before.includedVars &&
    after.omittedVars == before.omittedVars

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

/-- Recognize bare `noncomputable section`, `@[expose] public [noncomputable] section` and
successful stock `assert_not_exists` directives. The caller also checks the declaration delta. -/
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
  let (first, nc, expose) ← match stx with
    | `(command| noncomputable section) => pure (`noncomputable, true, false)
    | `(command| @[expose] public section) => pure (.mkSimple "@[", false, true)
    | `(command| @[expose] public noncomputable section) => pure (.mkSimple "@[", true, true)
    | _ => return false
  let pmctx : Parser.ParserModuleContext :=
    ⟨before.env, prior.opts, prior.currNamespace, prior.openDecls⟩
  return after.scopes.length == before.scopes.length + 1 &&
    uniqueNativeSection first input pmctx initial stx &&
    sectionTransition prior current nc expose

/-- Attach the command identity to kernel names checked under this observation. -/
def Observation.receipts (obs : Observation) (names : Array Name) : Array OutputKey :=
  names.map (⟨obs.site, ·⟩)

/-- The expected producer records for all outputs at this occurrence. -/
def Observation.outputKeys (obs : Observation) : Array OutputKey :=
  obs.receipts obs.outputs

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
