/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Lean.Elab.Command
meta import Lean.Elab.DeclModifiers
meta import Lean.Elab.DeclarationRange
meta import Lean.Meta.Check
meta import Lean.PrettyPrinter.Formatter
meta import Lean.PrettyPrinter.Parenthesizer
meta import Lean.Util.Sorry
import Mathlib.Init

/-!
# Fully specified theorem declarations

`explicit_theorem` uses Lean's command dispatch, doc-comment parser and declaration identifier.
The telescope, statement and proof use a fixed token table and a closed grammar. Juxtaposition
applies a function to exactly the written arguments. Global constants are specified by their
kernel names and universe arguments. Local `let x := value;` abbreviations expand within the
telescope. The command ends at `end_theorem`. No term parser, term elaborator, coercion or
instance search supplies any part of the resulting declaration. In a proof, or in the signature
of a private theorem, `private Fully.Qualified.helper` names exactly the private declaration
with that user name in this module.
-/

public meta section

namespace Mathlib.Elab.PriorityIndependent.ExplicitTheorems

open Lean Elab Command

/-- Declaration produced by a successfully kernel-checked explicit theorem command. -/
structure CheckedTheorem where
  /-- Kernel name of the theorem added by this command. -/
  declaration : Name
  /-- First UTF-8 byte of the theorem's written name in the frontend input. -/
  startByte : Nat
  /-- Byte immediately after the theorem's written name. -/
  endByte : Nat
  /-- Complete statement, including its telescope, checked against the kernel declaration. -/
  type : Expr
  /-- Proof term checked against both the statement and the proof stored by the kernel. -/
  value : Expr
  /-- Universe parameter names in their declared order. -/
  levelParams : List Name
  deriving Inhabited

private initialize theoremExt : EnvExtension (Array CheckedTheorem) ←
  registerEnvExtension (pure #[])

/-- Theorems checked in this environment. Compiled imports do not restore these entries. -/
def checkedTheorems (env : Environment) : Array CheckedTheorem := theoremExt.getState env

private partial def bodyFn : Parser.ParserFn := fun c start => Id.run do
  let mut s := start
  repeat
    if c.atEnd s.pos then return s.mkError "end_theorem"
    s := Parser.tokenFn [] c s
    if s.hasError then return s
    let token := s.stxStack.back
    if token.isToken "end_theorem" then
      return s.mkNode nullKind start.stackSize
  return s

private def bodyTokens : Parser.TokenTable :=
  ["(", ")", "[", "]", "{", "}", "⦃", "⦄", ".", ".{", ",", ":", ":=", "=>", ";", "+", "@",
   "Prop", "Sort", "Type", "fun", "let", "private", "end_theorem"].foldl
    (fun table token => table.insert token token) {}

/-- Use Lean's lexical rules with only the theorem body's delimiters and keywords. -/
def explicitBody : Parser.Parser where
  fn := Parser.adaptUncacheableContextFn (fun c => { c with tokens := bodyTokens }) fun c s =>
    -- The stock cache keys tokens by byte offset. Keep neither ambient lookahead in the body
    -- nor private token kinds in the enclosing command parser's cache.
    let fresh := (Parser.initCacheForInput c.inputString).tokenCache
    let r := bodyFn c { s with cache.tokenCache := fresh }
    { r with cache.tokenCache := s.cache.tokenCache }

open PrettyPrinter.Formatter Syntax.MonadTraverser in
/-- Format the original identifiers and delimiters of the explicit theorem body in order. -/
@[combinator_formatter explicitBody] def explicitBody.formatter : PrettyPrinter.Formatter := do
  let body ← getCur
  visitArgs <| body.getArgs.size.forM fun _ _ => do
    if let .ident info raw .. := ← getCur then
      pushToken info raw.toString true
      goLeft
    else
      visitAtom .anonymous

/-- Treat the token-delimited theorem body as one unit in the enclosing command grammar. -/
@[combinator_parenthesizer explicitBody] def explicitBody.parenthesizer :
    PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.visitToken

/-- A kernel-checked theorem with explicitly supplied universe and term arguments. -/
syntax (name := explicitTheorem) "explicit_theorem " (docComment)? ident explicitBody : command

/-- The source identifier bearing the obligation for this command. -/
def checkedTheoremSite? (stx : Syntax) : Option Syntax := do
  guard <| stx.isOfKind ``explicitTheorem && stx.getNumArgs == 4
  guard <| stx[0].isToken "explicit_theorem" && stx[2].isIdent
  guard <| (stx[0].getHeadInfo matches .original ..) && (stx[2].getHeadInfo matches .original ..)
  guard <| stx[3].getNumArgs > 0 && stx[3].getArgs.all (fun t => t.getHeadInfo matches .original ..)
  guard <| stx[3].getArgs.back!.isToken "end_theorem"
  if let some doc := stx[1].getArgs[0]? then
    guard <| doc[1].isAtom && (doc.getHeadInfo matches .original ..)
  return stx[2]

/-- Require the sole command parser and handler and the closed token grammar. -/
def hasTrustedTheoremDispatch (env : Environment) (stx : Syntax) : Bool := Id.run do
  unless (checkedTheoremSite? stx).isSome do return false
  let some cat := Parser.getParserCategory? env `command | return false
  unless cat.kinds.contains ``explicitTheorem &&
      cat.tables.leadingParsers.isEmpty && cat.tables.trailingParsers.isEmpty &&
      (cat.tables.leadingTable.getD `explicit_theorem []).length == 1 do return false
  for (token, parsers) in cat.tables.trailingTable do
    unless token == `in && parsers.length == 1 do return false
  return (macroAttribute.getEntries env stx.getKind).isEmpty &&
    (commandElabAttribute.getEntries env stx.getKind).map (·.declName) ==
      [`Mathlib.Elab.PriorityIndependent.ExplicitTheorems.elabExplicitTheorem]

private abbrev Read := StateT (List Syntax) (Except String)

private def nextToken : Read Syntax := do
  let t :: ts ← get | throw "unexpected end of explicit theorem"
  set ts
  return t

private def takeToken (token : String) : Read Bool := do
  let t :: ts ← get | return false
  unless t.isToken token do return false
  set ts
  return true

private def expectToken (token : String) : Read Unit := do
  unless ← takeToken token do throw s!"expected '{token}'"

private def binderName : Read Name := do
  let t ← nextToken
  unless t.isIdent && t.getId.isAtomic do throw "expected a local binder name"
  return t.getId

private def universes : Read (List Name) := do
  unless ← takeToken ".{" do return []
  let mut names := [← binderName]
  while ← takeToken "," do
    let name ← binderName
    if names.contains name then throw s!"repeated universe parameter '{name}'"
    names := name :: names
  expectToken "}"
  return names.reverse

private structure Context where
  env : Environment
  levels : List Name
  allowPrivate : Bool
  locals : List (Name × Expr) := []

private def Context.bind (ctx : Context) (name : Name) : Context :=
  { ctx with locals := (name, .bvar 0) :: ctx.locals.map fun (n, e) => (n, e.liftLooseBVars 0 1) }

private partial def level (ctx : Context) : Read Level := do
  if ← takeToken "(" then
    let op := (← get).head?
    let isOp := fun (t : Syntax) (s : String) =>
      t.isToken s || (t.isIdent && t.getId == .mkSimple s)
    let result ← if op.any (fun t => isOp t "max" || isOp t "imax") then do
      let tok ← nextToken
      let left ← level ctx
      let right ← level ctx
      pure <| if isOp tok "max" then .max left right else .imax left right
    else do
      let base ← level ctx
      expectToken "+"
      let some n := (← nextToken).isNatLit? | throw "expected a universe offset"
      pure (base.addOffset n)
    expectToken ")"
    return result
  let tok ← nextToken
  if let some n := tok.isNatLit? then return Level.zero.addOffset n
  if tok.isIdent && ctx.levels.contains tok.getId then return .param tok.getId
  throw "expected a declared universe parameter or numeral"

private def constantLevels (ctx : Context) : Read (List Level) := do
  unless ← takeToken ".{" do return []
  let mut levels := [← level ctx]
  while ← takeToken "," do levels := (← level ctx) :: levels
  expectToken "}"
  return levels.reverse

private def startsAtom (t : Syntax) : Bool :=
  t.isIdent || ["(", "Type", "Sort", "Prop", "fun", "@", "private"].any t.isToken

mutual
  private partial def expression (ctx : Context) : Read Expr := do
    let mut fn ← atom ctx
    while (← get).head?.any startsAtom do fn := .app fn (← atom ctx)
    return fn

  private partial def atom (ctx : Context) : Read Expr := do
    if ← takeToken "(" then
      let e ← expression ctx
      expectToken ")"
      return e
    if ← takeToken "Type" then return .sort (.succ (← level ctx))
    if ← takeToken "Sort" then return .sort (← level ctx)
    if ← takeToken "Prop" then return .sort .zero
    if ← takeToken "fun" then
      let name ← binderName
      expectToken ":"
      let ty ← expression ctx
      expectToken "=>"
      return .lam name ty (← expression (ctx.bind name)) .default
    discard <| takeToken "@"
    let isPrivate ← takeToken "private"
    if isPrivate && !ctx.allowPrivate then
      throw "a public theorem signature cannot reference a private declaration"
    let tok ← nextToken
    unless tok.isIdent do throw "expected an explicit expression"
    let name := tok.getId
    let ls ← constantLevels ctx
    unless isPrivate do
      if let some (_, value) := ctx.locals.find? (·.1 == name) then
        unless ls.isEmpty do throw "a local name cannot take universes"
        return value
    let exactName := if isPrivate then mkPrivateNameCore ctx.env.mainModule name else name
    let env := if isPrivate then ctx.env.setExporting false else ctx.env
    let some info := env.find? exactName | throw s!"unknown exact constant '{exactName}'"
    if isPrivateName info.name && !ctx.allowPrivate then
      throw "a public theorem signature cannot reference a private declaration"
    unless info.levelParams.length == ls.length do
      throw s!"expected {info.levelParams.length} universe arguments for '{name}'"
    return .const exactName ls
end

private partial def declarationBody (ctx : Context) : Read (Expr × Expr × List Expr) := do
  if ← takeToken "let" then
    let name ← binderName
    expectToken ":="
    let value ← expression ctx
    expectToken ";"
    let (type, proof, abbrevs) ← declarationBody { ctx with locals := (name, value) :: ctx.locals }
    return (type, proof, value :: abbrevs)
  let token := (← get).head?
  for (left, right, bi) in [("(", ")", BinderInfo.default), ("{", "}", .implicit),
      ("[", "]", .instImplicit), ("⦃", "⦄", .strictImplicit)] do
    if token.any (·.isToken left) then
      discard nextToken
      let name ← binderName
      expectToken ":"
      let ty ← expression ctx
      expectToken right
      let (statement, proof, abbrevs) ← declarationBody (ctx.bind name)
      return (.forallE name ty statement bi, .lam name ty proof bi, abbrevs.map (.lam name ty · bi))
  expectToken ":"
  let statement ← expression ctx
  expectToken ":="
  let proof ← expression { ctx with allowPrivate := true }
  return (statement, proof, [])

/-- Construct the statement and proof from the written telescope and record the checked theorem. -/
@[command_elab explicitTheorem] def elabExplicitTheorem : CommandElab := fun stx => do
  let some id := checkedTheoremSite? stx | throwError "expected an original explicit theorem"
  unless hasTrustedTheoremDispatch (← getEnv) stx do
    throwError "priority-independent theorem: unsupported command dispatch"
  let scope ← getScope
  if scope.isMeta then throwError "priority-independent theorem: expected a non-meta section"
  let saved ← get
  try withExporting (isExporting := scope.isPublic) do
    let (name, _) ← mkDeclName (← getCurrNamespace) {} id.getId
    let env ← getEnv
    let input := stx[3].getArgs.pop.toList
    let parse : Read (List Name × Expr × Expr × List Expr) := do
      let levels ← universes
      let (type, value, abbrevs) ←
        declarationBody { env, levels, allowPrivate := isPrivateName name }
      unless (← get).isEmpty do throw "unexpected tokens after the theorem proof"
      return (levels, type, value, abbrevs)
    let (levels, type, value, abbrevs) ← match parse.run input with
      | .ok (result, _) => pure result
      | .error msg => throwErrorAt stx[3] "priority-independent theorem: {msg}"
    unless !type.hasLooseBVars && !value.hasLooseBVars && !type.hasSorry && !value.hasSorry do
      throwError "priority-independent theorem: incomplete statement or proof"
    liftCoreM <| Meta.MetaM.run' <| Meta.withTransparency .all do
      -- Abbreviations may be unused, so checking the expanded theorem alone does not check them.
      for abbrevValue in abbrevs do
        if abbrevValue.hasSorry then
          throwError "priority-independent theorem: recovered abbreviation"
        Meta.check abbrevValue
      Meta.check type
      unless ← Meta.isProp type do throwError "priority-independent theorem: expected a proposition"
      withoutExporting do
        Meta.check value
        unless ← Meta.isDefEq (← Meta.inferType value) type do
          throwError "priority-independent theorem: proof has a different type"
    let opts := debug.skipKernelTC.set (Elab.async.set (← getOptions) false) false
    liftCoreM <| withOptions (fun _ => opts) <|
      addDecl <| .thmDecl {
      name, levelParams := levels, type, value }
    let some (.thmInfo actual) := (← getEnv).checked.get.find? name |
      throwError "priority-independent theorem: missing kernel theorem"
    unless actual.levelParams == levels && actual.type.equal type && actual.value.equal value do
      throwError "priority-independent theorem: kernel declaration differs from the source"
    if let some doc := stx[1].getArgs[0]? then
      addDocStringCore name (← getDocStringText ⟨doc⟩)
    addDeclarationRangesFromSyntax name stx id
    let some range := id.getRange? | throwError "priority-independent theorem: missing name range"
    modifyEnv fun e => theoremExt.modifyState e
      (·.push ⟨name, range.start.byteIdx, range.stop.byteIdx, type, value, levels⟩)
  catch ex =>
    set saved
    throw ex

end Mathlib.Elab.PriorityIndependent.ExplicitTheorems
