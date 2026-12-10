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
public meta import Lean.Meta.Tactic.Simp.Attr
public meta import Lean.Meta.DiscrTree.Util
meta import Lean.Meta.Eqns
public meta import Lean.Compiler.NoncomputableAttr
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

`explicit_theorem @[simp]` applies the stock global simp attribute with its default settings.
`explicit_instance` declares a proof of a class in `Prop` and registers it as a global instance
at the stock default priority. Both commands use the same written telescope and proof.
`explicit_instance noncomputable` constructs a data instance from its fully written value with
the native instance-reducible status and no generated executable code.
-/

public meta section

namespace Mathlib.Elab.PriorityIndependent.ExplicitTheorems

open Lean Elab Command

/-- Registration requested at the declaration site and verified in the native environment. -/
structure AttributeReceipt where
  /-- Canonical registered attribute name. -/
  attributeName : Name
  /-- Reference of the attribute implementation installed by Lean. -/
  handler : Name
  /-- Priority observed in the native registration. -/
  priority : Nat
  /-- Class head for an instance registration. -/
  className? : Option Name
  deriving Inhabited

/-- Declaration produced by a kernel-checked explicit theorem or instance command. -/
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
  /-- Native registration resulting from this source declaration, if one was requested. -/
  registration? : Option AttributeReceipt := none
  /-- Whether the written declaration produces a noncomputable instance of a data class. -/
  noncomputableInstance : Bool := false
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
syntax (name := explicitTheorem)
  "explicit_theorem " (docComment)? ("@[" &"simp" "]")? ident explicitBody : command

/-- A fully specified proof instance or noncomputable data instance at default global priority. -/
syntax (name := explicitInstance)
  "explicit_instance " ("noncomputable ")? (docComment)? ident explicitBody : command

/-- Whether the source explicitly requests a noncomputable data instance. -/
def isNoncomputableInstance (stx : Syntax) : Bool :=
  stx.isOfKind ``explicitInstance && !stx[1].getArgs.isEmpty

private def docSyntax (stx : Syntax) : Syntax :=
  if stx.isOfKind ``explicitInstance then stx[2] else stx[1]

/-- Attribute selected by the literal command syntax at a recognized theorem site. -/
def expectedAttribute? (stx : Syntax) : Option Name :=
  if stx.isOfKind ``explicitInstance then some `instance
  else if stx.isOfKind ``explicitTheorem && !stx[2].getArgs.isEmpty then some `simp
  else none

/-- The source identifier bearing the obligation for this command. -/
def checkedTheoremSite? (stx : Syntax) : Option Syntax := do
  let id ← if stx.isOfKind ``explicitTheorem then do
    guard <| stx.getNumArgs == 5 && stx[0].isToken "explicit_theorem"
    unless stx[2].getArgs.isEmpty do
      let #[left, attr, right] := stx[2].getArgs | none
      guard <| left.isToken "@[" && (attr.isToken "simp" || attr.getId == `simp) &&
        right.isToken "]" && #[left, attr, right].all (fun t => t.getHeadInfo matches .original ..)
    pure stx[3]
  else do
    guard <| stx.isOfKind ``explicitInstance && stx.getNumArgs == 5 &&
      stx[0].isToken "explicit_instance"
    if isNoncomputableInstance stx then
      let #[nc] := stx[1].getArgs | none
      guard <| nc.isToken "noncomputable" && (nc.getHeadInfo matches .original ..)
    pure stx[3]
  guard <| id.isIdent && (id.getHeadInfo matches .original ..) &&
    (stx[0].getHeadInfo matches .original ..)
  let body := stx.getArgs.back!
  guard <| !body.getArgs.isEmpty && body.getArgs.all (fun t => t.getHeadInfo matches .original ..)
  guard <| body.getArgs.back!.isToken "end_theorem"
  if let some doc := (docSyntax stx).getArgs[0]? then
    guard <| doc[1].isAtom && (doc.getHeadInfo matches .original ..)
  return id

/-- Require the sole command parser and handler and the closed token grammar. -/
def hasTrustedTheoremDispatch (env : Environment) (stx : Syntax) : Bool := Id.run do
  unless (checkedTheoremSite? stx).isSome do return false
  let some cat := Parser.getParserCategory? env `command | return false
  let keyword := Name.mkSimple stx[0].getAtomVal
  unless cat.kinds.contains stx.getKind &&
      cat.tables.leadingParsers.isEmpty && cat.tables.trailingParsers.isEmpty &&
      (cat.tables.leadingTable.getD keyword []).length == 1 do return false
  if let some attr := expectedAttribute? stx then
    let some attrs := Parser.getParserCategory? env `attr | return false
    -- Only the written keyword can select an attribute. Generic attribute parsers never run.
    unless (attrs.tables.leadingTable.getD attr []).length == 1 do return false
  for (token, parsers) in cat.tables.trailingTable do
    unless token == `in && parsers.length == 1 do return false
  return (macroAttribute.getEntries env stx.getKind).isEmpty &&
    (commandElabAttribute.getEntries env stx.getKind).map (·.declName) ==
      [`Mathlib.Elab.PriorityIndependent.ExplicitTheorems.elabExplicitTheorem]

/-- Recheck the global simp or instance registration independently of its stored receipt. -/
def matchesRegistration (env : Environment) (entry : CheckedTheorem) : Bool := Id.run do
  let some reg := entry.registration? | return !entry.noncomputableInstance
  let .ok attr := getAttributeImpl env reg.attributeName | return false
  unless attr.ref == reg.handler && reg.priority == eval_prio default do return false
  let n := entry.declaration
  if reg.attributeName == `simp then
    let thms := Meta.simpExtension.getState env
    unless !entry.noncomputableInstance && reg.className?.isNone &&
        attr.ref == ``Meta.simpExtension &&
        thms.isLemma (.decl n) && !thms.erased.contains (.decl n) do return false
    return thms.post.foldValues (init := false) fun found thm => found || match thm.origin with
      | .decl name true false => name == n && thm.post && thm.priority == reg.priority
      | _ => false
  if reg.attributeName == `instance then
    let instances := Meta.instanceExtension.getState env
    let some actual := instances.instanceNames.find? n | return false
    let some cls := reg.className? | return false
    unless isNoncomputable env n == entry.noncomputableInstance do return false
    if entry.noncomputableInstance then
      let some (.defnInfo d) := env.checked.get.find? n | return false
      let .regular height := d.hints | return false
      let visible := env.setExporting (!isPrivateName n)
      unless (d.safety matches .safe) && height == getMaxHeight visible entry.value + 1 &&
          getReducibilityStatusCore env n == .instanceReducible do return false
      unless isPrivateName n do
        let some (.defnInfo exported) := (env.setExporting true).find? n | return false
        unless exported.value.equal entry.value do return false
    let key? : Option Meta.DiscrTree.Key := actual.keys[0]?
    let some (.const registeredClass _) := key? | return false
    return isClass env cls && registeredClass == cls &&
      !instances.erased.contains n && actual.globalName? == some n && actual.val.isConstOf n &&
      actual.attrKind == .global && actual.priority == reg.priority
  return false

-- Lean rejects duplicate attribute names both at builtin initialization and at user registration.
-- Pass a fixed native syntax tree to the active builtin callback at its stock application time.
private def applyRegistration (name : Name) (type : Expr) (attrName : Name) (ref : Syntax) :
    CommandElabM AttributeReceipt := do
  let env ← getEnv
  let .ok active := getAttributeImpl env attrName | throwError "missing native attribute"
  let some builtin := (← attributeMapRef.get)[attrName]? | throwError "expected a builtin attribute"
  unless active.name == attrName && active.ref == builtin.ref do
    throwError "priority-independent theorem: unsupported attribute implementation"
  let (syntaxTree, className?) ← if attrName == `simp then do
    unless active.ref == ``Meta.simpExtension do throwError "expected the native simp extension"
    pure ((← `(attr| simp)).raw, none)
  else do
    let some cls ← liftCoreM <| Meta.MetaM.run' <|
      Meta.forallTelescopeReducing type fun _ target => Meta.isClass? target |
      throwError "expected an instance class"
    unless attrName == `instance do throwError "unsupported instance attribute"
    pure ((← `(attr| instance)).raw, some cls)
  let native := syntaxTree.copyHeadTailInfoFrom ref
  liftCoreM <| withRef ref <| Attribute.add name attrName native .global
  return ⟨attrName, active.ref, eval_prio default, className?⟩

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
  privateValue : Bool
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
  let proof ← expression { ctx with allowPrivate := ctx.privateValue }
  return (statement, proof, [])

/-- Construct the statement and proof from the written telescope and record the checked theorem. -/
@[command_elab explicitTheorem, command_elab explicitInstance]
def elabExplicitTheorem : CommandElab := fun stx => do
  let some id := checkedTheoremSite? stx | throwError "expected an original explicit theorem"
  unless hasTrustedTheoremDispatch (← getEnv) stx do
    throwError "priority-independent theorem: unsupported command dispatch"
  let scope ← getScope
  if scope.isMeta then throwError "priority-independent theorem: expected a non-meta section"
  let saved ← get
  try withExporting (isExporting := scope.isPublic) do
    let (name, _) ← mkDeclName (← getCurrNamespace) {} id.getId
    let env ← getEnv
    let body := stx.getArgs.back!
    let dataInstance := isNoncomputableInstance stx
    let input := body.getArgs.pop.toList
    let parse : Read (List Name × Expr × Expr × List Expr) := do
      let levels ← universes
      let (type, value, abbrevs) ← declarationBody {
        env, levels, allowPrivate := isPrivateName name
        privateValue := !dataInstance || isPrivateName name }
      unless (← get).isEmpty do throw "unexpected tokens after the theorem proof"
      return (levels, type, value, abbrevs)
    let (levels, type, value, abbrevs) ← match parse.run input with
      | .ok (result, _) => pure result
      | .error msg => throwErrorAt body "priority-independent theorem: {msg}"
    unless !type.hasLooseBVars && !value.hasLooseBVars && !type.hasSorry && !value.hasSorry do
      throwError "priority-independent theorem: incomplete statement or proof"
    liftCoreM <| Meta.MetaM.run' <| Meta.withTransparency .all do
      -- Abbreviations may be unused, so checking the expanded theorem alone does not check them.
      for abbrevValue in abbrevs do
        if abbrevValue.hasSorry then
          throwError "priority-independent theorem: recovered abbreviation"
        Meta.check abbrevValue
      Meta.check type
      if dataInstance then
        if ← Meta.isProp type then throwError "priority-independent instance: expected a data class"
      else unless ← Meta.isProp type do
        throwError "priority-independent theorem: expected a proposition"
      withoutExporting (when := !dataInstance) do
        Meta.check value
        unless ← Meta.isDefEq (← Meta.inferType value) type do
          throwError "priority-independent theorem: proof has a different type"
    let opts := debug.skipKernelTC.set (Elab.async.set (← getOptions) false) false
    liftCoreM <| withOptions (fun _ => opts) do
      if dataInstance then
        let height := getMaxHeight (← getEnv) value + 1
        addDecl <| .defnDecl {
          name, levelParams := levels, type, value, safety := .safe, hints := .regular height }
        setReducibilityStatus name .instanceReducible
        modifyEnv (addNoncomputable · name)
      else
        addDecl <| .thmDecl { name, levelParams := levels, type, value }
    let some actual := (← getEnv).checked.get.find? name | throwError "missing kernel declaration"
    let correctValue := match actual with
      | .defnInfo d => dataInstance && d.value.equal value
      | .thmInfo d => !dataInstance && d.value.equal value
      | _ => false
    unless correctValue && actual.levelParams == levels && actual.type.equal type do
      throwError "priority-independent theorem: kernel declaration differs from the source"
    if let some doc := (docSyntax stx).getArgs[0]? then
      addDocStringCore name (← getDocStringText ⟨doc⟩)
    addDeclarationRangesFromSyntax name stx id
    let some range := id.getRange? | throwError "priority-independent theorem: missing name range"
    let attrRef := if stx.isOfKind ``explicitInstance then stx[0] else stx[2]
    let registration? ← (expectedAttribute? stx).mapM (applyRegistration name type · attrRef)
    if dataInstance then
      liftCoreM <| Meta.MetaM.run' <| Meta.saveEqnAffectingOptions name
      liftCoreM <| enableRealizationsForConst name
    let checked : CheckedTheorem :=
      ⟨name, range.start.byteIdx, range.stop.byteIdx, type, value, levels,
        registration?, dataInstance⟩
    unless matchesRegistration (← getEnv) checked && !(← get).messages.hasErrors do
      throwError "priority-independent theorem: missing or inconsistent native registration"
    modifyEnv fun e => theoremExt.modifyState e (·.push checked)
  catch ex =>
    set saved
    throw ex

end Mathlib.Elab.PriorityIndependent.ExplicitTheorems
