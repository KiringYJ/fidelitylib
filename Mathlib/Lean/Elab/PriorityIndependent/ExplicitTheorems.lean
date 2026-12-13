/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Lean.Elab.Command
public meta import Lean.Meta.Constructions.RecOn
public meta import Lean.Meta.Constructions.CasesOn
public meta import Lean.Meta.Structure
meta import Lean.Elab.DeclModifiers
meta import Lean.Elab.DeclarationRange
public meta import Lean.DefEqAttrib
public meta import Lean.Elab.Tactic.Ext
public meta import Lean.Meta.Tactic.Ext
meta import Lean.Meta.Check
public meta import Lean.Meta.Tactic.Simp.Attr
public meta import Lean.Meta.DiscrTree.Util
meta import Lean.Meta.Eqns
meta import Lean.Meta.RecExt
public meta import Lean.Compiler.NoncomputableAttr
meta import Lean.PrettyPrinter.Formatter
meta import Lean.PrettyPrinter.Parenthesizer
meta import Lean.Util.Sorry
import Mathlib.Init
meta import Mathlib.Data.Nat.Monus.Defs

/-!
# Fully specified declarations

`explicit_theorem` uses Lean's command dispatch, doc-comment parser and declaration identifier.
The telescope, statement and proof use a fixed token table and a closed grammar. Juxtaposition
applies a function to exactly the written arguments. Global constants are specified by their
kernel names and universe arguments. A typed `∀ x : T, U` supplies a dependent function type.
Use `∀ {x : T}, U` for an implicit binder. Applications still supply every argument explicitly.
In the telescope, `{_ as x : T}` and `[_ as x : T]` name an anonymous implicit or instance
argument locally without adding a named argument to the public interface.
Numerals in terms denote kernel natural-number literals. Local `let x := value;` abbreviations
expand within the telescope. Inside an expression, `have x : T := value; body` instead preserves
the typed local binding in the kernel term. The command ends at `end_theorem`.
No term parser, term elaborator, coercion or instance search supplies any part of the resulting
declaration. In a proof, or in the
signature of a private theorem, `private Fully.Qualified.helper` names exactly the private
declaration with that user name in this module.

`explicit_theorem @[simp]` applies the stock global simp attribute with its default settings.
`explicit_theorem protected` uses Lean's native protected declaration visibility and can be
combined with `@[simp]`.
A theorem concluding with `Iff` or a proposition that simplifies to `True` can generate the
native equality rewrite helper. The receipt checks its telescope and its application of
`propext` or `eq_true` to the written theorem.
`explicit_ext` registers the written theorem with the native `ext (iff := false)` attribute.
Write any companion equivalence separately so that its statement and proof have their own
source locations and neither direction needs tactic search.
`explicit_instance` declares a proof of a class in `Prop` and registers it as a global instance.
The optional `(priority := n)` accepts a natural literal and otherwise the native default applies.
Both commands use the same written telescope and proof.
`explicit_instance computable` compiles a data instance from its fully written value.
`explicit_instance noncomputable` omits code generation. Both use the native instance-reducible
status.

`explicit_def computable` and `explicit_def noncomputable` require a public scope and `@[expose]`.
They accept `protected` after `@[expose]`. Both are semireducible. A public `explicit_abbrev`
is reducible, with the kernel hints of an ordinary `abbrev`. It compiles unless marked
`noncomputable`. These forms use the same grammar up to `end_def` and expose their bodies to
importing modules.
A theorem proved directly by the fully applied constant `rfl` requests Lean's native definitional
equality tags before any simp registration.

`explicit_class (iff := lemmaName)` declares a public, nonrecursive, one-field class in
`Prop`. The instance binders are anonymous in the public API. Their local names select exact
arguments in the field type. The command constructs the equivalence between the predicate and
its field by elimination and introduction, without invoking a tactic or attribute dispatcher.
The field ends at `end_class`. A nondependent `A → B` has the native inaccessible binder.

In a native class, `field_type% (R A sR sA) [toSMul] .{u, v} ... end_field` specifies a
field type in the same grammar. The names in parentheses stand for the class parameters in
order, including anonymous instance parameters. The bracketed names select earlier fields
by name. These are the only locals available to the expression. The source audit reconstructs
the types again from the constructor telescope, independently of the elaborator's local context.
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
  /-- Index computed from the written equality before the native ext callback runs. -/
  extKeys? : Option (Array Meta.DiscrTree.Key) := none
  deriving Inhabited

/-- The kernel representation and registration policy of a fully specified declaration. -/
inductive DeclarationKind
  | proof
  | dataInstance
  | compiledInstance
  | unsafeInstance
  | exposedDefinition
  | compiledDefinition
  | abbreviation
  | noncomputableAbbrev
  deriving BEq, Inhabited

/-- Whether a data declaration must be marked noncomputable. -/
def DeclarationKind.noncomputableData : DeclarationKind → Bool
  | .dataInstance | .exposedDefinition | .noncomputableAbbrev => true
  | _ => false

private def DeclarationKind.isAbbrev (kind : DeclarationKind) : Bool :=
  kind == .abbreviation || kind == .noncomputableAbbrev

private def DeclarationKind.publicDefinition (kind : DeclarationKind) : Bool :=
  kind.isAbbrev || kind == .exposedDefinition || kind == .compiledDefinition

/-- Declaration produced by a kernel-checked explicit theorem, instance or definition command. -/
structure CheckedTheorem where
  /-- Kernel name of the declaration added by this command. -/
  declaration : Name
  /-- First UTF-8 byte of the written name in the frontend input. -/
  startByte : Nat
  /-- Byte immediately after the written name. -/
  endByte : Nat
  /-- Complete statement, including its telescope, checked against the kernel declaration. -/
  type : Expr
  /-- Proof or data term checked against the type and the value stored by the kernel. -/
  value : Expr
  /-- Universe parameter names in their declared order. -/
  levelParams : List Name
  /-- Native registration resulting from this source declaration, if one was requested. -/
  registration? : Option AttributeReceipt := none
  /-- Distinguish proofs, compiled and noncomputable instances, and exposed definitions. -/
  kind : DeclarationKind := .proof
  deriving Inhabited

private initialize theoremExt : EnvExtension (Array CheckedTheorem) ←
  registerEnvExtension (pure #[])

/-- Theorems checked in this environment. Compiled imports do not restore these entries. -/
def checkedTheorems (env : Environment) : Array CheckedTheorem := theoremExt.getState env

private partial def bodyFn : Parser.ParserFn := fun c start => Id.run do
  let mut s := start
  repeat
    if c.atEnd s.pos then return s.mkError "expected an explicit declaration terminator"
    s := Parser.tokenFn [] c s
    if s.hasError then return s
    let token := s.stxStack.back
    if token.isToken "end_theorem" || token.isToken "end_def" ||
        token.isToken "where" || token.isToken "end_class" || token.isToken "end_field" then
      return s.mkNode nullKind start.stackSize
  return s

private def bodyTokens : Parser.TokenTable :=
  ["(", ")", "[", "]", "{", "}", "⦃", "⦄", ".", ".{", ",", ":", ":=", "=>", ";", "+", "@",
   "Prop", "Sort", "Type", "fun", "∀", "let", "private", "end_theorem", "end_def",
   "where", "end_class", "end_field", "→", "_", "have"].foldl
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
  visitArgs do
    let mut right := Syntax.missing
    for _ in body.getArgs do
      let token ← getCur
      unless right.isMissing || ["(", "[", "{", ".{", "@"].any token.isToken ||
          [")", "]", "}", ",", ";", ".{"].any right.isToken do
        pushLine
      if let .ident info raw .. := token then
        pushToken info raw.toString true
        goLeft
      else
        visitAtom token.getKind
      right := token

/-- Treat the token-delimited theorem body as one unit in the enclosing command grammar. -/
@[combinator_parenthesizer explicitBody] def explicitBody.parenthesizer :
    PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.visitToken

/-- A kernel-checked theorem with explicitly supplied universe and term arguments. -/
syntax (name := explicitTheorem)
  "explicit_theorem " (docComment)? ("@[" &"simp" "]")? ("protected ")? ident explicitBody : command

/-- Register an extensionality theorem without synthesizing the converse. -/
syntax (name := explicitExt)
  "explicit_ext " (docComment)? ident explicitBody : command

/-- A fully specified proof or data instance with a literal or default priority. -/
syntax (name := explicitInstance)
  "explicit_instance " ("noncomputable " <|> &"computable " <|> &"unsafe ")? (docComment)?
    ("(" &"priority" " := " num ") ")? ident explicitBody : command

/-- An exposed public definition with an explicit choice of code generation. -/
syntax (name := explicitDefinition)
  "explicit_def " ("noncomputable " <|> &"computable ") (docComment)? "@[" &"expose" "] "
    ("protected ")? ident explicitBody : command

/-- A reducible abbreviation with a fully written public value. -/
syntax (name := explicitAbbrev)
  "explicit_abbrev " ("noncomputable ")? (docComment)? ident explicitBody : command

private def compiledMode? (mode : Syntax) : Option Bool := do
  let .node .none wrapper #[.atom (.original ..) kw] := mode | none
  guard <| wrapper == .str `token (kw ++ " ")
  match kw with
  | "computable" => some true
  | "noncomputable" => some false
  | _ => none

/-- Decode the optional mode from its original parser nodes, independently of the kernel entry. -/
def declarationKind? (stx : Syntax) : Option DeclarationKind := do
  if stx.isOfKind ``explicitAbbrev then
    guard <| stx.getNumArgs == 5
    let .node .none kind args := stx[1] | none
    guard <| kind == nullKind
    if args.isEmpty then return .abbreviation
    let #[.atom (.original ..) "noncomputable"] := args | none
    return .noncomputableAbbrev
  if stx.isOfKind ``explicitDefinition then
    guard <| stx.getNumArgs == 9
    return if ← compiledMode? stx[1] then .compiledDefinition else .exposedDefinition
  if stx.isOfKind ``explicitTheorem || stx.isOfKind ``explicitExt then return .proof
  guard <| stx.isOfKind ``explicitInstance && stx.getNumArgs == 6
  let .node .none kind args := stx[1] | none
  guard <| kind == nullKind
  if args.isEmpty then return .proof
  let #[mode] := args | none
  if let .node .none (.str `token "unsafe ") #[.atom (.original ..) "unsafe"] := mode then
    return .unsafeInstance
  return if ← compiledMode? mode then .compiledInstance else .dataInstance

/-- Whether the written command requests protected visibility. -/
def requestsProtection (stx : Syntax) : Bool :=
  (stx.isOfKind ``explicitTheorem && !stx[3].getArgs.isEmpty) ||
    (stx.isOfKind ``explicitDefinition && !stx[6].getArgs.isEmpty)

private def validProtection (stx : Syntax) : Bool :=
  match stx with
  | .node .none kind #[] => kind == nullKind
  | .node .none kind #[.atom (.original ..) "protected"] => kind == nullKind
  | _ => false

private def docSyntax (stx : Syntax) : Syntax :=
  if stx.isOfKind ``explicitTheorem || stx.isOfKind ``explicitExt then stx[1] else stx[2]

/-- Attribute selected by the literal command syntax at a recognized theorem site. -/
def expectedAttribute? (stx : Syntax) : Option Name :=
  if stx.isOfKind ``explicitInstance then some `instance
  else if stx.isOfKind ``explicitExt then some `ext
  else if stx.isOfKind ``explicitTheorem && !stx[2].getArgs.isEmpty then some `simp
  else none

/-- Read the numeric priority in the command grammar without expanding priority macros. -/
def registrationPriority? (stx : Syntax) : Option Nat := do
  let attr ← expectedAttribute? stx
  if attr != `instance || stx[3].isNone then return eval_prio default
  let #[left, kw, assign, value, right] := stx[3].getArgs | none
  guard <| left.isToken "(" && (kw.isToken "priority" || kw.getId == `priority) &&
    assign.isToken ":=" && right.isToken ")" &&
    stx[3].getArgs.all (fun tok => tok.getHeadInfo matches .original ..)
  value.isNatLit?

/-- The source identifier bearing the obligation for this command. -/
def checkedTheoremSite? (stx : Syntax) : Option Syntax := do
  let id ← if stx.isOfKind ``explicitTheorem then do
    guard <| stx.getNumArgs == 6 && stx[0].isToken "explicit_theorem"
    unless stx[2].getArgs.isEmpty do
      let #[left, attr, right] := stx[2].getArgs | none
      guard <| left.isToken "@[" && (attr.isToken "simp" || attr.getId == `simp) &&
        right.isToken "]" && #[left, attr, right].all (fun t => t.getHeadInfo matches .original ..)
    guard <| validProtection stx[3]
    pure stx[4]
  else if stx.isOfKind ``explicitExt then do
    guard <| stx.getNumArgs == 4 && stx[0].isToken "explicit_ext"
    pure stx[2]
  else if stx.isOfKind ``explicitDefinition then do
    guard <| (declarationKind? stx).isSome && stx[0].isToken "explicit_def" &&
      stx[3].isToken "@[" && validProtection stx[6] &&
      (stx[4].isToken "expose" || stx[4].getId == `expose) && stx[5].isToken "]" &&
      #[stx[3], stx[4], stx[5]].all (fun t => t.getHeadInfo matches .original ..)
    pure stx[7]
  else if stx.isOfKind ``explicitAbbrev then do
    guard <| (declarationKind? stx).isSome && stx[0].isToken "explicit_abbrev"
    pure stx[3]
  else do
    guard <| stx.isOfKind ``explicitInstance && stx.getNumArgs == 6 &&
      stx[0].isToken "explicit_instance" && (registrationPriority? stx).isSome
    guard <| (declarationKind? stx).isSome
    pure stx[4]
  guard <| id.isIdent && (id.getHeadInfo matches .original ..) &&
    (stx[0].getHeadInfo matches .original ..)
  let body := stx.getArgs.back!
  guard <| !body.getArgs.isEmpty && body.getArgs.all (fun t => t.getHeadInfo matches .original ..)
  let stop := if (← declarationKind? stx).publicDefinition then "end_def" else "end_theorem"
  guard <| body.getArgs.back!.isToken stop
  if let some doc := (docSyntax stx).getArgs[0]? then
    guard <| doc[1].isAtom && (doc.getHeadInfo matches .original ..)
  return id

private def soleCommandHandler (env : Environment) (stx : Syntax) (handler : Name) :
    Bool := Id.run do
  let some cat := Parser.getParserCategory? env `command | return false
  let keyword := Name.mkSimple stx[0].getAtomVal
  unless cat.kinds.contains stx.getKind &&
      cat.tables.leadingParsers.isEmpty && cat.tables.trailingParsers.isEmpty &&
      (cat.tables.leadingTable.getD keyword []).length == 1 do return false
  for (token, parsers) in cat.tables.trailingTable do
    unless token == `in && parsers.length == 1 do return false
  return (macroAttribute.getEntries env stx.getKind).isEmpty &&
    (commandElabAttribute.getEntries env stx.getKind).map (·.declName) == [handler]

/-- Require the sole command parser and handler and the closed token grammar. -/
def hasTrustedTheoremDispatch (env : Environment) (stx : Syntax) : Bool := Id.run do
  unless (checkedTheoremSite? stx).isSome do return false
  if let some attr := expectedAttribute? stx then
    let some attrs := Parser.getParserCategory? env `attr | return false
    -- Only the written keyword can select an attribute. Generic attribute parsers never run.
    unless (attrs.tables.leadingTable.getD attr []).length == 1 do return false
    -- Unlike simp and instance, the native ext callback expands priority macros even
    -- for a numeric argument. Reject competing numeric handlers before calling it.
    if attr == `ext && !(macroAttribute.getEntries env numLitKind).isEmpty then return false
  return soleCommandHandler env stx
    `Mathlib.Elab.PriorityIndependent.ExplicitTheorems.elabExplicitTheorem

private partial def simpHelper (type proof : Expr) : Expr × Expr :=
  match type with
  | .forallE n domain body info =>
    let applied := mkApp (proof.liftLooseBVars 0 1) (.bvar 0)
    let (type, proof) := simpHelper body applied
    (.forallE n domain type info, .lam n domain proof info)
  | _ =>
    if let some (lhs, rhs) := type.iff? then
      let equality := mkApp3 (mkConst ``Eq [1]) (mkSort .zero) lhs rhs
      (equality, mkApp3 (mkConst ``propext) lhs rhs proof)
    else
      let equality := mkApp3 (mkConst ``Eq [1]) (mkSort .zero) type (mkConst ``True)
      (equality, mkApp2 (mkConst ``eq_true) type proof)

private def requestsDefEq (value : Expr) : Bool :=
  value.getLambdaBody.isAppOfArity ``rfl 2

private def simpRegistrationOutputs? (env : Environment) (entry : CheckedTheorem) :
    Option (Array Name) := do
  let reg ← entry.registration?
  guard <| reg.attributeName == `simp && reg.handler == ``Meta.simpExtension &&
    reg.priority == eval_prio default && reg.className?.isNone && entry.kind == .proof
  let n := entry.declaration
  let thms := Meta.simpExtension.getState env
  let owned (acc : Array Meta.SimpTheorem) (thm : Meta.SimpTheorem) :=
    if thm.origin.key == n then acc.push thm else acc
  guard <| thms.isLemma (.decl n) && !thms.erased.contains (.decl n) &&
    (thms.pre.foldValues (init := #[]) owned).isEmpty
  let #[thm] := thms.post.foldValues (init := #[]) owned | none
  let .decl root true false := thm.origin | none
  guard <| root == n && thm.post && thm.priority == reg.priority && thm.levelParams.isEmpty
  if requestsDefEq entry.value then
    guard <| thm.rfl && thm.backwardRfl
  -- The simp table omits universe arguments on constant proofs. The helper declaration
  -- supplies them, and its proof must apply the original theorem at exactly those universes.
  if thm.proof.equal (mkConst n) then
    guard entry.type.getForallBody.iff?.isNone
    return #[n]
  let levels := entry.levelParams.map Level.param
  let authored := mkConst n levels
  let (type, proof) := simpHelper entry.type authored
  let .const helper helperLevels := thm.proof | none
  guard <| n.isPrefixOf helper && helper != n && helperLevels.isEmpty &&
    isPrivateName helper == isPrivateName n
  let some (.thmInfo actual) := env.checked.get.find? helper | none
  guard <| actual.levelParams == entry.levelParams && actual.type.equal type &&
    actual.value.equal proof
  return #[n, helper]

/-- Recheck the native registration and return the outputs it accounts for.
A direct simp rule uses the written theorem, while an Iff rule may use its verified Eq helper. -/
def registrationOutputs? (env : Environment) (entry : CheckedTheorem) :
    Option (Array Name) := do
  let n := entry.declaration
  if entry.kind == .proof then
    let some (.thmInfo thm) := env.checked.get.find? n | none
    guard <| thm.type.equal entry.type && thm.value.equal entry.value &&
      thm.levelParams == entry.levelParams
    if requestsDefEq entry.value then
      guard <| defeqAttr.hasTag env n && backwardDefeqAttr.hasTag env n
  else
    let some (.defnInfo d) := env.checked.get.find? n | none
    let visible := env.setExporting (!isPrivateName n)
    let reducibility ← if entry.kind.isAbbrev then do
        guard <| d.hints == .abbrev
        pure ReducibilityStatus.reducible
      else do
        let .regular height := d.hints | none
        guard <| height == getMaxHeight visible entry.value + 1
        pure (if entry.kind.publicDefinition then .semireducible else .instanceReducible)
    guard <| isNoncomputable env n == entry.kind.noncomputableData &&
      d.safety == (if entry.kind == .unsafeInstance then .unsafe else .safe) &&
      d.type.equal entry.type && d.value.equal entry.value && d.levelParams == entry.levelParams &&
      getReducibilityStatusCore env n == reducibility
    unless isPrivateName n do
      let some (.defnInfo exported) := visible.find? n | none
      guard <| exported.value.equal entry.value && exported.type.equal entry.type
    if entry.kind.publicDefinition then
      guard <| !isPrivateName n && entry.registration?.isNone && !Meta.isInstanceCore env n
      return #[n]
  let some reg := entry.registration? | if entry.kind == .proof then some #[n] else none
  let .ok attr := getAttributeImpl env reg.attributeName | none
  guard <| attr.ref == reg.handler
  guard <| reg.extKeys?.isSome == (reg.attributeName == `ext)
  if reg.attributeName == `simp then
    return ← simpRegistrationOutputs? env entry
  if reg.attributeName == `ext then
    let ext := Meta.Ext.extExtension.getState env
    let expected ← reg.extKeys?
    let #[(path, rule)] := ext.tree.fold (init := #[]) fun acc keys thm =>
      if thm.declName == n then acc.push (keys, thm) else acc | none
    guard <| entry.kind == .proof && reg.className?.isNone && reg.priority == eval_prio default &&
      !ext.erased.contains n && path == expected && rule.keys == expected &&
      rule.priority == reg.priority
    return #[n]
  if reg.attributeName == `instance then
    let instances := Meta.instanceExtension.getState env
    let some actual := instances.instanceNames.find? n | none
    let some cls := reg.className? | none
    guard <| isNoncomputable env n == (entry.kind == .dataInstance)
    let key? : Option Meta.DiscrTree.Key := actual.keys[0]?
    let some (.const registeredClass _) := key? | none
    guard <| isClass env cls && registeredClass == cls &&
      !instances.erased.contains n && actual.globalName? == some n && actual.val.isConstOf n &&
      actual.attrKind == .global && actual.priority == reg.priority
    return #[n]
  none

/-- Check the global simp or instance registration against the written theorem. -/
def matchesRegistration (env : Environment) (entry : CheckedTheorem) : Bool :=
  (registrationOutputs? env entry).isSome

-- Lean rejects duplicate attribute names both at builtin initialization and at user registration.
-- Pass a fixed native syntax tree to the active builtin callback at its stock application time.
private def applyRegistration (name : Name) (type : Expr) (attrName : Name) (ref : Syntax)
    (priority : Nat) : CoreM AttributeReceipt := do
  let env ← getEnv
  let .ok active := getAttributeImpl env attrName | throwError "missing native attribute"
  let some builtin := (← attributeMapRef.get)[attrName]? | throwError "expected a builtin attribute"
  unless active.name == attrName && active.ref == builtin.ref do
    throwError "priority-independent theorem: unsupported attribute implementation"
  let (syntaxTree, className?) ← if attrName == `simp then do
    unless active.ref == ``Meta.simpExtension do throwError "expected the native simp extension"
    pure ((← `(attr| simp)).raw, none)
  else if attrName == `ext then
    let attr := (← `(attr| ext (iff := false))).raw
    pure (attr.setArg 3 (mkNullNode #[Syntax.mkNumLit (toString priority)]), none)
  else do
    let some cls ← Meta.MetaM.run' <|
      Meta.forallTelescopeReducing type fun _ target => Meta.isClass? target |
      throwError "expected an instance class"
    unless attrName == `instance do throwError "unsupported instance attribute"
    let attr := (← `(attr| instance)).raw
    pure (attr.setArg 1 (mkNullNode #[Syntax.mkNumLit (toString priority)]), some cls)
  let native := syntaxTree.copyHeadTailInfoFrom ref
  let extKeys? ← if attrName == `ext then Meta.MetaM.run' do
      let (_, _, result) ← Meta.withDefault <| Meta.forallMetaTelescopeReducing type
      let some (carrier, lhs, rhs) := result.eq? | throwError "expected an equality for ext"
      unless lhs.isMVar && rhs.isMVar do throwError "expected variables on both sides of ext"
      some <$> Meta.withReducible (Meta.DiscrTree.mkPath carrier)
    else pure none
  withRef ref <| withDeclNameForAuxNaming name do
    Attribute.add name attrName native .global
  return ⟨attrName, active.ref, priority, className?, extKeys?⟩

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
  t.isIdent || t.isNatLit?.isSome || t.isStrLit?.isSome ||
    ["(", "Type", "Sort", "Prop", "fun", "∀", "@", "private", "have"].any
    t.isToken

mutual
  private partial def expression (ctx : Context) : Read Expr := do
    let mut fn ← atom ctx
    while (← get).head?.any startsAtom do fn := .app fn (← atom ctx)
    if ← takeToken "→" then
      let codomain ← expression ctx
      return .forallE (addMacroScope `_internal `a reservedMacroScope) fn
        (codomain.liftLooseBVars 0 1) .default
    return fn

  private partial def atom (ctx : Context) : Read Expr := do
    if ← takeToken "(" then
      let e ← expression ctx
      expectToken ")"
      return e
    if ← takeToken "Type" then return .sort (.succ (← level ctx))
    if ← takeToken "Sort" then return .sort (← level ctx)
    if ← takeToken "Prop" then return .sort .zero
    if ← takeToken "have" then
      let name ← binderName
      expectToken ":"
      let ty ← expression ctx
      expectToken ":="
      let value ← expression ctx
      expectToken ";"
      return .letE name ty value (← expression (ctx.bind name)) true
    let token := (← get).head?
    let forallBinder := token.any (·.isToken "∀")
    if forallBinder || token.any (·.isToken "fun") then
      discard nextToken
      let implicitBinder ← if forallBinder then takeToken "{" else pure false
      let name ← binderName
      expectToken ":"
      let ty ← expression ctx
      if implicitBinder then expectToken "}"
      expectToken (if forallBinder then "," else "=>")
      let body ← expression (ctx.bind name)
      if forallBinder then
        return .forallE name ty body (if implicitBinder then .implicit else .default)
      return .lam name ty body .default
    if let some n := token.bind Syntax.isNatLit? then
      discard nextToken
      return mkRawNatLit n
    if let some s := token.bind Syntax.isStrLit? then
      discard nextToken
      return mkStrLit s
    discard <| takeToken "@"
    let isPrivate ← takeToken "private"
    if isPrivate && !ctx.allowPrivate then
      if !ctx.privateValue then throw "an exported definition cannot use a private name"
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

/-- Explicit type of a field of a native class. Parameters are positional and earlier
fields, including subobjects, are selected by their exact local names. -/
syntax:max (name := explicitFieldType)
  "field_type% " "(" ident* ") " "[" ident* "] " explicitBody : term

/-- Check that the closed field grammar has a unique active parser and handler. -/
def trustedFieldType (env : Environment) (stx : Syntax) : Bool := Id.run do
  let some cat := Parser.getParserCategory? env `term | return false
  let kind := ``explicitFieldType
  return stx.isOfKind kind && stx.getNumArgs == 8 && stx[0].isToken "field_type%" &&
    stx[1].isToken "(" && stx[3].isToken ")" && stx[4].isToken "[" && stx[6].isToken "]" &&
    cat.tables.leadingParsers.isEmpty &&
    (cat.tables.leadingTable.getD (.mkSimple "field_type%") []).length == 1 &&
    (macroAttribute.getEntries env kind).isEmpty &&
    (Term.termElabAttribute.getEntries env kind).map (·.declName) ==
      [`Mathlib.Elab.PriorityIndependent.ExplicitTheorems.elabFieldType]

private def readField (ctx : Context) : Read (Expr × List Expr) := do
  let mut ctx := ctx
  let mut abbrevs := []
  while ← takeToken "let" do
    let n ← binderName
    if ctx.locals.any (·.1 == n) then throw "duplicate field abbreviation"
    expectToken ":="
    let value ← expression ctx
    expectToken ";"
    abbrevs := value :: abbrevs
    ctx := { ctx with locals := (n, value) :: ctx.locals }
  let type ← expression ctx
  expectToken "end_field"
  unless (← get).isEmpty do throw "unexpected tokens after a field"
  return (type, abbrevs)

/-- Reconstruct the field from the supplied telescope, without searching for implicit arguments. -/
def fieldType (env : Environment) (stx : Syntax) (params : Array Expr)
    (fields : Array (Name × Expr)) : Except String (List Name × Expr × List Expr) := do
  unless trustedFieldType env stx && stx[2].getNumArgs == params.size do
    throw "invalid field dispatch or parameter count"
  let mut locals := []
  for id in stx[2].getArgs, value in params do
    let n := id.getId
    unless n.isAtomic && !locals.any (·.1 == n) do throw "invalid field parameter"
    locals := (n, value) :: locals
  for id in stx[5].getArgs do
    let n := id.getId
    let #[(_, value)] := fields.filter (·.1 == n) | throw "missing or ambiguous earlier field"
    unless n.isAtomic && !locals.any (·.1 == n) do throw "invalid field reference"
    locals := (n, value) :: locals
  let parse : Read (List Name × Expr × List Expr) := do
    let levels ← universes
    let (type, abbrevs) ← readField {
      env, levels, locals, allowPrivate := false, privateValue := false }
    return (levels, type, abbrevs)
  return (← parse.run stx[7].getArgs.toList).1

/-- Resolve the explicitly named parameters and fields in the native structure elaborator. -/
@[term_elab explicitFieldType]
def elabFieldType : Term.TermElab := fun stx _ => do
  let mut params := #[]
  let mut fields := #[]
  for d in ← getLCtx do
    if params.size < stx[2].getNumArgs then
      params := params.push d.toExpr
    else if !d.userName.hasMacroScopes then
      fields := fields.push (d.userName, d.toExpr)
  let .ok (_, type, abbrevs) := fieldType (← getEnv) stx params fields |
    throwError "invalid explicit field type"
  for value in abbrevs do Meta.check value
  Meta.check type
  return type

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
      let hidden ← takeToken "_"
      if hidden then
        unless (bi == .implicit || bi == .instImplicit) && (← binderName) == `as do
          throw "expected an anonymous implicit or instance argument with a local alias"
      let name ← binderName
      expectToken ":"
      let ty ← expression ctx
      expectToken right
      let (statement, proof, abbrevs) ← declarationBody (ctx.bind name)
      let publicName := if hidden then
          addMacroScope (.num `_internal ctx.locals.length)
            (if bi == .instImplicit then `inst else `x) reservedMacroScope
        else name
      return (.forallE publicName ty statement bi, .lam publicName ty proof bi,
        abbrevs.map (.lam publicName ty · bi))
  expectToken ":"
  let statement ← expression ctx
  expectToken ":="
  let proof ← expression { ctx with allowPrivate := ctx.privateValue }
  return (statement, proof, [])

/-- Construct the statement and proof from the written telescope and record the checked theorem. -/
@[command_elab explicitTheorem, command_elab explicitExt, command_elab explicitInstance,
  command_elab explicitDefinition, command_elab explicitAbbrev]
def elabExplicitTheorem : CommandElab := fun stx => do
  let some id := checkedTheoremSite? stx | throwError "expected an original explicit theorem"
  unless hasTrustedTheoremDispatch (← getEnv) stx do
    throwError "priority-independent theorem: unsupported command dispatch"
  let scope ← getScope
  if scope.isMeta then throwError "priority-independent theorem: expected a non-meta section"
  let saved ← get
  try withExporting (isExporting := scope.isPublic) do
    let protectedDecl := requestsProtection stx
    let (name, _) ← mkDeclName (← getCurrNamespace) { isProtected := protectedDecl } id.getId
    let env ← getEnv
    let body := stx.getArgs.back!
    let some kind := declarationKind? stx | throwError "invalid declaration kind"
    let dataDecl := kind != .proof
    if kind.publicDefinition && (!scope.isPublic || isPrivateName name) then
      throwError "priority-independent definition: expected a public section"
    let input := body.getArgs.pop.toList
    let parse : Read (List Name × Expr × Expr × List Expr) := do
      let levels ← universes
      let (type, value, abbrevs) ← declarationBody {
        env, levels, allowPrivate := isPrivateName name
        privateValue := !dataDecl || isPrivateName name }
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
      if dataDecl then
        if ← Meta.isProp type then throwError "priority-independent definition: expected data"
      else unless ← Meta.isProp type do
        throwError "priority-independent theorem: expected a proposition"
      withoutExporting (when := !dataDecl) do
        Meta.check value
        unless ← Meta.isDefEq (← Meta.inferType value) type do
          throwError "priority-independent theorem: proof has a different type"
    let opts := debug.skipKernelTC.set (Elab.async.set (← getOptions) false) false
    liftCoreM <| withOptions (fun _ => opts) do
      if dataDecl then
        let hints := if kind.isAbbrev then ReducibilityHints.abbrev
          else .regular (getMaxHeight env value + 1)
        let decl := Declaration.defnDecl {
          name, levelParams := levels, type, value, hints
          safety := if kind == .unsafeInstance then .unsafe else .safe }
        if kind.noncomputableData then
          addDecl decl
          modifyEnv (addNoncomputable · name)
        else
          addAndCompile decl
        if kind.isAbbrev then setReducibilityStatus name .reducible
        else if !kind.publicDefinition then setReducibilityStatus name .instanceReducible
      else
        addDecl <| .thmDecl { name, levelParams := levels, type, value }
        -- Match the native `:= rfl` path, which validates and applies defeq before simp.
        if requestsDefEq value then
          let .ok handler := getAttributeImpl (← getEnv) `defeq |
            throwError "missing native defeq attribute"
          unless handler.ref == ``defeqAttr do throwError "unrecognized defeq attribute"
          Attribute.add name `defeq (← `(attr| defeq)).raw .global
    let some actual := (← getEnv).checked.get.find? name | throwError "missing kernel declaration"
    unless actual.levelParams == levels && actual.type.equal type &&
        (actual.value? (allowOpaque := true)).any (·.equal value) do
      throwError "priority-independent theorem: kernel declaration differs from the source"
    if let some doc := (docSyntax stx).getArgs[0]? then
      addDocStringCore name (← getDocStringText ⟨doc⟩)
    addDeclarationRangesFromSyntax name stx id
    let some range := id.getRange? | throwError "priority-independent theorem: missing name range"
    let attrRef := if stx.isOfKind ``explicitTheorem then stx[2] else stx[0]
    -- Native simp preprocessing can add a second kernel declaration.
    let registration? ← (expectedAttribute? stx).mapM fun attr => do
      let some priority := registrationPriority? stx | throwError "invalid registration priority"
      liftCoreM <| withOptions (fun _ => opts) <| applyRegistration name type attr attrRef priority
    if dataDecl then
      liftCoreM <| Meta.MetaM.run' <| Meta.saveEqnAffectingOptions name
      liftCoreM <| enableRealizationsForConst name
    let checked : CheckedTheorem :=
      ⟨name, range.start.byteIdx, range.stop.byteIdx, type, value, levels,
        registration?, kind⟩
    let env ← getEnv
    unless isProtected env name == protectedDecl && matchesRegistration env checked &&
        !(← get).messages.hasErrors do
      throwError "priority-independent theorem: missing or inconsistent native registration"
    modifyEnv fun e => theoremExt.modifyState e (·.push checked)
  catch ex =>
    set saved
    throw ex

/-- Generate the one-step equations of an explicit natural-number recursion. The definition
must use `WellFounded.Nat.fix` with the identity measure and a constant motive. -/
syntax (name := explicitNatFixEq) "explicit_nat_fix_eq " ident : command

-- Peel only the parameters written before the final Nat argument. Under the remaining
-- binder x the recursive call is exactly fun y (_ : y < x) => self y.
private partial def natFixEquation? (type value self : Expr) : Option (Expr × Expr) := do
  let .forallE n domain body bi := type | none
  let under := self.liftLooseBVars 0 1
  let lhs := mkApp under (mkBVar 0)
  if let .lam _ ty rest info := value then
    guard <| info == bi && ty.equal domain
    let (statement, proof) ← natFixEquation? body rest lhs
    return (.forallE n domain statement bi, .lam n domain proof bi)
  let .const ``WellFounded.Nat.fix [.succ .zero, level] := value.getAppFn | none
  let #[carrier, motive, measure, step] := value.getAppArgs | none
  guard <| domain.isConstOf ``Nat && bi == .default && carrier.isConstOf ``Nat &&
    motive.isLambda && motive.bindingBody!.equal body && !body.hasLooseBVar 0 &&
    measure.isLambda && measure.bindingBody! == mkBVar 0 &&
    step.isLambda && step.bindingBody!.isLambda
  let nat := mkConst ``Nat
  let less := mkApp2 (mkConst ``Nat.lt) (mkBVar 0) (mkBVar 1)
  let call := mkLambda `y .default nat <| mkLambda `h .default less <|
    mkApp (under.liftLooseBVars 0 2) (mkBVar 1)
  let rhs := (mkApp2 (step.liftLooseBVars 0 1) (mkBVar 0) call).headBeta
  let eq := mkApp3 (mkConst ``Eq [level]) body lhs rhs
  let fixEq := mkAppN (mkConst ``WellFounded.Nat.fix_eq [.one, level]) value.getAppArgs
  let x := addMacroScope `_internal `x reservedMacroScope
  return (.forallE x nat eq .default, .lam x nat (mkApp (fixEq.liftLooseBVars 0 1) (mkBVar 0))
    .default)

private def natFixDeclarations? (env : Environment) (stx : Syntax) :
    Option (Name × TheoremVal × TheoremVal) := do
  guard <| stx.isOfKind ``explicitNatFixEq && stx.getNumArgs == 2 &&
    stx[0].isToken "explicit_nat_fix_eq" && stx[1].isIdent &&
    (stx[0].getHeadInfo matches .original ..) && (stx[1].getHeadInfo matches .original ..) &&
    soleCommandHandler env stx
      `Mathlib.Elab.PriorityIndependent.ExplicitTheorems.elabExplicitNatFixEq
  let name := stx[1].getId
  let #[entry] := (checkedTheorems env).filter (·.declaration == name) | none
  let some (.defnInfo d) := env.checked.get.find? name | none
  guard <| entry.kind == .exposedDefinition && !isPrivateName name &&
    !env.isImportedConst name && d.levelParams == entry.levelParams &&
    d.type.equal entry.type && d.value.equal entry.value && !Meta.recExt.isTagged env name
  let (type, value) ← natFixEquation? d.type d.value (mkConst name (d.levelParams.map Level.param))
  let build := fun suffix => ({
    name := Meta.mkEqLikeNameFor env name suffix
    levelParams := d.levelParams
    type, value } : TheoremVal)
  let unfold := build Meta.unfoldThmSuffix
  let equation := build Meta.eqn1ThmSuffix
  guard <| !env.contains unfold.name && !env.contains equation.name &&
    getReducibilityStatusCore env name == .semireducible
  return (name, unfold, equation)

/-- Replay the equations against the pre-command definition, including the recursion tag. -/
def verifiedNatFixOutputs? (before after : Environment) (stx : Syntax) :
    Option (Array Name) := do
  let (name, unfold, equation) ← natFixDeclarations? before stx
  guard <| Meta.recExt.isTagged after name && getReducibilityStatusCore after name == .irreducible
  for expected in #[unfold, equation] do
    let some (.thmInfo actual) := after.checked.get.find? expected.name | none
    guard <| actual.levelParams == expected.levelParams && actual.type.equal expected.type &&
      actual.value.equal expected.value && actual.all == expected.all
  return #[unfold.name, equation.name]

/-- Install the verified recursion equations and the native recursive transparency status. -/
@[command_elab explicitNatFixEq]
def elabExplicitNatFixEq : CommandElab := fun stx => do
  let before ← getEnv
  let some (name, unfold, equation) := natFixDeclarations? before stx |
    throwError "expected a fresh explicit natural-number recursion with the identity measure"
  let scope ← getScope
  unless scope.isPublic && !scope.isMeta do throwError "expected a public non-meta section"
  let saved ← get
  try
    let opts := debug.skipKernelTC.set (Elab.async.set (← getOptions) false) false
    liftCoreM <| withOptions (fun _ => opts) <| withExporting (isExporting := true) do
      Meta.markAsRecursive name
      addDecl (.thmDecl unfold)
      addDecl (.thmDecl equation)
      setReducibilityStatus name .irreducible
    unless (verifiedNatFixOutputs? before (← getEnv) stx).isSome do
      throwError "inconsistent natural-number recursion equations"
  catch ex =>
    set saved
    throw ex

/-- A single-field predicate class. The telescope, field type and local abbreviations
use the closed expression grammar. Instance parameters must name registered classes.
Their local aliases select the supplied dictionaries within the statement. -/
syntax (name := explicitLaw)
  "explicit_class " (docComment)? "(" &"iff" " := " ident ") " ident explicitBody
  (docComment)? ("protected ")? ident " : " explicitBody : command

private structure LawReceipt where
  moduleName : Name
  source : String
  options : Lean.Options
  command : Syntax
  outputs : Array ConstantInfo

private initialize lawExt : EnvExtension (Array LawReceipt) ← registerEnvExtension (pure #[])

private def trustedLawDispatch (env : Environment) (stx : Syntax) : Bool := Id.run do
  unless stx.isOfKind ``explicitLaw && stx.getNumArgs == 14 &&
      stx[0].isToken "explicit_class" && stx[2].isToken "(" &&
      (stx[3].isToken "iff" || stx[3].getId == `iff) && stx[4].isToken ":=" &&
      stx[6].isToken ")" && stx[12].isToken ":" do return false
  let original := fun t : Syntax => t.getHeadInfo matches .original ..
  for i in [0, 2, 3, 4, 6, 12] do unless original stx[i] do return false
  for i in [5, 7, 11] do
    let .ident (.original ..) _ name [] := stx[i] | return false
    unless name.isAtomic && !name.hasMacroScopes do return false
  for i in [1, 9] do
    if let some doc := stx[i].getArgs[0]? then
      unless doc[1].isAtom && original doc do return false
  unless stx[10].isNone do
    let #[kw] := stx[10].getArgs | return false
    unless kw.isToken "protected" && original kw do return false
  for (i, stop) in [(8, "where"), (13, "end_class")] do
    let tokens := stx[i].getArgs
    unless !tokens.isEmpty && tokens.back!.isToken stop && tokens.all original do return false
  return soleCommandHandler env stx `Mathlib.Elab.PriorityIndependent.ExplicitTheorems.elabLaw

private def lawNames (ns : Name) (stx : Syntax) : Array Name :=
  let name := ns ++ stx[7].getId
  let ctor := name ++ `mk
  #[name, ctor, mkRecName name, mkRecOnName name, mkCasesOnName name,
    mkFlatCtorOfStructCtorName ctor, name ++ stx[11].getId, ns ++ stx[5].getId]

private def sameLawOutput (a b : ConstantInfo) : Bool :=
  a.name == b.name && a.levelParams == b.levelParams && a.type.equal b.type &&
    match a, b with
    | .inductInfo i, .inductInfo j =>
      i.numParams == j.numParams && i.ctors == j.ctors && i.all == j.all &&
        i.isReflexive == j.isReflexive && i.numNested == j.numNested
    | .ctorInfo i, .ctorInfo j => i == j
    | .recInfo i, .recInfo j => i == j
    | .thmInfo i, .thmInfo j => i.value.equal j.value
    | .defnInfo i, .defnInfo j =>
      i.hints == j.hints && i.safety == j.safety && i.value.equal j.value
    | _, _ => false

private def lawOutputs? (env : Environment) (ns : Name) (stx : Syntax) :
    Option (Array ConstantInfo) := do
  let names := lawNames ns stx
  let #[name, ctor, recursor, recOn, casesOn, flat, field, iffName] := names | none
  let lookup := fun n => env.checked.get.find? n
  let some (.inductInfo ind) := lookup name | none
  let some (.ctorInfo c) := lookup ctor | none
  let some (.recInfo r) := lookup recursor | none
  let some (.defnInfo f) := lookup flat | none
  let some (.thmInfo projection) := lookup field | none
  let some (.thmInfo iffThm) := lookup iffName | none
  let info ← getStructureInfo? env name
  let proj ← env.getProjectionFnInfo? field
  guard <| isClass env name && ind.ctors == [ctor] && !ind.isRec && ind.numIndices == 0 &&
    ind.all == [name] && ind.type.getForallBody.isProp &&
    c.induct == name && c.numFields == 1 && r.getMajorInduct == name &&
    info.fieldNames == #[stx[11].getId] && info.parentInfo.isEmpty &&
    info.getProjFn? 0 == some field && proj.fromClass && proj.i == 0 &&
    proj.numParams == ind.numParams && proj.ctorName == ctor &&
    isProtected env field == !stx[10].isNone && isProtected env recOn &&
    isAuxRecursor env recOn && isAuxRecursor env casesOn &&
    getReducibilityStatusCore env recOn == .reducible &&
    getReducibilityStatusCore env casesOn == .reducible &&
    f.hints == .abbrev && f.type.equal c.type &&
    projection.value.getLambdaBody == .proj name 0 (.bvar 0) &&
    iffThm.value.getLambdaBody.isAppOfArity ``Iff.intro 4
  let records ← names.mapM lookup
  guard <| records.all fun entry =>
    !entry.isUnsafe && !entry.type.hasSorry && (entry.value? (allowOpaque := true)).all
      (fun v => !v.hasSorry) && (env.setExporting true).contains entry.name
  return records

/-- Match the original command and all eight kernel outputs to the closed class producer.
The caller must additionally require the exact independently observed declaration delta. -/
def verifiedLawOutputs? (input : Parser.InputContext) (pmctx : Parser.ParserModuleContext)
    (stx : Syntax) (after : Environment) : Option (Array Name) := do
  guard <| trustedLawDispatch pmctx.env stx
  let first := (lawExt.getState pmctx.env).size
  let #[receipt] := (lawExt.getState after)[first:].toArray | none
  guard <| receipt.moduleName == pmctx.env.mainModule && receipt.moduleName == after.mainModule &&
    receipt.source == input.inputString && receipt.options == pmctx.options &&
    receipt.command.eqWithInfo stx
  let actual ← lawOutputs? after pmctx.currNamespace stx
  guard <| receipt.outputs.size == actual.size &&
    (receipt.outputs.zip actual).all (fun (a, b) => sameLawOutput a b) &&
    actual.all (fun a => !(pmctx.env.setExporting false).contains a.name)
  return actual.map (·.name)

private structure Parameter where
  name : Name
  type : Expr
  info : BinderInfo

private partial def lawParameters (ctx : Context) (params : Array Parameter)
    (abbrevs : Array Expr) : Read (Context × Array Parameter × Array Expr) := do
  if ← takeToken ":" then
    expectToken "Prop"
    expectToken "where"
    return (ctx, params, abbrevs)
  if ← takeToken "let" then
    let n ← binderName
    if ctx.locals.any (·.1 == n) then throw "duplicate local abbreviation"
    expectToken ":="
    let e ← expression ctx
    expectToken ";"
    let e' := params.foldr (fun p v => Expr.lam p.name p.type v p.info) e
    return ← lawParameters { ctx with locals := (n, e) :: ctx.locals } params (abbrevs.push e')
  let (right, bi) ←
    if ← takeToken "(" then pure (")", BinderInfo.default)
    else if ← takeToken "[" then pure ("]", BinderInfo.instImplicit)
    else throw "expected a parameter or the result sort"
  let n ← binderName
  if (ctx.locals.any (·.1 == n)) then throw "duplicate parameter"
  expectToken ":"
  let ty ← expression ctx
  expectToken right
  if bi.isInstImplicit && !ty.getAppFn.constName?.any (isClass ctx.env) then
    throw "instance parameter must have a class head"
  return ← lawParameters (ctx.bind n) (params.push ⟨n, ty, bi⟩) abbrevs

private def addLaw (name iffName : Name) (levels : List Name) (params : Array Parameter)
    (fieldStx : Syntax) (law : Expr) (protect : Bool) : Meta.MetaM Unit := do
  -- The aliases name the instance arguments within the grammar. Only the native anonymous
  -- instance binders are exposed on the generated declarations.
  let binders ← params.mapM fun b => do
    if b.info.isInstImplicit then
      return { b with name := ← mkFreshUserName `inst }
    return b
  let close := fun t => binders.foldr (fun b e => Expr.forallE b.name b.type e b.info) t
  let lvls := levels.map Level.param
  let cls := close (mkSort .zero)
  let constructor := name ++ `mk
  let field := fieldStx.getId
  let projection := name ++ field
  -- The final binder is the field proof, so the parameters start at de Bruijn index one.
  let args := (Array.range binders.size).map fun i => mkBVar (binders.size ∸ i)
  let result := mkAppN (mkConst name lvls) args
  let value := mkAppN (mkConst constructor lvls) args
  let ctorType := (close (.forallE field law result .default)).inferImplicit binders.size true
  let flat := binders.foldr (fun b e => Expr.lam b.name b.type e b.info)
    (.lam field law (mkApp value (.bvar 0)) .default)
  Meta.check (close law)
  unless ← Meta.isProp (close law) do
    throwError "priority-independent class: expected a proof field"
  addDecl <| .inductDecl levels binders.size [⟨name, cls, [⟨constructor, ctorType⟩]⟩] false
  mkRecOn name
  mkCasesOn name
  -- Match the inductive elaborator's realization contexts before installing class projections.
  enableRealizationsForConst name
  enableRealizationsForConst constructor
  Meta.mkProjections name #[{ref := fieldStx, projName := projection}] true
  if protect then modifyEnv (addProtected · projection)
  modifyEnv fun env => Lean.registerStructure env {
    structName := name
    fields := #[{
      fieldName := field
      projFn := projection
      binderInfo := .default
      subobject? := none }] }
  addDecl <| .defnDecl {
    name := mkFlatCtorOfStructCtorName constructor
    levelParams := levels
    type := ctorType
    value := flat
    hints := .abbrev
    safety := .safe }
  setStructureParents name #[]
  discard <| computeStructureResolutionOrder name false
  setEnv (← ofExcept <| addClass (← getEnv) name)
  enableRealizationsForConst projection
  -- Prove the named equivalence with casesOn and the constructor. No search occurs here.
  let proofParams ← binders.mapM fun b => do
    if b.name.hasMacroScopes then return b
    return { b with name := ← mkFreshUserName b.name }
  let closeValue := fun v => proofParams.foldr (fun b e => Expr.lam b.name b.type e b.info) v
  let lhs := result.lowerLooseBVars 1 1
  let iffType := close (mkApp2 (mkConst ``Iff) lhs law)
  let cases := mkAppN (mkConst (mkCasesOnName name) (.zero :: lvls)) args
  let motive := Expr.lam `x result (law.liftLooseBVars 0 2) .default
  let step := Expr.lam (← mkFreshUserName field) (law.liftLooseBVars 0 1) (.bvar 0) .default
  let forward := Expr.lam (← mkFreshUserName `a) lhs (mkApp3 cases motive (.bvar 0) step) .default
  let reverse := Expr.lam (← mkFreshUserName `a) law (mkApp value (.bvar 0)) .default
  let body := closeValue (mkApp4 (mkConst ``Iff.intro) lhs law forward reverse)
  addDecl <| .thmDecl { name := iffName, levelParams := levels, type := iffType, value := body }

/-- Install the explicitly written predicate class and its generated projections. -/
@[command_elab explicitLaw]
def elabLaw : CommandElab := fun stx => do
  unless trustedLawDispatch (← getEnv) stx do
    throwError "priority-independent class: unsupported command dispatch"
  let scope ← getScope
  unless scope.isPublic && !scope.isMeta do throwError "expected a public class"
  let saved ← get
  try withExporting (isExporting := true) do
    let id := stx[7]
    let field := stx[11]
    let (name, _) ← mkDeclName (← getCurrNamespace) {} id.getId
    let (iffName, _) ← mkDeclName (← getCurrNamespace) {} stx[5].getId
    let env ← getEnv
    let ns ← getCurrNamespace
    unless (lawNames ns stx).all (fun n => !(env.setExporting false).contains n) do
      throwError "priority-independent class: a generated name is already in use"
    let parse : Read (List Name × Array Parameter × Array Expr × Expr) := do
      let levels ← universes
      let (ctx, params, abbrevs) ← lawParameters {
        env, levels, allowPrivate := false, privateValue := false } #[] #[]
      let law ← expression ctx
      expectToken "end_class"
      unless (← get).isEmpty do throw "extra input"
      return (levels, params, abbrevs, law)
    let tokens := stx[8].getArgs ++ stx[13].getArgs
    let (levels, params, abbrevs, law) ← match parse.run tokens.toList with
      | .ok (result, _) => pure result
      | .error e => throwError "priority-independent class: {e}"
    let opts := debug.skipKernelTC.set (Elab.async.set (← getOptions) false) false
    liftCoreM <| withOptions (fun _ => opts) <| Meta.MetaM.run' do
      for a in abbrevs do
        if a.hasSorry then throwError "recovered parameter abbreviation"
        Meta.check a
      if law.hasSorry then throwError "recovered class field"
      addLaw name iffName levels params field law (!stx[10].isNone)
    let proj := name ++ field.getId
    addDeclarationRangesFromSyntax name stx id
    addDeclarationRangesFromSyntax proj field field
    addDeclarationRangesFromSyntax (name ++ `mk) stx id
    if let some doc := stx[1].getArgs[0]? then addDocStringCore name (← getDocStringText ⟨doc⟩)
    if let some doc := stx[9].getArgs[0]? then addDocStringCore proj (← getDocStringText ⟨doc⟩)
    addDeclarationRangesFromSyntax iffName stx stx[5]
    let some outputs := lawOutputs? (← getEnv) ns stx |
      throwError "priority-independent class: missing or inconsistent outputs"
    if (← get).messages.hasErrors then throwError "priority-independent class: declaration failed"
    let receipt : LawReceipt := ⟨env.mainModule, (← getFileMap).source, scope.opts, stx, outputs⟩
    modifyEnv fun e => lawExt.modifyState e (·.push receipt)
  catch ex =>
    set saved
    throw ex

end Mathlib.Elab.PriorityIndependent.ExplicitTheorems
