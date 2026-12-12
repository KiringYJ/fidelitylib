/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Mathlib.Lean.Elab.PriorityIndependent.Producers
public meta import Mathlib.Lean.Name
public meta import Lean.Elab.MutualInductive
public meta import Lean.Meta.Constructions.CtorIdx
meta import Lean.Compiler.InlineAttrs
meta import Lean.DeclarationRange
meta import Lean.Elab.Inductive
meta import Lean.Elab.Structure
meta import Lean.Meta.CompletionName
meta import Lean.Meta.Constructions.CasesOn
meta import Lean.Util.Sorry

/-! # Provenance of native inductive declarations

The original command and declaration ranges identify the primary inductive. Kernel metadata
links its constructors and recursor. The native recursor determines the two auxiliary
recursor wrappers. The constructor order and verified case eliminator determine the
constructor index. For structures without parents the flat constructor can be a direct
application of the constructor to the full telescope. Structure and projection metadata,
together with the projection body, link direct field and subobject projections. These receipts
attest ownership. They do not justify choices made while elaborating the declaration.
-/

public meta section

namespace Mathlib.Elab.PriorityIndependent.Producer

open Lean Elab

private def trustedInductive (env : Environment) (kind : Name) : Bool := Id.run do
  let isStructure := kind == ``Parser.Command.«structure»
  unless isStructure || kind == ``Parser.Command.«inductive» ||
      kind == ``Parser.Command.classInductive do return false
  let handlers := Command.commandElabAttribute.getEntries env ``Parser.Command.declaration
  let native := `Lean.Elab.Command.elabDeclaration
  unless handlers.map (·.declName) == [native] ||
      handlers.map (·.declName) == [`Mathlib.OperatorPolicy.elabDeclaration, native] do return false
  unless (macroAttribute.getEntries env ``Parser.Command.declaration).map (·.declName) ==
      [`Lean.Elab.Tactic.Do.expandDefContract, `Lean.Elab.Command.expandNamespacedDeclaration] do
    return false
  let [entry] := Command.inductiveElabAttr.getEntries env kind | return false
  return entry.isBuiltin && entry.declName ==
    (if isStructure then `Lean.Elab.Command.Structure.elabStructureCommand
      else `Lean.Elab.Command.elabInductiveCommand)

private def matchesRange (input : Parser.InputContext) (r : DeclarationRange)
    (s : Syntax.Range) : Bool :=
  r.pos == input.fileMap.toPosition s.start && r.endPos == input.fileMap.toPosition s.stop

private partial def commandSnapshot? (input : Parser.InputContext) (moduleName ns : Name)
    (stx : Syntax) (ctx? : Option CommandContextInfo := none) :
    InfoTree → Option (Environment × PersistentArray InfoTree)
  | .context (.commandCtx ctx) tree => commandSnapshot? input moduleName ns stx (some ctx) tree
  | .context _ tree => commandSnapshot? input moduleName ns stx ctx? tree
  | .node (.ofCommandInfo info) children => do
    let ctx ← ctx?
    guard (ctx.env.mainModule == moduleName && ctx.currNamespace == ns &&
      ctx.fileMap.source == input.inputString && info.stx == stx &&
      info.stx.getRange? == stx.getRange? &&
      (info.elaborator == `Lean.Elab.Command.elabDeclaration ||
        info.elaborator == `Mathlib.OperatorPolicy.elabDeclaration))
    return (ctx.env, children)
  | _ => none

-- Native inductive and structure elaboration emit binder info for authored names.
-- A nested command or macro expansion does not witness a binder of this command.
private partial def binderWitness (input : Parser.InputContext) (decl : Name)
    (range : DeclarationRange) : InfoTree → Bool
  | .context _ child => binderWitness input decl range child
  | .node (.ofCommandInfo _) _ | .node (.ofMacroExpansionInfo _) _ => false
  | .node info children =>
    (match info with
      | .ofTermInfo term => term.isBinder && term.expr.isConstOf decl &&
        (term.stx.getRange? (canonicalOnly := true)).any (matchesRange input range)
      | _ => false) || children.any (binderWitness input decl range)
  | .hole _ => false

private def sameInductive (a b : InductiveVal) : Bool :=
  a.name == b.name && a.levelParams == b.levelParams && a.type.equal b.type &&
    a.all == b.all && a.ctors == b.ctors && a.numNested == b.numNested &&
    a.numParams == b.numParams && a.numIndices == b.numIndices && a.isRec == b.isRec &&
    a.isUnsafe == b.isUnsafe && a.isReflexive == b.isReflexive

private def isKernelRecursor (ind : InductiveVal) (ctors : List ConstructorVal)
    (recursor : RecursorVal) : Bool :=
  !recursor.type.hasSorry && recursor.all == [ind.name] && recursor.numParams == ind.numParams &&
    recursor.numIndices == ind.numIndices && recursor.getMajorInduct == ind.name &&
    recursor.rules.map (·.ctor) == ind.ctors &&
    (recursor.rules.zip ctors).all (fun (rule, ctor) =>
      rule.nfields == ctor.numFields && !rule.rhs.hasSorry)

-- `recOn` moves the indices and major premise before the minor premises.
private def expectedRecOn (recursor : RecursorVal) (name : Name) :
    Meta.MetaM (Option DefinitionVal) :=
  Meta.forallTelescope recursor.type fun params result => do
    unless params.size == recursor.getMajorIdx + 1 do return none
    let minor := recursor.getFirstMinorIdx
    let index := recursor.getFirstIndexIdx
    let reordered := params.extract 0 minor ++ params.extract index params.size ++
      params.extract minor index
    let fn := mkConst recursor.name (recursor.levelParams.map Level.param)
    return some {
      name
      levelParams := recursor.levelParams
      type := ← Meta.mkForallFVars reordered result
      value := ← Meta.mkLambdaFVars reordered (mkAppN fn params)
      hints := .abbrev
      safety := .safe
    }

private def matchesDefinition (env : Environment) (expected : DefinitionVal) : Bool := Id.run do
  let some (.defnInfo actual) := env.checked.get.find? expected.name | return false
  return actual.name == expected.name && actual.levelParams == expected.levelParams &&
    actual.type.equal expected.type && actual.value.equal expected.value &&
    actual.hints == expected.hints && actual.safety == expected.safety &&
    actual.all == expected.all

private def agreesWithWrapper (env : Environment) (expected : DefinitionVal) : Bool :=
  matchesDefinition env expected && isAuxRecursor env expected.name &&
    getReducibilityStatusCore env expected.name == .reducible

-- Reconstruct the native case split from the kernel constructor signatures. Calling mkCtorIdx
-- on the post-command environment would just find the declaration already present.
private def expectedCtorIdx (ind : InductiveVal) (ctors : List ConstructorVal) :
    Meta.MetaM (Option DefinitionVal) := do
  let casesOn := mkCasesOnName ind.name
  let some cases := (← getEnv).find? casesOn | return none
  if ctors.isEmpty || (← Meta.isPropFormerType ind.type) ||
      cases.levelParams.length != ind.levelParams.length + 1 then return none
  let name := mkCtorIdxName ind.name
  let some actual := (← getEnv).checked.get.find? name | return none
  -- mkArrow gives its anonymous domain a fresh inaccessible name. Reuse only that hygiene
  -- stamp so both environments must agree on every binder and on the entire type.
  let mut arrow := actual.type
  for _ in [:(ind.numParams + ind.numIndices)] do
    let .forallE _ _ rest _ := arrow | return none
    arrow := rest
  let .forallE arg _ _ .default := arrow | return none
  unless arg.hasMacroScopes && arg.eraseMacroScopes == `x do return none
  let levels := ind.levelParams.map Level.param
  let nat := mkConst ``Nat
  Meta.forallBoundedTelescope ind.type (ind.numParams + ind.numIndices) fun xs _ => do
    Meta.withImplicitBinderInfos xs do
      let carrier := mkAppN (mkConst ind.name levels) xs
      let type ← Meta.mkForallFVars xs (.forallE arg carrier nat .default)
      let value ← Meta.withLocalDeclD `x carrier fun x => do
        if ctors.length == 1 then
          return ← Meta.mkLambdaFVars (xs.push x) (mkRawNatLit 0)
        let params := xs.extract 0 ind.numParams
        let indices := xs.extract ind.numParams xs.size
        let motive ← Meta.mkLambdaFVars (indices.push x) nat
        let major := mkApp (mkAppN (mkConst casesOn (Level.one :: levels)) params) motive
        let mut body := mkApp (mkAppN major indices) x
        for ctor in ctors do
          let fields ← Meta.instantiateForall ctor.type params
          let branch ← Meta.forallBoundedTelescope fields ctor.numFields fun ys _ =>
            Meta.mkLambdaFVars ys (mkRawNatLit ctor.cidx)
          body := mkApp body branch
        Meta.mkLambdaFVars (xs.push x) body
      let hints := ReducibilityHints.regular (getMaxHeight (← getEnv) value + 1)
      return some {
        name
        levelParams := ind.levelParams
        type, value, hints
        safety := .safe }

private def agreesWithCtorIdx (env : Environment) (ind : InductiveVal)
    (expected : DefinitionVal) : Bool :=
  -- A fresh output must use the current module's attribute state. Imported enum attributes
  -- live in a separate table and cannot establish the origin of a new constructor index.
  let localAttrs := Compiler.inlineAttrs.ext.getState (asyncDecl := expected.name) env
  (env.getModuleIdxFor? expected.name).isNone && matchesDefinition env expected &&
    isProtected env expected.name &&
    Meta.completionBlackListExt.isTagged env expected.name &&
    isMarkedMeta env expected.name == isMarkedMeta env ind.name &&
    localAttrs.find? expected.name == (if ind.numCtors == 1 then some .macroInline else none)

private def recursorWrappers (ind : InductiveVal) (ctors : List ConstructorVal)
    (snapshot after : Environment) (eligible : Name → Bool) :
    Command.CommandElabM (Array Name) := do
  let recName := mkRecName ind.name
  let recOn := mkRecOnName ind.name
  let casesOn := mkCasesOnName ind.name
  unless eligible recName && (eligible recOn || eligible casesOn) do return #[]
  let some (.recInfo recursor) := after.checked.get.find? recName | return #[]
  let some (.recInfo prior) := snapshot.checked.get.find? recName | return #[]
  unless recursor == prior && !recursor.isUnsafe && recursor.numMotives == 1 &&
      recursor.numMinors == ctors.length && isKernelRecursor ind ctors recursor do return #[]
  let agrees := fun defn => agreesWithWrapper snapshot defn && agreesWithWrapper after defn
  let mut names := #[]
  if eligible recOn && isProtected snapshot recOn && isProtected after recOn then
    if let some expected ← withEnv snapshot <| Command.liftCoreM <|
        Meta.MetaM.run' (expectedRecOn recursor recOn) then
      if agrees expected then names := names.push recOn
  if eligible casesOn && snapshot.contains ``PUnit then
    -- The pinned kernel builder returns a declaration without modifying the environment.
    if let .ok (.defnDecl expected) := mkCasesOnImp snapshot.toKernelEnv ind.name then
      if expected.name == casesOn && agrees expected then names := names.push casesOn
  return names

-- A genuine projection elaborated by `mkProjections` has a constructor field index
-- in both environment tables and returns the corresponding primitive projection.
private def isDirectProjection (env : Environment) (ind : InductiveVal)
    (ctor : ConstructorVal) (name : Name) (body : Expr) : Bool := Id.run do
  let some info := getStructureInfo? env ind.name | return false
  let some proj := env.getProjectionFnInfo? name | return false
  unless info.structName == ind.name && info.fieldNames.size == ctor.numFields &&
      proj.ctorName == ctor.name && proj.numParams == ctor.numParams &&
      proj.fromClass == isClass env ind.name && info.getProjFn? proj.i == some name do return false
  let mut body := body
  for _ in *...(ctor.numParams + 1) do
    let .lam _ _ result _ := body.consumeMData | return false
    body := result
  return body.consumeMData == .proj ind.name proj.i (.bvar 0)

-- Without parent fields the flat constructor is the eta expansion of the sole constructor.
-- Its lambda uses the parameter modes of the structure header, before the constructor's
-- implicit-parameter inference. Field domains keep their original dependencies.
private def directFlatCtor? (ind : InductiveVal) (ctors : List ConstructorVal)
    (before snapshot after : Environment) (eligible : Name → Bool) : Option Name := do
  let [ctor] := ctors | none
  let name := mkFlatCtorOfStructCtorName ctor.name
  guard <| eligible ctor.name && eligible name && !(before.setExporting false).contains name
  guard <| !ind.isRec && ind.numIndices == 0 && ctor.levelParams == ind.levelParams
  for env in [snapshot, after] do
    let info ← getStructureInfo? env ind.name
    guard <| info.structName == ind.name && info.parentInfo.isEmpty &&
      info.fieldNames.size == ctor.numFields && info.fieldInfo.all (·.subobject?.isNone)
  let mut header := ind.type
  let mut telescope := ctor.type
  let arity := ind.numParams + ctor.numFields
  let mut binders := []
  let mut value := mkConst ctor.name (ctor.levelParams.map Level.param)
  for i in [:arity] do
    let .forallE n domain tail info := telescope | none
    let mut binder := info
    if i < ind.numParams then
      let .forallE param ty rest bi := header | none
      guard <| param == n && ty.equal domain
      binder := bi
      header := rest
    binders := (n, domain, binder) :: binders
    telescope := tail
    value := mkApp value (.bvar (arity ∸ (i + 1)))
  guard <| header.isSort && telescope.isAppOfArity ind.name ind.numParams
  for (n, domain, info) in binders do
    value := .lam n domain value info
  let expected : DefinitionVal := {
    name
    levelParams := ctor.levelParams
    type := ctor.type
    value
    hints := .abbrev
    safety := .safe }
  guard <| matchesDefinition snapshot expected && matchesDefinition after expected
  return name

private def isSubobjectProjection (env : Environment) (owner name : Name) : Bool :=
  (getStructureInfo? env owner).any fun info =>
    info.fieldInfo.any fun field => field.projFn == name && field.subobject?.any fun parent =>
      (getStructureInfo? env parent).isSome && info.parentInfo.any fun entry =>
        entry.structName == parent && entry.projFn == name && entry.subobject

private def checkedRanges (before snapshot after : Environment) (decl : Name) :
    Command.CommandElabM (Option DeclarationRanges) := do
  let ranges : Command.CommandElabM (Option DeclarationRanges) := findDeclarationRanges? decl
  if (← withEnv before ranges).isSome then return none
  let some witnessed ← withEnv snapshot ranges | return none
  let some active ← withEnv after ranges | return none
  return if witnessed.range == active.range && witnessed.selectionRange == active.selectionRange
    then some active else none

-- On an unindexed proposition with one constructor whose fields are independent proofs,
-- mk_iff takes the conjunction of the field types, in constructor order.
private def expectedIff? (ind : InductiveVal) (ctor : ConstructorVal) :
    Meta.MetaM (Option Expr) :=
  Meta.forallTelescope ind.type fun params sort => do
    unless sort.isProp && params.size == ind.numParams && ctor.numFields > 0 do return none
    let lhs := mkAppN (mkConst ind.name (ind.levelParams.map Level.param)) params
    let mut telescope ← Meta.instantiateForall ctor.type params
    let mut fields := []
    for _ in [:ctor.numFields] do
      let .forallE _ domain tail _ := telescope | return none
      if tail.hasLooseBVar 0 || !(← Meta.isProp domain) then return none
      fields := domain :: fields
      telescope := tail.lowerLooseBVars 1 1
    let last :: rest := fields | return none
    unless telescope.equal lhs do return none
    let rhs := rest.foldl (fun result field => mkApp2 (mkConst ``And) field result) last
    return some (← Meta.mkForallFVars params (mkApp2 (mkConst ``Iff) lhs rhs))

private partial def iffWitness (attr : Syntax) (handler name : Name) (input : Parser.InputContext)
    (range : DeclarationRange) : InfoTree → Bool
  | .context _ child => iffWitness attr handler name input range child
  | .node (.ofCommandInfo info) children =>
    info.elaborator == handler && info.stx.eqWithInfo attr &&
      children.any (binderWitness input name range)
  | _ => false

-- Require the attribute command itself to have introduced the theorem at its written span.
-- The presence of the conventional name in the final environment is insufficient.
private def generatedIff? (input : Parser.InputContext) (stx : Syntax) (ind : InductiveVal)
    (ctor : ConstructorVal) (before snapshot after : Environment)
    (children : PersistentArray InfoTree) (eligible : Name → Bool) :
    Command.CommandElabM (Option Name) := do
  let #[inst] := stx[0][1][0][1].getArgs | return none
  let attr := inst[1]
  unless inst.isOfKind ``Parser.Term.attrInstance && inst[0][0].isNone &&
      attr.isOfKind `Mathlib.Tactic.MkIff.mkIff && attr.getNumArgs == 2 &&
      attr[0].isToken "mk_iff" && attr[1].isNone && (attr[0].getHeadInfo matches .original ..) &&
      !isPrivateName ind.name && !ind.isRec && ind.numIndices == 0 && eligible ctor.name do
    return none
  let some span := attr.getRange? (canonicalOnly := true) | return none
  unless String.Pos.Raw.extract input.inputString span.start span.stop == "mk_iff" do return none
  let some cat := Parser.getParserCategory? before `attr | return none
  let .ok handler := getAttributeImpl before `mkIff | return none
  let some idx := before.getModuleIdxFor? handler.ref | return none
  unless (cat.tables.leadingTable.getD `mk_iff []).length == 1 &&
      (macroAttribute.getEntries before attr.getKind).isEmpty &&
      before.header.moduleNames[idx]! == `Mathlib.Tactic.MkIffOfInductiveProp &&
      privateToUserName handler.ref.eraseMacroScopes == `Mathlib.Tactic.MkIff.initFn do return none
  let name := ind.name.decapitalize.appendAfter "_iff"
  unless eligible name do return none
  let some ranges ← checkedRanges before snapshot after name | return none
  unless matchesRange input ranges.range span && matchesRange input ranges.selectionRange span &&
      children.any (iffWitness attr handler.ref name input ranges.selectionRange) do return none
  let some (.thmInfo seen) := snapshot.checked.get.find? name | return none
  let some (.thmInfo actual) := after.checked.get.find? name | return none
  unless seen.levelParams == ind.levelParams && actual.levelParams == seen.levelParams &&
      actual.type.equal seen.type && actual.value.equal seen.value && !actual.value.hasSorry &&
      actual.value.getLambdaBody.isAppOfArity ``Iff.intro 4 do return none
  let some expected ← withEnv snapshot <| Command.liftCoreM <|
      Meta.MetaM.run' (expectedIff? ind ctor) | return none
  return if actual.type.equal expected then some name else none

/-- Collect provenance receipts for the original primary inductive, its witnessed kernel
constructors and recursor, `recOn` and `casesOn` wrappers, constructor index, direct flat
constructor, structure projections, and default `mk_iff` theorems for independent proof fields.
Other helpers, mutual and nested inductives, and macro-produced declarations are unsupported. -/
def authoredInductiveOutputs (input : Parser.InputContext) (pmctx : Parser.ParserModuleContext)
    (stx : Syntax) (after : Command.State) (obs : Observation) :
    Command.CommandElabM (Array OutputKey) := do
  let before := pmctx.env
  let site := obs.site
  unless stx.isOfKind ``Parser.Command.declaration && site.commandKind == stx.getKind &&
      site.moduleName == before.mainModule && site.moduleName == after.env.mainModule &&
      after.infoState.enabled && trustedInductive before stx[1].getKind &&
      (commandErrors after).isEmpty do return #[]
  let .original .. := stx.getHeadInfo | return #[]
  let id := stx[1][1][0]
  let .ident (.original ..) raw written [] := id | return #[]
  unless written.isAtomic && !written.hasMacroScopes do return #[]
  let some span := stx.getRange? (canonicalOnly := true) | return #[]
  let some innerSpan := stx[1].getRange? (canonicalOnly := true) | return #[]
  let some selection := id.getRange? (canonicalOnly := true) | return #[]
  unless site.startByte == span.start.byteIdx && site.endByte == span.stop.byteIdx &&
      span.start ≤ selection.start && selection.stop ≤ span.stop &&
      String.Pos.Raw.extract input.inputString selection.start selection.stop == raw.toString do
    return #[]
  let name := pmctx.currNamespace ++ written
  let isNew := fun n => !before.contains n && !after.env.isImportedConst n
  let #[primary] := #[name, mkPrivateName before name].filter (fun n =>
      isNew n && obs.outputs.contains n && after.env.contains n) | return #[]
  let #[ (snapshot, children) ] := after.infoState.trees.toArray.filterMap
    (commandSnapshot? input site.moduleName pmctx.currNamespace stx) | return #[]
  let some (.inductInfo ind) := after.env.checked.get.find? primary | return #[]
  let some (.inductInfo witnessed) := snapshot.checked.get.find? primary | return #[]
  unless ind.all == [primary] && !ind.isNested && !ind.isUnsafe && !ind.type.hasSorry &&
      sameInductive witnessed ind do return #[]
  let some ranges ← checkedRanges before snapshot after.env primary | return #[]
  unless matchesRange input ranges.range span &&
      matchesRange input ranges.selectionRange selection &&
      children.any (binderWitness input primary ranges.selectionRange) do return #[]
  let ctors := ind.ctors.zipIdx.filterMap fun (name, i) => do
    guard (isNew name)
    let .ctorInfo ctor ← after.env.checked.get.find? name | none
    let .ctorInfo witnessed ← snapshot.checked.get.find? name | none
    guard (ctor == witnessed && ctor.induct == primary && ctor.cidx == i &&
      ctor.numParams == ind.numParams && !ctor.type.hasSorry)
    return ctor
  unless ctors.length == ind.ctors.length do return #[]
  let eligible := fun name => isNew name && obs.outputs.contains name
  let mut names := #[primary] ++ (← recursorWrappers ind ctors snapshot after.env eligible)
  let ctorIdx := mkCtorIdxName primary
  if names.contains (mkCasesOnName primary) && eligible ctorIdx &&
      pmctx.options.getBool `genCtorIdx true && !(before.setExporting false).contains ctorIdx then
    if let some expected ← withEnv snapshot <| Command.liftCoreM <|
        withExporting (isExporting := !isPrivateName primary) <|
          Meta.MetaM.run' (expectedCtorIdx ind ctors) then
      if agreesWithCtorIdx snapshot ind expected && agreesWithCtorIdx after.env ind expected then
        names := names.push ctorIdx
  if stx[1].isOfKind ``Parser.Command.«structure» then
    if let some flat := directFlatCtor? ind ctors before snapshot after.env eligible then
      names := names.push flat
    if names.contains (mkCasesOnName primary) then
      if let [ctor] := ctors then
        if let some theoremName ← generatedIff? input stx ind ctor before snapshot after.env
            children eligible then
          names := names.push theoremName
  for output in obs.outputs do
    unless isNew output && !names.contains output do continue
    let some current := after.env.checked.get.find? output | continue
    let some witnessed := snapshot.checked.get.find? output | continue
    match current, witnessed with
    | .ctorInfo ctor, .ctorInfo prior =>
      if ctor == prior && ctors.contains ctor then names := names.push output
    | .recInfo r, .recInfo prior =>
      if r == prior && isKernelRecursor ind ctors r then names := names.push output
    | _, _ =>
      unless stx[1].isOfKind ``Parser.Command.«structure» do continue
      let [ctor] := ctors | continue
      let some value := current.value? (allowOpaque := true) | continue
      unless !value.hasSorry && !current.type.hasSorry && current.type.equal witnessed.type &&
          current.levelParams == witnessed.levelParams &&
          witnessed.value? (allowOpaque := true) == some value &&
          isDirectProjection after.env ind ctor output value &&
          isDirectProjection snapshot ind ctor output value do continue
      let some ranges ← checkedRanges before snapshot after.env output | continue
      if children.any (binderWitness input output ranges.selectionRange) ||
          (isSubobjectProjection after.env primary output &&
            isSubobjectProjection snapshot primary output &&
            matchesRange input ranges.range innerSpan)
        then names := names.push output
  return (names.qsort Name.quickLt (hi := names.size ∸ 1)).map (⟨site, ·⟩)

end Mathlib.Elab.PriorityIndependent.Producer
