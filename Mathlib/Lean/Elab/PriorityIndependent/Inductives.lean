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
public meta import Lean.Meta.Injective
meta import Lean.Compiler.InlineAttrs
meta import Lean.DeclarationRange
meta import Lean.Elab.Inductive
meta import Lean.Elab.Structure
meta import Lean.Meta.CompletionName
meta import Lean.Meta.Constructions.CasesOn
meta import Lean.Meta.Constructions.NoConfusion
meta import Lean.Meta.SizeOf
meta import Lean.Util.Sorry

/-! # Provenance of native inductive declarations

The original command and declaration ranges identify the primary inductive. Kernel metadata
links its constructors and recursor. The native recursor determines the two auxiliary
recursor wrappers. The constructor order and verified case eliminator determine the
constructor index. For single-constructor structures the native no-confusion, size and
injectivity constructions can be replayed from the checked signatures and any tactic syntax
re-quoted from the written field defaults. A flat constructor follows the structure's
tree of embedded parents. An inherited projection follows the corresponding field or parent
from the written `extends` list. An inherited default combines the selected ancestor's explicit
default with the flattened fields. These receipts attest ownership. They do not justify choices
made while elaborating the declaration.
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

private def matchesDefinition (env : Environment) (expected : DefinitionVal)
    (sameExpr : Expr → Expr → Bool := Expr.equal) : Bool := Id.run do
  let some (.defnInfo actual) := env.checked.get.find? expected.name | return false
  return actual.name == expected.name && actual.levelParams == expected.levelParams &&
    sameExpr actual.type expected.type && sameExpr actual.value expected.value &&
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

-- Replay runs with a fresh name generator. Forget its hygiene stamps on binders, retaining
-- their underlying names, binding modes and domains. Constant names and metadata stay exact.
private partial def eraseBinderScopes (e : Expr) : Expr :=
  e.replace fun e => match e with
    | .forallE name domain body mode =>
      if name.hasMacroScopes then
        some (.forallE name.eraseMacroScopes (eraseBinderScopes domain)
          (eraseBinderScopes body) mode)
      else none
    | .lam name domain body mode =>
      if name.hasMacroScopes then
        some (.lam name.eraseMacroScopes (eraseBinderScopes domain)
          (eraseBinderScopes body) mode)
      else none
    | .letE name type value body nonDep =>
      if name.hasMacroScopes then
        some (.letE name.eraseMacroScopes (eraseBinderScopes type) (eraseBinderScopes value)
          (eraseBinderScopes body) nonDep)
      else none
    | _ => none

private def sameNoConfusionInfo : Option NoConfusionInfo → Option NoConfusionInfo → Bool
  | some (.regular a l r), some (.regular b l' r') => a == b && l == l' && r == r'
  | some (.perCtor a f), some (.perCtor b f') => a == b && f == f'
  | none, none => true
  | _, _ => false

private def sameReplayExpr (a b : Expr) : Bool :=
  (eraseBinderScopes a).equal (eraseBinderScopes b)

private def agreesWithReplay (env replay : Environment) (candidate : Name)
    (sameExpr : Expr → Expr → Bool) : Bool :=
  match replay.checked.get.find? candidate, env.checked.get.find? candidate with
  | some (.defnInfo expected), _ =>
    !expected.type.hasSorry && !expected.value.hasSorry && matchesDefinition env expected sameExpr
  | some (.thmInfo expected), some (.thmInfo actual) =>
    actual.name == expected.name && actual.levelParams == expected.levelParams &&
      !expected.type.hasSorry && !expected.value.hasSorry &&
      sameExpr actual.type expected.type && sameExpr actual.value expected.value &&
      actual.all == expected.all
  | _, _ => false

private def agreesWithSimpReplay (env replay : Environment) (candidate : Name) : Bool := Id.run do
  let relevant := fun env =>
    let simp := Meta.simpExtension.getState env
    let collect := fun (acc : Array Meta.SimpTheorem) thm =>
      if thm.origin.key == candidate then acc.push thm else acc
    (simp.isLemma (.decl candidate), simp.erased.contains (.decl candidate),
      simp.pre.foldValues (init := #[]) collect ++ simp.post.foldValues (init := #[]) collect)
  let (actualLemma, actualErased, actual) := relevant env
  let (expectedLemma, expectedErased, expected) := relevant replay
  return actualLemma == expectedLemma && actualErased == expectedErased &&
    actual.size == expected.size && (actual.zip expected).all (fun (a, b) =>
      a.origin == b.origin && a.keys == b.keys && a.levelParams == b.levelParams &&
        a.proof.equal b.proof && a.priority == b.priority && a.post == b.post &&
        a.perm == b.perm && a.rfl == b.rfl && a.backwardRfl == b.backwardRfl)

private def agreesWithGrindReplay (env replay : Environment) (candidate : Name) : Bool := Id.run do
  let actual := (Meta.Grind.grindExt.getState env).ematch
  let expected := (Meta.Grind.grindExt.getState replay).ematch
  let origin := Meta.Grind.Origin.decl candidate
  let actualThms := actual.find origin
  let expectedThms := expected.find origin
  return actual.contains origin == expected.contains origin &&
    actual.isErased origin == expected.isErased origin &&
    actualThms.length == expectedThms.length && (actualThms.zip expectedThms).all (fun (a, b) =>
      a.origin == b.origin && a.symbols == b.symbols && a.levelParams == b.levelParams &&
        a.numParams == b.numParams && a.kind == b.kind && a.minIndexable == b.minIndexable &&
        a.cnstrs.isEmpty && b.cnstrs.isEmpty && a.proof.equal b.proof &&
        a.patterns.length == b.patterns.length &&
        (a.patterns.zip b.patterns).all (fun (a, b) => sameReplayExpr a b))

private def stockSizeOfAttributes (env : Environment) : Bool :=
  (getAttributeImpl env `simp).toOption.any (·.ref == ``Meta.simpExtension) &&
    (getAttributeImpl env `grind).toOption.any (·.ref == ``Meta.Grind.grindExt)

private def agreesWithInstanceReplay (env replay : Environment) (candidate : Name) : Bool :=
    Id.run do
  let actual := Meta.instanceExtension.getState env
  let expected := Meta.instanceExtension.getState replay
  let some a := actual.instanceNames.find? candidate | return false
  let some b := expected.instanceNames.find? candidate | return false
  return !actual.erased.contains candidate && a.globalName? == some candidate &&
    a.keys == b.keys && a.val.equal b.val && a.attrKind == b.attrKind && a.priority == b.priority

-- Auxiliary constructions run before structure projections and attributes are registered.
-- Reintroduce the witnessed signatures and source-quoted syntax in the pre-command
-- environment. The native generators cannot see later outputs.
private def auxiliaryStructureOutputs (ind : InductiveVal) (ctor : ConstructorVal)
    (before snapshot after : Environment) (opts : Options) (eligible : Name → Bool)
    (autoParams : Array DefinitionVal) (isStructureClass : Bool) :
    Command.CommandElabM (Array Name) := do
  let typeName := ind.name.str "noConfusionType"
  let name := ind.name.str "noConfusion"
  let ctorName := ctor.name.str "noConfusion"
  let noConfusion := #[typeName, name, ctorName]
  let sizeFn := ind.name.str "_sizeOf_1"
  let sizeInst := ind.name.str "_sizeOf_inst"
  let sizeSpec := Meta.mkSizeOfSpecLemmaName ctor.name
  let inj := Meta.mkInjectiveTheoremNameFor ctor.name
  let injEq := Meta.mkInjectiveEqTheoremNameFor ctor.name
  let supportsExtras := !isStructureClass && !ind.isRec
  let extras := if supportsExtras then #[sizeFn, sizeInst, sizeSpec, inj, injEq] else #[]
  let candidates := noConfusion ++ extras
  unless eligible ctor.name && candidates.any eligible &&
      candidates.all (!(before.setExporting false).contains ·) &&
      before.contains ``PUnit && before.contains ``Eq && before.contains ``HEq do return #[]
  try
    let replay ← withEnv before <| Command.liftCoreM <|
        withOptions (fun _ => Elab.async.set opts false) <|
        withExporting (isExporting := !isPrivateName ind.name && !isPrivateName ctor.name) do
      for param in autoParams do
        addDecl (.defnDecl param)
        modifyEnv (markMeta · param.name)
      let signatures : InductiveType := ⟨ind.name, ind.type, [⟨ctor.name, ctor.type⟩]⟩
      addDecl (.inductDecl ind.levelParams ind.numParams [signatures] false)
      Meta.MetaM.run' do
        Lean.mkCasesOn ind.name
        Lean.mkNoConfusion ind.name
        if supportsExtras then
          if stockSizeOfAttributes before && #[sizeFn, sizeInst, sizeSpec].any eligible then
            let save ← Meta.saveState
            try Meta.mkSizeOfInstances ind.name catch _ => save.restore
          if #[inj, injEq].any eligible then
            let save ← Meta.saveState
            try Meta.mkInjectiveTheorems ind.name catch _ => save.restore
      getEnv
    let agrees := fun candidate env =>
      agreesWithReplay env replay candidate sameReplayExpr &&
      getReducibilityStatusCore env candidate == getReducibilityStatusCore replay candidate &&
      isProtected env candidate == isProtected replay candidate &&
      Meta.completionBlackListExt.isTagged env candidate ==
        Meta.completionBlackListExt.isTagged replay candidate &&
      sameNoConfusionInfo (noConfusionExt.find? env candidate)
        (noConfusionExt.find? replay candidate) &&
      (!(candidate == sizeSpec || candidate == injEq) ||
        agreesWithSimpReplay env replay candidate) &&
      (candidate != sizeSpec || agreesWithGrindReplay env replay candidate)
    let verified := fun candidate =>
      eligible candidate && agrees candidate snapshot && agrees candidate after &&
        agreesWithReplay after snapshot candidate Expr.equal
    let mut names := #[]
    if verified typeName && verified name then
      names := noConfusion.filter verified
    if supportsExtras && verified sizeFn then
      names := names.push sizeFn
      if verified sizeInst && agreesWithInstanceReplay snapshot replay sizeInst &&
          agreesWithInstanceReplay after replay sizeInst then
        names := names.push sizeInst
        if verified sizeSpec then names := names.push sizeSpec
    if supportsExtras && names.contains ctorName && verified inj then
      names := names.push inj
      if verified injEq then names := names.push injEq
    return names
  catch _ =>
    return #[]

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

-- Substituting a rebuilt subobject in a constructor telescope can expose projections
-- on known constructors, in either constant or primitive form. Reduce those applications
-- without unfolding the operations in other field types.
private def reduceFlatFieldProjections (ancestors : NameSet) (type : Expr) :
    Meta.MetaM Expr := do
  let env ← getEnv
  let field? := fun structName i (major : Expr) => do
    guard <| ancestors.contains structName
    let .const name _ := major.getAppFn | none
    let .ctorInfo ctor ← env.find? name | none
    guard <| ctor.induct == structName && major.getAppNumArgs == ctor.numParams + ctor.numFields
    guard <| i < ctor.numFields
    major.getAppArgs[ctor.numParams + i]?
  Meta.transform type (post := fun e => do
    let reduced := match e with
      | .proj structName i major => field? structName i major
      | _ => do
        let .const name _ := e.getAppFn | none
        let proj ← env.getProjectionFnInfo? name
        let .ctorInfo ctor ← env.find? proj.ctorName | none
        let args := e.getAppArgs
        let major ← args[proj.numParams]?
        let field ← field? ctor.induct proj.i major
        return mkAppN field (args.extract (proj.numParams + 1) args.size)
    return match reduced with
      | some value => .visit value
      | none => .continue)

-- Flatten the real subobjects in constructor field order. Other parents share fields
-- already represented by the kernel telescope and contribute no additional arguments.
-- Default functions use field locals with the constructor annotations removed.
private partial def withFlatFields {α : Type} (ancestors : NameSet) (structName : Name)
    (type body : Expr) (fields : Array Expr)
    (finish : Expr → Array Expr → Meta.MetaM (Option α)) (stripAnnotations := false) :
    Meta.MetaM (Option α) := do
  let env ← getEnv
  let some info := getStructureInfo? env structName | return none
  let .const ctorName _ := body.getAppFn | return none
  let some (.ctorInfo ctor) := env.find? ctorName | return none
  unless ctor.induct == structName && info.structName == structName &&
      ctor.numFields == info.fieldNames.size do return none
  let rec visit (i : Nat) (type body : Expr) (fields : Array Expr) :
      Meta.MetaM (Option α) := do
    if h : i < info.fieldNames.size then
      let field := info.fieldNames[i]
      let some fieldInfo := getFieldInfo? env structName field | return none
      let some proj := env.getProjectionFnInfo? fieldInfo.projFn | return none
      let .forallE _ domain rest _ := type | return none
      unless proj.ctorName == ctor.name && proj.numParams == ctor.numParams && proj.i == i &&
          proj.fromClass == isClass env structName do
        return none
      let domain := if stripAnnotations then domain.consumeTypeAnnotations else domain
      let domain ← reduceFlatFieldProjections ancestors domain
      let accept := fun val fields => visit (i + 1) (rest.instantiate1 val) (mkApp body val) fields
      if let some parent := fieldInfo.subobject? then
        let .const parentName levels := domain.getAppFn | return none
        let some (.inductInfo parentInd) := env.find? parent | return none
        let [parentCtor] := parentInd.ctors | return none
        unless parentName == parent && ancestors.contains parent && !parentInd.isRec &&
            domain.getAppNumArgs == parentInd.numParams && parentInd.numIndices == 0 do return none
        let parentBody := mkAppN (mkConst parentCtor levels) domain.getAppArgs
        withFlatFields ancestors parent (← Meta.inferType parentBody) parentBody fields accept
          stripAnnotations
      else
        Meta.withLocalDecl field fieldInfo.binderInfo domain fun val => accept val (fields.push val)
    else
      if type.isForall then return none
      finish body fields
  visit 0 type body fields

private partial def embeddedParents (env : Environment) (name : Name) (seen : NameSet) : NameSet :=
  (getStructureSubobjects env name).foldl (fun seen parent =>
    if seen.contains parent then seen else embeddedParents env parent (seen.insert parent)) seen

private def expectedInheritedFlatCtor (ind : InductiveVal) (ctor : ConstructorVal) :
    Meta.MetaM (Option DefinitionVal) := do
  let env ← getEnv
  let some info := getStructureInfo? env ind.name | return none
  if info.parentInfo.isEmpty then return none
  let ancestors := embeddedParents env ind.name {}
  Meta.forallBoundedTelescope ind.type ind.numParams fun params sort => do
    unless sort.isSort && params.size == ind.numParams do return none
    let body := mkAppN (mkConst ctor.name (ind.levelParams.map Level.param)) params
    let type ← Meta.instantiateForall ctor.type params
    withFlatFields ancestors ind.name type body #[] fun result fields => do
      let value ← Meta.mkLambdaFVars (params ++ fields) result
      let type := (← Meta.inferType value).inferImplicit params.size true
      return some {
        name := mkFlatCtorOfStructCtorName ctor.name
        levelParams := ctor.levelParams
        type, value
        hints := .abbrev
        safety := .safe }

private def inheritedFlatCtor? (ind : InductiveVal) (ctors : List ConstructorVal)
    (before snapshot after : Environment) (eligible : Name → Bool) :
    Command.CommandElabM (Option Name) := do
  let [ctor] := ctors | return none
  let name := mkFlatCtorOfStructCtorName ctor.name
  unless eligible ctor.name && eligible name && !(before.setExporting false).contains name &&
      !ind.isRec && ind.numIndices == 0 && ctor.levelParams == ind.levelParams do return none
  try
    for env in [snapshot, after] do
      let some expected ← withEnv env <| Command.liftCoreM <|
          withExporting (isExporting := !isPrivateName ctor.name) <|
          Meta.MetaM.run' (expectedInheritedFlatCtor ind ctor) | return none
      unless !expected.type.hasSorry && !expected.value.hasSorry &&
          matchesDefinition env expected do return none
    return some name
  catch _ =>
    return none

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

-- The syntax declaration is linked to the same authored field by its binder info,
-- projection index and the constructor's autoParam annotation.
private def fieldAutoParam? (env : Environment) (ind : InductiveVal) (ctor : ConstructorVal)
    (field : Name) : Option (Name × Name) := do
  let info ← getFieldInfo? env ind.name field
  guard info.subobject?.isNone
  let proj ← env.getProjectionFnInfo? info.projFn
  guard <| proj.ctorName == ctor.name && proj.numParams == ctor.numParams &&
    proj.i < ctor.numFields
  let mut type := ctor.type
  for _ in [:ctor.numParams + proj.i] do
    let .forallE _ _ rest _ := type | none
    type := rest
  let .forallE binder domain _ _ := type | none
  let .app (.app (.const ``autoParam [_]) _) (.const name []) := domain.consumeMData | none
  guard <| binder.eraseMacroScopes == field && name == mkAutoParamFnOfProjFn info.projFn
  return (info.projFn, name)

private def structureAutoParams (input : Parser.InputContext) (stx : Syntax) (ind : InductiveVal)
    (ctor : ConstructorVal) (before snapshot after : Environment)
    (children : PersistentArray InfoTree) (eligible : Name → Bool) :
    Command.CommandElabM (Array DefinitionVal) := do
  unless eligible ctor.name && stx[4][0].isToken "where" do return #[]
  let mut result := #[]
  for binder in stx[4][2][0].getArgs do
    let (fields, modifier) ←
      if binder.isOfKind ``Parser.Command.structSimpleBinder then
        pure (#[binder[1]], binder[3][0])
      else if binder.isOfKind ``Parser.Command.structExplicitBinder then
        pure (binder[2].getArgs, binder[4][0])
      else
        continue
    unless modifier.isOfKind ``Parser.Term.binderTactic && modifier.getNumArgs == 3 &&
        modifier[0].isToken ":=" && modifier[1].isToken "by" &&
        (modifier[0].getHeadInfo matches .original ..) &&
        (modifier[1].getHeadInfo matches .original ..) &&
        (modifier[2].getRange? (canonicalOnly := true)).isSome do continue
    for field in fields do
      let .ident (.original ..) _ written [] := field | continue
      unless written.isAtomic && !written.hasMacroScopes do continue
      let some (projection, name) := fieldAutoParam? snapshot ind ctor written | continue
      unless eligible projection && eligible name && !(before.setExporting false).contains name &&
          fieldAutoParam? after ind ctor written == some (projection, name) do continue
      let some span := field.getRange? (canonicalOnly := true) | continue
      let some ranges ← checkedRanges before snapshot after projection | continue
      unless matchesRange input ranges.selectionRange span &&
          children.any (binderWitness input projection ranges.selectionRange) do continue
      try
        let value ← Command.liftCoreM <| Term.quoteAutoTactic modifier[2]
        let expected : DefinitionVal := {
          name
          levelParams := []
          type := mkConst ``Syntax
          value
          hints := .opaque
          safety := .safe }
        if [snapshot, after].all
            (fun env => isMarkedMeta env name && matchesDefinition env expected) then
          result := result.push expected
      catch _ =>
        continue
  return result

-- The registered direct parents follow the written extends list. A copied field inherits
-- the span of the parent that introduced it, including an embedded grandparent.
private def parentsAt (env : Environment) (owner : Name) (stx : Syntax) :
    Array (StructureParentInfo × Syntax.Range) := Id.run do
  let ext := stx[3][0]
  unless ext.isOfKind ``Parser.Command.«extends» do return #[]
  let parents := getStructureParentInfo env owner
  let written := ext[1].getSepArgs
  unless parents.size == written.size do return #[]
  return (parents.zip written).filterMap fun (parent, written) => do
    guard (written.isOfKind ``Parser.Command.structParent &&
      (written.getHeadInfo matches .original ..))
    let range ← written.getRange? (canonicalOnly := true)
    return (parent, range)

private def copiedFieldProjection (input : Parser.InputContext) (before env : Environment)
    (owner output : Name) (stx : Syntax) (innerSpan : Syntax.Range)
    (ranges : DeclarationRanges) : Bool := Id.run do
  let some info := getStructureInfo? env owner | return false
  let some field := info.fieldInfo.find? (·.projFn == output) | return false
  return (parentsAt env owner stx).any fun (parent, span) =>
    !parent.subobject && before.contains parent.structName &&
      matchesRange input ranges.selectionRange span &&
      (match field.subobject? with
        | some embedded => matchesRange input ranges.range innerSpan &&
            (embeddedParents before parent.structName {}).contains embedded
        | none => matchesRange input ranges.range span &&
            (findField? before parent.structName field.fieldName).isSome)

-- These parents have the same parameter telescope as their child (up to universe names).
-- Rebuild the parent's constructor from the child's field projections.
private def expectedCopiedParent (ind : InductiveVal) (parent : StructureParentInfo) :
    Meta.MetaM (Option (Bool × DefinitionVal)) := do
  let env ← getEnv
  let some (.inductInfo parentInd) := env.find? parent.structName | return none
  let [ctor] := parentInd.ctors | return none
  unless parentInd.levelParams.length == ind.levelParams.length &&
      parentInd.numParams == ind.numParams && parentInd.numIndices == 0 &&
      !parentInd.isRec do return none
  let isClassParent := isClass env ind.name && isClass env parent.structName
  let ancestors := embeddedParents env ind.name <|
    embeddedParents env parent.structName {}
  let levels := ind.levelParams.map Level.param
  Meta.forallBoundedTelescope ind.type ind.numParams fun params sort => do
    unless sort.isSort && params.size == ind.numParams do return none
    let carrier := mkAppN (mkConst ind.name levels) params
    let parentType := mkAppN (mkConst parent.structName levels) params
    Meta.withLocalDeclD `self carrier fun self => do
      let body := mkAppN (mkConst ctor levels) params
      let ctorType ← Meta.inferType body
      withFlatFields ancestors parent.structName ctorType body #[] fun body fields => do
        let values ← fields.mapM fun f => do
          Meta.mkProjection self (← f.fvarId!.getUserName)
        let body ← Meta.etaStructReduce (body.replaceFVars fields values) ancestors.contains
        unless (← Meta.inferType body).equal parentType do return none
        let value ← Meta.mkLambdaFVars (params.push self) body
        let type ← if isClassParent then
          Meta.withLocalDecl `self .instImplicit carrier fun inst =>
            Meta.mkForallFVars (params.push inst) parentType
        else
          Meta.mkForallFVars (params.push self) parentType
        return some ((← Meta.isProp parentType), {
          name := parent.projFn
          levelParams := ind.levelParams
          type := type.inferImplicit params.size true
          value
          hints := .abbrev
          safety := .safe })

private def agreesWithCopiedParent (env : Environment) (expected : DefinitionVal)
    (ind : InductiveVal) (parent : StructureParentInfo) (proofValued : Bool) : Bool := Id.run do
  let fromClass := isClass env ind.name && isClass env parent.structName
  let some info := env.getAuxParentProjectionInfo? expected.name | return false
  unless info.numParams == ind.numParams && info.fromClass == fromClass &&
    !env.isProjectionFn expected.name && !isProtected env expected.name do return false
  match env.checked.get.find? expected.name with
  | some (.defnInfo _) => return !proofValued && matchesDefinition env expected
  | some (.thmInfo proof) =>
    return proofValued && proof.name == expected.name &&
      proof.levelParams == expected.levelParams && proof.type.equal expected.type &&
      proof.value.equal expected.value && proof.all == [proof.name]
  | _ => return false

-- Lean registers a direct class parent unless another direct parent already supplies it.
-- Subobjects, including promoted grandparents, keep instance reducibility even when they
-- do not get their own instance. Constructors for copied parents follow different rules.
private def parentAttributesAgree (ind : InductiveVal) (parentName projection : Name)
    (subobject proofValued : Bool) : Meta.MetaM Bool := do
  let env ← getEnv
  let fromClass := isClass env ind.name && isClass env parentName
  let parents := (getStructureParentInfo env ind.name).filter fun p => isClass env p.structName
  let direct := parents.any fun p => p.structName == parentName && p.projFn == projection
  let inherited ← parents.anyM fun candidate => do
    let order ← getStructureResolutionOrder candidate.structName
    return (order.extract 1 order.size).contains parentName
  let instanceParent := fromClass && direct && !inherited
  let status := if instanceParent || (fromClass && subobject) then .instanceReducible
    else if fromClass || proofValued then .semireducible else .reducible
  unless getReducibilityStatusCore env projection == status do return false
  let instances := Meta.instanceExtension.getState env
  let entry := instances.instanceNames.find? projection
  unless instanceParent do return entry.isNone
  let some info := entry | return false
  let key? : Option Meta.DiscrTree.Key := info.keys[0]?
  let some (.const cls _) := key? | return false
  return cls == parentName && !instances.erased.contains projection &&
    info.attrKind == .global && info.globalName? == some projection &&
    info.val.isConstOf projection && info.priority == eval_prio default

private def subobjectAttributesAgree (ind : InductiveVal) (name : Name)
    (snapshot after : Environment) : Command.CommandElabM Bool := do
  let some info := getStructureInfo? snapshot ind.name | return false
  let some field := info.fieldInfo.find? (·.projFn == name) | return false
  let some current := getStructureInfo? after ind.name | return false
  let some active := current.fieldInfo.find? (·.projFn == name) | return false
  unless field.subobject? == active.subobject? do return false
  let some parent := field.subobject? | return true
  try
    for env in [snapshot, after] do
      unless isClass env ind.name && isClass env parent do continue
      unless ← withEnv env <| Command.liftCoreM <| Meta.MetaM.run'
          (parentAttributesAgree ind parent name true false) do return false
    return true
  catch e =>
    if e.isInterrupt then throw e
    return false

private def copiedParentProjection (input : Parser.InputContext) (stx : Syntax)
    (innerSpan : Syntax.Range) (ind : InductiveVal) (before snapshot after : Environment)
    (output : Name) (ranges : DeclarationRanges) : Command.CommandElabM Bool := do
  unless matchesRange input ranges.range innerSpan do return false
  try
    for env in [snapshot, after] do
      let #[(parent, span)] := (parentsAt env ind.name stx).filter (·.1.projFn == output) |
        return false
      unless !parent.subobject && before.contains parent.structName &&
          matchesRange input ranges.selectionRange span do return false
      let verify : Meta.MetaM Bool := do
        let some (proofValued, expected) ← expectedCopiedParent ind parent | return false
        return !expected.type.hasSorry && !expected.value.hasSorry &&
          agreesWithCopiedParent env expected ind parent proofValued &&
          (← parentAttributesAgree ind parent.structName parent.projFn false proofValued)
      unless ← withEnv env <| Command.liftCoreM <|
          withExporting (isExporting := !isPrivateName output) <|
          Meta.MetaM.run' verify do return false
    return true
  catch _ =>
    return false

-- Replay an existing explicit default through the child's flattened field telescope.
-- The native helper retains only fields used by the marked value.
private def expectedInheritedDefault (ind : InductiveVal) (ctor : ConstructorVal)
    (parent source output : Name) : Meta.MetaM (Option DefinitionVal) := do
  let env ← getEnv
  let some (.inductInfo parentInd) := env.find? parent | return none
  let some (.defnInfo defaultDef) := env.find? source | return none
  unless parentInd.numParams == ind.numParams &&
      parentInd.levelParams.length == ind.levelParams.length &&
      defaultDef.levelParams.length == ind.levelParams.length do return none
  let ancestors := embeddedParents env ind.name {}
  let levels := ind.levelParams.map Level.param
  Meta.forallBoundedTelescope ind.type ind.numParams fun params sort => do
    unless sort.isSort && params.size == ind.numParams do return none
    let type ← Meta.instantiateForall ctor.type params
    let body := mkAppN (mkConst ctor.name levels) params
    Meta.withImplicitBinderInfos params do
      withFlatFields ancestors ind.name type body #[] (stripAnnotations := true) fun _ fields => do
        let entries ← fields.mapM fun f => return (← f.fvarId!.getUserName, f)
        let fieldValue := fun name => return (entries.find? (·.1 == name)).map (·.2)
        let some (_, inherited) ← Meta.instantiateStructDefaultValueFn? source (some levels)
            params fieldValue | return none
        let mut value ← Meta.mkId inherited
        for field in fields.reverse do
          let decl ← field.fvarId!.getDecl
          let abstracted := value.abstract #[field]
          if abstracted.hasLooseBVar 0 then
            value := .lam decl.userName decl.type abstracted .default
        value ← Meta.etaStructReduce value ancestors.contains
        value ← Meta.mkLambdaFVars params value
        return some {
          name := output
          levelParams := ind.levelParams
          type := ← Meta.inferType value
          value
          hints := .abbrev
          safety := .safe }

private def inheritedDefaultSource (before env : Environment) (ind : InductiveVal)
    (stx : Syntax) (field : Name) : CoreM (Option (Name × Name)) := do
  let parents := (parentsAt env ind.name stx).map (·.1.structName)
  unless !parents.isEmpty && parents.all before.contains &&
      (getDefaultFnForField? env ind.name field).isNone do return none
  let { resolutionOrder, .. } ← withEnv before <|
    mergeStructureResolutionOrders ind.name parents (relaxed := true)
  for parent in resolutionOrder.extract 1 resolutionOrder.size do
    if let some fn := getDefaultFnForField? before parent field then return some (parent, fn)
    if (getAutoParamFnForField? before parent field).isSome then return none
  return none

private def inheritedDefaultOutputs (ind : InductiveVal) (ctor : ConstructorVal) (stx : Syntax)
    (before snapshot after : Environment) (eligible : Name → Bool) :
    Command.CommandElabM (Array Name) := do
  let mut names := #[]
  for field in getStructureFieldsFlattened snapshot ind.name (includeSubobjectFields := false) do
    let output := mkInheritedDefaultFnOfProjFn (ind.name ++ field)
    unless eligible output && !(before.setExporting false).contains output do continue
    try
      let getSource := fun env =>
        Command.liftCoreM <| inheritedDefaultSource before env ind stx field
      let some (parent, source) ← getSource snapshot | continue
      unless (← getSource after) == some (parent, source) do continue
      let some expected ← withEnv snapshot <| Command.liftCoreM <|
          withExporting (isExporting := !isPrivateName output) <|
          Meta.MetaM.run' (expectedInheritedDefault ind ctor parent source output) | continue
      unless !expected.type.hasSorry && !expected.value.hasSorry &&
          [snapshot, after].all (fun env => matchesDefinition env expected &&
            getReducibilityStatusCore env output == .semireducible && !isProtected env output) do
        continue
      names := names.push output
    catch _ =>
      continue
  return names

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

/-- Collect the kernel names verified at this observation for the primary inductive, its
constructors and recursor, `recOn` and `casesOn` wrappers, and constructor index.
For structures this includes no-confusion definitions, native size and injectivity helpers on
nonrecursive structures, flat constructors, tactic syntax quoted from authored defaults,
structure projections, inherited defaults on a shared parameter telescope, and default
`mk_iff` theorems for independent proof fields.
Other helpers, mutual and nested inductives, and macro-produced declarations are unsupported. -/
def authoredInductiveNames (input : Parser.InputContext) (pmctx : Parser.ParserModuleContext)
    (stx : Syntax) (after : Command.State) (obs : Observation) :
    Command.CommandElabM (Array Name) := do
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
    (inductiveSnapshot? input site.moduleName pmctx.currNamespace stx) | return #[]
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
    else if let some flat ← inheritedFlatCtor? ind ctors before snapshot after.env eligible then
      names := names.push flat
      if let [ctor] := ctors then
        names := names ++
          (← inheritedDefaultOutputs ind ctor stx[1] before snapshot after.env eligible)
    if let [ctor] := ctors then
      let autoParams ← structureAutoParams input stx[1] ind ctor before snapshot after.env
        children eligible
      names := names ++ autoParams.map (·.name)
      if names.contains (mkCasesOnName primary) then
        names := names ++
          (← auxiliaryStructureOutputs ind ctor before snapshot after.env pmctx.options eligible
            autoParams (stx[1][0].isOfKind ``Parser.Command.classTk))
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
          witnessed.value? (allowOpaque := true) == some value do continue
      let some ranges ← checkedRanges before snapshot after.env output | continue
      if isDirectProjection after.env ind ctor output value &&
          isDirectProjection snapshot ind ctor output value then
        unless ← subobjectAttributesAgree ind output snapshot after.env do continue
        if children.any (binderWitness input output ranges.selectionRange) ||
            (isSubobjectProjection after.env primary output &&
              isSubobjectProjection snapshot primary output &&
              matchesRange input ranges.range innerSpan) ||
            (copiedFieldProjection input before snapshot primary output stx[1] innerSpan ranges &&
              copiedFieldProjection input before after.env primary output stx[1] innerSpan ranges)
          then names := names.push output
      else if ← copiedParentProjection input stx[1] innerSpan ind before snapshot after.env
          output ranges then
        names := names.push output
  return names.qsort Name.quickLt (hi := names.size ∸ 1)

end Mathlib.Elab.PriorityIndependent.Producer
