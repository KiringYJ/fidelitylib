/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Mathlib.Lean.Elab.PriorityIndependent.Producers
public meta import Lean.Elab.MutualInductive
meta import Lean.DeclarationRange
meta import Lean.Elab.Inductive
meta import Lean.Elab.Structure
meta import Lean.Util.Sorry

/-! # Provenance of native inductive declarations

The original command and declaration ranges identify the primary inductive. Kernel metadata
links its constructors and recursor. Structure and projection metadata, together with the
projection body, link direct field and subobject projections. These receipts attest ownership.
They do not justify choices made while elaborating the declaration.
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

/-- Collect provenance receipts for the original primary inductive and its witnessed kernel
constructors, recursor, and direct structure projections. Generated helper definitions,
mutual and nested inductives, and macro-produced declarations yield no such receipts. -/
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
  let mut names := #[primary]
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
