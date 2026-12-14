/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Mathlib.Tactic.Simps.Basic
public meta import Mathlib.Lean.Elab.PriorityIndependent.Attributes
meta import Lean.Compiler.NoncomputableAttr
meta import Lean.Util.Sorry

/-! # Evidence for native simps projection initialization and registration

A structure can initialize its direct projection table explicitly. A native definition's
source receipt identifies the constructor application from which the table and fields
determine the projection equations. Mathematical choices in the definition itself require
separate evidence. The checks cover the plain `[simps]` form and a single named projection with
`grind =`. Recursive generation and custom projection expressions remain unverified.
-/

public meta section

namespace Mathlib.Elab.PriorityIndependent.SimpsEvidence

open Lean Elab Meta

-- Only direct, native projections. A custom projection, notation-class lookup or parent
-- traversal would require separate evidence for how its expression was chosen.
private def simpleProjections (owner : Name) (projs : Array Simps.ProjectionData) :
    MetaM Bool := do
  let env ← getEnv
  let some info := getStructureInfo? env owner | return false
  unless info.parentInfo.isEmpty && !info.fieldNames.isEmpty &&
      info.fieldNames.size == projs.size do return false
  let c ← mkConstWithLevelParams owner
  forallTelescope (← inferType c) fun args _ =>
    withLocalDeclD `x (mkAppN c args) fun self => do
      let xs := args.push self
      for field in info.fieldNames, p in projs, i in *...projs.size do
        let n := owner ++ field
        unless p.name == field && p.projNrs == [i] && !p.isPrefix &&
            info.getProjFn? i == some n && env.isProjectionFn n &&
            !env.contains (owner ++ `Simps ++ field) &&
            (Simps.notationClassAttr.find? env field).isNone do return false
        let expected ← mkLambdaFVars xs (mkAppN (← mkConstWithLevelParams n) xs)
        unless p.expr.equal expected && p.isDefault == !(← isProof expected) do return false
      return true

/-- Verify the structure extension at the original unmodified source command. -/
def isCheckedProjectionInit (input : Parser.InputContext) (before after : Command.State)
    (stx : Syntax) : IO Bool := do
  let some owner := Attributes.projectionInitOwner? input before after stx | return false
  let some scope := before.scopes.head? | return false
  let some ci := before.env.find? owner | return false
  let some (levels, projs) := Simps.structureExt.find? after.env owner | return false
  unless levels == ci.levelParams &&
      (Simps.structureExt.find? before.env owner).isNone do return false
  try
    let (result, _) ← (MetaM.run' (simpleProjections owner projs)).toIO
      { fileName := input.fileName, fileMap := input.fileMap, options := scope.opts }
      { env := before.env }
    return result
  catch _ => return false

private def authored (input : Parser.InputContext) (stx : Syntax) (text : String) : Bool :=
  (stx.getHeadInfo matches .original ..) &&
    (stx.getRange? (canonicalOnly := true)).any (fun r =>
      String.Pos.Raw.extract input.inputString r.start r.stop == text)

private def identifier? (input : Parser.InputContext) (stx : Syntax) : Option Name := do
  let .ident (.original ..) raw name [] := stx | none
  guard <| !name.hasMacroScopes && authored input stx raw.toString
  return name

private def uniqueSource (input : Parser.InputContext) (ctx : Parser.ParserModuleContext)
    (category : Name) (stx : Syntax) : Bool := Id.run do
  let some grammar := Parser.getParserCategory? ctx.env category | return false
  unless grammar.tables.trailingParsers.isEmpty do return false
  for (token, parsers) in grammar.tables.trailingTable do
    unless category == `command && token == `in && parsers.length == 1 do return false
  return Producer.uniqueLeadingParse input ctx category stx

private unsafe def sameCallbackImpl (a b : AttributeImpl) : Bool :=
  a.ref == b.ref && a.name == b.name && a.applicationTime == b.applicationTime &&
    ptrAddrUnsafe a.add == ptrAddrUnsafe b.add && ptrAddrUnsafe a.erase == ptrAddrUnsafe b.erase

@[implemented_by sameCallbackImpl]
private opaque sameCallback (a b : AttributeImpl) : Bool

private unsafe def sameObjectImpl {α : Type} (a b : α) : Bool :=
  ptrAddrUnsafe a == ptrAddrUnsafe b

@[implemented_by sameObjectImpl]
private opaque sameObject {α : Type} (a b : α) : Bool

private initialize stockGrind : AttributeImpl ← getBuiltinAttributeImpl `grind

private def stockIn (env : Environment) (attr : AttributeImpl) : Bool :=
  (getAttributeImpl env attr.name).toOption.any (sameCallback attr)

private def scopeState (a b : Command.Scope) : Bool :=
  a.header == b.header && a.opts == b.opts && a.currNamespace == b.currNamespace &&
    a.openDecls == b.openDecls && a.levelNames == b.levelNames && a.varUIds == b.varUIds &&
    a.varDecls == b.varDecls && a.attrs == b.attrs && a.includedVars == b.includedVars &&
    a.omittedVars == b.omittedVars && a.isPublic == b.isPublic && a.isMeta == b.isMeta &&
    a.isNoncomputable == b.isNoncomputable

private def actualAttribute (input : Parser.InputContext) (before : Environment)
    (scope : Command.Scope) (stx : Syntax) : InfoTree → Bool
  | .context (.commandCtx ctx) (.node (.ofCommandInfo info) _) =>
    ctx.env.mainModule == before.mainModule && ctx.currNamespace == scope.currNamespace &&
      ctx.openDecls == scope.openDecls && ctx.options == scope.opts &&
      ctx.fileMap.source == input.inputString && info.elaborator == ``Command.elabAttr &&
      info.stx.eqWithInfo stx
  | _ => false

private def modifier? (input : Parser.InputContext) (ctx : Parser.ParserModuleContext)
    (stx : Syntax) : Option (Option (Name × Syntax)) := do
  guard <| stx.isOfKind ``Parser.Attr.simps && stx.getNumArgs == 4 &&
    authored input stx[0] "simps" && stx[1].isNone && stx[2].isNone &&
    (macroAttribute.getEntries ctx.env stx.getKind).isEmpty && uniqueSource input ctx `attr stx
  let cfg := stx[3][0]
  let ids := stx[3][1].getArgs
  if cfg[0].isNone && ids.isEmpty then return none
  let #[id] := ids | none
  let projection ← identifier? input id
  guard projection.isAtomic
  let #[item] := cfg[0].getArgs | none
  let setting := item[0]
  guard <| item.isOfKind ``Parser.Attr.simpsConfigItem &&
    setting.isOfKind ``Parser.Attr.simpsConfigAttrItem && setting.getNumArgs == 5 &&
    authored input setting[0] "(" && authored input setting[1] "attr" &&
    authored input setting[2] ":=" && authored input setting[4] ")"
  let #[entry] := setting[3].getSepArgs | none
  let grind := entry[1]
  let `(attr| grind =) := grind | none
  guard <| entry[0][0].isNone && authored input grind[0] "grind" &&
    authored input grind[1][0] "=" && uniqueSource input ctx `attr grind &&
    (macroAttribute.getEntries ctx.env grind.getKind).isEmpty
  return some (projection, grind)

/-- A native definition identified at its own source command, before a later `simps` attribute. -/
structure DefinitionReceipt where
  private mk ::
  /-- The source command that introduced the definition. -/
  site : Producer.Site
  private input : Parser.InputContext
  private definition : DefinitionVal

-- The definition and its attribute must belong to this module. Use the local
-- branch of ParametricAttribute.getParam? without searching imported entries.
private def localSimps? (env : Environment) (name : Name) : Option (Array Name) :=
  (simpsAttr.ext.getState env).2.find? name

private def dataDefinition? (env : Environment) (name : Name) : Option DefinitionVal := do
  let some (.defnInfo defn) := env.checked.get.find? name | none
  guard <| defn.safety == .safe && !isPrivateName name && !env.isImportedConst name &&
    !defn.type.hasSorry && !defn.value.hasSorry && !Meta.isInstanceCore env name &&
    !isNoncomputable env name && !isMarkedMeta env name && (localSimps? env name).isNone
  return defn

/-- Retain the native producer's type and value for a subsequent projection check. -/
def recordDefinition? (input : Parser.InputContext) (before after : Command.State)
    (stx : Syntax) (obs : Producer.Observation) :
    Command.CommandElabM (Option DefinitionReceipt) := do
  unless stx.isOfKind ``Parser.Command.declaration &&
      stx[1].isOfKind ``Parser.Command.definition do return none
  let some scope := before.scopes.head? | return none
  let ctx : Parser.ParserModuleContext :=
    ⟨before.env, scope.opts, scope.currNamespace, scope.openDecls⟩
  let some output ← Producer.authoredDeclarationOutput? input ctx stx after obs | return none
  let some defn := dataDefinition? after.env output.declName | return none
  return some ⟨output.site, input, defn⟩

private def closedDefinition? (input : Parser.InputContext) (env : Environment) (name : Name)
    (site : Producer.Site) (definitions : Array DefinitionReceipt) : Option DefinitionVal := do
  let #[receipt] := definitions.filter (·.definition.name == name) | none
  let checked := receipt.definition
  let defn ← dataDefinition? env name
  guard <| receipt.input.fileName == input.fileName &&
    receipt.input.inputString == input.inputString && receipt.site.moduleName == site.moduleName &&
    receipt.site.endByte ≤ site.startByte && checked.levelParams == defn.levelParams &&
    checked.type.equal defn.type && checked.value.equal defn.value
  return defn

private structure Equation where
  name : Name
  type : Expr
  value : Expr
  defeq : Bool

private def deriveEquations (d : DefinitionVal) (chosen : Option Name) :
    MetaM (Name × Array Equation) := do
  let env ← getEnv
  forallTelescope d.type fun params tgt => do
    let .const structureName levels := tgt.getAppFn | failure
    let some info := getStructureInfo? env structureName | failure
    let some (.inductInfo ind) := env.find? structureName | failure
    let [ctor] := ind.ctors | failure
    let some (.ctorInfo ctorInfo) := env.find? ctor | failure
    let rhs := d.value.instantiateLambdasOrApps params
    let structureArgs := tgt.getAppArgs
    let fields := getStructureFields env structureName
    unless !ind.isRec && structureArgs.size == ctorInfo.numParams &&
        info.parentInfo.isEmpty && rhs.getAppFn.isConstOf ctor &&
        rhs.getAppArgs.size == ctorInfo.numParams + ctorInfo.numFields &&
        fields.size == ctorInfo.numFields do failure
    let some (projUnivs, projections) := Simps.structureExt.find? env structureName | failure
    unless projUnivs.length == levels.length && projections.size == fields.size do failure
    let lhs := mkAppN (mkConst d.name (d.levelParams.map Level.param)) params
    let mut equations := #[]
    for h : i in [:fields.size] do
      let field := fields[i]
      let proj := projections[i]!
      let native := structureName ++ field
      let some projInfo := env.getProjectionFnInfo? native | failure
      unless projInfo.ctorName == ctor && projInfo.i == i &&
          projInfo.numParams == ctorInfo.numParams do failure
      let direct := mkAppN (mkConst native levels) (structureArgs.push lhs)
      let cached := (proj.expr.instantiateLevelParams projUnivs levels)
        |>.instantiateLambdasOrApps (structureArgs.push lhs)
      let component := rhs.getAppArgs[ctorInfo.numParams + i]!
      let type ← inferType component
      unless proj.name == field && proj.projNrs == [i] && !proj.isPrefix &&
          cached.eqv direct && proj.isDefault == !(← isProp type) do failure
      unless (chosen.isNone && proj.isDefault) || chosen == some field do continue
      let eq ← withTransparency .instances <| forallTelescopeReducing type fun arguments ty => do
        let whnf ← whnfD ty
        unless (getStructureInfo? env whnf.getAppFn.constName).isNone do failure
        let lhs := mkAppN direct arguments
        let rhs := component.instantiateLambdasOrApps arguments
        let strict ← withImplicit (isDefEq lhs rhs)
        let level ← getLevel ty
        let type ← mkForallFVars (params ++ arguments) (mkApp3 (mkConst ``Eq [level]) ty lhs rhs)
        let value ← mkLambdaFVars (params ++ arguments) (mkApp2 (mkConst ``Eq.refl [level]) ty lhs)
        return ⟨d.name.appendAfter ("_" ++ field.toString), type, value, strict⟩
      equations := equations.push eq
    unless !equations.isEmpty && (chosen.isNone || equations.size == 1) do failure
    return (structureName, equations)

private def sameSimp (a b : SimpTheorem) : Bool :=
  a.keys == b.keys && a.levelParams == b.levelParams && a.proof.equal b.proof &&
    a.priority == b.priority && a.post == b.post && a.perm == b.perm &&
    a.origin == b.origin && a.rfl == b.rfl && a.backwardRfl == b.backwardRfl

private def sameEMatch (a b : Grind.EMatchTheorem) : Bool :=
  a.levelParams == b.levelParams && a.proof.equal b.proof && a.numParams == b.numParams &&
    a.patterns.length == b.patterns.length &&
    (a.patterns.zip b.patterns).all (fun (x, y) => x.equal y) &&
    a.symbols == b.symbols && a.origin == b.origin && a.kind == b.kind &&
    a.minIndexable == b.minIndexable && a.cnstrs.isEmpty && b.cnstrs.isEmpty

private def checkedDecorations (context : Core.Context) (before after : Environment)
    (names : Array Name) (grind : Option Syntax) : IO Bool := do
  let oldSimp := simpExtension.ext.getState (asyncMode := .local) before
  let newSimp := simpExtension.ext.getState (asyncMode := .local) after
  let oldGrind := Grind.grindExt.ext.getState (asyncMode := .local) before
  let newGrind := Grind.grindExt.ext.getState (asyncMode := .local) after
  let some simp ← (do
    try
      let recover := withoutExporting do
        names.toList.flatMapM fun name =>
          (·.toList) <$> mkSimpTheoremFromConst name (checkLhs := true)
      some <$> (MetaM.run' recover).toIO' context { env := after }
    catch _ => pure none) | return false
  let ematch ← if let some attr := grind then do
      let #[name] := names | return false
      let some thms ← Attributes.replayGrind? context before after attr name 1 | return false
      pure thms
    else pure []
  unless simp.length == names.size &&
      sameObject (newSimp.newEntries.drop simp.length) oldSimp.newEntries &&
      sameObject (newGrind.newEntries.drop ematch.length) oldGrind.newEntries do return false
  let actualSimp := (newSimp.newEntries.take simp.length).filterMap fun
    | .global (.thm thm) => some thm
    | _ => none
  let actualGrind := (newGrind.newEntries.take ematch.length).filterMap fun
    | .global (.ematch thm) => some thm
    | _ => none
  return actualSimp.length == simp.length && actualGrind.length == ematch.length &&
    (simp.reverse.zip actualSimp).all (fun (a, b) => sameSimp a b) &&
    (ematch.reverse.zip actualGrind).all (fun (a, b) => sameEMatch a b) &&
    newSimp.stateStack.all (fun level => names.all fun name =>
      level.state.lemmaNames.contains (.decl name true false)) &&
    newGrind.stateStack.all (fun level => ematch.all fun thm =>
      (level.state.ematch.find thm.origin).any (fun active =>
        active.proof.equal thm.proof && active.kind == thm.kind &&
        active.patterns == thm.patterns && active.symbols == thm.symbols.drop 1))

private def sameRecipe (st : Name) (a b : Environment) : Bool := Id.run do
  let some (au, ap) := Simps.structureExt.find? a st | return false
  let some (bu, bp) := Simps.structureExt.find? b st | return false
  return au == bu && ap.size == bp.size && (ap.zip bp).all fun (x, y) =>
    x.name == y.name && x.expr.equal y.expr && x.projNrs == y.projNrs &&
      x.isDefault == y.isDefault && x.isPrefix == y.isPrefix

/-- Verify the mathematical outputs and native registration effects of a standalone `simps`
command. The checked data definition and each direct projection supply the generated equations. -/
def checkedOutputs? (input : Parser.InputContext) (before after : Command.State)
    (stx : Syntax) (obs : Producer.Observation) (definitions : Array DefinitionReceipt) :
    IO (Option (Array Name)) := do
  unless stx.isOfKind ``Parser.Command.«attribute» && stx.getNumArgs == 5 &&
      authored input stx[0] "attribute" && authored input stx[1] "[" &&
      authored input stx[3] "]" && after.infoState.enabled &&
      (Producer.commandErrors after).isEmpty do return none
  let #[entry] := stx[2].getSepArgs | return none
  let #[id] := stx[4].getArgs | return none
  let some written := identifier? input id | return none
  let some scope := before.scopes.head? | return none
  let ctx : Parser.ParserModuleContext :=
    ⟨before.env, scope.opts, scope.currNamespace, scope.openDecls⟩
  let some choice := modifier? input ctx entry[1] | return none
  let kind := stx.getKind
  let [elaborator] := Command.commandElabAttribute.getEntries before.env kind | return none
  unless entry[0][0].isNone && elaborator.isBuiltin && elaborator.declName == ``Command.elabAttr &&
      (macroAttribute.getEntries before.env kind).isEmpty && uniqueSource input ctx `command stx &&
      before.scopes.length == after.scopes.length &&
      (before.scopes.zip after.scopes).all (fun (a, b) => scopeState a b) &&
      (after.infoState.trees.toArray.filter
        (actualAttribute input before.env scope stx)).size == 1 &&
      stockIn before.env simpsAttr.attr && stockIn after.env simpsAttr.attr &&
      (!choice.isSome || (stockIn before.env stockGrind && stockIn after.env stockGrind)) do
    return none
  let [(name, [])] := ResolveName.resolveGlobalName before.env scope.opts scope.currNamespace
    scope.openDecls written | return none
  let some d := closedDefinition? input before.env name obs.site definitions | return none
  let .ok actual := Producer.observe stx before.env after.env | return none
  unless actual.site == obs.site && actual.outputs == obs.outputs do return none
  let core : Core.Context := {
    fileName := input.fileName, fileMap := input.fileMap, options := scope.opts,
    currNamespace := scope.currNamespace, openDecls := scope.openDecls }
  let some (structureName, equations) ← (do
    try
      some <$> (MetaM.run' (deriveEquations d (choice.map (·.1)))).toIO' core { env := before.env }
    catch _ => pure none) | return none
  let names := equations.map (·.name)
  unless names.size == obs.outputs.size && obs.outputs.all names.contains &&
      !after.env.isImportedConst name && localSimps? after.env name == some names &&
      sameRecipe structureName before.env after.env do return none
  for eq in equations do
    let some (.thmInfo thm) := after.env.checked.get.find? eq.name | return none
    unless thm.levelParams == d.levelParams && thm.type.eqv eq.type && thm.value.eqv eq.value &&
        !thm.type.hasSorry && !thm.value.hasSorry &&
        defeqAttr.hasTag after.env eq.name == eq.defeq &&
        backwardDefeqAttr.hasTag after.env eq.name do
      return none
  unless ← checkedDecorations core before.env after.env names (choice.map (·.2)) do
    return none
  return some obs.outputs

end Mathlib.Elab.PriorityIndependent.SimpsEvidence
