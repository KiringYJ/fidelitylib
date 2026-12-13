/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Mathlib.Lean.Elab.PriorityIndependent.Producers
public meta import Lean.Elab.App
public meta import Lean.Meta.Tactic.Simp.Attr
public meta import Lean.Meta.Tactic.Simp.Simproc
public meta import Lean.Meta.Tactic.Simp.SimpTheorems
public meta import Lean.Meta.Tactic.Grind.Attr
meta import Mathlib.Lean.Elab.PriorityIndependent.Nonzero
meta import Lean.Elab.Declaration
meta import Lean.Elab.MacroRules
meta import Lean.Elab.Mixfix
meta import Lean.Elab.Notation
meta import Lean.Meta.DiscrTree.Util
meta import Lean.PrettyPrinter.Delaborator.Basic

/-! # Checking native simp and notation registrations

The attribute checks support standalone native equality registration on existing proofs, including
fully applied proposition-valued structure projections. They verify the additions to the native
simp table and to the E-matching table for explicit side selection. They give no receipt for
definition unfolding, auxiliary theorem generation, custom callbacks, or a child command under `in`.

The supported notation and infix forms store a hygienic application template under global or
named scoped registration. The receipt covers the parser, macro and any native unexpander
generated at this source command. Applying the notation later requires that use site's own evidence.
-/

public meta section

namespace Mathlib.Elab.PriorityIndependent.Attributes

open Lean Elab Meta

private def written (input : Parser.InputContext) (stx : Syntax) (text : String) : Bool :=
  (stx.getHeadInfo matches .original ..) &&
    (stx.getRange? (canonicalOnly := true)).any (fun r =>
      String.Pos.Raw.extract input.inputString r.start r.stop == text)

private def uniqueDispatch (input : Parser.InputContext) (pmctx : Parser.ParserModuleContext)
    (stx attr : Syntax) : Bool := Id.run do
  let env := pmctx.env
  let kind := ``Parser.Command.«attribute»
  let some cmd := Parser.getParserCategory? env `command | return false
  let some attrs := Parser.getParserCategory? env `attr | return false
  unless cmd.tables.trailingParsers.isEmpty && cmd.kinds.contains ``Parser.Command.«in» &&
      attrs.tables.trailingParsers.isEmpty && attrs.tables.trailingTable.isEmpty &&
      Producer.uniqueLeadingParse input pmctx `command stx &&
      Producer.uniqueLeadingParse input pmctx `attr attr do return false
  for (key, parsers) in cmd.tables.trailingTable do
    unless key == `in && parsers.length == 1 do return false
  unless (macroAttribute.getEntries env kind).isEmpty &&
      (macroAttribute.getEntries env attr.getKind).isEmpty do return false
  let [entry] := Command.commandElabAttribute.getEntries env kind | return false
  return entry.isBuiltin && entry.declName == ``Command.elabAttr

-- Names and descriptions are not proof of the registered callbacks' identities.
private unsafe def sameImplementationImpl (a b : AttributeImpl) : Bool :=
  a.ref == b.ref && a.name == b.name && a.applicationTime == b.applicationTime &&
    ptrAddrUnsafe a.add == ptrAddrUnsafe b.add && ptrAddrUnsafe a.erase == ptrAddrUnsafe b.erase

@[implemented_by sameImplementationImpl]
private opaque sameImplementation (a b : AttributeImpl) : Bool

private initialize stockSimp : AttributeImpl ← getBuiltinAttributeImpl `simp

private def sameScope (a b : Command.Scope) : Bool :=
  a.header == b.header && a.opts == b.opts && a.currNamespace == b.currNamespace &&
  a.openDecls == b.openDecls && a.levelNames == b.levelNames && a.varUIds == b.varUIds &&
  a.varDecls == b.varDecls && a.includedVars == b.includedVars &&
  a.omittedVars == b.omittedVars && a.attrs == b.attrs && a.isPublic == b.isPublic &&
  a.isMeta == b.isMeta && a.isNoncomputable == b.isNoncomputable

private partial def commandEvent (input : Parser.InputContext) (env : Environment)
    (scope : Command.Scope) (stx : Syntax) (handler : Name) : InfoTree → Bool
  | .context (.commandCtx ctx) (.node (.ofCommandInfo info) _) =>
    ctx.env.mainModule == env.mainModule && ctx.fileMap.source == input.inputString &&
    ctx.currNamespace == scope.currNamespace && ctx.openDecls == scope.openDecls &&
    ctx.options == scope.opts && info.elaborator == handler &&
    info.stx == stx && info.stx.getRange? == stx.getRange?
  | .context _ child => commandEvent input env scope stx handler child
  | _ => false

private def nativeCommand (input : Parser.InputContext) (env : Environment)
    (scope : Command.Scope) (stx : Syntax) : InfoTree → Bool :=
  commandEvent input env scope stx ``Command.elabAttr

private partial def eqConclusion : Expr → Bool
  | .forallE _ _ body _ => eqConclusion body
  | type => type.isAppOfArity ``Eq 3

private def equalityProof (env : Environment) (name : Name) (info : ConstantInfo) : Bool :=
  ((info matches .thmInfo _) || (env.getProjectionFnInfo? name).isSome) && eqConclusion info.type

private def recoverTheorem (name : Name) : MetaM (Array SimpTheorem) := do
  if (← Simp.isSimproc name) || (← Simp.isBuiltinSimproc name) then return #[]
  withoutExporting do mkSimpTheoremFromConst name (checkLhs := true)

private def sameTheorem (a b : SimpTheorem) : Bool :=
  a.keys == b.keys && a.levelParams == b.levelParams && a.proof.equal b.proof &&
  a.priority == b.priority && a.post == b.post && a.perm == b.perm &&
  a.origin == b.origin && a.rfl == b.rfl && a.backwardRfl == b.backwardRfl

private def sameTree (a b : SimpTheoremTree) : Bool :=
  let xs := a.toArray
  let ys := b.toArray
  xs.size == ys.size && (xs.zip ys).all fun ((ka, a), (kb, b)) => ka == kb && sameTheorem a b

private def sameTable (a b : SimpTheorems) : Bool :=
  sameTree a.pre b.pre && sameTree a.post b.post && a.lemmaNames.toList == b.lemmaNames.toList &&
  a.toUnfold.toList == b.toUnfold.toList && a.erased.toList == b.erased.toList &&
  a.toUnfoldThms.toList == b.toUnfoldThms.toList

private def sameEntry : SimpEntry → SimpEntry → Bool
  | .thm a, .thm b => sameTheorem a b
  | .toUnfold a, .toUnfold b => a == b
  | .toUnfoldThms a as, .toUnfoldThms b bs => a == b && as == bs
  | _, _ => false

private def sameRegistration : ScopedEnvExtension.Entry SimpEntry →
    ScopedEnvExtension.Entry SimpEntry → Bool
  | .global a, .global b => sameEntry a b
  | .scoped a x, .scoped b y => a == b && sameEntry x y
  | _, _ => false

/-- Verify a bare top-level `[simp]` command dispatched in its original frontend scope and the
resulting native simp-table change. Wrapped commands retain their own coverage obligations. -/
def isCheckedSimpAttribute (input : Parser.InputContext) (before after : Command.State)
    (stx : Syntax) : IO Bool := do
  unless stx.isOfKind ``Parser.Command.«attribute» && stx.getNumArgs == 5 &&
      written input stx[0] "attribute" && written input stx[1] "[" && written input stx[3] "]" &&
      after.infoState.enabled && (Producer.commandErrors after).isEmpty &&
      before.env.mainModule == after.env.mainModule do return false
  let #[attrInst] := stx[2].getSepArgs | return false
  unless attrInst.getNumArgs == 2 && attrInst[0].getNumArgs == 1 && attrInst[0][0].isNone do
    return false
  let attr := attrInst[1]
  let `(attr| simp) := attr | return false
  let some scope := before.scopes.head? | return false
  let pmctx : Parser.ParserModuleContext :=
    ⟨before.env, scope.opts, scope.currNamespace, scope.openDecls⟩
  unless attr.getNumArgs == 4 && written input attr[0] "simp" &&
      [attr[1], attr[2], attr[3]].all Syntax.isNone &&
      uniqueDispatch input pmctx stx attr do return false
  unless before.scopes.length == after.scopes.length &&
      (before.scopes.zip after.scopes).all (fun (a, b) => sameScope a b) &&
      after.infoState.trees.any (nativeCommand input before.env scope stx) do return false
  let .ok obs := Producer.observe stx before.env after.env | return false
  unless obs.outputs.isEmpty do return false
  let .ok actual := getAttributeImpl before.env `simp | return false
  let .ok resulting := getAttributeImpl after.env `simp | return false
  unless sameImplementation actual stockSimp && sameImplementation resulting stockSimp &&
      !simp.rfl.checkTransparency.get scope.opts do return false
  let mut names := #[]
  for arg in stx[4].getArgs do
    let .ident (.original ..) raw name [] := arg | return false
    unless written input arg raw.toString && !name.hasMacroScopes do return false
    let [(decl, [])] := ResolveName.resolveGlobalName before.env scope.opts scope.currNamespace
      scope.openDecls name | return false
    let some info := before.env.find? decl | return false
    unless !isPrivateName decl && !names.contains decl &&
        equalityProof before.env decl info do return false
    names := names.push decl
  unless !names.isEmpty do return false
  let old := simpExtension.ext.getState (asyncMode := .local) before.env
  let actual := simpExtension.ext.getState (asyncMode := .local) after.env
  let mut entries := #[]
  for name in names do
    let some (thms, replay) ← (do
      try
        some <$> (MetaM.run' (recoverTheorem name)).toIO
          { fileName := input.fileName, fileMap := input.fileMap, options := scope.opts }
          { env := before.env }
      catch _ => pure none) | return false
    let #[thm] := thms | return false
    unless thm.proof.isConstOf name && thm.origin == .decl name true false &&
        thm.post && thm.priority == eval_prio default && !thm.keys.isEmpty &&
        (Producer.observe stx before.env replay.env).toOption.any (·.outputs.isEmpty) do
      return false
    entries := entries.push thm
  let expected := (entries.toList.reverse.map fun thm => .global (.thm thm)) ++ old.newEntries
  return expected.length == actual.newEntries.length &&
    (expected.zip actual.newEntries).all (fun (a, b) => sameRegistration a b) &&
    old.stateStack.length == actual.stateStack.length &&
    (old.stateStack.zip actual.stateStack).all fun (a, b) =>
      a.delimitsLocal == b.delimitsLocal && a.activeScopes.toList == b.activeScopes.toList &&
        sameTable (entries.foldl SimpTheorems.addSimpTheorem a.state) b.state

private def scopedKind : Name := `Mathlib.Tactic.scopedNS
private def scopedMacro : Name :=
  `Mathlib.Tactic._aux_Mathlib_Tactic_ScopedNS___macroRules_Mathlib_Tactic_scopedNS_1
private def notation3Macro : Name :=
  `Mathlib.Notation3._aux_Mathlib_Util_Notation3___macroRules_Mathlib_Tactic_scopedNS_1
private def weakKind : Name := `Lean.Elab.Command.commandWith_weak_namespace__
private def weakHandler : Name :=
  `Lean.Elab.Command ++ .mkSimple
    ("_aux_Mathlib_Util_WithWeakNamespace___elabRules_" ++
      "Lean_Elab_Command_commandWith_weak_namespace___1")
private def nativeWeakHandler : Name :=
  .num `_private.Lean.Elab.Command.WithWeakNamespace 0 ++
    `Lean.Elab.Command.elabWithWeakNamespace

private def sourceId? (input : Parser.InputContext) (stx : Syntax) : Option Name := do
  let .ident (.original ..) raw id [] := stx | none
  guard <| !id.hasMacroScopes && written input stx raw.toString
  return id

private initialize stockGrind : AttributeImpl ← getBuiltinAttributeImpl `grind

private def sameEMatch (a b : Grind.EMatchTheorem) : Bool :=
  a.levelParams == b.levelParams && a.proof.equal b.proof && a.numParams == b.numParams &&
    a.patterns.length == b.patterns.length &&
    (a.patterns.zip b.patterns).all (fun (x, y) => x.equal y) &&
    a.symbols == b.symbols && a.origin == b.origin && a.kind == b.kind &&
    a.minIndexable == b.minIndexable && a.cnstrs.isEmpty && b.cnstrs.isEmpty

-- Native global registration prepends entries and retains the old immutable list.
private unsafe def sameObjectImpl {α : Type} (a b : α) : Bool :=
  ptrAddrUnsafe a == ptrAddrUnsafe b

@[implemented_by sameObjectImpl]
private opaque sameObject {α : Type} (a b : α) : Bool

private initialize stockInstance : AttributeImpl ← getBuiltinAttributeImpl `instance

-- The stock BEq for instance entries compares only the value, ignoring both the index
-- and the priority. Both matter when checking a re-registration.
private def sameInstance (a b : InstanceEntry) : Bool :=
  a.keys == b.keys && a.val.equal b.val && a.priority == b.priority &&
    a.globalName? == b.globalName? && a.synthOrder == b.synthOrder && a.attrKind == b.attrKind

private def sameInstances (a b : Instances) : Bool := Id.run do
  let xs := a.discrTree.toArray
  let ys := b.discrTree.toArray
  unless xs.size == ys.size && a.erased.toList == b.erased.toList &&
      (xs.zip ys).all (fun ((ka, x), (kb, y)) => ka == kb && sameInstance x y) do
    return false
  let names := a.instanceNames.toList
  return names.length == b.instanceNames.toList.length &&
    names.all fun (n, entry) => (b.instanceNames.find? n).any (sameInstance entry)

/-- Replay a global instance registration with a default or literal priority. This checks
the registered dictionary, index and synthesis order, without granting evidence to a later
typeclass search merely because it uses this instance. -/
def isCheckedInstanceAttribute (input : Parser.InputContext) (before after : Command.State)
    (stx : Syntax) : IO Bool := do
  unless stx.isOfKind ``Parser.Command.«attribute» && stx.getNumArgs == 5 &&
      written input stx[0] "attribute" && written input stx[1] "[" && written input stx[3] "]" &&
      after.infoState.enabled && (Producer.commandErrors after).isEmpty &&
      before.env.mainModule == after.env.mainModule do return false
  let #[entry] := stx[2].getSepArgs | return false
  let #[id] := stx[4].getArgs | return false
  let some writtenName := sourceId? input id | return false
  let attr := entry[1]
  unless entry[0][0].isNone && attr.getNumArgs == 2 && written input attr[0] "instance" do
    return false
  let some scope := before.scopes.head? | return false
  let pmctx : Parser.ParserModuleContext :=
    ⟨before.env, scope.opts, scope.currNamespace, scope.openDecls⟩
  let priority ← if attr[1].isNone then pure (eval_prio default) else do
    let #[num] := attr[1].getArgs | return false
    let some p := num.isNatLit? | return false
    unless written input num[0] (toString p) &&
        Producer.uniqueLeadingParse input pmctx `prio num do return false
    pure p
  unless uniqueDispatch input pmctx stx attr &&
      before.scopes.length == after.scopes.length &&
      (before.scopes.zip after.scopes).all (fun (a, b) => sameScope a b) &&
      after.infoState.trees.any (nativeCommand input before.env scope stx) do return false
  let .ok obs := Producer.observe stx before.env after.env | return false
  let .ok active := getAttributeImpl before.env `instance | return false
  let .ok resulting := getAttributeImpl after.env `instance | return false
  unless obs.outputs.isEmpty && sameImplementation active stockInstance &&
      sameImplementation resulting stockInstance do return false
  let [(name, [])] := ResolveName.resolveGlobalName before.env scope.opts scope.currNamespace
    scope.openDecls writtenName | return false
  let some info := before.env.find? name | return false
  unless !isPrivateName name && !info.type.hasSorry && !info.isUnsafe &&
      (info.value? (allowOpaque := true)).all (!·.hasSorry) do return false
  let some replay ← (do
    try
      let (_, state) ← (MetaM.run' (addInstance name .global priority)).toIO
        { fileName := input.fileName, fileMap := input.fileMap, options := scope.opts }
        { env := before.env }
      pure (some state.env)
    catch _ => pure none) | return false
  let ext := instanceExtension.ext
  let old := ext.getState (asyncMode := .local) before.env
  let actual := ext.getState (asyncMode := .local) after.env
  let expected := ext.getState (asyncMode := .local) replay
  let .global exp :: _ := expected.newEntries | return false
  let .global found :: rest := actual.newEntries | return false
  return exp.globalName? == some name && exp.priority == priority && sameInstance exp found &&
    sameObject rest old.newEntries && sameObject actual.scopedEntries old.scopedEntries &&
    actual.stateStack.length == expected.stateStack.length &&
    (expected.stateStack.zip actual.stateStack).all fun (a, b) =>
      a.delimitsLocal == b.delimitsLocal && a.activeScopes.toList == b.activeScopes.toList &&
        sameInstances a.state b.state

private def sameEMatchEntries (expected actual : List Grind.EMatchTheorem) : Bool :=
  expected.length == actual.length &&
    (expected.zip actual).all (fun (a, b) => sameEMatch a b)

/-- Run the stock attribute on the original grind state. The declaration environment may
also contain projection equations generated by the current command. Only the expected global
E-matching entries may be prepended, in the order used by the native extension. -/
def replayGrind? (ctx : Core.Context) (before declarations : Environment)
    (attr : Syntax) (name : Name) (count : Nat) : IO (Option (List Grind.EMatchTheorem)) := do
  let ext := Grind.grindExt.ext
  let old := ext.getState (asyncMode := .local) before
  let seed := ext.modifyState (asyncMode := .local) declarations (fun _ => old)
  let action : CoreM Unit := withRef attr <| stockGrind.add name attr .global
  try
    let (_, replay) ← action.toIO ctx { env := seed }
    unless !replay.messages.hasErrors &&
        (Producer.observe attr seed replay.env).toOption.any (·.outputs.isEmpty) do return none
    let entries := (ext.getState (asyncMode := .local) replay.env).newEntries
    unless sameObject (entries.drop count) old.newEntries do return none
    let thms := (entries.take count).filterMap fun
      | .global (.ematch thm) => some thm
      | _ => none
    unless thms.length == count && thms.all (fun thm =>
        thm.proof.isConstOf name && thm.origin == .decl name && !thm.minIndexable &&
        thm.cnstrs.isEmpty && !thm.patterns.isEmpty) do return none
    return some thms.reverse
  catch _ => return none

/-- Verify an original standalone `[grind =]` or `[grind _=_]` on one already-existing equality
proof. The written modifier determines the side or sides used for E-matching registration. -/
def isCheckedGrindAttribute (input : Parser.InputContext) (before after : Command.State)
    (stx : Syntax) : IO Bool := do
  unless stx.isOfKind ``Parser.Command.«attribute» && stx.getNumArgs == 5 &&
      written input stx[0] "attribute" && written input stx[1] "[" && written input stx[3] "]" &&
      after.infoState.enabled && (Producer.commandErrors after).isEmpty &&
      before.env.mainModule == after.env.mainModule do return false
  let #[entry] := stx[2].getSepArgs | return false
  let #[id] := stx[4].getArgs | return false
  let some writtenName := sourceId? input id | return false
  unless entry[0][0].isNone do return false
  let attr := entry[1]
  let modifiers ← match attr with
    | `(attr| grind =) => pure [true]
    | `(attr| grind _=_) => pure [true, false]
    | _ => return false
  let token := if modifiers.length == 1 then "=" else "_=_"
  unless written input attr[0] "grind" && written input attr[1][0] token do return false
  let some scope := before.scopes.head? | return false
  let pmctx : Parser.ParserModuleContext :=
    ⟨before.env, scope.opts, scope.currNamespace, scope.openDecls⟩
  unless uniqueDispatch input pmctx stx attr &&
      before.scopes.length == after.scopes.length &&
      (before.scopes.zip after.scopes).all (fun (a, b) => sameScope a b) &&
      after.infoState.trees.any (nativeCommand input before.env scope stx) do return false
  let .ok obs := Producer.observe stx before.env after.env | return false
  let .ok active := getAttributeImpl before.env `grind | return false
  let .ok resulting := getAttributeImpl after.env `grind | return false
  unless obs.outputs.isEmpty && sameImplementation active stockGrind &&
      sameImplementation resulting stockGrind do return false
  let [(name, [])] := ResolveName.resolveGlobalName before.env scope.opts scope.currNamespace
    scope.openDecls writtenName | return false
  let some info := before.env.find? name | return false
  -- The other stock branch can realize equation theorems for a definition.
  unless !isPrivateName name && wasOriginallyTheorem before.env name &&
      equalityProof before.env name info do return false
  let ctx : Core.Context := {
    fileName := input.fileName, fileMap := input.fileMap, options := scope.opts,
    currNamespace := scope.currNamespace, openDecls := scope.openDecls }
  let some thms ← replayGrind? ctx before.env before.env attr name modifiers.length |
    return false
  let ext := Grind.grindExt.ext
  let old := ext.getState (asyncMode := .local) before.env
  let actual := ext.getState (asyncMode := .local) after.env
  let inserted := (actual.newEntries.take thms.length).filterMap fun entry =>
    match entry with
    | .global (.ematch thm) => some thm
    | _ => none
  let origin := Grind.Origin.decl name
  return sameEMatchEntries thms.reverse inserted &&
    sameObject (actual.newEntries.drop thms.length) old.newEntries &&
    sameObject actual.scopedEntries old.scopedEntries &&
    actual.stateStack.length == old.stateStack.length &&
    (old.stateStack.zip actual.stateStack).all fun (a, b) =>
      let expected := thms.foldl Grind.Theorems.insert a.state.ematch
      !a.state.ematch.isErased origin && !a.state.ematch.contains origin &&
        a.activeScopes.toList == b.activeScopes.toList && a.delimitsLocal == b.delimitsLocal &&
        sameObject a.state.casesTypes b.state.casesTypes &&
        sameObject a.state.extThms b.state.extThms && sameObject a.state.funCC b.state.funCC &&
        sameObject a.state.inj b.state.inj &&
        sameEMatchEntries (expected.find origin) (b.state.ematch.find origin)

private def commandDispatch (env : Environment) (kind handler : Name) (builtin := true) : Bool :=
  (macroAttribute.getEntries env kind).isEmpty &&
    (Command.commandElabAttribute.getEntries env kind).map
      (fun entry => (entry.declName, entry.isBuiltin)) == [(handler, builtin)]

private initialize stockImplicitReducible : AttributeImpl ←
  getBuiltinAttributeImpl `implicit_reducible

private initialize stockInstanceReducible : AttributeImpl ←
  getBuiltinAttributeImpl `instance_reducible

/-- Verify an implicit or instance transparency change on one semireducible definition. -/
def isCheckedReducibilityAttribute (input : Parser.InputContext) (before after : Command.State)
    (stx : Syntax) : Bool := Id.run do
  unless stx.isOfKind ``Parser.Command.«attribute» && stx.getNumArgs == 5 &&
      written input stx[0] "attribute" && written input stx[1] "[" && written input stx[3] "]" &&
      after.infoState.enabled && (Producer.commandErrors after).isEmpty &&
      before.env.mainModule == after.env.mainModule do return false
  let #[entry] := stx[2].getSepArgs | return false
  let #[id] := stx[4].getArgs | return false
  let some writtenName := sourceId? input id | return false
  let attr := entry[1]
  unless entry[0][0].isNone && attr.isOfKind ``Parser.Attr.simple && attr[1].isNone do
    return false
  let some attrName := sourceId? input attr[0] | return false
  let (stock, status) ← match attrName with
    | `implicit_reducible => pure (stockImplicitReducible, ReducibilityStatus.implicitReducible)
    | `instance_reducible => pure (stockInstanceReducible, ReducibilityStatus.instanceReducible)
    | _ => return false
  let some scope := before.scopes.head? | return false
  let pmctx : Parser.ParserModuleContext :=
    ⟨before.env, scope.opts, scope.currNamespace, scope.openDecls⟩
  unless uniqueDispatch input pmctx stx attr &&
      before.scopes.length == after.scopes.length &&
      (before.scopes.zip after.scopes).all (fun (a, b) => sameScope a b) &&
      after.infoState.trees.any (nativeCommand input before.env scope stx) do return false
  let [(name, [])] := ResolveName.resolveGlobalName before.env scope.opts scope.currNamespace
    scope.openDecls writtenName | return false
  let .ok obs := Producer.observe stx before.env after.env | return false
  let some (.defnInfo d) := before.env.find? name | return false
  let .ok active := getAttributeImpl before.env attrName | return false
  let .ok installed := getAttributeImpl after.env attrName | return false
  return obs.outputs.isEmpty && !isPrivateName name && !d.type.hasSorry && !d.value.hasSorry &&
    sameImplementation active stock &&
    sameImplementation installed stock &&
    getReducibilityStatusCore before.env name == .semireducible &&
    getReducibilityStatusCore after.env name == status

/-- Identify the structure selected by a bare native projection-initialization command.
The caller must still verify the projections installed in the simps extension. -/
def projectionInitOwner? (input : Parser.InputContext) (before after : Command.State)
    (stx : Syntax) : Option Name := do
  let kind := `Lean.Parser.Command.initialize_simps_projections
  let handler := `Simps.elabInitializeSimpsProjections
  guard <| stx.isOfKind kind && stx.getNumArgs == 3 &&
      written input stx[0] "initialize_simps_projections" && stx[1].isNone &&
      stx[2].isOfKind `Lean.Parser.Command.simpsProj && stx[2][1].isNone &&
      commandDispatch before.env kind handler false && after.infoState.enabled &&
      (Producer.commandErrors after).isEmpty
  let scope ← before.scopes.head?
  let pmctx : Parser.ParserModuleContext :=
    ⟨before.env, scope.opts, scope.currNamespace, scope.openDecls⟩
  let cat ← Parser.getParserCategory? before.env `command
  guard <| scope.varDecls.isEmpty && cat.tables.trailingParsers.isEmpty &&
      Producer.uniqueLeadingParse input pmctx `command stx &&
      before.scopes.length == after.scopes.length &&
      (before.scopes.zip after.scopes).all (fun (a, b) => sameScope a b) &&
      after.infoState.trees.any (commandEvent input before.env scope stx handler)
  for (key, entries) in cat.tables.trailingTable do
    guard <| key == `in && entries.length == 1
  let .ok obs := Producer.observe stx before.env after.env | none
  let id ← sourceId? input stx[2][0]
  let [(owner, [])] := ResolveName.resolveGlobalName before.env scope.opts scope.currNamespace
    scope.openDecls id | none
  guard <| obs.outputs.isEmpty && !isPrivateName owner
  return owner

private def notationDispatch (env : Environment) : Bool := Id.run do
  let some commands := Parser.getParserCategory? env `command | return false
  unless commands.tables.trailingParsers.isEmpty &&
      commands.kinds.contains ``Parser.Command.«in» do return false
  for (key, entries) in commands.tables.trailingTable do
    unless key == `in && entries.length == 1 do return false
  let decl := ``Parser.Command.declaration
  let declarationHandlers := (Command.commandElabAttribute.getEntries env decl).map
    (fun entry => (entry.declName, entry.isBuiltin))
  return commandDispatch env ``Parser.Command.notation ``Command.elabNotation &&
    commandDispatch env ``Parser.Command.«macro_rules» ``Command.elabMacroRules &&
    commandDispatch env ``Command.aux_def ``Command.elabAuxDef &&
    (macroAttribute.getEntries env decl).map (·.declName) ==
      [`Lean.Elab.Tactic.Do.expandDefContract, `Lean.Elab.Command.expandNamespacedDeclaration] &&
    (declarationHandlers == [(``Command.elabDeclaration, true)] ||
      declarationHandlers == [(`Mathlib.OperatorPolicy.elabDeclaration, false),
        (``Command.elabDeclaration, true)])

private def scopedDispatch (env : Environment) : Bool :=
  let macros := (macroAttribute.getEntries env scopedKind).map (·.declName)
  -- The notation3 clause matches a different child command kind.
  (macros == [scopedMacro] || macros == [notation3Macro, scopedMacro]) &&
    (Command.commandElabAttribute.getEntries env scopedKind).isEmpty &&
    commandDispatch env choiceKind `Lean.Elab.Command.elabChoice &&
    commandDispatch env weakKind weakHandler false &&
    commandDispatch env ``Parser.Command.withWeakNamespace nativeWeakHandler

private def mixfixDispatch (env : Environment) : Bool :=
  let kind := ``Parser.Command.mixfix
  (macroAttribute.getEntries env kind).map (·.declName) == [``Command.expandMixfix] &&
    (Command.commandElabAttribute.getEntries env kind).isEmpty

private initialize stockNotationAttributes : Array AttributeImpl ←
  #[`inherit_doc, `term_parser, `macro, `app_unexpander, `expose].mapM getBuiltinAttributeImpl

private def stockAttributes (env : Environment) : Bool :=
  stockNotationAttributes.all fun stock =>
    (getAttributeImpl env stock.name).toOption.any (sameImplementation stock)

private initialize stockParserHooks : List Parser.ParserAttributeHook ←
  Parser.parserAttributeHooks.get

private unsafe def sameHookImpl (a b : Parser.ParserAttributeHook) : Bool :=
  ptrAddrUnsafe a.postAdd == ptrAddrUnsafe b.postAdd

@[implemented_by sameHookImpl]
private opaque sameHook (a b : Parser.ParserAttributeHook) : Bool

private def knownParserHooks : BaseIO Bool := do
  let current ← Parser.parserAttributeHooks.get
  -- On the pinned toolchain these are the formatter, parenthesizer, and tactic-doc hooks.
  return current.length == 3 && stockParserHooks.length == current.length &&
    (stockParserHooks.zip current).all (fun (a, b) => sameHook a b)

private def storedExpose (stx : Syntax) : Bool :=
  stx.isOfKind ``Parser.Term.attrInstance && stx.getNumArgs == 2 &&
    stx[0].isOfKind ``Parser.Term.attrKind && stx[0][0].isNone &&
    stx[1].isOfKind ``Parser.Attr.simple && stx[1].getNumArgs == 2 &&
    stx[1][0].getId.eraseMacroScopes == `expose && stx[1][1].isNone

private def noIndexedTail (input : Parser.InputContext) (pmctx : Parser.ParserModuleContext)
    (tables : Parser.PrattParsingTables) (stx : Syntax) : Bool := Id.run do
  let some pos := stx.getTrailingTailPos? (canonicalOnly := true) | return false
  let check : Parser.ParserFn := fun c s =>
    if c.atEnd s.pos then s
    else Id.run do
      let some token := Producer.dispatchToken? c s | return s.mkError "unverified trailing token"
      let some indexed := Producer.indexedParsers? tables.trailingTable .default token.token |
        return s.mkError "invalid trailing token"
      return if indexed.isEmpty then s else s.mkError "competing trailing term parser"
  let result := check.run input pmctx (Parser.getTokenTable pmctx.env)
    { cache := Parser.initCacheForInput input.inputString, pos }
  return !result.hasError

private def stringToken (input : Parser.InputContext) (stx : Syntax) : Bool :=
  stx.isStrLit?.isSome && stx[0].isAtom && written input stx[0] stx[0].getAtomVal

private def closeTemplateHead? (input : Parser.InputContext) (pmctx : Parser.ParserModuleContext)
    (terms : Parser.PrattParsingTables) (ns : Name) (stx : Syntax) : Option Name := do
  let head ← sourceId? input stx
  guard <| Producer.uniqueLeadingParse input pmctx `term stx && noIndexedTail input pmctx terms stx
  let [(target, [])] := ResolveName.resolveGlobalName pmctx.env pmctx.options ns
    pmctx.openDecls head | none
  guard <| pmctx.env.contains target && !isPrivateName target
  return target

private def literalPrecedence? (input : Parser.InputContext) (pmctx : Parser.ParserModuleContext)
    (stx : Syntax) : Option Nat := do
  let prec ← Parser.getParserCategory? pmctx.env `prec
  guard <| stx.isOfKind ``Parser.precedence && stx.getNumArgs == 2 && written input stx[0] ":" &&
    prec.tables.trailingParsers.isEmpty && written input stx[1][0] stx[1][0].getAtomVal &&
    Producer.uniqueLeadingParse input pmctx `prec stx[1] &&
    noIndexedTail input pmctx prec.tables stx[1]
  stx[1].isNatLit?

private def optionalPrecedence (input : Parser.InputContext) (pmctx : Parser.ParserModuleContext)
    (stx : Syntax) : Bool :=
  stx.isNone || (stx.getNumArgs == 1 && (literalPrecedence? input pmctx stx[0]).isSome)

private def sourceHole (input : Parser.InputContext) (stx : Syntax) : Bool :=
  stx.isOfKind ``Parser.Term.hole && stx.getNumArgs == 1 && stx[0].isToken "_" &&
    written input stx[0] "_"

private def templateTerms? (env : Environment) : Option Parser.PrattParsingTables := do
  let terms ← Parser.getParserCategory? env `term
  guard <| terms.tables.leadingParsers.isEmpty && terms.tables.trailingParsers.length == 1 &&
    terms.kinds.contains ``Parser.Term.app
  return terms.tables

private def template? (input : Parser.InputContext) (pmctx : Parser.ParserModuleContext)
    (ns : Name) (items rhs : Syntax) : Option (Name × String × Bool) := do
  let terms ← templateTerms? pmctx.env
  let mut operands := #[]
  let mut firstSymbol := none
  let mut previousOperand := false
  for item in items.getArgs do
    if stringToken input item then
      let symbol ← item.isStrLit?
      let symbol := symbol.trimAscii.toString
      guard (!symbol.isEmpty)
      firstSymbol := firstSymbol.or (some symbol)
      previousOperand := false
    else
      guard <| !previousOperand && item.isOfKind ``Parser.Command.identPrec &&
        item.getNumArgs == 2 && optionalPrecedence input pmctx item[1]
      let name ← sourceId? input item[0]
      guard <| name.isAtomic && !operands.contains name
      operands := operands.push name
      previousOperand := true
  let symbol ← firstSymbol
  let leading := stringToken input items[0]
  if rhs.isIdent then
    guard operands.isEmpty
    return (← closeTemplateHead? input pmctx terms ns rhs, symbol, leading)
  guard <| rhs.isOfKind ``Parser.Term.app && rhs.getNumArgs == 2
  let head ← sourceId? input rhs[0]
  guard (!operands.contains head)
  let target ← closeTemplateHead? input pmctx terms ns rhs[0]
  let args := rhs[1].getArgs
  let mut uses := #[]
  for arg in args do
    unless sourceHole input arg do
      let id ← sourceId? input arg
      guard (operands.contains id && !uses.contains id)
      uses := uses.push id
    guard <| Producer.uniqueLeadingParse input pmctx `term arg &&
      noIndexedTail input pmctx terms arg
  guard (uses.size == operands.size)
  return (target, symbol, leading)

private def isLeftInfix (stx : Syntax) : Bool := stx[3].isOfKind ``Parser.Command.infixl

private def infixTemplate? (input : Parser.InputContext) (pmctx : Parser.ParserModuleContext)
    (ns : Name) (stx : Syntax) : Option (Name × String × Bool) := do
  let left := isLeftInfix stx
  guard <| (left || stx[3].isOfKind ``Parser.Command.infixr) && stx[3].getNumArgs == 1 &&
    written input stx[3][0] (if left then "infixl" else "infixr") &&
    stringToken input stx[7] && mixfixDispatch pmctx.env
  let _ ← literalPrecedence? input pmctx stx[4]
  let symbol ← stx[7].isStrLit?
  let symbol := symbol.trimAscii.toString
  guard (!symbol.isEmpty)
  let terms ← templateTerms? pmctx.env
  let rhs := stx[9]
  if rhs.isIdent then
    return (← closeTemplateHead? input pmctx terms ns rhs, symbol, true)
  -- `expandMixfix` uses this application as a nested head, so the native notation produces no
  -- application unexpander for this form.
  guard <| rhs.isOfKind ``Parser.Term.app && rhs.getNumArgs == 2 && rhs[1].getNumArgs == 1
  let hole := rhs[1][0]
  guard <| sourceHole input hole && Producer.uniqueLeadingParse input pmctx `term hole &&
    noIndexedTail input pmctx terms hole
  return (← closeTemplateHead? input pmctx terms ns rhs[0], symbol, false)

private def notationChild (outer : Syntax) (ns : Name) (weak : Syntax) : Bool :=
  let authored := outer[6]
  weak.getNumArgs == 3 && weak[0].isToken "with_weak_namespace" &&
    weak[1].getId == rootNamespace ++ ns &&
    weak[2].getKind == authored.getKind && weak[2].getNumArgs == 10 &&
    weak[2][0][0].eqWithInfo outer[0][0] && weak[2][1][0].eqWithInfo outer[1][0] &&
    (weak[2][2] matches `(Parser.Term.attrKind| scoped)) &&
    weak[2][8].isToken "=>" && [5, 6].all (fun i => weak[2][i].isNone) &&
    weak[2][9].eqWithInfo authored[9] &&
    (if authored.isOfKind ``Parser.Command.mixfix then
      [3, 4, 7].all (fun i => weak[2][i].eqWithInfo authored[i])
    else
      weak[2][3].isToken "notation" &&
      (if authored[4].isNone then weak[2][4].isNone
       else weak[2][4].getNumArgs == 1 && weak[2][4][0][0].isToken ":" &&
         weak[2][4][0][1].eqWithInfo authored[4][0][1]) &&
      weak[2][7].getArgs.size == authored[7].getArgs.size &&
      (weak[2][7].getArgs.zip authored[7].getArgs).all (fun (a, b) => a.eqWithInfo b))

private def commandContext (input : Parser.InputContext) (env : Environment)
    (scope : Command.Scope) (ns : Name) (ctx : CommandContextInfo) : Bool :=
  ctx.env.mainModule == env.mainModule && ctx.fileMap.source == input.inputString &&
    ctx.currNamespace == ns && ctx.openDecls == scope.openDecls && ctx.options == scope.opts

private def nativeNotation (input : Parser.InputContext) (env : Environment)
    (scope : Command.Scope) (ns : Name) (stx : Syntax) : InfoTree → Bool
  | .context (.commandCtx ctx) (.node (.ofCommandInfo info) _) =>
    commandContext input env scope ns ctx && (ns.isAnonymous || ctx.env.isNamespace ns) &&
      info.elaborator == ``Command.elabNotation && info.stx.eqWithInfo stx
  | _ => false

private def infixExpansion (stx expanded : Syntax) : Bool := Id.run do
  let some prec := stx[4][1].isNatLit? | return false
  let #[left, op, right] := expanded[7].getArgs | return false
  let rhs := expanded[9]
  let sameAttrs := expanded[1][0][1].getArgs.size == stx[1][0][1].getArgs.size &&
    (expanded[1][0][1].getArgs.zip stx[1][0][1].getArgs).all (fun (a, b) => a.eqWithInfo b)
  let leftPrec := if isLeftInfix stx then prec else prec + 1
  let rightPrec := if isLeftInfix stx then prec + 1 else prec
  return expanded.isOfKind ``Parser.Command.notation && expanded.getNumArgs == 10 &&
    expanded[0][0].eqWithInfo stx[0][0] && sameAttrs &&
    expanded[2].eqWithInfo stx[2] && expanded[4][0][1].isNatLit? == some prec &&
    expanded[5].isNone && expanded[6].isNone &&
    left[1][0][1].isNatLit? == some leftPrec && right[1][0][1].isNatLit? == some rightPrec &&
    op.eqWithInfo stx[7] && rhs.isOfKind ``Parser.Term.app && rhs[0].eqWithInfo stx[9] &&
    rhs[1].getArgs == #[left[0], right[0]]

private def nativeInfix (input : Parser.InputContext) (env : Environment)
    (scope : Command.Scope) (ns : Name) (stx : Syntax) : InfoTree → Bool
  | .context (.commandCtx ctx) (.node (.ofCommandInfo info) children) => Id.run do
    unless commandContext input env scope ns ctx &&
        info.elaborator == ``Command.expandMixfix && info.stx.eqWithInfo stx do return false
    let #[.node (.ofMacroExpansionInfo expansion) nested] := children.toArray | return false
    let #[tree] := nested.toArray | return false
    return expansion.stx.eqWithInfo stx && infixExpansion stx expansion.output &&
      nativeNotation input env scope ns expansion.output tree
  | _ => false

private def notationWitness (input : Parser.InputContext) (env : Environment)
    (scope : Command.Scope) (stx : Syntax) (ns : Name) : InfoTree → Bool
  | .context (.commandCtx outerCtx) (.node (.ofCommandInfo outer) children) => Id.run do
    unless commandContext input env scope scope.currNamespace outerCtx &&
        outer.elaborator == scopedMacro && outer.stx.eqWithInfo stx do return false
    let #[.node (.ofMacroExpansionInfo expansion) branches] := children.toArray | return false
    unless expansion.stx.eqWithInfo stx do return false
    let (weak, wrappers) ← if expansion.output.isOfKind choiceKind then do
      -- The two retained parsers for this generated wrapper share the same namespace action.
      let #[a, b] := expansion.output.getArgs | return false
      unless [a.getKind, b.getKind].contains weakKind &&
          [a.getKind, b.getKind].contains ``Parser.Command.withWeakNamespace &&
          (a.setKind b.getKind).eqWithInfo b && notationChild stx ns a do return false
      let #[.context (.commandCtx ctx) (.node (.ofCommandInfo choice) weak)] :=
        branches.toArray | return false
      unless commandContext input env scope scope.currNamespace ctx &&
          choice.elaborator == `Lean.Elab.Command.elabChoice &&
          choice.stx.eqWithInfo expansion.output do return false
      pure (weak, #[a, b])
    else
      pure (branches, #[expansion.output])
    let #[.context (.commandCtx weakCtx) (.node (.ofCommandInfo wrapper) child)] :=
      weak.toArray | return false
    unless commandContext input env scope scope.currNamespace weakCtx &&
        wrappers.any (·.eqWithInfo wrapper.stx) && notationChild stx ns wrapper.stx &&
        (wrapper.elaborator == weakHandler || wrapper.elaborator == nativeWeakHandler)
      do return false
    let #[tree] := child.toArray | return false
    if wrapper.stx[2].isOfKind ``Parser.Command.mixfix then
      return nativeInfix input env scope ns wrapper.stx[2] tree
    return nativeNotation input env scope ns wrapper.stx[2] tree
  | _ => false

private def parserRegistration : ScopedEnvExtension.Entry Parser.ParserExtension.OLeanEntry →
    Option (Name × Name × Name × Nat)
  | .scoped ns (.parser cat name prio) => some (ns, cat, name, prio)
  | .global (.parser cat name prio) => some (.anonymous, cat, name, prio)
  | _ => none

private def parserEntryKey : ScopedEnvExtension.Entry Parser.ParserExtension.OLeanEntry →
    Name × Name × Name × Nat
  | .global (.kind kind) => (.anonymous, `kind, kind, 0)
  | .global (.token token) => (.anonymous, `token, .mkSimple token, 0)
  | .scoped ns (.token token) => (ns, `token, .mkSimple token, 0)
  | .global (.parser cat name prio) => (.anonymous, cat, name, prio)
  | .scoped ns (.parser cat name prio) => (ns, cat, name, prio)
  | _ => (.anonymous, .anonymous, .anonymous, 0)

private def keyedEntry : ScopedEnvExtension.Entry KeyedDeclsAttribute.OLeanEntry →
    Name × Name × Name
  | .scoped ns entry => (ns, entry.key, entry.declName)
  | .global entry => (.anonymous, entry.key, entry.declName)

private def entriesAdded {α β : Type} [BEq β] (key : α → β) (before after : List α) :
    Option (List α) := do
  guard (before.length ≤ after.length)
  let added := after.length ∸ before.length
  guard ((after.drop added).map key == before.map key)
  return after.take added

private def sameMetaDefinition (expected actual : Environment) (name : Name) : Bool := Id.run do
  let some (.defnInfo a) := expected.checked.get.find? name | return false
  let some (.defnInfo b) := actual.checked.get.find? name | return false
  return a.safety == b.safety && a.hints == b.hints && a.levelParams == b.levelParams &&
    a.type.equal b.type && a.value.equal b.value

private def checkNotationDelta (input : Parser.InputContext) (before after : Command.State)
    (stx : Syntax) (obs : Producer.Observation) (ns target : Name) (symbol : String)
    (leading unexpands inheritDoc hasDoc : Bool) :
    OptionT IO (Array Name) := do
  let .ok actual := Producer.observe stx before.env after.env | failure
  guard <| actual.site == obs.site && actual.outputs == obs.outputs &&
    obs.outputs.size == (if unexpands then 3 else 2)
  -- Replay only after the source grammar, namespace expansion, and registered callbacks have
  -- been checked. The local state retains the exact quotation scope and aux-name allocation.
  let some pos := stx.getPos? (canonicalOnly := true) | failure
  let commandContext : Command.Context := {
    fileName := input.fileName, fileMap := input.fileMap, cmdPos := pos, snap? := none,
    cancelTk? := none }
  let .ok (_, replay) ← liftM <| EIO.toIO' <|
    (Command.elabCommandTopLevel stx #[] commandContext).run before | failure
  guard (Producer.commandErrors replay).isEmpty
  let .ok expected := Producer.observe stx before.env replay.env | failure
  guard <| expected.outputs == obs.outputs &&
    obs.outputs.all (sameMetaDefinition replay.env after.env) &&
    (ns.isAnonymous || after.env.isNamespace ns)
  let parserState := Parser.parserExtension.ext.getState (asyncMode := .local)
  let getParsers := fun env => (parserState env).newEntries
  let getMacros := fun env => (macroAttribute.ext.ext.getState (asyncMode := .local) env).newEntries
  let unexpanderExt := PrettyPrinter.Delaborator.appUnexpanderAttribute.ext.ext
  let unexpanderState := unexpanderExt.getState (asyncMode := .local)
  let getUnexpanders := fun env => (unexpanderState env).newEntries
  let some parserEntries := entriesAdded parserEntryKey (getParsers before.env)
    (getParsers after.env) | failure
  let some replayParsers := entriesAdded parserEntryKey (getParsers before.env)
    (getParsers replay.env) | failure
  guard <| parserEntries.map parserEntryKey == replayParsers.map parserEntryKey &&
    parserEntries.all (fun entry => (parserEntryKey entry).2.1 != .anonymous)
  let [(parserNs, category, parser, prio)] := parserEntries.filterMap parserRegistration | failure
  guard <| parserNs == ns && category == `term && prio == eval_prio default &&
    parserEntries.any (fun entry => parserEntryKey entry == (.anonymous, `kind, parser, 0))
  let some [addedMacro] := entriesAdded keyedEntry (getMacros before.env) (getMacros after.env) |
    failure
  let (macroNs, macroKey, macroName) := keyedEntry addedMacro
  let some replayMacros := entriesAdded keyedEntry (getMacros before.env) (getMacros replay.env) |
    failure
  let some unexpanders :=
    entriesAdded keyedEntry (getUnexpanders before.env) (getUnexpanders after.env) | failure
  let some replayUnexpanders :=
    entriesAdded keyedEntry (getUnexpanders before.env) (getUnexpanders replay.env) | failure
  guard <| macroNs == ns && macroKey == parser &&
    replayMacros.map keyedEntry == [keyedEntry addedMacro] &&
    unexpanders.map keyedEntry == replayUnexpanders.map keyedEntry
  let unexpanderName ← if unexpands then do
    let [added] := unexpanders | failure
    let (unexpanderNs, key, name) := keyedEntry added
    guard (unexpanderNs == ns && key == target)
    pure (some name)
  else do
    guard unexpanders.isEmpty
    pure none
  if ns.isAnonymous then
    let some oldCategory := Parser.getParserCategory? before.env category | failure
    let some newCategory := Parser.getParserCategory? after.env category | failure
    let table := fun (cat : Parser.ParserCategory) =>
      if leading then cat.tables.leadingTable else cat.tables.trailingTable
    let oldPriorities := ((table oldCategory).getD (.mkSimple symbol) []).map Prod.snd
    let newPriorities := ((table newCategory).getD (.mkSimple symbol) []).map Prod.snd
    guard <| !oldCategory.kinds.contains parser && newCategory.kinds.contains parser &&
      newPriorities == prio :: oldPriorities &&
      (macroAttribute.getEntries after.env parser).map (·.declName) == [macroName]
    let unexpandAttr := PrettyPrinter.Delaborator.appUnexpanderAttribute
    let oldActive := (unexpandAttr.getEntries before.env target).map (·.declName)
    let newActive := (unexpandAttr.getEntries after.env target).map (·.declName)
    guard (newActive == unexpanderName.toList ++ oldActive)
  else
    let some (.parser storedCat storedParser storedLeading _ storedPrio) :=
      ((parserState after.env).scopedEntries.map.find? ns).bind (·.toArray.back?) | failure
    let macroState := macroAttribute.ext.ext.getState (asyncMode := .local) after.env
    let some storedMacro := (macroState.scopedEntries.map.find? ns).bind (·.toArray.back?) | failure
    guard <| storedCat == category && storedParser == parser && storedLeading == leading &&
      storedPrio == prio && storedMacro.key == parser && storedMacro.declName == macroName
    if let some name := unexpanderName then
      let some storedUnexpander :=
        ((unexpanderState after.env).scopedEntries.map.find? ns).bind (·.toArray.back?) | failure
      guard (storedUnexpander.key == target && storedUnexpander.declName == name)
  let doc ← liftM <| findInternalDocString? after.env parser (includeBuiltin := false)
  let replayDoc ← liftM <| findInternalDocString? replay.env parser (includeBuiltin := false)
  if inheritDoc then
    let targetDoc ← liftM <| findInternalDocString? before.env target (includeBuiltin := false)
    let sameDoc : Bool := match doc, replayDoc, targetDoc with
      | some (.inl actual), some (.inl expected), some (.inl original) =>
        actual == expected && actual == original
      | none, none, none => true
      | _, _, _ => false
    guard sameDoc
  else
    let sameDoc : Bool := match hasDoc, doc, replayDoc with
      | true, some (.inl actual), some (.inl expected) => actual == expected
      | false, none, none => true
      | _, _, _ => false
    guard sameDoc
  let names := [parser, macroName] ++ unexpanderName.toList
  guard (names.eraseDups == names && obs.outputs.all (names.contains ·))
  return obs.outputs

private def notationModifiers (input : Parser.InputContext) (pmctx : Parser.ParserModuleContext)
    (ns target : Name) (stx : Syntax) : Bool := Id.run do
  if !stx[0].isNone then
    let #[doc] := stx[0].getArgs | return false
    unless !Lean.doc.verso.get pmctx.options && stx[1].isNone &&
      doc.isOfKind ``Parser.Command.docComment && doc.getNumArgs == 2 &&
      written input doc[0] "/--" && doc[1].isAtom do return false
  if stx[1].isNone then return true
  let #[attrs] := stx[1].getArgs | return false
  let #[entry] := attrs[1].getArgs | return false
  let attr := entry[1]
  let docTarget := if attr[1].isNone then some target else do
    let #[id] := attr[1].getArgs | none
    let name ← sourceId? input id
    let [(resolved, [])] := ResolveName.resolveGlobalName pmctx.env pmctx.options ns
      pmctx.openDecls name | none
    return resolved
  return attrs.isOfKind ``Parser.Term.attributes && attrs.getNumArgs == 3 &&
    written input attrs[0] "@[" && written input attrs[2] "]" &&
    entry.isOfKind ``Parser.Term.attrInstance && entry.getNumArgs == 2 &&
    entry[0][0].isNone && attr.isOfKind ``Parser.Attr.simple && attr.getNumArgs == 2 &&
    docTarget == some target && sourceId? input attr[0] == some `inherit_doc &&
    Producer.uniqueLeadingParse input pmctx `attr attr

/-- Check global and scoped notation with a uniquely resolved template head and its native
registrations. Holes and operands remain syntax until each use site. -/
def checkedScopedNotationOutputs? (input : Parser.InputContext) (before after : Command.State)
    (stx : Syntax) (obs : Producer.Observation) : IO (Option (Array Name)) := do
  return ← (do
    let some scope := before.scopes.head? | failure
    let pmctx : Parser.ParserModuleContext :=
      ⟨before.env, scope.opts, scope.currNamespace, scope.openDecls⟩
    let isScoped := stx.isOfKind scopedKind
    let ns ← if isScoped then do
      guard <| stx.getNumArgs == 7 && stx[2].isToken "scoped" &&
        written input stx[2] "scoped" && written input stx[3] "[" && written input stx[5] "]"
      let some name := sourceId? input stx[4] | failure
      guard (!name.isAnonymous && !rootNamespace.isPrefixOf name)
      pure name
    else pure Name.anonymous
    let child := if isScoped then stx[6] else stx
    let isNotation := child.isOfKind ``Parser.Command.notation
    guard <| (isNotation || child.isOfKind ``Parser.Command.mixfix) && child.getNumArgs == 10 &&
      [5, 6].all (fun i => child[i].isNone) && child[2].isOfKind ``Parser.Term.attrKind &&
      child[2].getNumArgs == 1 && child[2][0].isNone && written input child[8] "=>" &&
      (!isScoped || (child[0].isNone && child[1].isNone))
    if isNotation then
      guard <| optionalPrecedence input pmctx child[4] && written input child[3] "notation"
    let contextNs := if isScoped then ns else scope.currNamespace
    let some (target, symbol, leading, unexpands) := (if isNotation then
      (template? input pmctx contextNs child[7] child[9]).map (fun (name, symbol, leading) =>
        (name, symbol, leading, true))
    else
      (infixTemplate? input pmctx contextNs child).map (fun (name, symbol, unexpands) =>
        (name, symbol, false, unexpands))) | failure
    let witness := if isScoped then notationWitness input before.env scope stx ns
      else if isNotation then nativeNotation input before.env scope contextNs stx
      else nativeInfix input before.env scope contextNs stx
    guard <| before.env.mainModule == after.env.mainModule &&
      after.infoState.enabled && (Producer.commandErrors after).isEmpty &&
      scope.attrs.all (storedExpose ·.raw) && scope.varDecls.isEmpty &&
      before.scopes.length == after.scopes.length &&
      (before.scopes.zip after.scopes).all (fun (a, b) => sameScope a b) &&
      notationDispatch before.env && (!isScoped || scopedDispatch before.env) &&
      stockAttributes before.env && stockAttributes after.env &&
      Producer.uniqueLeadingParse input pmctx `command stx &&
      notationModifiers input pmctx contextNs target stx &&
      !(before.infoState.trees.any witness) &&
      (after.infoState.trees.toArray.filter witness).size == 1
    guard (← knownParserHooks)
    let receipt ← checkNotationDelta input before after stx obs ns target symbol leading unexpands
      (!stx[1].isNone) (!stx[0].isNone)
    pure receipt : OptionT IO (Array Name)).run

/-- Extend `checked_nonzero` by applying the reverse implications of explicit lemmas. -/
syntax (name := nonzeroIffCommand) "explicit_nonzero_iff_rules " ident,+ : command

private def isZeroLiteral (e : Expr) : Bool :=
  e.isAppOfArity ``OfNat.ofNat 3 && e.appFn!.appArg! == mkRawNatLit 0 &&
    e.appArg!.isAppOfArity ``Zero.toOfNat0 2

private def nonzeroRules? (env : Environment) (stx : Syntax) :
    Option (Name × Expr) := do
  guard <| stx.isOfKind ``nonzeroIffCommand && stx.getNumArgs == 2 &&
    stx[0].isToken "explicit_nonzero_iff_rules" && (stx[0].getHeadInfo matches .original ..) &&
    commandDispatch env stx.getKind
      `Mathlib.Elab.PriorityIndependent.Attributes.elabNonzeroIffRules false
  let some cat := Parser.getParserCategory? env `command | none
  guard <| cat.tables.leadingParsers.isEmpty && cat.tables.trailingParsers.isEmpty &&
    (cat.tables.leadingTable.getD `explicit_nonzero_iff_rules []).length == 1 &&
    (Parser.getParserCategory? env `tactic).any (·.kinds.contains `checkedNonzero)
  for (key, parsers) in cat.tables.trailingTable do
    guard <| key == `in && parsers.length == 1
  guard <| stx[1].isOfKind nullKind && stx[1].getNumArgs % 2 == 1
  for token in stx[1].getArgs, i in [:stx[1].getNumArgs] do
    if i % 2 == 1 then guard (token.isToken "," && (token.getHeadInfo matches .original ..))
  let names ← stx[1].getSepArgs.mapM fun arg => do
    let .ident (.original ..) raw id [] := arg | none
    guard <| !id.hasMacroScopes && !isPrivateName id && raw.toString == id.toString
    let some decl := env.find? id | none
    guard (wasOriginallyTheorem env id)
    guard ((env.setExporting true).contains id)
    let (result, premise) ← decl.type.getForallBody.iff?
    guard <| result.isAppOfArity ``Ne 3 && premise.isAppOfArity ``Ne 3 &&
      isZeroLiteral result.appArg! && isZeroLiteral premise.appArg!
    -- The recursive goal concerns the input, a strict subterm of the mapped expression.
    let input := premise.appFn!.appArg!
    let mapped := result.appFn!.appArg!
    guard <| input.isBVar && mapped.isApp && mapped.getAppFn.isConst && mapped.appArg! == input
    pure id
  guard <| !names.isEmpty && names.toList.eraseDups == names.toList
  let suggestion := `_aux ++ env.mainModule ++ `_ ++ `macroRules ++ `checkedNonzero
  let stem := String.intercalate "_" (suggestion.components.map (·.toString (escape := false)))
  let gen := DeclNameGenerator.ofPrefix .anonymous
  let (output, _) := gen.mkUniqueName (env.setExporting true) (Name.mkSimple stem)
  return (output, mkApp (mkConst ``nonzeroIffRules) (toExpr names.toList))

private initialize stockMacro : AttributeImpl ← getBuiltinAttributeImpl `macro

private def nonzeroOutputs? (before after : Environment) (stx : Syntax) :
    Option (Array Name) := do
  let (name, value) ← nonzeroRules? before stx
  let .ok delta := Producer.observe stx before after | none
  guard <| delta.outputs == #[name] && [before, after].all fun env =>
    (getAttributeImpl env `macro).toOption.any (sameImplementation stockMacro)
  let some (.defnInfo d) := after.checked.get.find? name | none
  guard <| !before.contains name && d.levelParams.isEmpty && d.type.isConstOf ``Macro &&
    d.safety == .safe && d.hints == .regular (getMaxHeight before value + 1) &&
    d.value.equal value && isMarkedMeta after name && (after.setExporting true).contains name
  let entries := fun env => (macroAttribute.ext.ext.getState (asyncMode := .local) env).newEntries
  let some [.global entry] := entriesAdded keyedEntry (entries before) (entries after) | none
  let active := fun env =>
    (macroAttribute.getEntries env `checkedNonzero).map (·.declName)
  guard <| entry.key == `checkedNonzero && entry.declName == name &&
    active after == name :: active before
  return #[name]

/-- Compile and register a fixed tactic template, with the theorem names supplied explicitly. -/
@[command_elab nonzeroIffCommand]
def elabNonzeroIffRules : Command.CommandElab := fun stx => do
  let env ← getEnv
  let scope ← Command.getScope
  let some (name, value) := nonzeroRules? env stx |
    throwError "expected distinct public equivalences for checked_nonzero"
  let .ok attr := getAttributeImpl env `macro | throwError "missing macro attribute"
  unless scope.isPublic && scope.currNamespace.isAnonymous &&
      sameImplementation attr stockMacro do throwError "expected global macro registration"
  let saved ← get
  try
    let opts := debug.skipKernelTC.set (Elab.async.set (← getOptions) false) false
    Command.liftCoreM <| withOptions (fun _ => opts) <| withExporting (isExporting := true) do
      let decl := Declaration.defnDecl {
        name, levelParams := [], type := mkConst ``Macro, value
        safety := .safe, hints := .regular (getMaxHeight env value + 1) }
      addAndCompile decl (markMeta := true)
      Attribute.add name `macro (← `(attr| macro $(mkIdent `checkedNonzero))).raw .global
    unless (nonzeroOutputs? env (← getEnv) stx).isSome do
      throwError "inconsistent checked_nonzero registration"
  catch ex =>
    set saved
    throw ex

/-- Verify the authored nonzero rule, the compiled macro and its global registration.
The receipt is for this command only and does not certify any later tactic invocation. -/
def verifiedNonzeroRules? (input : Parser.InputContext) (before after : Command.State)
    (stx : Syntax) : Option (Array Name) := do
  guard <| stx.isOfKind ``nonzeroIffCommand && after.infoState.enabled &&
    (Producer.commandErrors after).isEmpty
  let scope ← before.scopes.head?
  let pmctx : Parser.ParserModuleContext :=
    ⟨before.env, scope.opts, scope.currNamespace, scope.openDecls⟩
  guard <| scope.isPublic && scope.currNamespace.isAnonymous &&
    before.scopes.length == after.scopes.length &&
    (before.scopes.zip after.scopes).all (fun (a, b) => sameScope a b) &&
    written input stx[0] "explicit_nonzero_iff_rules" &&
    (stx[1].getSepArgs.all fun id => (sourceId? input id).isSome) &&
    Producer.uniqueLeadingParse input pmctx `command stx &&
    after.infoState.trees.any (commandEvent input before.env scope stx ``elabNonzeroIffRules)
  nonzeroOutputs? before.env after.env stx

private initialize stockElabAsElim : AttributeImpl ← getBuiltinAttributeImpl `elab_as_elim

private initialize stockInductionEliminator : AttributeImpl ←
  getBuiltinAttributeImpl `induction_eliminator

private initialize stockDeprecated : AttributeImpl ← getBuiltinAttributeImpl `deprecated

private def globalAttribute? (entry : Syntax) : Option Syntax := do
  guard <| entry.isOfKind ``Parser.Term.attrInstance && entry.getNumArgs == 2 &&
    entry[0].isOfKind ``Parser.Term.attrKind && entry[0].getNumArgs == 1 && entry[0][0].isNone
  return entry[1]

private def bareAttribute (input : Parser.InputContext) (attr : Syntax) (name : Name) : Bool :=
  attr.isOfKind ``Parser.Attr.simple && attr.getNumArgs == 2 && attr[1].isNone &&
    sourceId? input attr[0] == some name

private def sourceString? (input : Parser.InputContext) (stx : Syntax) : Option String := do
  let value ← stx.isStrLit?
  let #[token] := stx.getArgs | none
  guard <| token.isAtom && written input token token.getAtomVal
  return value

private def deprecationText? (input : Parser.InputContext) (attr : Syntax) :
    Option (String × String) := do
  guard <| attr.isOfKind `Lean.deprecated && attr.getNumArgs == 5 &&
    written input attr[0] "deprecated" && attr[1].isNone && attr[3].isNone
  let #[message] := attr[2].getArgs | none
  let since := attr[4]
  guard <| since.isOfKind nullKind && since.getNumArgs == 5 &&
    written input since[0] "(" && written input since[1] "since" &&
    written input since[2] ":=" && written input since[4] ")"
  return (← sourceString? input message, ← sourceString? input since[3])

private def sameStockAttribute (before after : Environment) (stock : AttributeImpl) : Bool :=
  [before, after].all fun env =>
    (getAttributeImpl env stock.name).toOption.any (sameImplementation stock)

private def checkedDeprecation (before after : Environment) (name : Name)
    (message since : String) : Bool := Id.run do
  let attr := Linter.deprecatedAttr
  let ext := attr.ext
  let old := ext.getState before
  let actual := ext.getState after
  let key := fun (d : Linter.DeprecationEntry) => (d.newName?, d.text?, d.since?)
  let expected : Linter.DeprecationEntry := { text? := some message, since? := some since }
  let entries := fun (m : NameMap Linter.DeprecationEntry) =>
    m.toList.map fun (n, d) => (n, key d)
  -- Only declarations in this module are eligible, so the parameter is in the local map.
  return (old.2.find? name).isNone &&
    actual.1 == name :: old.1 &&
    entries actual.2 == entries (old.2.insert name expected) &&
    (actual.2.find? name).any (fun d => key d == key expected)

private def checkedInductionEliminator (input : Parser.InputContext) (scope : Command.Scope)
    (before after : Environment) (name : Name) (elabAttr inductionAttr : Syntax) : IO Bool := do
  let tag := Elab.Term.elabAsElim
  unless !tag.hasTag before name && tag.hasTag after name &&
      (tag.ext.getState after).toList == ((tag.ext.getState before).insert name).toList do
    return false
  let ext := customEliminatorExt.ext
  let old := ext.getState (asyncMode := .local) before
  let actual := ext.getState (asyncMode := .local) after
  let .global found :: rest := actual.newEntries | return false
  unless sameObject rest old.newEntries && sameObject actual.scopedEntries old.scopedEntries &&
      old.stateStack.length == actual.stateStack.length do return false
  -- Recover the key from the actual stock callbacks in the original environment.
  let replay : CoreM Unit := do
    withRef elabAttr <| stockElabAsElim.add name elabAttr .global
    withRef inductionAttr <| stockInductionEliminator.add name inductionAttr .global
  let expected ← try
    let (_, state) ← replay.toIO {
      fileName := input.fileName, fileMap := input.fileMap, options := scope.opts
      currNamespace := scope.currNamespace, openDecls := scope.openDecls } { env := before }
    let .global result :: tail := (ext.getState (asyncMode := .local) state.env).newEntries |
      return false
    unless !state.messages.hasErrors && sameObject tail old.newEntries &&
        result.induction && result.elimName == name do return false
    pure result
  catch _ => return false
  let key := (true, expected.typeNames)
  return !expected.typeNames.isEmpty && found.induction && found.elimName == name &&
    found.typeNames == expected.typeNames &&
    (old.stateStack.zip actual.stateStack).all fun (a, b) =>
      a.delimitsLocal == b.delimitsLocal && a.activeScopes.toList == b.activeScopes.toList &&
      (a.state.map.find? key).isNone &&
      b.state.map.toList == (a.state.map.insert key name).toList

/-- Verify a standalone stock `elab_as_elim` and `induction_eliminator` registration, or a
message-only deprecation with a `since` string, on one existing public theorem. The receipt
covers the authored command and its metadata change. -/
def isCheckedEliminatorAttribute (input : Parser.InputContext) (before after : Command.State)
    (stx : Syntax) : IO Bool := do
  unless stx.isOfKind ``Parser.Command.«attribute» && stx.getNumArgs == 5 &&
      written input stx[0] "attribute" && written input stx[1] "[" && written input stx[3] "]" &&
      after.infoState.enabled && (Producer.commandErrors after).isEmpty &&
      before.env.mainModule == after.env.mainModule do return false
  let #[id] := stx[4].getArgs | return false
  let some writtenName := sourceId? input id | return false
  let some scope := before.scopes.head? | return false
  let pmctx : Parser.ParserModuleContext :=
    ⟨before.env, scope.opts, scope.currNamespace, scope.openDecls⟩
  unless !Elab.async.get scope.opts && before.scopes.length == after.scopes.length &&
      (before.scopes.zip after.scopes).all (fun (a, b) => sameScope a b) &&
      (after.infoState.trees.toArray.filter (nativeCommand input before.env scope stx)).size == 1 do
    return false
  let [(name, [])] := ResolveName.resolveGlobalName before.env scope.opts scope.currNamespace
    scope.openDecls writtenName | return false
  let some (.thmInfo old) := before.env.checked.get.find? name | return false
  let some (.thmInfo new) := after.env.checked.get.find? name | return false
  unless !isPrivateName name && (before.env.getModuleIdxFor? name).isNone &&
      (before.env.setExporting true).contains name && (after.env.setExporting true).contains name &&
      old.levelParams == new.levelParams && old.type.equal new.type && old.value.equal new.value &&
      !old.type.hasSorry && !old.value.hasSorry do return false
  let .ok obs := Producer.observe stx before.env after.env | return false
  unless obs.outputs.isEmpty do return false
  match stx[2].getArgs with
  | #[elabEntry, comma, inductionEntry] =>
    let some elabAttr := globalAttribute? elabEntry | return false
    let some inductionAttr := globalAttribute? inductionEntry | return false
    unless written input comma "," && bareAttribute input elabAttr `elab_as_elim &&
        bareAttribute input inductionAttr `induction_eliminator &&
        uniqueDispatch input pmctx stx elabAttr && uniqueDispatch input pmctx stx inductionAttr &&
        sameStockAttribute before.env after.env stockElabAsElim &&
        sameStockAttribute before.env after.env stockInductionEliminator do return false
    checkedInductionEliminator input scope before.env after.env name elabAttr inductionAttr
  | #[entry] =>
    let some attr := globalAttribute? entry | return false
    let some (message, since) := deprecationText? input attr | return false
    return uniqueDispatch input pmctx stx attr &&
      sameStockAttribute before.env after.env stockDeprecated &&
      checkedDeprecation before.env after.env name message since
  | _ => return false

end Mathlib.Elab.PriorityIndependent.Attributes
