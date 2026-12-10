/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Mathlib.Lean.Elab.PriorityIndependent.Producers
public meta import Lean.Meta.Tactic.Simp.Attr
public meta import Lean.Meta.Tactic.Simp.Simproc
public meta import Lean.Meta.Tactic.Simp.SimpTheorems
meta import Lean.Elab.Declaration
meta import Lean.Meta.DiscrTree.Util

/-! # Checking standalone additions to the native simp table

The supported command is bare `attribute [simp]` on already-existing equality proofs. This includes
fully applied proposition-valued structure projections. This check uses the stock, forward equality
indexing procedure. It does not certify definition unfolding, auxiliary theorem generation, custom
attribute callbacks, or a child command under `in`.
-/

public meta section

namespace Mathlib.Elab.PriorityIndependent.Attributes

open Lean Elab Meta

private def written (input : Parser.InputContext) (stx : Syntax) (text : String) : Bool :=
  (stx.getHeadInfo matches .original ..) &&
    (stx.getRange? (canonicalOnly := true)).any (fun r =>
      String.Pos.Raw.extract input.inputString r.start r.stop == text)

private def uniqueParse (input : Parser.InputContext) (pmctx : Parser.ParserModuleContext)
    (catName token : Name) (stx : Syntax) : Bool := Id.run do
  let some cat := Parser.getParserCategory? pmctx.env catName | return false
  let some pos := stx.getPos? (canonicalOnly := true) | return false
  let replay : Parser.Parser := { fn := fun c s => Id.run do
    let mut found := false
    for (parser, _) in cat.tables.leadingParsers ++ cat.tables.leadingTable.getD token [] do
      let attempt := parser.fn c { s with lhsPrec := Parser.maxPrec }
      unless attempt.recoveredErrors.isEmpty do return s.mkError "recovered attribute parser"
      if attempt.hasError then continue
      let #[parsed] := attempt.stxStack.extract 0 2 |
        return s.mkError "invalid attribute parser stack"
      unless !found && parsed == stx && parsed.getRange? == stx.getRange? do
        return s.mkError "competing attribute parser"
      found := true
    return if found then s else s.mkError "missing attribute parser" }
  let result := (Parser.withPosition replay).fn.run input pmctx (Parser.getTokenTable pmctx.env)
    { cache := Parser.initCacheForInput input.inputString, pos }
  return !result.hasError

private def uniqueDispatch (input : Parser.InputContext) (pmctx : Parser.ParserModuleContext)
    (stx attr : Syntax) : Bool := Id.run do
  let env := pmctx.env
  let kind := ``Parser.Command.«attribute»
  let some cmd := Parser.getParserCategory? env `command | return false
  let some attrs := Parser.getParserCategory? env `attr | return false
  unless cmd.tables.trailingParsers.isEmpty && cmd.kinds.contains ``Parser.Command.«in» &&
      attrs.tables.trailingParsers.isEmpty && attrs.tables.trailingTable.isEmpty &&
      uniqueParse input pmctx `command `attribute stx &&
      uniqueParse input pmctx `attr `simp attr do return false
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
  a.varDecls == b.varDecls && a.attrs == b.attrs && a.isPublic == b.isPublic &&
  a.isMeta == b.isMeta && a.isNoncomputable == b.isNoncomputable

private partial def nativeCommand (input : Parser.InputContext) (env : Environment)
    (scope : Command.Scope) (stx : Syntax) : InfoTree → Bool
  | .context (.commandCtx ctx) (.node (.ofCommandInfo info) _) =>
    ctx.env.mainModule == env.mainModule && ctx.fileMap.source == input.inputString &&
    ctx.currNamespace == scope.currNamespace && ctx.openDecls == scope.openDecls &&
    ctx.options == scope.opts && info.elaborator == ``Command.elabAttr &&
    info.stx == stx && info.stx.getRange? == stx.getRange?
  | .context _ child => nativeCommand input env scope stx child
  | _ => false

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
  unless attrInst.getNumArgs == 2 && attrInst[0].getNumArgs == 1 && attrInst[0][0].isNone do return false
  let attr := attrInst[1]
  let `(attr| simp) := attr | return false
  let some scope := before.scopes.head? | return false
  let pmctx : Parser.ParserModuleContext := ⟨before.env, scope.opts, scope.currNamespace, scope.openDecls⟩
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
        (Producer.observe stx before.env replay.env).toOption.any (·.outputs.isEmpty) do return false
    entries := entries.push thm
  let expected := (entries.toList.reverse.map fun thm => .global (.thm thm)) ++ old.newEntries
  return expected.length == actual.newEntries.length &&
    (expected.zip actual.newEntries).all (fun (a, b) => sameRegistration a b) &&
    old.stateStack.length == actual.stateStack.length &&
    (old.stateStack.zip actual.stateStack).all fun (a, b) =>
      a.delimitsLocal == b.delimitsLocal && a.activeScopes.toList == b.activeScopes.toList &&
        sameTable (entries.foldl SimpTheorems.addSimpTheorem a.state) b.state

end Mathlib.Elab.PriorityIndependent.Attributes
