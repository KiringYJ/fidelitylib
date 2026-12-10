/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Mathlib.Lean.Elab.PriorityIndependent.Producers
meta import Lean.Elab.Open
meta import Lean.PrettyPrinter.Delaborator.Basic

/-!
# Verifying standalone namespace commands

Lean activates scoped extensions on `open`, `open scoped`, and entry into a namespace.
For each namespace and extension, inspect the registry and local state used by `activateScoped`. An
already-active namespace or an empty batch invokes no callback. Nonempty batches are supported
for the pinned parser, macro, delaborator and app-unexpander tables. Their activation inserts
prepared entries. The registered parser and elaboration functions run later at their use sites.

A stock `export` with unambiguous source namespace and exact declaration names only updates
the alias table. The audit compares those updates with the aliases actually registered.
-/

public meta section

namespace Mathlib.Elab.PriorityIndependent.Opens

open Lean Elab

private abbrev RegisteredExtension :=
  ScopedEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState

-- The registry erases each extension's payload types. Compare the identities of live objects
-- without inspecting an erased payload, invoking a callback, or trusting its declared name.
-- ParserExtension.addEntryImpl indexes data including prepared parsers; the three
-- KeyedDeclsAttribute extensions store entries using ExtensionState.insert.
private unsafe def isTableRegistrationImpl (ext : RegisteredExtension) : BaseIO Bool :=
  let actual := ptrAddrUnsafe ext
  pure <| actual == ptrAddrUnsafe Parser.parserExtension ||
    actual == ptrAddrUnsafe macroAttribute.ext ||
    actual == ptrAddrUnsafe PrettyPrinter.Delaborator.delabAttribute.ext ||
    actual == ptrAddrUnsafe PrettyPrinter.Delaborator.appUnexpanderAttribute.ext

@[implemented_by isTableRegistrationImpl]
private opaque isTableRegistration (ext : RegisteredExtension) : BaseIO Bool

private def checkedActivations (before after : Environment) (names : Array Name) (push : Bool) :
    BaseIO Bool := do
  for ext in ← scopedEnvExtensionsRef.get do
    let old := ext.ext.getState (asyncMode := .local) before
    let new := ext.ext.getState (asyncMode := .local) after
    let summary := fun (s : ScopedEnvExtension.State EnvExtensionState) =>
      (Std.TreeSet.toList s.activeScopes, s.delimitsLocal)
    let mut expected := old.stateStack.map summary
    if let head :: _ := old.stateStack then
      let mut active := head.activeScopes
      for ns in names do
        unless active.contains ns do
          if (old.scopedEntries.map.find? ns).any (!·.isEmpty) then
            unless ← isTableRegistration ext do return false
          active := active.insert ns
        if push then expected := (Std.TreeSet.toList active, true) :: expected
        else
          expected := expected.modifyHead fun (_, delimits) => (Std.TreeSet.toList active, delimits)
    unless expected == new.stateStack.map summary do return false
  return true

private def sourceName? (input : Parser.InputContext) (stx : Syntax) : Option Name := do
  let .ident (.original ..) raw name [] := stx | none
  let span ← stx.getRange? (canonicalOnly := true)
  guard <| !name.isAnonymous && !name.hasMacroScopes &&
    String.Pos.Raw.extract input.inputString span.start span.stop == raw.toString
  return name

private def sourceToken (input : Parser.InputContext) (stx : Syntax) (token : String) : Bool :=
  stx.isToken token && (stx.getHeadInfo matches .original ..) &&
    stx.getRange?.any fun span =>
      String.Pos.Raw.extract input.inputString span.start span.stop == token

-- Reject hidden namespace interpretations as well as multiple visible ones.
private def unshadowed (env : Environment) (written chosen : Name) : Name → Bool
  | .str parent part =>
    let candidate := Name.str parent part ++ written
    (!env.isNamespace candidate || candidate == chosen) && unshadowed env written chosen parent
  | .anonymous =>
    let candidate := written.replacePrefix rootNamespace .anonymous
    !env.isNamespace candidate || candidate == chosen
  | _ => false

private def uniqueDispatch (env : Environment) (kind keyword handler : Name) : Bool := Id.run do
  let some cat := Parser.getParserCategory? env `command | return false
  unless cat.tables.leadingParsers.isEmpty && cat.tables.trailingParsers.isEmpty &&
      cat.kinds.contains kind && cat.kinds.contains ``Parser.Command.«in» do
    return false
  for (key, entries) in cat.tables.trailingTable do
    unless key == `in && entries.length == 1 do return false
  let count := (cat.tables.leadingTable.getD keyword []).length
  if count != 1 then
    -- The additional Batteries parsers require the reserved second token `private`.
    let other ← if keyword == `open then pure `Lean.Elab.Command.openPrivate
      else if keyword == `export then pure `Lean.Elab.Command.exportPrivate
      else return false
    unless count == 2 && cat.kinds.contains other &&
        (env.getModuleIdxFor? other).any
          (env.header.moduleNames[·]! == `Batteries.Tactic.OpenPrivate) do
      return false
  unless (macroAttribute.getEntries env kind).isEmpty do return false
  let [entry] := Command.commandElabAttribute.getEntries env kind | return false
  return entry.isBuiltin && entry.declName == handler

private partial def nativeCommand (input : Parser.InputContext) (moduleName handler : Name)
    (scope : Command.Scope) (stx : Syntax) : InfoTree → Bool
  | .context (.commandCtx ctx) (.node (.ofCommandInfo info) _) =>
    ctx.env.mainModule == moduleName && ctx.fileMap.source == input.inputString &&
      ctx.currNamespace == scope.currNamespace && ctx.openDecls == scope.openDecls &&
      info.elaborator == handler && info.stx == stx &&
      info.stx.getRange? == stx.getRange?
  | .context _ child => nativeCommand input moduleName handler scope stx child
  | _ => false

private def inheritedScope (earlier later : Command.Scope) : Bool :=
  earlier.opts == later.opts && earlier.levelNames == later.levelNames &&
    earlier.varUIds == later.varUIds && earlier.varDecls == later.varDecls &&
    earlier.includedVars == later.includedVars && earlier.omittedVars == later.omittedVars &&
    earlier.attrs == later.attrs && earlier.isPublic == later.isPublic &&
    earlier.isMeta == later.isMeta && earlier.isNoncomputable == later.isNoncomputable

/-- Verify a standalone `open`, `open scoped` or `namespace` in its original scope. The caller also
checks that the declaration delta is empty. A command wrapped in `open … in` needs a separate
check of its child and receives no verdict here. -/
def isPureNamespaceDirective (input : Parser.InputContext) (before after : Command.State)
    (stx : Syntax) : BaseIO Bool := do
  let push := stx.isOfKind ``Parser.Command.«namespace»
  unless push || stx.isOfKind ``Parser.Command.«open» do return false
  let keyword := if push then "namespace" else "open"
  let handler := if push then `Lean.Elab.Command.elabNamespace else `Lean.Elab.Command.elabOpen
  unless stx.getNumArgs == 2 && sourceToken input stx[0] keyword &&
      (stx.getHeadInfo matches .original ..) && before.env.mainModule == after.env.mainModule &&
      after.infoState.enabled && (PriorityIndependent.Producer.commandErrors after).isEmpty &&
      uniqueDispatch before.env stx.getKind (.mkSimple keyword) handler do return false
  let some prior := before.scopes.head? | return false
  let some current := after.scopes.head? | return false
  unless after.infoState.trees.any
      (nativeCommand input before.env.mainModule handler current stx) do
    return false
  if push then
    let some written := sourceName? input stx[1] | return false
    if rootNamespace.isPrefixOf written then return false
    let parts := written.components
    unless after.scopes.length == before.scopes.length + parts.length do return false
    let mut ns := prior.currNamespace
    let mut activations := #[]
    for part in parts, sc in (after.scopes.take parts.length).reverse do
      unless part.isStr do return false
      ns := ns ++ part
      unless sc.header == part.getString! && sc.currNamespace == ns && after.env.isNamespace ns &&
          sc.openDecls == prior.openDecls && inheritedScope prior sc do return false
      activations := activations.push ns
    return ← checkedActivations before.env after.env activations true
  let decl := stx[1]
  let scopedOnly := decl.isOfKind ``Parser.Command.openScoped
  unless (scopedOnly && decl.getNumArgs == 2 && sourceToken input decl[0] "scoped") ||
      (decl.isOfKind ``Parser.Command.openSimple && decl.getNumArgs == 1) do return false
  let ids := if scopedOnly then decl[1] else decl[0]
  unless ids.isOfKind nullKind && !ids.getArgs.isEmpty &&
      before.scopes.length == after.scopes.length && prior.currNamespace == current.currNamespace &&
      prior.header == current.header && inheritedScope prior current do
    return false
  let mut opens := prior.openDecls
  let mut activations := #[]
  for id in ids.getArgs do
    let some written := sourceName? input id | return false
    if written == `private then return false
    let resolved := ResolveName.resolveNamespace before.env prior.currNamespace opens written
    let [ns] := resolved.eraseDups |
      return false
    unless unshadowed before.env written ns prior.currNamespace do return false
    for _ in resolved do
      unless scopedOnly do opens := .simple ns [] :: opens
      activations := activations.push ns
  unless opens == current.openDecls do return false
  checkedActivations before.env after.env activations false

/-- Verify an original standalone `export` of exactly resolved constants. The native command
adds alias entries and creates no declarations. The caller checks the declaration delta. -/
def isPureExport (input : Parser.InputContext) (before after : Command.State)
    (stx : Syntax) : Bool := Id.run do
  let `(command| export $ns ($ids*)) := stx | return false
  let env := before.env
  let next := after.env
  let handler := `Lean.Elab.Command.elabExport
  unless sourceToken input stx[0] "export" && env.mainModule == next.mainModule &&
      !ids.isEmpty && after.infoState.enabled && (Producer.commandErrors after).isEmpty &&
      uniqueDispatch env stx.getKind `export handler do return false
  let some prior := before.scopes.head? | return false
  unless before.scopes.length == after.scopes.length &&
      (before.scopes.zip after.scopes).all (fun (a, b) =>
        a.header == b.header && a.currNamespace == b.currNamespace &&
          a.openDecls == b.openDecls && inheritedScope a b) do return false
  unless (after.infoState.trees.toArray.filter
      (nativeCommand input env.mainModule handler prior stx)).size == 1 do return false
  let some written := sourceName? input ns.raw | return false
  if written == `private then return false
  let [namespaceName] := ResolveName.resolveNamespace env prior.currNamespace prior.openDecls
    written | return false
  unless namespaceName != prior.currNamespace &&
      unshadowed env written namespaceName prior.currNamespace do return false
  let mut entries : List AliasEntry := []
  for id in ids do
    let some localName := sourceName? input id.raw | return false
    unless localName.isAtomic do return false
    let source := namespaceName ++ localName
    let aliasName := prior.currNamespace ++ localName
    -- The stock handler directly selects a visible exact constant before any fallback lookup.
    unless env.contains source && !isPrivateName source &&
        (getAliases env aliasName false).all (· == source) do return false
    unless getAliases next aliasName false == [source] do return false
    entries := (aliasName, source) :: entries
  return aliasExtension.getEntries next == entries ++ aliasExtension.getEntries env

end Mathlib.Elab.PriorityIndependent.Opens
