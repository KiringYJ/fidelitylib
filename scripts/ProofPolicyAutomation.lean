/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Lean
import Mathlib.Tactic.FunProp.Attr
import Mathlib.Tactic.GCongr.Core
import Mathlib.Tactic.Monotonicity.Attr
import Mathlib.Tactic.Positivity.Core

/-! # Detect unresolved dependencies registered in Lean's default automation -/

open Lean Meta

namespace ProofPolicy

/-- Find the open roots and all imported declarations that use them. Restrict the
expensive per-declaration queries to this closure. -/
def affectedDeclarations (env : Environment) (roots : NameSet) : NameSet := Id.run do
  let mut affected := roots
  -- Imported modules are in topological order. Within a module, follow references
  -- to a fixed point, including private helpers, generated proofs and definitions.
  let mut activeModules : NameSet := {}
  for mod in env.header.modules, data in env.header.moduleData do
    if data.constNames.any roots.contains || data.imports.any (activeModules.contains ·.module) then
      activeModules := activeModules.insert mod.module
      let mut changed := true
      while changed do
        changed := false
        for ci in data.constants do
          if affected.contains ci.name then continue
          if ci.getUsedConstantsAsSet.any affected.contains then
            affected := affected.insert ci.name
            changed := true
  return affected

private def simpUses (s : SimpTheorems) (n : Name) : Bool :=
  -- Simp preserves the original declaration when it generates auxiliary proofs for
  -- conjunctions or reversed rewrites. Equation theorems have their own names.
  s.isLemma (.decl n) || s.isLemma (.decl n (inv := true)) || s.isDeclToUnfold n ||
    (s.toUnfoldThms.find? n).any (fun eqns => eqns.any fun eqn => s.isLemma (.decl eqn))

private def grindUses (s : Grind.ExtensionState) (n : Name) : Bool :=
  s.ematch.contains (.decl n) || s.inj.contains (.decl n) || s.extThms.contains n ||
    s.casesTypes.casesMap.contains n || s.funCC.contains n

-- Read the registered names before the tactic-specific search trees index them. This also
-- handles lazy trees and procedures that do not retain their declaration name at runtime.
private def registered {α β σ : Type} (env : Environment) (ext : ScopedEnvExtension α β σ)
    (name : α → Name) : NameSet := Id.run do
  let s := ext.ext.toEnvExtension.getState env
  let active := (s.state.stateStack.head?.map (·.activeScopes)).getD {}
  let mut names := {}
  for entries in s.importedEntries.push s.state.newEntries.toArray do
    for entry in entries do
      match entry with
      | .global e => names := names.insert (name e)
      | .scoped ns e => if active.contains ns then names := names.insert (name e)
  return names

open Mathlib.Meta Mathlib.Tactic.GCongr in
private def mathlibAutomation (env : Environment) (dependent : NameSet) :
    Array (Name × String) := Id.run do
  let mut hits := #[]
  let funProp := registered env FunProp.lambdaTheoremsExt (·.thmName) ++
    registered env FunProp.functionTheoremsExt (·.thmOrigin.name) ++
    registered env FunProp.transitionTheoremsExt (·.thmName) ++
    registered env FunProp.morTheoremsExt (·.thmName)
  let gcongr := registered env gcongrExt (·.declName)
  let mono := Mathlib.Tactic.Monotonicity.Attr.ext.getState env
  let normNum := registered env NormNum.normNumExt Prod.snd
  let erased := (NormNum.normNumExt.getState env).erased
  let pos := Positivity.positivityExt.toEnvExtension.getState env
  for n in dependent do
    if funProp.contains n then hits := hits.push (n, "fun_prop")
    if gcongr.contains n then hits := hits.push (n, "gcongr")
    if mono.contains n then hits := hits.push (n, "mono")
    if normNum.contains n && !erased.contains n then hits := hits.push (n, "norm_num")
  for (n, _) in (forwardExt.getState env).2 do
    if dependent.contains n then hits := hits.push (n, "gcongr_forward")
  for entries in pos.importedEntries.push pos.state.1.toArray do
    for (_, n) in entries do
      if dependent.contains n then hits := hits.push (n, "positivity")
  return hits

/-- Find marked roots and their dependents in the active default rule sets. Run in a
fresh audit environment with full imports, outside any local attribute scopes. Explicit
arguments to tactics such as `simp [foo]` do not register rules in these extensions. -/
def unsafeAutomation (dependent : NameSet) : MetaM (Array (Name × String)) := do
  if dependent.isEmpty then return #[]
  let env ← getEnv
  let simpRules ← getSimpTheorems
  let simprocs ← Simp.getSimprocs
  let normRules ← Grind.normExt.getTheorems
  let grindRules := Grind.grindExt.getState env
  let liaRules := Grind.liaExt.getState env
  let mut hits := mathlibAutomation env dependent
  for n in dependent do
    if simpUses simpRules n || simprocs.simprocNames.contains n then
      hits := hits.push (n, "simp")
    if isInstanceCore env n then hits := hits.push (n, "instance")
    if grindUses grindRules n || simpUses normRules n then hits := hits.push (n, "grind")
    if grindUses liaRules n then hits := hits.push (n, "lia")
    if ← Ext.isExtTheorem n then hits := hits.push (n, "ext")
  for (_, entries) in (defaultInstanceExtension.getState env).defaultInstances do
    for (n, _) in entries do
      if dependent.contains n then hits := hits.push (n, "default_instance")
  for (_, entries) in (← getSimpCongrTheorems).lemmas do
    for thm in entries do
      if dependent.contains thm.theoremName then hits := hits.push (thm.theoremName, "congr")
  for thm in (← Grind.getHomoTheorems).thms.values do
    for n in thm.expr.getUsedConstants do
      if dependent.contains n then hits := hits.push (n, "grind hom")
  for (_, entries) in ← Grind.getHomoPredTheorems do
    for thm in entries do
      if dependent.contains thm.declName then hits := hits.push (thm.declName, "grind hom_pred")
  return hits

end ProofPolicy
