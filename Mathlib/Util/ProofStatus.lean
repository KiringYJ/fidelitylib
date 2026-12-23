/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Mathlib.Util.OpenTheorem
public meta import Mathlib.Util.UnresolvedDependencies
public meta import Lean.DeclarationRange

/-!
# Admission and status of theorem proofs

Use `Lean.auditProofs` on the declarations of a built library, including private declarations.
Use `Lean.proofStatus` for a single theorem. Both require full imports. The evidence kind and
citation recorded by `Lean.openTheorems` have no effect on the dependency calculation.

In a file with full imports (omit the `module` header), use `#status T` in the infoview
or `#status T +paths` to see how the stored proof reaches each open theorem. The names
link to their declarations. These dependencies need not be logically minimal.
Use `scripts/proof_status.py` to generate or search the same information by module.
-/

public meta section

namespace Lean

/-- Audit the stored types and bodies reachable from `decls` in a fully elaborated environment.
Only the standard logical axioms and registered whole-proof gaps are permitted. In particular,
evaluation axioms and unregistered copies of a gap fail admission. -/
def auditProofs (decls : Array Name) : CoreM Unit := do
  let env ← getEnv
  if env.header.modules.any (!·.importAll) then
    throwError "proof admission requires full imports"
  let roots := openTheorems env
  let kernel := env.checked.get
  let mut seen : NameHashSet := {}
  let mut todo := decls
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := kernel.find? n | throwError "missing declaration '{n}'"
    if roots.contains n then
      let .thmInfo info := ci | throwError "registered root '{n}' is not a theorem"
      if info.type.hasSorry || !isWholeProofSorry info.value then
        throwError "invalid whole-proof gap in '{n}'"
    if ci.isAxiom && ![``propext, ``Classical.choice, ``Quot.sound].contains n then
      throwError "unapproved axiom '{n}'"
    for dep in ci.getUsedConstantsAsSet do
      if dep == ``sorryAx then
        unless roots.contains n do throwError "unregistered proof gap in '{n}'"
      else if !seen.contains dep then
        todo := todo.push dep

/-- Formal status of a theorem under the admitted trust base. -/
inductive ProofStatus where
  /-- A registered theorem awaiting a Lean proof, of either evidence kind. -/
  | conjecture
  /-- The stored proof still depends on an open theorem. -/
  | conditional
  /-- The stored theorem has no unresolved dependencies. -/
  | unconditional
  deriving BEq, Repr

-- Call only after auditing the queried declarations in this environment.
private def admittedReport (decl : Name) : CoreM (ProofStatus × List (Name × OpenTheorem)) := do
  let env ← getEnv
  unless (env.checked.get.find? decl).any (·.isTheorem) do
    throwError "expected a theorem, got '{decl}'"
  let roots := openTheorems env
  if roots.isEmpty then return (.unconditional, [])
  let deps ← decl.unresolvedDependencies (.ofList roots.keys)
  let status := if roots.contains decl then ProofStatus.conjecture
    else if deps.isEmpty then .unconditional else .conditional
  return (status, (roots.filter fun n _ => deps.contains n).toList)

/-- Check a theorem and its dependencies before returning its current formal status. -/
def proofStatus (decl : Name) : CoreM ProofStatus := do
  auditProofs #[decl]
  return (← admittedReport decl).1

private def statusLabel : ProofStatus → String
  | .conjecture => "Conjecture"
  | .conditional => "Conditional"
  | .unconditional => "Unconditional"

private def evidenceLabel : OpenTheoremKind → String
  | .genuineConjecture => "Genuine conjecture"
  | .awaitingFormalization => "Awaiting formalization"

-- Only retain a frontier of reversed paths when an explanation is requested.
private def proofDependencyPath (decl root : Name) : CoreM (List Name) := do
  let kernel := (← getEnv).checked.get
  let mut seen : NameHashSet := {}
  seen := seen.insert decl
  let mut frontier := #[(decl, ([] : List Name))]
  while !frontier.isEmpty do
    let mut next := #[]
    for (name, prefixRev) in frontier do
      let some ci := kernel.find? name | throwError "missing declaration '{name}'"
      let pathRev := name :: prefixRev
      if name == root then return pathRev.reverse
      for dep in ci.getUsedConstantsAsSet do
        unless seen.contains dep do
          seen := seen.insert dep
          next := next.push (dep, pathRev)
    frontier := next
  throwError "no dependency path from '{decl}' to '{root}'"

open Elab Command in
/-- Show a theorem's status and unresolved dependencies. Add `+paths` for witnesses. -/
elab "#status " id:ident paths:(" +paths")? : command => do
  let decl ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  liftCoreM do
    auditProofs #[decl]
    let (status, roots) ← admittedReport decl
    let mut msg := m!"{.ofConstName decl} — {statusLabel status}"
    for (root, entry) in roots do
      let path ← if paths.isSome then proofDependencyPath decl root else pure [root]
      let names := MessageData.joinSep (path.map MessageData.ofConstName) " → "
      msg := msg ++ m!"\n  {names} — {evidenceLabel entry.kind} — {entry.source}"
    logInfo msg

/-- Return documentation data for the public theorems of the specified imported modules.
Audit the entire selection before returning any result. -/
def proofStatusDocs (modules : Array Name) : CoreM Json := do
  let env ← getEnv
  let mut selected := #[]
  for mod in modules do
    let some idx := env.getModuleIdx? mod | throwError "module '{mod}' is not imported"
    for ci in env.header.moduleData[idx]!.constants do
      if ci.isTheorem && !isPrivateName ci.name && !ci.name.isInternal then
        selected := selected.push (ci.name, mod)
  auditProofs (selected.map Prod.fst)
  let rows ← selected.mapM fun (decl, mod) => do
    let (status, roots) ← admittedReport decl
    let range ← findDeclarationRanges? decl
    let evidence := roots.map fun (name, entry) => Json.mkObj [
      ("name", toJson name.toString), ("kind", toJson (evidenceLabel entry.kind)),
      ("source", toJson entry.source)]
    return Json.mkObj [("name", toJson decl.toString), ("module", toJson mod.toString),
      ("line", toJson (range.map (·.selectionRange.pos.line) |>.getD 0)),
      ("status", toJson (statusLabel status)), ("roots", toJson evidence)]
  return .arr rows

end Lean
