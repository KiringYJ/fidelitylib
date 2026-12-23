/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Mathlib.Util.OpenTheorem
public meta import Mathlib.Util.UnresolvedDependencies

/-!
# Admission and status of theorem proofs

Use `Lean.auditProofs` on the declarations of a built library, including private declarations.
Use `Lean.proofStatus` for a single theorem. Both require full imports. The evidence kind and
citation recorded by `Lean.openTheorems` have no effect on the dependency calculation.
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

/-- Check a theorem and its dependencies before returning its current formal status. -/
def proofStatus (decl : Name) : CoreM ProofStatus := do
  auditProofs #[decl]
  let env ← getEnv
  unless (env.checked.get.find? decl).any (·.isTheorem) do
    throwError "expected a theorem, got '{decl}'"
  let roots := openTheorems env
  if roots.contains decl then return .conjecture
  let deps ← decl.unresolvedDependencies (.ofList roots.keys)
  return if deps.isEmpty then .unconditional else .conditional

end Lean
