/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.Init
public meta import Lean.Elab.Command
public meta import Lean.Meta.Sorry

/-!
# Unproved theorems

Write `@[unproved] theorem foo : P := by sorry` when this library lacks a proof.
Review the exact statement and known refutations before registration. Cite sources and
explain external proofs in the docstring. When integrating the proof, remove the attribute
and replace the whole proof without changing callers. See `Mathlib.Util.ProofStatus`.
-/

public meta section

namespace Lean

private initialize openTheoremExt : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := NameSet.insert
    addImportedFn := mkStateFromImportedEntries NameSet.insert {}
  }

/-- The names of theorems whose proofs are missing from this environment. -/
def openTheorems (env : Environment) : NameSet :=
  openTheoremExt.getState env

/-- Recognize a single deliberate proof gap under ordinary binders. Reject applications of
a function-valued gap, synthetic holes, and further holes in binder types or arguments. -/
def isWholeProofSorry : Expr → Bool
  | .lam _ type body _ => !type.hasSorry && isWholeProofSorry body
  | .mdata _ body => isWholeProofSorry body
  | e => e.isNonSyntheticSorry && !e.getAppArgs.any Expr.hasSorry &&
      (e.getAppNumArgs == 2 || (e.getAppNumArgs == 3 && (Meta.isLabeledSorry? e).isSome))

open Elab Command

/-- Mark a theorem whose entire proof is missing locally. -/
syntax (name := unprovedAttr) &"unproved" : attr

initialize registerBuiltinAttribute {
  name := `unprovedAttr
  descr := "theorem awaiting a proof in this library"
  add := fun n _ kind => do
    unless (← getOptions).getBool `Lean.elabUnproved false do
      throwError "apply unproved directly to the theorem declaration"
    unless kind == .global do throwError "unproved must be global"
    let env ← getEnv
    if env.isImportedConst n then throwError "cannot register an imported declaration"
    let some (.thmInfo info) := env.checked.get.find? n
      | throwError "unproved requires a theorem"
    if info.type.hasSorry || !isWholeProofSorry info.value then
      throwError "unproved requires a complete type and a single whole-proof gap"
    modifyEnv fun env => openTheoremExt.addEntry env n
}

/-- Recognize a declaration carrying `@[unproved]` before Lean emits the kernel-checking
warning. The attribute itself validates the stored proof after that check. -/
syntax (name := unprovedDecl) (priority := high)
  atomic(lookahead((docComment)? "@["
    (notFollowedBy(&"unproved") Lean.Parser.Term.attrInstance ",")* &"unproved"))
  Lean.Parser.Command.declaration : command

/-- Elaborate the marked declaration with its local diagnostic exception. -/
@[command_elab unprovedDecl]
def elabUnproved : CommandElab := fun stx => do
  let decl := stx.getArgs.back!
  unless decl matches `(command| $_:declModifiers theorem $_:declId $_:declSig := by sorry) do
    throwError "unproved requires a theorem with proof `by sorry`"
  let opts := (warn.sorry.set (← getOptions) false).setBool `Lean.elabUnproved true
  withScope (fun scope => { scope with opts }) <| elabCommand decl

end Lean
