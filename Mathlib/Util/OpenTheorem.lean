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
# Open theorems

`genuine_conjecture foo : P from "source"` and `awaiting_formalization foo : P from "source"`
declare ordinary theorems. Use `foo` directly in downstream proofs. Once a proof is available,
replace the command with `theorem foo : P := ...` and keep its callers unchanged.

Before registration, check the exact statement against the cited source and reject any
refuted claim. This is a mathematical review obligation. The command checks the presence of
a citation and the shape of the proof. See `Mathlib.Util.ProofStatus` for proof admission.
-/

public meta section

namespace Lean

/-- Mathematical evidence for an open theorem. -/
inductive OpenTheoremKind where
  /-- The statement is conjectural. -/
  | genuineConjecture
  /-- A mathematical proof exists but has yet to be formalized. -/
  | awaitingFormalization
  deriving BEq, Repr

/-- Source evidence on a theorem whose Lean proof is pending. -/
structure OpenTheorem where
  /-- How the source presents the result. -/
  kind : OpenTheoremKind
  /-- Citation for the exact statement. -/
  source : String

private initialize openTheoremExt :
    SimplePersistentEnvExtension (Name × OpenTheorem) (NameMap OpenTheorem) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s (n, entry) => s.insert n entry
    addImportedFn := mkStateFromImportedEntries (fun s (n, entry) => s.insert n entry) {}
  }

/-- The open theorem declarations in this environment, including imported registrations. -/
def openTheorems (env : Environment) : NameMap OpenTheorem :=
  openTheoremExt.getState env

/-- Recognize a single deliberate proof gap under ordinary binders. Reject applications of
a function-valued gap, synthetic holes, and further holes in binder types or arguments. -/
def isWholeProofSorry : Expr → Bool
  | .lam _ type body _ => !type.hasSorry && isWholeProofSorry body
  | .mdata _ body => isWholeProofSorry body
  | e => e.isNonSyntheticSorry && !e.getAppArgs.any Expr.hasSorry &&
      (e.getAppNumArgs == 2 || (e.getAppNumArgs == 3 && (Meta.isLabeledSorry? e).isSome))

open Elab Command

/-- Evidence kind introducing an open theorem declaration. -/
syntax openTheoremKind := "genuine_conjecture " <|> "awaiting_formalization "

/-- Declare an open theorem with its evidence kind and a source for the statement. -/
elab (name := openTheoremCmd) mods:declModifiers k:openTheoremKind
    id:declId sig:declSig " from " citation:str : command => do
  let source := citation.getString.trimAscii.toString
  if source.isEmpty then throwErrorAt citation "expected a source for the open theorem"
  let kind := if k matches `(openTheoremKind| genuine_conjecture) then
    OpenTheoremKind.genuineConjecture else .awaitingFormalization
  -- Only the generated theorem receives the warning exemption. Check its final kernel entry.
  elabCommand <| ← `(set_option warn.sorry false in
    $mods:declModifiers theorem $id:declId $sig:declSig := by sorry)
  if (← get).messages.hasErrors then return
  let name ← resolveGlobalConstNoOverload id.raw[0]
  let some (.thmInfo info) := (← getEnv).checked.get.find? name
    | throwError "expected an ordinary theorem"
  if info.type.hasSorry || !isWholeProofSorry info.value then
    throwError "an open theorem requires a complete type and a single whole-proof gap"
  modifyEnv fun env => openTheoremExt.addEntry env (name, { kind, source })

end Lean
