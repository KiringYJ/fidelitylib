/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Tactic.Linter.OperatorFidelity
import Lean.Elab.Frontend

/-!
# Operator audit for one compiled module

The checker needs its own reference declarations for the elaborator comparisons.
Each process loads one target with this fixed support. Initializers can retain references
to compacted regions, so no environment is recycled across independent tests.
-/

open Lean Lean.Elab Mathlib.Linter.OperatorFidelity

/-- Check the target's kernel declarations, including private and generated declarations,
alongside Mathlib support. Emit the receipt only after a complete traversal. -/
unsafe def main (args : List String) : IO Unit := do
  let [name] := args | throw <| IO.userError "expected one module name"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let opts := maxHeartbeats.set {} 0
  let target := name.toName
  let imports : Array Import :=
    #[{ module := target }, { module := `Mathlib.Tactic.Linter.OperatorFidelity }]
  let env ← importModules imports opts (leakEnv := true) (loadExts := true) (level := .private)
  let ctx := Parser.mkInputContext "" name
  let ((owners, total), st) ←
    ((Frontend.runCommandElabM (auditImportedModule target)) {inputCtx := ctx}).run
      { commandState := Command.mkState env {} opts, parserState := {}, cmdPos := 0 }
  for msg in st.commandState.messages.toList do
    IO.println (← msg.toString)
  if st.commandState.messages.hasErrors then throw <| IO.userError s!"audit failed for {name}"
  IO.println s!"Verified {name}: {owners} declarations, {total} including Mathlib support"
