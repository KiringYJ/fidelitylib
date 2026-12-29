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

private def references (env : Environment) (es : List Expr) : Json :=
  let names := es.foldl (init := ({} : NameSet)) fun acc e => acc ++ expressionConstants env e
  toJson (names.toList.map toString)

/-- Write every direct edge once. Keep imported proof bodies separate so the reader can
compare the audit policy with the full kernel dependency graph. A companion supplies new
modules and declarations whose canonical owner differs from the base environment. -/
private def exportGraph (env : Environment) (target : Name) (file : String)
    (base : Option String) : IO Unit := do
  let mut skip : Std.HashSet String := {}
  let mut alternatives : Array (String × Nat × String) := #[]
  let mut candidates : Std.HashMap String (Array (Nat × String)) := {}
  if let some path := base then
    for line in ← IO.FS.lines path do skip := skip.insert line
    let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile (path ++ ".owners"))
    alternatives ← IO.ofExcept (fromJson? json)
    for (mod, i, name) in alternatives do
      candidates := candidates.insert mod ((candidates[mod]?.getD #[]).push (i, name))
  unless env.header.moduleNames.contains target && !skip.contains target.toString do
    throw <| IO.userError s!"missing or excluded target {target}"
  let out ← IO.FS.Handle.mk file .write
  let mut count := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    let shared := skip.contains mod.toString
    let indices := if shared then candidates[mod.toString]?.getD #[] else #[]
    if shared && indices.isEmpty then continue
    for j in [:(if shared then indices.size else data.constNames.size)] do
      let i := if shared then indices[j]!.1 else j
      let some n := data.constNames[i]? | throw <| IO.userError s!"stale index for {mod}"
      if shared && indices[j]!.2 != n.toString then
        throw <| IO.userError s!"stale base graph at {mod}.{n}"
      -- Imported modules may independently synthesize the same auxiliary declaration.
      -- Use the environment's canonical owner, just as the semantic checker does.
      let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"missing owner for {n}"
      if env.header.moduleNames[idx]! != mod then
        if base.isNone then alternatives := alternatives.push (mod.toString, i, n.toString)
        continue
      let some info := env.find? n | throw <| IO.userError s!"missing declaration {n}"
      let kind := if forbiddenRoots.contains n then "root"
        else if let .thmInfo _ := info then "proof"
        else if isElaborationImplementation env n info.type then "host" else "data"
      let row := Json.arr #[toJson mod.toString, toJson n.toString, toJson kind,
        toJson (isLawfulBoundary env n), references env (declarationTypesAndRules info),
        references env (info.value? (allowOpaque := true)).toList]
      out.putStrLn row.compress
      count := count + 1
  if base.isNone then
    IO.FS.writeFile (file ++ ".modules.owners") (toJson alternatives).compress
    IO.FS.writeFile (file ++ ".modules") <|
      String.join (env.header.moduleNames.toList.map fun n => s!"{n}\n")
  out.putStrLn (Json.arr #[toJson "complete", toJson target.toString, toJson count]).compress
  out.flush

/-- Check the target's kernel declarations, including private and generated declarations,
alongside Mathlib support. Emit the receipt only after a complete traversal. -/
unsafe def main (args : List String) : IO Unit := do
  let (name, graph) ← match args with
    | [name] => pure (name, none)
    | ["--graph", name, file] => pure (name, some (file, none))
    | ["--graph", name, file, base] => pure (name, some (file, some base))
    | _ => throw <| IO.userError "expected MODULE or --graph MODULE OUTPUT [BASE_MODULES]"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let opts := maxHeartbeats.set {} 0
  let target := name.toName
  let imports : Array Import :=
    #[{ module := target }, { module := `Mathlib.Tactic.Linter.OperatorFidelity }]
  let env ← importModules imports opts (leakEnv := true) (loadExts := true) (level := .private)
  if let some (file, base) := graph then
    return ← exportGraph env target file base
  let ctx := Parser.mkInputContext "" name
  let ((owners, total), st) ←
    ((Frontend.runCommandElabM (auditImportedModule target)) {inputCtx := ctx}).run
      { commandState := Command.mkState env {} opts, parserState := {}, cmdPos := 0 }
  for msg in st.commandState.messages.toList do
    IO.println (← msg.toString)
  if st.commandState.messages.hasErrors then throw <| IO.userError s!"audit failed for {name}"
  IO.println s!"Verified {name}: {owners} declarations, {total} including Mathlib support"
