/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Lean.Elab.ParseImportsFast
import Lean.Util.Path
import Lean.Data.NameMap.Basic

/-!
# Check the Archive import boundary

Run with `lake env lean --run scripts/check_archive_imports.lean` from the repository root.
Follow every header edge, including private imports invisible in the exported environment.
-/

open Lean

private def showPath (path : List Name) : String :=
  String.intercalate " -> " (path.reverse.map (·.toString))

/-- Visit the generated root first, then any remaining sources in stable order. -/
def main : IO Unit := do
  let sp ← getSrcSearchPath
  let files := (← System.FilePath.walkDir "Mathlib").filter (·.extension == some "lean")
  let roots ← (files.qsort (·.toString < ·.toString)).mapM fun file =>
    moduleNameOfFileName file none
  -- Store reversed paths so siblings share their entire prefix.
  let mut pending := [`Mathlib] :: roots.toList.map (fun n => [n])
  let mut seen : NameSet := {}
  while let path :: rest := pending do
    pending := rest
    let n := path.head!
    if seen.contains n then continue
    if (`Archive).isPrefixOf n then
      throw <| IO.userError s!"forbidden Archive dependency: {showPath path}"
    seen := seen.insert n
    try
      let file ← findLean sp n
      let header ← parseImports' (← IO.FS.readFile file) file.toString
      for imp in header.imports.reverse do
        pending := (imp.module :: path) :: pending
    catch e =>
      throw <| IO.userError s!"cannot check {showPath path}: {e}"
  IO.println s!"Archive boundary passed for {roots.size + 1} roots ({seen.size} modules)"
