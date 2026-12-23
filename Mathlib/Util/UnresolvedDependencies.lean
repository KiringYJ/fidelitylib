/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.Init
public meta import ImportGraph.Imports.RequiredModules

/-!
# Dependencies on unresolved theorems

Query a fully elaborated environment with the current set of open theorem names.
The caller supplies this set and is responsible for validating the proofs.
-/

public meta section

namespace Lean

/-- The open theorems referenced transitively by the type or value of `decl`, including
`decl` itself if open. This describes the stored proof, not minimal logical hypotheses.

Use a full import (e.g. `Lean.importModules` at the private level) for auditing. A missing
declaration or an imported axiom whose body may have been hidden makes the query fail. -/
def Name.unresolvedDependencies (decl : Name) (openRoots : NameSet) : CoreM NameSet :=
  withoutExporting do
    let used ← decl.transitivelyUsedConstants
    let env ← getEnv
    for name in used do
      -- Ordinary module imports can expose a theorem or opaque definition as an axiom.
      if let some idx := env.getModuleIdxFor? name then
        if !env.header.modules[idx]?.any (·.importAll) && (← getConstInfo name).isAxiom then
          throwError "incomplete dependencies for '{name}': use a full import"
    return openRoots ∩ used

end Lean
