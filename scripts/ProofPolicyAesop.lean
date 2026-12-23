/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Aesop.Frontend.Extension

/-! # Isolation of unproved results from the default Aesop rule sets -/

open Lean

namespace ProofPolicy

/-- Inspect the same enabled sets as a plain `aesop` call. Aesop keeps its normalization
simp lemmas and simprocs separately from the active names of its other rules. -/
def unsafeAesop (dependent : NameSet) : MetaM (Array (Name × String)) := do
  let env ← getEnv
  let mut hits := #[]
  for setName in (← Aesop.getDefaultRuleSetNames).toArray.qsort Name.lt do
    let (rules, _, _) ← Aesop.Frontend.getGlobalRuleSet setName
    for (name, _) in rules.ruleNames do
      -- Anonymous tactics are stored as unevaluated syntax with a fresh identifier.
      -- They have no declaration whose proof dependencies can be audited.
      unless env.contains name do
        throwError "cannot audit anonymous Aesop rule in default set '{setName}'"
    for name in dependent do
      if rules.ruleNames.contains name ||
          Aesop.SimpTheorems.containsDecl rules.simpTheorems name ||
          rules.simpTheorems.isLemma (.decl name (inv := true)) ||
          rules.simprocs.simprocNames.contains name then
        hits := hits.push (name, s!"aesop ({setName})")
  return hits

end ProofPolicy
