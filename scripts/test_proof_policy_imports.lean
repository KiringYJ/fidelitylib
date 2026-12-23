/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import test_proof_policy_automation
import Mathlib.Util.ProofStatus

/-! # Check real imported dependencies and registrations together -/

open Lean Elab Command AutomationFixture ProofPolicy

run_cmd do
  let env ← getEnv
  let roots := openTheorems env
  let affected := affectedDeclarations env roots
  unless affected.contains ``everything &&
      (← liftCoreM <| (``everything).unresolvedDependencies roots).toList == [``nonsense] do
    throwError "lost the dependency of False.elim on its unproved premise"
  for n in [``root, ``viaOpaque, ``onlyInType, ``derived, ``ordinary, ``explicitUse, ``localUse,
      ``fromImported] do
    unless affected.contains n do throwError "missing imported dependency: {n}"
  if affected.contains ``independent then throwError "unrelated declaration included"
  let deps ← liftCoreM <| (``fromImported).unresolvedDependencies roots
  let expected : NameSet := {``AdmissionFixture.a, ``AdmissionFixture.b}
  unless deps.toList == expected.toList do throwError "incorrect root set"
  let hits ← liftTermElabM <| unsafeAutomation affected
  unless hits.contains (``root, "simp") && hits.contains (``derived, "simp") &&
      hits.contains (``ordinary, "instance") do throwError "missed an imported registration"
  if hits.any (fun h => h.1 == ``explicitUse || h.1 == ``localUse) then
    throwError "an explicit or local use leaked into global automation"
