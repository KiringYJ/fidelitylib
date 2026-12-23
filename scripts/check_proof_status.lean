/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib
import Archive
import Counterexamples
import Wanted
import Mathlib.Util.ProofStatus
import ProofPolicyFingerprint
import ProofPolicyAutomation
import ProofPolicyAesop

/-! # Audit the production environment and write its sparse proof dependencies. -/

open Lean Elab Command ProofPolicy

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let roots := openTheorems env
  let mut decls := #[]
  let affected := affectedDeclarations env roots
  for mod in env.header.modules, data in env.header.moduleData do
    let owned := #[`Mathlib, `Archive, `Counterexamples, `Wanted].any (·.isPrefixOf mod.module)
    if owned then
      for ci in data.constants do
        if !ci.isUnsafe || ci.type.hasSorry ||
            (ci.value? (allowOpaque := true)).any Expr.hasSorry then
          decls := decls.push ci.name
  liftCoreM <| auditProofs decls
  let hits ← liftTermElabM do
    return (← unsafeAutomation affected) ++ (← unsafeAesop affected)
  for (name, rule) in hits do
    logError m!"unproved dependency in global {rule} rule '{name}'"
  unless hits.isEmpty do return
  let some dir ← IO.getEnv "PROOF_POLICY_DIR" | throwError "missing proof policy output directory"
  let path := System.FilePath.mk dir
  let mut names := #[]
  for name in roots do
    let .ok material := statementFingerprint env name
      | throwError "cannot fingerprint '{name}'"
    IO.FS.writeFile (path / s!"root-{names.size}") material
    names := names.push name.toString
  let mut deps := #[]
  for name in affected do
    if roots.contains name then continue
    let used ← liftCoreM <| name.unresolvedDependencies roots
    if used.isEmpty then throwError "inconsistent dependency evidence for '{name}'"
    deps := deps.push (name.toString, used.toList.map Name.toString)
  IO.FS.writeFile (path / "report.json") (Json.mkObj [
    ("roots", toJson names), ("dependencies", toJson deps)]).compress
