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

/-! # Check all production declarations with private imports and completed proofs. -/

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut decls := #[]
  for mod in env.header.modules, data in env.header.moduleData do
    if #[`Mathlib, `Archive, `Counterexamples, `Wanted].any (·.isPrefixOf mod.module) then
      for ci in data.constants do
        -- Unsafe runtime implementations (e.g. Quot.unquot) cannot supply kernel proofs.
        -- Still reject gaps there and follow every edge from a safe declaration.
        if !ci.isUnsafe || ci.type.hasSorry ||
            (ci.value? (allowOpaque := true)).any Expr.hasSorry then
          decls := decls.push ci.name
  liftCoreM <| auditProofs decls
