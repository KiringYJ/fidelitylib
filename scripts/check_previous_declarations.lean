/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib
import Archive
import Counterexamples
import Wanted

/-! # Reject a new conditional dependency on a previously independent declaration

Run only on the base checkout. The review step removes previously conditional and
unproved names from the candidate list, so any remaining match is a regression.
-/

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let some file ← IO.getEnv "PROOF_POLICY_NAMES" | throwError "missing name list"
  let raw ← IO.FS.readFile file
  let .ok names := Json.parse raw >>= (fromJson? (α := Array String))
    | throwError "invalid name list"
  let wanted := Std.HashSet.ofArray names
  let env ← getEnv
  if env.header.modules.any (!·.importAll) then throwError "incomplete base environment"
  for data in env.header.moduleData do
    for n in data.constNames do
      if wanted.contains n.toString then
        logError m!"previously unconditional declaration '{n}' now depends on an unproved theorem"
