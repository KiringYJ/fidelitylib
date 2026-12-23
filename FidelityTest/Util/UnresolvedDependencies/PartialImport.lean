/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

meta import Mathlib.Util.ProofStatus
import FidelityTest.Util.UnresolvedDependencies.Fixture

/-! # An exported signature alone cannot establish independence. -/

open Lean Elab Command DependencyFixture

/-- error: incomplete dependencies for 'DependencyFixture.viaHelper': use a full import -/
#guard_msgs in
run_cmd do
  discard <| liftCoreM <| (``viaHelper).unresolvedDependencies {``a}

/-- error: proof admission requires full imports -/
#guard_msgs in
#status a
