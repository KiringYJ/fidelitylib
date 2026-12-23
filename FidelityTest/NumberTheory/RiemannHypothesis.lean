/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Util.ProofStatus

/-! # The Riemann hypothesis and its consequences -/

open Lean Elab Command

namespace RiemannZetaTest

theorem onCriticalLine :
    ∀ (s : ℂ) (hs : s ≠ 1), riemannZeta s (hs := hs) = 0 →
      (¬∃ n : ℕ, s = -2 * (n + 1)) → s.re = 1 / 2 :=
  riemannHypothesis

theorem re_pos (s : ℂ) (hs : s ≠ 1) (hz : riemannZeta s (hs := hs) = 0)
    (hnt : ¬∃ n : ℕ, s = -2 * (n + 1)) : 0 < s.re := by
  rw [onCriticalLine s hs hz hnt]
  norm_num

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let roots := openTheorems env
  unless (roots.find? ``riemannHypothesis).map (·.kind) == some .genuineConjecture do
    throwError "expected an open Riemann hypothesis"
  let (_, tags) := PersistentEnvExtension.getState Mathlib.CrossRef.tagExt env
  unless tags.any (·.any fun t => t.declName == ``riemannHypothesis &&
      t.database == .wikidata && t.tag == "Q205966") do
    throwError "missing Wikidata attribution"
  liftCoreM do
    unless (← proofStatus ``riemannHypothesis) == .conjecture do
      throwError "unexpected status for the Riemann hypothesis"
    for decl in [``onCriticalLine, ``re_pos] do
      let deps ← decl.unresolvedDependencies (.ofList roots.keys)
      unless deps.toList == [``riemannHypothesis] do
        throwError "unexpected dependencies for {decl}"
    unless (← proofStatus ``riemannZeta_neg_two_mul_nat_add_one) == .unconditional do
      throwError "the trivial zeros must remain independent"

end RiemannZetaTest
