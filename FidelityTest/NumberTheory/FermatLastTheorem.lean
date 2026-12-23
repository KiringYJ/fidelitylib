/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.FLT.Three
import Mathlib.Util.ProofStatus

/-! # Fermat's Last Theorem and the independent reduction to odd primes -/

open Lean Elab Command

example : ∀ n ≥ 3, ∀ a b c : ℕ, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ^ n + b ^ n ≠ c ^ n :=
  fermatLastTheorem

example : (∀ p : ℕ, Nat.Prime p → Odd p → FermatLastTheoremFor p) →
    ∀ n ≥ 3, FermatLastTheoremFor n :=
  FermatLastTheorem.of_odd_primes

example : FermatLastTheoremFor 3 := fermatLastTheoremThree
example : FermatLastTheoremFor 4 := fermatLastTheoremFour

set_option maxHeartbeats 0 in
run_cmd do
  let roots := openTheorems (← getEnv)
  unless roots.contains ``fermatLastTheorem do
    throwError "missing registration for Fermat's Last Theorem"
  liftCoreM do
    unless (← proofStatus ``fermatLastTheorem) == .unproved do
      throwError "unexpected status for Fermat's Last Theorem"
    for decl in [``FermatLastTheorem.of_odd_primes, ``fermatLastTheoremThree,
        ``fermatLastTheoremFour] do
      unless (← proofStatus decl) == .unconditional do
        throwError "{decl} should be independent of open theorems"
