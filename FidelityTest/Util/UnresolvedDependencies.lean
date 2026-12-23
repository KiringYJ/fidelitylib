/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Util.UnresolvedDependencies
import FidelityTest.Util.UnresolvedDependencies.Fixture

/-! # Query the same proofs before and after removing roots from the open set -/

open Lean Elab Command

namespace DependencyFixture

theorem c : True := a
theorem d : True ∧ True := ⟨c, b⟩
theorem e : True ∧ True := d
theorem independent (P : Prop) (h : P) : P := h

/-- Put a proof reference in the statement while keeping the proof term constant. -/
def tagged (_ : True) : Prop := True
theorem typeOnly : tagged a := True.intro

run_cmd do
  let both : NameSet := {``a, ``b}
  let checkDeps (decl : Name) (roots expected : NameSet) : CommandElabM Unit := do
    let actual ← liftCoreM <| decl.unresolvedDependencies roots
    unless actual.toList == expected.toList do
      throwError "{decl}: expected {expected.toList}, got {actual.toList}"
  checkDeps ``a both {``a}
  checkDeps ``viaHelper both {``a}
  checkDeps ``typeOnly both {``a}
  checkDeps ``independent both {}
  for roots in [both, {``b}, ∅] do
    checkDeps ``c roots (roots ∩ {``a})
    checkDeps ``d roots roots
    checkDeps ``e roots roots

end DependencyFixture
