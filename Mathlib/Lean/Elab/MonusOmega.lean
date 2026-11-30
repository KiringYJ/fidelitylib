/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Lean.Elab.Tactic.Omega
public meta import Lean.Meta.Tactic.Assert
public meta import Mathlib.Data.Nat.Monus.Defs
import Mathlib.Tactic.Linter.Header

/-!
# Natural monus in `omega`

The graph of natural monus is a disjunction of two linear systems. Supply that graph to
`omega` once for each occurrence of natural monus in the problem.
-/

public meta section

namespace Mathlib.OperatorPolicy

open Lean Meta Elab Tactic

private def isMonusHead (e : Expr) : Bool :=
  e.isConstOf ``Monus.monus || e.isConstOf ``Nat.monus

private def collectMonusFacts (type : Expr) (facts : ExprSet) : MetaM ExprSet := do
  let type ← instantiateMVars type
  unless (type.find? isMonusHead).isSome do return facts
  let visit : StateRefT ExprSet MetaM Unit := type.forEach fun e => do
    if e.hasLooseBVars then return
    let (inst, a, b) ← match e.getAppFnArgs with
      | (``Nat.monus, #[a, b]) => do
        -- Omega indexes atoms by syntax, so link the named operation to its projection.
        modify (·.insert (mkApp2 (mkConst ``Nat.monus_eq) a b))
        pure (mkConst ``Nat.instMonus, a, b)
      | (``Monus.monus, #[α, le, add, inst, a, b]) =>
        let standard ← withNewMCtxDepth <| withReducibleAndInstances do
          return (← isDefEq α (mkConst ``Nat)) && (← isDefEq le (mkConst ``instLENat)) &&
            (← isDefEq add (mkConst ``instAddNat))
        unless standard do return
        pure (inst, a, b)
      | _ => return
    let fact := mkApp3 (mkConst ``Nat.monus_cases) inst a b
    modify (·.insert fact)
  return (← visit.run facts).2

/-- Supply `omega` with the graph of each natural monus in the goal or local hypotheses. -/
def addNatMonusFacts : TacticM Unit := do
  liftMetaTactic1 fun goal => do
    let type := (← instantiateMVars (← goal.getType)).consumeMData
    let hasBinders := type.isForall || type.isLet
    let (goal, beforeIntros?) ← if hasBinders && (type.find? isMonusHead).isSome then do
      let saved ← saveState
      pure ((← goal.intros).2, some (goal, saved))
    else pure (goal, none)
    goal.withContext do
      let mut facts ← collectMonusFacts (← goal.getType) {}
      for decl in ← getLCtx do
        unless decl.isImplementationDetail do
          facts ← collectMonusFacts decl.type facts
          if let some value := decl.value? then
            facts ← collectMonusFacts value facts
      if facts.isEmpty then
        if let some (original, saved) := beforeIntros? then
          saved.restore
          return original
      let mut goal := goal
      for fact in facts do
        goal := (← goal.note (← mkFreshUserName `monusCases) fact).2
      return goal

end Mathlib.OperatorPolicy
