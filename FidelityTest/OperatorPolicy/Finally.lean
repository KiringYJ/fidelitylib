/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Lean.Elab.OperatorPolicy
import Lean.Elab.GuardMsgs

private structure Pack where
  carrier : Type
  action : HSub carrier carrier carrier → carrier → carrier → IO Unit
  law : True := trivial

private def dropValue {α : Type} (_ : α) : Unit := ()

/-- error: no subtraction notation on Nat; use Nat.monus or cast explicitly to a signed carrier -/
#guard_msgs in
private def rejected : Pack where
  carrier := ?carrier
  action inst x y := do
    let _ ← pure (dropValue (letI := inst; x - y))
    IO.println "rejected action ran"
  law := ?law
where
finally
  case carrier => exact Nat

/-- error: Unknown identifier `rejected.action` -/
#guard_msgs in
#eval! rejected.action (⟨Nat.add⟩ : HSub Nat Nat Nat) (1 : Nat) (2 : Nat)

/-- error: no subtraction notation on Nat; use Nat.monus or cast explicitly to a signed carrier -/
#guard_msgs in
private def rejectedInTactic : Pack where
  carrier := ?carrier
  action := keep ?operation
where
  keep {α : Type} (v : α) := v
finally
  case operation =>
    exact fun inst x y => do
      let _ ← pure (dropValue (letI := inst; x - y))
      pure ()
  case carrier => exact Nat

private def signed : Pack where
  carrier := ?carrier
  action := ?operation
where
finally
  case operation =>
    exact fun inst x y => do
      let _ ← pure (dropValue (letI := inst; x - y))
      IO.println "signed"
  case carrier => exact Int

/-- info: signed -/
#guard_msgs in
#eval signed.action (⟨Int.sub⟩ : HSub Int Int Int) (1 : Int) (2 : Int)

private def explicit : Pack where
  carrier := ?carrier
  action inst x y := do
    let _ ← pure (dropValue (@HSub.hSub _ _ _ inst x y))
    IO.println "explicit"
where
finally
  exact Nat

/-- info: explicit -/
#guard_msgs in
#eval! explicit.action (⟨Nat.add⟩ : HSub Nat Nat Nat) (1 : Nat) (2 : Nat)
