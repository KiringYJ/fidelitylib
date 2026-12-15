module
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.Ring.Int.Defs
meta import Lean.Elab.Command

open Lean Elab Term Meta in
private meta def checkMonoidAlgebraRoundTrips : TermElabM Unit := do
  let readType := fun (s : String) => do
    let .ok stx := Parser.runParserCategory (← getEnv) `term s | throwError "cannot parse {s}"
    let e ← elabType stx
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  -- Parse the printed text afresh under the active scopes, including mixed nesting.
  let mul := ``MonoidAlgebra
  let add := ``AddMonoidAlgebra
  for (head, inner) in [(mul, add), (add, mul)] do
    for (coeffs, coeffHead) in [("ℕ", ``Nat), (s!"({inner} ℕ ℤ)", inner)] do
      let input := s!"{head} {coeffs} ℤ"
      let orig ← readType input
      let shown := (← ppExpr orig).pretty
      let restored ← readType shown
      let correctHeads := fun e : Expr =>
        e.isAppOf head && e.getAppArgs[0]?.any (·.getAppFn.isConstOf coeffHead)
      unless correctHeads orig && shown == input && correctHeads restored &&
          (← isDefEq orig restored) do
        throwError "wrong constructor or failed round trip: {input} printed as {shown}"

variable {R M : Type} [Semiring R]

run_cmd Lean.Elab.Command.liftTermElabM checkMonoidAlgebraRoundTrips

/--
error: failed to synthesize instance of type class
  GetElem Type Type ?_ ?_

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example (x : MonoidAlgebra R M) : R[M] := x

section Notation
open scoped MonoidAlgebra AddMonoidAlgebra

run_cmd Lean.Elab.Command.liftTermElabM checkMonoidAlgebraRoundTrips

noncomputable example (x : MonoidAlgebra ℕ ℤ) : AddMonoidAlgebra (MonoidAlgebra ℕ ℤ) ℤ :=
  AddMonoidAlgebra.single 1 x

noncomputable example (x : AddMonoidAlgebra ℕ ℤ) : MonoidAlgebra (AddMonoidAlgebra ℕ ℤ) ℤ :=
  MonoidAlgebra.single 1 x

example : (#[11, 12] : Array Nat)[0] = 11 := rfl
example : ([11, 12] : List Nat)[1] = 12 := rfl

/-- info: MonoidAlgebra R M : Type -/
#guard_msgs in
#check MonoidAlgebra R M

/-- info: AddMonoidAlgebra R M : Type -/
#guard_msgs in
#check AddMonoidAlgebra R M

/--
error: failed to synthesize instance of type class
  GetElem Type Type ?_ ?_

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
#check R[M]

/--
error: Type mismatch
  f
has type
  AddMonoidAlgebra R M
but is expected to have type
  MonoidAlgebra R M
-/
#guard_msgs in
example (f : AddMonoidAlgebra R M) : MonoidAlgebra R M := f

example : MonoidAlgebra.single (2 : ℕ) (1 : ℕ) * MonoidAlgebra.single 3 1 =
    MonoidAlgebra.single 6 1 := by simp

example : AddMonoidAlgebra.single (2 : ℕ) (1 : ℕ) * AddMonoidAlgebra.single 3 1 =
    AddMonoidAlgebra.single 5 1 := by simp

-- On the same carrier the basis at 1 squares to different indices.
example : MonoidAlgebra.single (1 : ℤ) (1 : ℕ) * MonoidAlgebra.single 1 1 =
    MonoidAlgebra.single 1 1 := by simp

example : AddMonoidAlgebra.single (1 : ℤ) (1 : ℕ) * AddMonoidAlgebra.single 1 1 =
    AddMonoidAlgebra.single 2 1 := by simp

end Notation

section FormerCollision

-- Recreate both original parser alternatives for the ambiguity regression.
local macro:max (priority := high) R:term noWs "[" M:term "]" : term => `(MonoidAlgebra $R $M)
local macro:max (priority := high) R:term noWs "[" M:term "]" : term => `(AddMonoidAlgebra $R $M)

/--
error: Ambiguous term
  R[M]
Possible interpretations:
  AddMonoidAlgebra R M : Type
  ⏎
  MonoidAlgebra R M : Type
-/
#guard_msgs in
#check R[M]

end FormerCollision
