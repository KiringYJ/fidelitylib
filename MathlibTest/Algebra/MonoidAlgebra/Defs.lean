module
import Mathlib.Algebra.MonoidAlgebra.Defs

variable {R M : Type} [Semiring R]

section Notation
open scoped MonoidAlgebra AddMonoidAlgebra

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
