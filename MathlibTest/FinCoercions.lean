-- We verify that after importing Mathlib,
-- we have not introduced a global coercion from `Nat` to `Fin n`.
-- Such coercions introduce unexpected invisible wrap-around arithmetic.
-- `open scoped Fin.CommRing ...` makes the modular cast available locally.

module
import Mathlib

-- We first verify that there is no global coercion from `Nat` to `Fin n`.
-- Such a coercion would frequently introduce unexpected modular arithmetic.

/-- error: Type mismatch -/
#guard_msgs (substring := true) in
example (n : Nat) : Fin 3 := n

example (x : Fin 3) (n : Nat) : (x < n) = (x.val < n) := rfl
example (x : Fin 3) (n : Nat) : (n ≤ x) = (n ≤ x.val) := rfl

section

open scoped Fin.CommRing

variable (n : Nat) (x : Fin 3)

/-- error: ambiguous comparison between Fin and Nat -/
#guard_msgs (substring := true) in
example : Prop := x < n

/-- error: ambiguous comparison between Fin and Nat -/
#guard_msgs (substring := true) in
example : Prop := n ≤ x

example : decide ((2 : Fin 3).val < (5 : Nat)) = true := rfl
example : decide ((2 : Fin 3) < (Nat.cast 5 : Fin 3)) = false := rfl
example : (Nat.castRingHom (Fin 3)) 5 = 2 := rfl

end

/-- error: ambiguous comparison between Fin and Nat -/
#guard_msgs (substring := true) in
example (x : Fin 3) (n : Nat) : Prop :=
  letI : CommRing (Fin 3) := Fin.instCommRing 3
  n < x

example : (letI : CommRing (Fin 3) := Fin.instCommRing 3
    decide ((2 : Fin 3).val < (5 : Nat) ∧ ¬ ((2 : Fin 3) < (Nat.cast 5 : Fin 3)))) = true := rfl

example (x : Fin (n + 1)) (h : x < n) : Fin (n + 1) := x.succ.castLT (by simp [h])
