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

section

variable {k : Nat} (x : Fin k) (n m : Nat)

example : (x < n) = (x.val < n) := rfl
example : (n < x) = (n < x.val) := rfl
example : (x ≤ n) = (x.val ≤ n) := rfl
example : (n ≤ x) = (n ≤ x.val) := rfl
example : (x < n + m) = (x.val < n + m) := rfl
example : (n + m ≤ x) = (n + m ≤ x.val) := rfl

-- The bounded constructor keeps the input. Reduction requires a nonzero bound.
example (h : n < k) : (Fin.mk n h).val = n := rfl
example [NeZero k] : (Fin.ofNat k n).val = n % k := rfl

/-- error: failed to synthesize instance of type class
  NeZero 0 -/
#guard_msgs (substring := true) in
example : Fin 0 := Fin.ofNat 0 n

end

section

open scoped Fin.CommRing

variable {k : Nat} [NeZero k] (x : Fin k) (n m : Nat)

example : (x < n) = (x.val < n) := rfl
example : (n < x) = (n < x.val) := rfl
example : (x ≤ n) = (x.val ≤ n) := rfl
example : (n ≤ x) = (n ≤ x.val) := rfl
example : (x > n) = (x.val > n) := rfl
example : (x ≥ n) = (x.val ≥ n) := rfl

-- Arithmetic must not hide the Nat operand from the comparison.
example : (x < n + 0) = (x.val < n + 0) := rfl
example : (x ≤ n + m) = (x.val ≤ n + m) := rfl
example : (n + m < x) = (n + m < x.val) := rfl
example : (n + m ≤ x) = (n + m ≤ x.val) := rfl
example : (x < n + (m * n)) = (x.val < n + (m * n)) := rfl
example : (x < (n : Fin k)) = (x < Fin.ofNat k n) := rfl
example : (Nat.castRingHom (Fin k)) n = Fin.ofNat k n := rfl

-- The result type of a heterogeneous operation is only known after elaboration.
private structure Offset where
  val : Nat

local instance : HAdd Offset Unit Nat := ⟨fun a _ => a.val⟩

example (a : Offset) : (x < a + ()) = (x.val < a.val) := rfl
example (a : Offset) : (a + () ≤ x) = (a.val ≤ x.val) := rfl

private def ltSum (x : Fin 3) (n m : Nat) := decide (x < n + m)
private def leSum (x : Fin 3) (n m : Nat) := decide (x ≤ n + m)

example : ltSum 2 5 0 = true := rfl
example : ltSum 2 2 3 = true := rfl
example : leSum 2 4 0 = true := rfl

example : decide ((2 : Fin 3).val < (5 : Nat)) = true := rfl
example : decide ((2 : Fin 3) < (Nat.cast 5 : Fin 3)) = false := rfl
example : decide (4 < (2 : Fin 3).val) = false := rfl
example : decide ((Nat.cast 4 : Fin 3) < (2 : Fin 3)) = true := rfl
example : decide (5 ≤ (2 : Fin 3).val) = false := rfl
example : decide ((Nat.cast 5 : Fin 3) ≤ (2 : Fin 3)) = true := rfl
example : (Nat.castRingHom (Fin 3)) 5 = 2 := rfl

end

section

-- Even if every leaf has type Fin, the right operand can return Nat.
local instance (priority := high) : HAdd (Fin 3) (Fin 3) Nat := ⟨fun _ _ => 5⟩

variable (x y z : Fin 3)

example : (x < y + z) = (x.val < 5) := rfl
example : (y + z ≤ x) = (5 ≤ x.val) := rfl

open scoped Fin.CommRing

example : (x < y + z) = (x.val < 5) := rfl
example : (y + z ≤ x) = (5 ≤ x.val) := rfl
example : decide ((2 : Fin 3) < (0 : Fin 3) + (0 : Fin 3)) = true := rfl

end

example (x : Fin 3) (n : Nat) :
    (letI : CommRing (Fin 3) := Fin.instCommRing 3
     n < x) = (n < x.val) := rfl

example : (letI : CommRing (Fin 3) := Fin.instCommRing 3
    decide ((2 : Fin 3).val < (5 : Nat) ∧ ¬ ((2 : Fin 3) < (Nat.cast 5 : Fin 3)))) = true := rfl

example (x : Fin (n + 1)) (h : x < n) : Fin (n + 1) := x.succ.castLT (by simp [h])
