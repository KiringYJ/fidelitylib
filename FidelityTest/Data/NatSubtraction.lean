/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Data.Nat.Monus
import Mathlib.Algebra.Order.Group.Nat

namespace NatSubtractionTest

/--
error: failed to synthesize
  Sub ℕ

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#synth Sub ℕ

variable (n m : ℕ) (i : Int)

/-- error: no subtraction notation on Nat; use Nat.monus or cast explicitly to a signed carrier -/
#guard_msgs in
example (_h : m ≤ n) : Int := n - m

/-- error: no subtraction notation on Nat; use Nat.monus or cast explicitly to a signed carrier -/
#guard_msgs in
#check (n - m : ℕ)

/-- error: no subtraction notation on Nat; use Nat.monus or cast explicitly to a signed carrier -/
#guard_msgs in
#check 3 - 2

/-- error: no subtraction notation on Nat; use Nat.monus or cast explicitly to a signed carrier -/
#guard_msgs in
#check (n - i : Int)

/-- error: no subtraction notation on Nat; use Nat.monus or cast explicitly to a signed carrier -/
#guard_msgs in
#check (i - m : Int)

/-- error: no subtraction notation on Nat; use Nat.monus or cast explicitly to a signed carrier -/
#guard_msgs in
#check (i - (n + m) : Int)

/-- error: no subtraction notation on Nat; use Nat.monus or cast explicitly to a signed carrier -/
#guard_msgs in
#check n - m ≤ i

/--
error: failed to synthesize
  HSub ℕ ℕ ℕ

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#synth HSub ℕ ℕ ℕ

/--
error: failed to synthesize
  OrderedSub ℕ

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
#synth @OrderedSub ℕ instLENat instAddNat instSubNat

private abbrev Count := ℕ
@[irreducible] private def Hidden := ℕ

private instance : Coe Hidden Int := ⟨fun b => by unfold Hidden at b; exact (b : Int)⟩

variable (a : Count) (b : Hidden)

example : Int := (a : Int) - (b : Int) + i

/-- error: no subtraction notation on Nat; use Nat.monus or cast explicitly to a signed carrier -/
#guard_msgs in
#check (a - i : Int)

/-- error: no subtraction notation on Nat; use Nat.monus or cast explicitly to a signed carrier -/
#guard_msgs in
#check (b - i : Int)

private structure Other where val : Int
private instance : Coe ℕ Other := ⟨fun n => ⟨n⟩⟩
private instance : Sub Other := ⟨fun x y => ⟨x.val - y.val⟩⟩

variable (v : Other)

example : Other := (i.natAbs : Other) - v

/-- error: no subtraction notation on Nat; use Nat.monus or cast explicitly to a signed carrier -/
#guard_msgs in
#check (i.natAbs - v : Other)

/-- error: no subtraction notation on Nat; use Nat.monus or cast explicitly to a signed carrier -/
#guard_msgs in
#check (n - m : Other)

example : ((2 : ℕ) : Int) - ((5 : ℕ) : Int) = -3 := rfl
example : (2 - 5 : Int) = -3 := rfl
example : (n : Int) - 1 = Int.sub n 1 := rfl
example : (n : Int) - (2 + 3) = Int.sub n 5 := rfl
example : (3 - 2) - i = Int.sub 1 i := rfl
example : (fun x y => x - y) (0 : Int) (1 : Int) = -1 := rfl
example : (1 : Fin 3) - 2 = 2 := rfl
example {α β γ : Type*} [HSub α β γ] (a : α) (b : β) : γ := a - b
example {α β : Type*} [HSub α β ℕ] (a : α) (b : β) : ℕ := a - b

/-- error: no subtraction notation on Nat; use Nat.monus or cast explicitly to a signed carrier -/
#guard_msgs in
#check (letI : Sub ℕ := instSubNat; n - m)

/-- error: no subtraction notation on Nat; use Nat.monus or cast explicitly to a signed carrier -/
#guard_msgs in
#check (letI : Sub ℕ := instSubNat; (3 - 2 : ℕ))

/-- error: no subtraction notation on Nat; use Nat.monus or cast explicitly to a signed carrier -/
#guard_msgs in
#check (letI : HSub ℕ Int Int := ⟨fun _ z => z⟩; n - i)

/-- error: no subtraction notation on Nat; use Nat.monus or cast explicitly to a signed carrier -/
#guard_msgs in
#check ((let k := n; k) - i : Int)

variable (xs ys : List ℕ)

/-- error: no subtraction notation on Nat; use Nat.monus or cast explicitly to a signed carrier -/
#guard_msgs in
example : Int := (match xs with | x :: _ => x | [] => n) -
  (match ys with | y :: _ => y | [] => m)

/-- error: no subtraction notation on Nat; use Nat.monus or cast explicitly to a signed carrier -/
#guard_msgs in
example : Prop := (match xs with | x :: _ => x | [] => n) - i ≤ (4 : Int)

example : Int := ((match xs with | x :: _ => x | [] => n) : Int) - i
example : Int := (match xs with | x :: _ => (x : Int) | [] => i) - i
example : Int := (match xs with | _ :: _ => 3 + 1 | [] => 2 * 3) - i
example : Int := (match xs with | x :: _ => ↑x | [] => ↑n) - i

set_option Elab.async true in
theorem explicitSignedCastInProof : Int.natAbs ((2 : Int) - (5 : Int)) = 3 := by
  change Int.natAbs (↑(2 : ℕ) - ↑(5 : ℕ)) = 3
  rfl

/-- error: no subtraction notation on Nat; use Nat.monus or cast explicitly to a signed carrier -/
#guard_msgs in
#check (↑n : ℕ) - (↑m : ℕ)

/-- info: (n : ℤ) - (m : ℤ) : ℤ -/
#guard_msgs in
#check (n : Int) - (m : Int)

/-- info: (n : ℤ) - 1 : ℤ -/
#guard_msgs in
#check (n : Int) - 1

/-- info: Nat.monus n 1 : ℕ -/
#guard_msgs in
#check Nat.pred n

/-- info: Nat.monus n m : ℕ -/
#guard_msgs in
#check Nat.sub n m

/-- info: @HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) n m : ℕ -/
#guard_msgs in
#check @HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) n m

end NatSubtractionTest
