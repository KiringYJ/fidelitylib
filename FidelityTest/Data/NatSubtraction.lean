/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Data.Nat.Monus
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Ring.Pi
import Mathlib.Tactic.Widget.LibraryRewrite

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

example {ι : Type*} [DecidableEq ι] (R : ι → Type*) [∀ i, CommRing (R i)] (i : ι) :
    (j : ι) → R j := 1 - Pi.single i 1

example {R : Type*} [Ring R] (a b c d : R) :
    (a - b - c) * d = (a - b) * d - c * d := by
  simp_rw [sub_mul (_ - _)]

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

private abbrev PackedSubtraction := (α : Type) × (HSub α α α → α → α → α)

-- The first component is still a goal when `refine'` elaborates the function.
/-- error: no subtraction notation on Nat; use Nat.monus or cast explicitly to a signed carrier -/
#guard_msgs in
example : PackedSubtraction := by
  refine' ⟨_, fun inst a b => letI := inst; a - b⟩
  exact ℕ

private def lateIntSubtraction : PackedSubtraction := by
  refine' ⟨_, fun inst a b => letI := inst; a - b⟩
  exact Int

example : lateIntSubtraction.2 ⟨Int.sub⟩ (2 : Int) (5 : Int) = (-3 : Int) := rfl

private def lateExplicitHSub : PackedSubtraction := by
  refine' ⟨_, fun inst a b => @HSub.hSub _ _ _ inst a b⟩
  exact ℕ

example : lateExplicitHSub.2 ⟨Nat.add⟩ (2 : ℕ) (5 : ℕ) = (7 : ℕ) := rfl

private def Carrier (isNat : Bool) : Type := if isNat then ℕ else Int

private def packAddition {isNat : Bool}
    (f : Add (Carrier isNat) → Coe (Carrier isNat) Int → Carrier isNat → Int)
    (_ : isNat = true) : (tag : Bool) × (Add (Carrier tag) → Coe (Carrier tag) Int →
      Carrier tag → Int) := ⟨isNat, f⟩

/-- error: no subtraction notation on Nat; use Nat.monus or cast explicitly to a signed carrier -/
#guard_msgs in
example := packAddition (fun add coe x => letI := add; letI := coe; (x + x) - (0 : Int)) (by rfl)

private def explicitCompoundCast :=
  packAddition (fun add coe x => letI := add; letI := coe; ((x + x : Carrier _) : Int) - 0) (by rfl)

example : explicitCompoundCast.2 ⟨Nat.add⟩ ⟨Int.ofNat⟩ (2 : ℕ) = 4 := rfl

private abbrev consumeSubtraction {α β : Type}
    (_ : HSub α α α → α → α → α) (_ : α) (result : β) : β := result

/-- error: no subtraction notation on Nat; use Nat.monus or cast explicitly to a signed carrier -/
#guard_msgs in
#guard_expr true =
  consumeSubtraction (fun inst a b => letI := inst; a - b) (by exact (0 : ℕ)) true

#guard_expr true =
  consumeSubtraction (fun inst a b => letI := inst; a - b) (by exact (0 : Int)) true

/-- error: no subtraction notation on Nat; use Nat.monus or cast explicitly to a signed carrier -/
#guard_msgs in
variable (x : ℕ := consumeSubtraction (fun inst a b => letI := inst; a - b) (by exact (0 : ℕ)) 3)

-- `do` elaboration drops these pure actions once their results are discarded.
/-- error: no subtraction notation on Nat; use Nat.monus or cast explicitly to a signed carrier -/
#guard_msgs in
private def discardedNatSubtraction : IO Unit := do
  let _ ← pure (consumeSubtraction (fun inst a b => letI := inst; a - b) (by exact (0 : ℕ)) ())
  pure ()

/-- error: no subtraction notation on Nat; use Nat.monus or cast explicitly to a signed carrier -/
#guard_msgs in
#eval (show IO Unit from do
  let _ ← pure (consumeSubtraction (fun inst a b => letI := inst; a - b) (by exact (0 : ℕ)) ())
  IO.println "unexpected evaluation")

/-- info: checked action ran -/
#guard_msgs in
#eval (show IO Unit from do
  let _ ← pure (consumeSubtraction (fun inst a b => letI := inst; a - b) (by exact (0 : Int)) ())
  let _ ← pure (consumeSubtraction (fun inst a b => @HSub.hSub _ _ _ inst a b) (by exact (0 : ℕ)) ())
  IO.println "checked action ran")

private structure DiscardedAction where
  carrier : Type
  action : IO Unit
  sample : carrier

private def ignoreValue {α : Type} (_ : α) : Unit := ()

-- The sample tactic determines the carrier after elaboration has discarded the action's bind.
/-- error: no subtraction notation on Nat; use Nat.monus or cast explicitly to a signed carrier -/
#guard_msgs in
example : DiscardedAction where
  carrier := ?carrier
  action := do
    let _ ← pure (ignoreValue (fun (inst : HSub ?carrier ?carrier ?carrier) (a b : ?carrier) =>
      letI := inst; a - b))
    pure ()
  sample := by exact (0 : ℕ)

example : DiscardedAction where
  carrier := ?carrier
  action := do
    let _ ← pure (ignoreValue (fun (inst : HSub ?carrier ?carrier ?carrier) (a b : ?carrier) =>
      letI := inst; a - b))
    pure ()
  sample := by exact (0 : Int)

example : DiscardedAction where
  carrier := ?carrier
  action := do
    let _ ← pure (ignoreValue (fun (inst : HSub ?carrier ?carrier ?carrier) (a b : ?carrier) =>
      @HSub.hSub _ _ _ inst a b))
    pure ()
  sample := by exact (0 : ℕ)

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

open Lean Meta Mathlib.Tactic.LibraryRewrite in
run_meta do
  withLocalDeclD `n (mkConst ``Nat) fun n => do
    let raw := mkApp2 (mkConst ``Nat.sub) n (mkNatLit 0)
    let other := mkApp2 (mkConst ``Nat.sub) n n
    let add := mkApp2 (mkConst ``Nat.add)
    let input := add raw n
    let duplicateType ← mkEq input (add raw raw)
    let changedType ← mkEq input (add other n)
    withLocalDeclD `duplicate duplicateType fun _ => do
      withLocalDeclD `changed changedType fun _ => do
        let (filtered, all) ← getRewriteInterfaces input none none none default
        for sections in #[filtered, all] do
          let tactics := (sections.map fun rwGroup => rwGroup.1.map (·.tactic)).flatten
          unless tactics.any (·.contains "duplicate") do
            throwError "expected a rewrite duplicating the inherited raw subtraction"
          if tactics.any (·.contains "changed") then
            throwError "unexpected rewrite introducing a different raw subtraction"

-- The official congruence rules require an already selected subtraction instance.
set_option linter.unusedTactic false in
example (a b c : ℕ) (h : a ≤ b) : True := by
  have : { inst : HSub ℕ ℕ ℕ //
      @HSub.hSub _ _ _ inst a c ≤ @HSub.hSub _ _ _ inst b c } := by
    apply Subtype.mk
    case' property => fail_if_success gcongr
    case val => exact @instHSub ℕ instSubNat
    case property => gcongr
  trivial

set_option linter.unusedTactic false in
example (a b c : ℕ) (h : a ≤ b) : True := by
  have : { inst : Sub ℕ //
      @HSub.hSub _ _ _ (@instHSub ℕ inst) a c ≤ @HSub.hSub _ _ _ (@instHSub ℕ inst) b c } := by
    apply Subtype.mk
    case' property => fail_if_success gcongr
    case val => exact instSubNat
    case property => gcongr
  trivial

end NatSubtractionTest
