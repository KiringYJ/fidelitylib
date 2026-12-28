/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.Tactic.Linter.AuxLemma

/-!
# Reserved names for extracted proofs
-/

namespace ReservedProofNames

-- A linter runs after elaboration. Discard the negative fixtures so that even a guarded
-- diagnostic cannot leave a hand-written proof helper in the compiled test module.
open Lean Elab Command in
local elab "#isolated " cmd:command : command => withoutModifyingEnv (elabCommand cmd)

/-- error: The name `_proof_123` is reserved for generated proof helpers. -/
#guard_msgs in
#isolated
public theorem _proof_123 : Rat.div 1 0 = Rat.div 1 0 := rfl

-- Disabling warnings about references does not authorize declarations.
set_option linter.auxLemma false

/-- error: The name `_proof_0_17` is reserved for generated proof helpers. -/
#guard_msgs in
#isolated
private theorem Hidden.«_proof_0_17» : True := trivial

/-- error: The name `_proof_1_2_3` is reserved for generated proof helpers. -/
#guard_msgs in
#isolated
def _proof_1_2_3 := 0

/-- error: The name `_proof_01` is reserved for generated proof helpers. -/
#guard_msgs in
#isolated
structure WithField where
  _proof_01 : Nat

/-- error: The name `_proof_4` is reserved for generated proof helpers. -/
#guard_msgs in
#isolated
inductive WithConstructor where
  | _proof_4

/-- error: The name `_proof_5` is reserved for generated proof helpers. -/
#guard_msgs in
#isolated
def withLocal (n : Nat) : Nat := _proof_5 n
where
  _proof_5 (x : Nat) := x

/-- error: The name `_proof_6` is reserved for generated proof helpers. -/
#guard_msgs in
#isolated
def withLetRec (n : Nat) : Nat :=
  let rec _proof_6 (x : Nat) := x
  _proof_6 n

local macro "declareProof" : command => `(private theorem _proof_237 : True := trivial)

/-- error: The name `_proof_237` is reserved for generated proof helpers. -/
#guard_msgs in
#isolated
declareProof

#guard_msgs in
def _proof_2.allowed := 0

def _proof_ := 0
def _proof_a := 0
def _proof_1_ := 0
def _proof_1__2 := 0
def «x._proof_1» := 0

#guard_msgs in
example (_proof_1 : Nat) : Nat := _proof_1

structure WithProof where
  n : Nat
  h : 0 < n

def generated : WithProof := ⟨1, by decide⟩

#guard_msgs in
example : 0 < (1 : Nat) := generated._proof_1

end ReservedProofNames
