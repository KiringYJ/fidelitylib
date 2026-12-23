/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Aesop
import ProofPolicyAesop

/-! # Aesop rule registration checks, isolated from the production environment -/

open Lean ProofPolicy

namespace AesopFixture

theorem explicitOnly : True := trivial

example : True := by aesop (add safe apply explicitOnly)

section
attribute [local aesop safe apply] explicitOnly
end

@[aesop safe apply] theorem registered : True := explicitOnly

theorem added : True := explicitOnly
add_aesop_rules unsafe 50% apply added

@[aesop norm simp] theorem normalize (n : Nat) : n + 0 = n := rfl

@[aesop safe apply (rule_sets := [builtin])] theorem builtinRule : True := trivial

run_meta do
  let expected : NameSet := {``registered, ``added, ``normalize, ``builtinRule}
  let hits ← unsafeAesop (expected.insert ``explicitOnly)
  unless (NameSet.ofArray (hits.map Prod.fst)).toList == expected.toList do
    throwError "unexpected Aesop registrations: {repr hits}"
  unless (← unsafeAesop {}).isEmpty do
    throwError "an independent registration failed the Aesop policy"

add_aesop_rules safe tactic (by exact explicitOnly)

/-- error: cannot audit anonymous Aesop rule in default set 'default' -/
#guard_msgs in
run_meta do discard <| unsafeAesop {``explicitOnly}

end AesopFixture
