/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Mathlib.Lean.Elab.PriorityIndependent.ExplicitTheorems
meta import Lean.DocString

/-! # Source-checked explicit theorem declarations -/

open Lean Elab Command Mathlib.Elab.PriorityIndependent.ExplicitTheorems

public section

namespace ExplicitFixture

explicit_theorem
/-- Reflexivity with the supplied witness and argument. -/
pointwise.{u} {α : Type u} [w : Nonempty.{(u + 1)} α] (x : α)
    let y := x ;
    : Eq.{(u + 1)} α x y := Eq.refl.{(u + 1)} α x
end_theorem

example {α : Type u} [Nonempty α] (x : α) : x = x := pointwise x

run_cmd
  let #[entry] := checkedTheorems (← getEnv) | throwError "expected one checked theorem"
  let some (.thmInfo actual) := (← getEnv).checked.get.find? ``ExplicitFixture.pointwise |
    throwError "missing kernel theorem"
  let .forallE _ _ (.forallE _ _ (.forallE _ _ _ .default) .instImplicit) .implicit :=
    actual.type | throwError "wrong binder visibility"
  let some doc ← findDocString? (← getEnv) actual.name | throwError "missing theorem docstring"
  unless doc.contains "Reflexivity with the supplied witness and argument." do
    throwError "the theorem has the wrong docstring"
  unless entry.declaration == actual.name && actual.levelParams == [`u] &&
      entry.levelParams == actual.levelParams && entry.type.equal actual.type &&
      entry.value.equal actual.value &&
      String.Pos.Raw.extract (← getFileMap).source ⟨entry.startByte⟩ ⟨entry.endByte⟩ ==
        "pointwise" do
    throwError "the receipt differs from the independent kernel declaration or source range"

/-- error: priority-independent theorem: proof has a different type -/
#guard_msgs in
explicit_theorem missingArgument : Eq.{1} Nat Nat.zero Nat.zero := Eq.refl.{1} Nat end_theorem

/-- error: priority-independent theorem: proof has a different type -/
#guard_msgs in
explicit_theorem wrongStatement : False := True.intro end_theorem

/-- error: priority-independent theorem: expected 1 universe arguments for 'Eq.refl' -/
#guard_msgs in
explicit_theorem missingUniverse : True := Eq.refl Nat Nat.zero end_theorem

/-- error: Application type mismatch -/
#guard_msgs (substring := true) in
explicit_theorem unusedIllTyped let bad := Nat.succ True.intro ; : True := True.intro end_theorem

section

local syntax (name := competingTheorem) (priority := low)
  "explicit_theorem " ident explicitBody : command

/-- error: priority-independent theorem: unsupported command dispatch -/
#guard_msgs in
explicit_theorem alternateParser : True := True.intro end_theorem

end

section

@[local command_elab Mathlib.Elab.PriorityIndependent.ExplicitTheorems.explicitTheorem]
private meta def otherHandler : CommandElab :=
  fun _ => throwUnsupportedSyntax

/-- error: priority-independent theorem: unsupported command dispatch -/
#guard_msgs in
explicit_theorem alternateHandler : True := True.intro end_theorem

end

run_cmd
  let env ← getEnv
  unless (checkedTheorems env).size == 1 do throwError "rejected theorem issued a receipt"
  for name in [`missingArgument, `wrongStatement, `missingUniverse, `unusedIllTyped, `alternateParser,
      `alternateHandler] do
    if (env.checked.get.find? (`ExplicitFixture ++ name)).isSome then
      throwError "rejected theorem produced a declaration"

section

-- These ordinary term tokens would change both a binder and the terminator in the ambient lexer.
local syntax "end_theorem" : term
local syntax "tokenCarrier" : term
local syntax "((" term "))" : term

explicit_theorem keywordControl.{u} {tokenCarrier : Type u} (x : tokenCarrier)
    let end_theorem_long := x ;
    : ((Eq.{(u + 1)} tokenCarrier x x)) :=
    Eq.refl.{(u + 1)} tokenCarrier end_theorem_long end_theorem

end

example {α : Type} (x : α) : x = x := keywordControl x

private theorem proofHelper : True := True.intro

explicit_theorem publicUsingPrivate : True := private ExplicitFixture.proofHelper end_theorem

private def hiddenProposition : Prop := True

/--
error: priority-independent theorem: a public theorem signature cannot reference a private declaration
-/
#guard_msgs in
explicit_theorem privateInSignature : private ExplicitFixture.hiddenProposition :=
  True.intro end_theorem

run_cmd
  let env ← getEnv
  let some (.thmInfo info) := env.checked.get.find? ``publicUsingPrivate |
    throwError "missing theorem with private proof helper"
  unless info.type.isConstOf ``True &&
      info.value.isConstOf (mkPrivateNameCore env.mainModule `ExplicitFixture.proofHelper) do
    throwError "wrong public statement or private helper"
  if (env.checked.get.find? `ExplicitFixture.privateInSignature).isSome then
    throwError "a rejected public signature produced a declaration"

end ExplicitFixture
