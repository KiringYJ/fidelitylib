/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Mathlib.Lean.Elab.PriorityIndependent.NativeApplications
import Mathlib.Algebra.GroupWithZero.Defs

/-! # Native instance argument allocation and retained application spines -/

open Lean Elab Command Mathlib.Elab.PriorityIndependent.NativeApplications

local elab "#verify_native_app " mode:ident cmd:command : command => do
  let before ← get
  modify fun s => { s with infoState := { enabled := true }, messages := {} }
  withScope (fun s => { s with opts :=
    (s.opts.setBool `trace.Elab.app.args true).setBool `Elab.async false }) <|
    withoutCommandIncrementality true <| elabCommand cmd
  let after ← get
  if after.messages.hasErrors then throwError "native command failed"
  modify fun s => { s with messages := before.messages }
  let file ← getFileMap
  let fileName ← getFileName
  let report ← observe fileName file cmd after
  if mode.getId == `statement || mode.getId == `data || mode.getId == `selected ||
      mode.getId == `hole || mode.getId == `proof then
    unless needsTrace cmd do throwError "the driver would skip this declaration"
    if mode.getId == `hole then
      unless report.unresolved.map (·.2) == #["unsupported written argument"] &&
          report.observations.isEmpty do
        throwError "an underscore supplied no explicit dictionary"
      return
    unless report.unresolved.isEmpty do
      throwError m!"unresolved native application: {report.unresolved.map (·.2)}"
    let count := if mode.getId == `statement then 2 else if mode.getId == `selected then 0 else 1
    unless report.slots.size == count && report.observations.size == count do
      throwError m!"expected {count} inferred dictionary slots, found {report.slots.size}"
    if let #[first, second] := report.observations then
      unless first.site.ref.getRange? != second.site.ref.getRange? &&
          first.mvarId != second.mvarId && first.parentDecl? == second.parentDecl? do
        throwError "repeated operands must have independent occurrence identities"
    for row in report.observations do
      unless row.parentDecl?.isSome && row.slot == 0 && row.site.key == row.mvarId.name do
        throwError "lost the declaration owner or native slot"
      match mode.getId, row.decision with
      | `proof, .coherent _ | `statement, .ambiguous .. | `data, .ambiguous .. => pure ()
      | _, .unknown reason => throwError m!"unsupported native occurrence: {reason}"
      | _, _ => throwError "wrong priority-independence verdict"
    let absent ← observe fileName file cmd { after with messages := {} }
    unless absent.slots.size == count && absent.observations.isEmpty do
      throwError "a missing trace erased or certified a slot"
    let erased ← observe fileName file cmd { after with infoState := { enabled := true } }
    unless !erased.unresolved.isEmpty && erased.observations.isEmpty do
      throwError "missing term information escaped the source inventory"
    return
  let body? := cmd.raw[1].getArgs.find? (·.isOfKind ``Parser.Command.declValSimple)
  let some rhs := body?.map (·[1]) |
    throwError "expected a direct RHS"
  let rows := report.observations.filter fun r => r.site.ref.getRange? == rhs.getRange?
  if mode.getId == `firstWave || mode.getId == `polyEquality ||
      mode.getId == `unanchoredPredecessor then
    let #[row] := rows | throwError "missing unique original projection slot"
    unless row.site.key == row.mvarId.name && row.original.type.hasMVar &&
        row.original.localInstances.any (·.fvar == row.dictionary) do
      throwError "missing original projection instance argument"
    if mode.getId == `unanchoredPredecessor then
      let .unknown reason := row.decision | throwError "unwritten predecessor was certified"
      unless (← reason.toString).contains "projection input is not fixed by a written proof" do
        throwError m!"wrong unanchored predecessor evidence: {reason}"
      return
    unless !row.constraints.isEmpty do
      let detail ← evidence file row
      throwError m!"missing written proof constraints: {detail.compress}"
    if mode.getId == `polyEquality then
      let .coherent _ := row.decision | throwError "expected coherent proof projection"
      unless row.slot == 1 do throwError "expected the law at slot 1"
    else
      unless row.slot == 3 && row.original.type.getAppFn.isConstOf ``IsLeftCancelMulZero do
        throwError "expected the actual cancellation law at slot 3"
      unless row.constraints.size == 6 &&
          row.constraints.any (·.ref.getId == `ha) && row.constraints.any (·.ref.getId == `h) do
        throwError "expected the cancellation inputs from both written proofs"
      let .coherent _ := row.decision | do
        let detail ← evidence file row
        throwError m!"unsettled cancellation law or predecessor: {detail.compress}"
    return
  let #[p, q] := rows | throwError m!"missing native pair: {report.unresolved.map (·.2)}"
  unless p.slot == 1 && q.slot == 2 && p.mvarId != q.mvarId &&
      p.original.type.equal q.original.type && p.original.type.hasMVar &&
      p.original.localInstances.any (·.fvar == p.dictionary) &&
      q.original.localInstances.any (·.fvar == q.dictionary) do
    throwError "expected distinct slot identities and the original local instance"
  for row in rows do
    let json ← evidence file row
    unless (json.getObjVal? "instance_hole").toOption == some (toJson row.mvarId.name.toString) &&
        (json.getObjVal? "slot").toOption == some (toJson row.slot) do
      throwError "wrong serialized identity"
    match mode.getId, row.decision with
    | `coherent, .coherent _ | `ambiguous, .ambiguous .. =>
      let #[arg] := row.constraints | throwError "missing independent written argument"
      let some range := arg.ref.getRange? | throwError "missing written argument span"
      unless String.Pos.Raw.extract file.source range.start range.stop == "n" &&
          arg.type.isConstOf ``Nat do throwError "different source constraint"
    | `coupled, .unknown reason =>
      unless (← reason.toString).contains "unsettled application constraints" do
        throwError m!"unexpected cause of unresolved dependent result: {reason}"
    | _, .unknown reason => throwError m!"unexpected unsupported application: {reason}"
    | _, _ => throwError "unexpected instance decision"
  let absent ← observe fileName file cmd { after with messages := {} }
  unless (absent.slots.filter (·.ref.getRange? == rhs.getRange?)).size == 2 &&
      absent.observations.isEmpty do throwError "missing traces erased or certified a native slot"
  let doubled := after.messages ++ after.messages
  let duplicate ← observe fileName file cmd { after with messages := doubled }
  unless duplicate.observations.isEmpty do throwError "duplicate origins certified a slot"
  let repeated := after.infoState.trees ++ after.infoState.trees
  let duplicates ← observe fileName file cmd { after with infoState.trees := repeated }
  unless duplicates.observations.isEmpty &&
      (duplicates.slots.filter (·.ref.getRange? == rhs.getRange?)).size == 2 do
    throwError "non-unique retained application certified or lost a slot"

private class AppChoice (α : Type) where
  tag : Nat

-- The enclosing function erases both dictionaries. The actual dictionary slots remain relevant.
set_option linter.overlappingInstances false in
private def readBoth {α : Type} [_p : AppChoice α] [_q : AppChoice α] (_x : α) : Nat := 7

#verify_native_app coherent
private def sourceBoth [AppChoice Nat] (n : Nat) : Nat := readBoth n

private instance otherChoice : AppChoice Nat := ⟨42⟩

#verify_native_app ambiguous
private def sourceConflict [AppChoice Nat] (n : Nat) : Nat := readBoth n

private structure Indexed (a b : Nat) where

set_option linter.overlappingInstances false in
private def indexedBoth {α : Type} [p : AppChoice α] [q : AppChoice α] (_x : α) :
    Indexed p.tag q.tag := ⟨⟩

-- A dependent result couples the two dictionaries; per-slot replay cannot certify it.
#verify_native_app coupled
private def sourceCoupled [h : AppChoice Nat] (n : Nat) : Indexed h.tag h.tag := indexedBoth n

private class EqualityLaw (α : Type u) : Prop where
  preserve : ∀ {x y : α}, x = y → x = y

#verify_native_app polyEquality
private theorem sourceEquality {α : Type u} [EqualityLaw α] {x y : α} (h : x = y) : x = y :=
  EqualityLaw.preserve h

private class ProjectionParameter (α : Type u) where
  tag : Nat

private class ParameterizedLaw (α : Type u) [ProjectionParameter α] : Prop where
  preserve : ∀ {x y : α}, x = y → x = y

#verify_native_app unanchoredPredecessor
private theorem sourceUnanchored {α : Type u} [ProjectionParameter α] [ParameterizedLaw α]
    {x y : α} (h : x = y) : x = y :=
  ParameterizedLaw.preserve h

namespace FirstWaveApplication

variable {M₀ : Type u} [Mul M₀] [Zero M₀] [IsLeftCancelMulZero M₀] {a b c : M₀}

-- The ordinary theorem command from Mathlib/Algebra/GroupWithZero/Defs.lean.
#verify_native_app firstWave
theorem mul_left_cancel₀ (ha : a ≠ 0) (h : a * b = a * c) : b = c :=
  IsLeftCancelMulZero.mul_left_cancel_of_ne_zero ha h

end FirstWaveApplication

private class Pick where
  value : Nat

@[instance_reducible] private def firstPick : Pick := ⟨0⟩
@[instance_reducible] private def secondPick : Pick := ⟨1⟩

section

attribute [local instance 1100] firstPick
attribute [local instance 1000] secondPick

#verify_native_app statement
private theorem picksFirst : Pick.value = Pick.value := rfl

#verify_native_app data
private def firstData : Nat := by exact Pick.value

example : firstData = 0 := rfl

#verify_native_app selected
private theorem explicitPick : @Pick.value firstPick = @Pick.value firstPick := by rfl

#verify_native_app hole
private def placeholderPick : Nat := @Pick.value _

end

section

attribute [local instance 1000] firstPick
attribute [local instance 1100] secondPick

#verify_native_app statement
private lemma picksSecond : Pick.value = Pick.value := by rfl

#verify_native_app data
private def secondData : Nat := by exact Pick.value

example : secondData = 1 := rfl

#verify_native_app data
private abbrev secondAbbrev : Nat := Pick.value

private class FromPick where
  result : Nat

@[instance_reducible] private def makePick [chosen : Pick] : FromPick := ⟨chosen.value⟩

#verify_native_app data
private instance inheritedPick : FromPick := makePick

end

private class Established : Prop where
  holds : True

private instance establishedOne : Established := ⟨trivial⟩
private instance establishedTwo : Established := ⟨True.intro⟩

#verify_native_app proof
private theorem sameProposition : True := by exact Established.holds
