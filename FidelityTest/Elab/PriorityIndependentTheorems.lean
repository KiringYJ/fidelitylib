/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Mathlib.Lean.Elab.PriorityIndependent.ExplicitTheorems
meta import Lean.DocString
meta import Lean.Elab.Frontend
meta import Lean.Meta.CongrTheorems
meta import Lean.ProjFns

/-! # Source-checked explicit theorem declarations -/

open Lean Elab Command Mathlib.Elab.PriorityIndependent.ExplicitTheorems

public section

namespace ExplicitFixture

explicit_theorem
/-- Reflexivity with the supplied witness and argument. -/
pointwise.{u} {α : Type u} [w : Nonempty.{(u + 1)} α] (x : α)
    let y := x; :
    Eq.{(u + 1)} α x y := Eq.refl.{(u + 1)} α x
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
    let end_theorem_long := x; :
    ((Eq.{(u + 1)} tokenCarrier x x)) :=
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

def marker (n : Nat) : Nat := Nat.add Nat.zero n

explicit_theorem
/-- The marker leaves its input unchanged. -/
@[simp] marker_eq (n : Nat) : Eq.{1} Nat (ExplicitFixture.marker n) n :=
  Nat.zero_add n
end_theorem

example (n : Nat) : marker n = n := by simp

run_cmd
  let addCollision (name : Name) := liftCoreM <| addDecl <| .thmDecl {
    name, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro }
  withExporting (isExporting := true) do
    addCollision (.str `ExplicitFixture.marker_iff "_simp_1")
  let privateName := mkPrivateName (← getEnv) (.str `ExplicitFixture.marker_iff "_simp_2")
  withoutExporting do
    addCollision privateName

explicit_theorem
/-- Equality to the marker's input simplifies to truth. -/
@[simp] marker_iff (n : Nat) :
    Iff (Eq.{1} Nat (ExplicitFixture.marker n) n) True :=
  iff_true_intro (Eq.{1} Nat (ExplicitFixture.marker n) n) (Nat.zero_add n)
end_theorem

example (n : Nat) : marker n = n := by simp [-marker_eq]

run_cmd
  let env ← getEnv
  let some entry := (checkedTheorems env).find? (·.declaration == ``marker_iff) |
    throwError "missing simp Iff receipt"
  unless registrationOutputs? env entry == some #[``marker_iff, .str ``marker_iff "_simp_3"] do
    throwError "the simp Iff helper did not bypass both native naming collisions"
  let .forallE n type body .default := entry.type | throwError "missing explicit binder"
  let wrongBinder := { entry with type := .forallE n type body .implicit }
  if matchesRegistration env wrongBinder ||
      matchesRegistration env { entry with declaration := ``marker_eq } then
    throwError "accepted a simp helper for a different telescope or theorem"

attribute [-simp] marker_iff in
run_cmd
  let env ← getEnv
  let some entry := (checkedTheorems env).find? (·.declaration == ``marker_iff) |
    throwError "missing simp Iff receipt"
  if matchesRegistration env entry then throwError "accepted an erased simp Iff rule"

explicit_theorem @[simp]
natZeroLe (n : Nat) : Nat.le Nat.zero n :=
  Nat.zero_le n
end_theorem

example (n : Nat) : Nat.le 0 n := by simp only [natZeroLe]

run_cmd
  let env ← getEnv
  let some entry := (checkedTheorems env).find? (·.declaration == ``natZeroLe) |
    throwError "missing proposition simp receipt"
  unless registrationOutputs? env entry == some #[``natZeroLe, .str ``natZeroLe "_simp_1"] do
    throwError "the proposition simp helper was not recorded"
  let .forallE n type body .default := entry.type | throwError "missing explicit binder"
  if matchesRegistration env { entry with type := .forallE n type body .implicit } then
    throwError "accepted a proposition simp helper with a different binder"

attribute [-simp] natZeroLe in
run_cmd
  let env ← getEnv
  let some entry := (checkedTheorems env).find? (·.declaration == ``natZeroLe) |
    throwError "missing proposition simp receipt"
  if matchesRegistration env entry then throwError "accepted an erased proposition simp rule"

/-- error: priority-independent theorem: missing or inconsistent native registration -/
#guard_msgs in
explicit_theorem @[simp]
unsupportedNegatedSimp : Not False := fun h : False => h
end_theorem

/-- error: priority-independent theorem: missing or inconsistent native registration -/
#guard_msgs in
explicit_theorem @[simp]
unsupportedConjunctionSimp : And True True := And.intro True True True.intro True.intro
end_theorem

run_cmd
  let env ← getEnv
  for name in [`ExplicitFixture.unsupportedNegatedSimp, `ExplicitFixture.unsupportedConjunctionSimp] do
    unless !env.contains name && !env.contains (.str name "_simp_1") &&
        !env.contains (.str name "_simp_2") && !(checkedTheorems env).any (·.declaration == name) do
      throwError "rejected simp registration left a declaration, helper or receipt"

class HasProof : Prop where
  valid : True

abbrev ProofAlias := HasProof

explicit_instance
/-- A proof-only instance has a theorem body. -/
hasProof : ExplicitFixture.ProofAlias := ExplicitFixture.HasProof.mk True.intro end_theorem

example : HasProof := inferInstance

class RankedProof : Prop where
  valid : True

explicit_instance (priority := 10)
rankedProof : ExplicitFixture.RankedProof :=
  ExplicitFixture.RankedProof.mk True.intro
end_theorem

example : RankedProof := inferInstance

run_cmd
  let env ← getEnv
  let some entry := (checkedTheorems env).find? (·.declaration == ``rankedProof) |
    throwError "missing the ranked instance receipt"
  let some reg := entry.registration? | throwError "missing instance registration"
  unless reg.priority == 10 && matchesRegistration env entry do
    throwError "the native registration lost the written priority"
  let forged := { entry with registration? := some { reg with priority := eval_prio default } }
  if matchesRegistration env forged then throwError "accepted a different instance priority"
  let .ok source := Parser.runParserCategory env `command
    "explicit_instance (priority := 10) ranked : True := True.intro end_theorem"
    | throwError "could not parse the original priority"
  let synthetic := source.setArg 3 (source[3].setArg 3 (Syntax.mkNumLit "10"))
  if (checkedTheoremSite? synthetic).isSome || hasTrustedTheoremDispatch env synthetic then
    throwError "accepted a synthetic priority"

class HasData where
  value : Nat

class CompiledData (α : Type) where
  value : α

explicit_instance computable (priority := 200)
compiledData {_ as α : Type 0} [_ as data : Inhabited.{1} α] :
    ExplicitFixture.CompiledData α :=
  ExplicitFixture.CompiledData.mk α (Inhabited.default.{1} α data)
end_theorem

example : (inferInstance : CompiledData Nat).value = 0 := rfl

/-- info: 37 -/
#guard_msgs in
#eval (@compiledData Nat ⟨37⟩).value

run_cmd
  let env ← getEnv
  let some entry := (checkedTheorems env).find? (·.declaration == ``compiledData) |
    throwError "missing compiled instance"
  let .forallE a _ (.forallE b _ _ .instImplicit) .implicit := entry.type |
    throwError "changed implicit argument modes"
  unless a.hasMacroScopes && b.hasMacroScopes && a.eraseMacroScopes == `x &&
      b.eraseMacroScopes == `inst && !isNoncomputable env entry.declaration &&
      entry.kind == .compiledInstance && entry.registration?.any (·.priority == 200) &&
      matchesRegistration env entry do
    throwError "changed compiled instance metadata"
  if matchesRegistration env { entry with kind := .dataInstance } then
    throwError "accepted a noncomputable receipt for a compiled instance"
  let .ok source := Parser.runParserCategory env `command
    "explicit_instance computable test : HasData := HasData.mk 0 end_theorem" |
    throwError "could not parse the compiled instance"
  let token := source[1][0][0]
  for malformed in [token, mkNullNode #[token], mkNullNode #[mkNullNode #[token]]] do
    let altered := source.setArg 1 malformed
    if (declarationKind? altered).isSome || (checkedTheoremSite? altered).isSome ||
        hasTrustedTheoremDispatch env altered then
      throwError "accepted a malformed instance mode"

attribute [-instance] compiledData

class RenderFixture where
  text : String

explicit_instance unsafe
renderFixture : ExplicitFixture.RenderFixture :=
  ExplicitFixture.RenderFixture.mk " ⊗ₜ "
end_theorem

/-- info: " ⊗ₜ " -/
#guard_msgs in
#eval renderFixture.text

run_cmd
  let env ← getEnv
  let some entry := (checkedTheorems env).find? (·.declaration == ``renderFixture) |
    throwError "missing compiled renderer"
  let some (.defnInfo d) := env.checked.get.find? entry.declaration |
    throwError "missing kernel definition"
  unless d.safety == .unsafe && entry.kind == .unsafeInstance &&
      matchesRegistration env entry &&
      !matchesRegistration env { entry with kind := .compiledInstance } &&
      !matchesRegistration env { entry with
        value := mkApp (mkConst ``RenderFixture.mk) (mkStrLit "tensor") } do
    throwError "lost the renderer's safety flag or literal"

explicit_instance computable
renamedData {_ as T : Type 0} [_ as witness : Inhabited.{1} T] :
    ExplicitFixture.CompiledData T :=
  ExplicitFixture.CompiledData.mk T (Inhabited.default.{1} T witness)
end_theorem

run_cmd
  let env ← getEnv
  let some (.defnInfo a) := env.checked.get.find? ``compiledData | throwError "missing instance"
  let some (.defnInfo b) := env.checked.get.find? ``renamedData | throwError "missing renamed instance"
  unless a.type.equal b.type && a.value.equal b.value do
    throwError "local aliases escaped into the public instance"

noncomputable def noCode : Nat := Classical.choice (inferInstance : Nonempty Nat)

/--
error: failed to compile definition, consider marking it as 'noncomputable' because it depends on 'noCode', which is 'noncomputable'
-/
#guard_msgs in
explicit_instance computable uncompiled : ExplicitFixture.HasData :=
  ExplicitFixture.HasData.mk ExplicitFixture.noCode
end_theorem

run_cmd
  let env ← getEnv
  let n := `ExplicitFixture.uncompiled
  if env.contains n || Meta.isInstanceCore env n || (checkedTheorems env).any (·.declaration == n) then
    throwError "failed compilation left a declaration, registration or receipt"

/-- error: priority-independent definition: expected data -/
#guard_msgs in
explicit_instance computable badData : ExplicitFixture.HasProof :=
  ExplicitFixture.HasProof.mk True.intro
end_theorem

noncomputable instance stockData : HasData := HasData.mk Nat.zero
attribute [-instance] stockData

explicit_instance noncomputable
/-- A data instance keeps the stock noncomputable instance-reducible definition. -/
hasData : ExplicitFixture.HasData := ExplicitFixture.HasData.mk Nat.zero end_theorem

example : (inferInstance : HasData).value = 0 := rfl

run_cmd
  let env ← getEnv
  let receipts := checkedTheorems env
  for (name, attr) in [(``marker_eq, `simp), (``hasProof, `instance), (``hasData, `instance)] do
    let some entry := receipts.find? (·.declaration == name) | throwError "missing receipt"
    unless entry.registration?.any (·.attributeName == attr) && matchesRegistration env entry do
      throwError "native registration is missing"
  let some (.thmInfo proof) := env.checked.get.find? ``hasProof | throwError "missing proof instance"
  unless proof.type.isConstOf ``ProofAlias do throwError "the public class alias was unfolded"
  let some (.defnInfo stock) := env.checked.get.find? ``stockData | throwError "missing control"
  let some (.defnInfo data) := env.checked.get.find? ``hasData | throwError "missing definition"
  let .regular stockHeight := stock.hints | throwError "expected regular control"
  let .regular dataHeight := data.hints | throwError "expected regular definition"
  unless stockHeight == dataHeight && getReducibilityStatusCore env stock.name ==
      getReducibilityStatusCore env data.name && isNoncomputable env stock.name &&
      isNoncomputable env data.name && data.type.equal stock.type && data.value.equal stock.value do
    throwError "changed native definition metadata"

attribute [-simp] marker_eq in
run_cmd
  let env ← getEnv
  let some entry := (checkedTheorems env).find? (·.declaration == ``marker_eq) |
    throwError "missing simp receipt"
  if matchesRegistration env entry then throwError "accepted an erased simp rule"

attribute [-instance] hasData in
run_cmd
  let env ← getEnv
  let some entry := (checkedTheorems env).find? (·.declaration == ``hasData) |
    throwError "missing instance receipt"
  if matchesRegistration env entry then throwError "accepted an erased instance"

section

local syntax (name := alternateSimpAttr) (priority := low) "simp" : attr

/-- error: priority-independent theorem: unsupported command dispatch -/
#guard_msgs in
explicit_theorem @[simp] alternateSimp (n : Nat) : Eq.{1} Nat (ExplicitFixture.marker n) n :=
  Nat.zero_add n
end_theorem

end

/-- error: expected an instance class -/
#guard_msgs in
explicit_instance notAClass : True := True.intro end_theorem

run_cmd
  let env ← getEnv
  for n in [`ExplicitFixture.alternateSimp, `ExplicitFixture.notAClass] do
    if (env.checked.get.find? n).isSome || (checkedTheorems env).any (·.declaration == n) then
      throwError "rejected registration left a declaration or receipt"

end ExplicitFixture

namespace ExplicitFunctionFixture

explicit_theorem kernelFunext :
    Eq.{1} (∀ n : Nat, Nat) (fun _n : Nat => 1) (fun _n : Nat => Nat.succ Nat.zero) :=
  funext.{1, 1} Nat (fun _n : Nat => Nat) (fun _n : Nat => 1)
    (fun _n : Nat => Nat.succ Nat.zero) (fun _n : Nat => Eq.refl.{1} Nat 1)
end_theorem

example : (fun _ : Nat => 1) = (fun _ : Nat => Nat.succ Nat.zero) := kernelFunext

explicit_theorem dependentTelescope (all : ∀ n : Nat, Eq.{1} Nat n n) :
    Eq.{1} Nat 1 1 :=
  all 1
end_theorem

explicit_theorem implicitTelescope (all : ∀ {n : Nat}, Eq.{1} Nat n n) :
    Eq.{1} Nat 1 1 :=
  all 1
end_theorem

run_cmd
  let env ← getEnv
  let some (.thmInfo checked) := env.checked.get.find? ``kernelFunext |
    throwError "missing kernel theorem"
  let some (.thmInfo telescope) := env.checked.get.find? ``implicitTelescope |
    throwError "missing implicit telescope"
  unless telescope.type.bindingDomain!.bindingInfo! == .implicit do
    throwError "an explicitly implicit binder lost its binder annotation"
  unless (checked.value.find? (·.equal (mkRawNatLit 1))).isSome do
    throwError "literal did not retain its kernel representation"

public structure NumeralTarget where
  value : Bool

instance : OfNat NumeralTarget 1 := ⟨⟨true⟩⟩

/-- error: Application type mismatch -/
#guard_msgs (substring := true) in
explicit_theorem implicitNumeral : Eq.{1} ExplicitFunctionFixture.NumeralTarget 1 1 :=
  Eq.refl.{1} ExplicitFunctionFixture.NumeralTarget 1
end_theorem

end ExplicitFunctionFixture

namespace ExplicitExtFixture

structure Box where
  value : Nat

section

-- The stock ext callback expands the ambient default when no priority is written.
local macro_rules | `(prio| default) => `(prio| 17)

explicit_ext
/-- Equality of the contents determines equality of boxes. -/
same (x : ExplicitExtFixture.Box) (y : ExplicitExtFixture.Box)
    (h : Eq.{1} Nat (ExplicitExtFixture.Box.value x) (ExplicitExtFixture.Box.value y)) :
    Eq.{1} ExplicitExtFixture.Box x y :=
  congrArg.{1, 1} Nat ExplicitExtFixture.Box
    (ExplicitExtFixture.Box.value x) (ExplicitExtFixture.Box.value y) ExplicitExtFixture.Box.mk h
end_theorem

end

example (x y : Box) (h : x.value = y.value) : x = y := by
  ext
  exact h

run_cmd
  let env ← getEnv
  let some entry := (checkedTheorems env).find? (·.declaration == ``same) |
    throwError "no extensionality receipt"
  let some reg := entry.registration? | throwError "missing ext registration"
  unless reg.attributeName == `ext && registrationOutputs? env entry == some #[``same] &&
      !env.contains `ExplicitExtFixture.same_iff do
    throwError "expected the written extensionality theorem alone"
  if matchesRegistration env { entry with registration? := some { reg with priority := 17 } } then
    throwError "accepted an altered ext priority"
  let some keys := reg.extKeys? | throwError "missing ext index"
  let rule : Meta.Ext.ExtTheorem := { declName := ``same, keys, priority := reg.priority }
  let wrongPath := #[Meta.DiscrTree.Key.const ``Bool 0]
  for wrong in [rule, { rule with keys := wrongPath }] do
    let indexed := Meta.Ext.extExtension.modifyState env fun s =>
      { s with tree := ({} : Meta.DiscrTree Meta.Ext.ExtTheorem).insertKeyValue wrongPath wrong }
    if matchesRegistration indexed entry then throwError "accepted a misindexed ext theorem"

attribute [-ext] same in
run_cmd
  let env ← getEnv
  let some entry := (checkedTheorems env).find? (·.declaration == ``same) |
    throwError "no extensionality receipt"
  if matchesRegistration env entry then throwError "accepted an erased ext theorem"

section

@[local macro num]
private meta def changePriority : Macro := fun stx => do
  unless stx.isNatLit? == some 1000 do Macro.throwUnsupported
  return Syntax.mkNumLit "17"

/-- error: priority-independent theorem: unsupported command dispatch -/
#guard_msgs in
explicit_ext altered (x : ExplicitExtFixture.Box) (y : ExplicitExtFixture.Box)
    (h : Eq.{1} ExplicitExtFixture.Box x y) : Eq.{1} ExplicitExtFixture.Box x y := h
end_theorem

end

end ExplicitExtFixture

namespace ExplicitDefinitionFixture

abbrev nativeAbbrev (n : Nat) : Nat := Nat.succ n

explicit_abbrev
/-- A reducible, compiled public function. -/
successor (n : Nat) : Nat := Nat.succ n
end_def

explicit_def computable @[expose] protected twice (n : Nat) : Nat :=
  ExplicitDefinitionFixture.successor (ExplicitDefinitionFixture.successor n)
end_def

explicit_abbrev noncomputable chosen : Nat :=
  ExplicitFixture.noCode
end_def

/-- info: 42 -/
#guard_msgs in
#eval ExplicitDefinitionFixture.twice 40

explicit_theorem withBinding (n : Nat) :
    have m : Nat := ExplicitDefinitionFixture.successor n;
    Eq.{1} Nat m (Nat.succ n) :=
  rfl.{1} Nat (ExplicitDefinitionFixture.successor n)
end_theorem

run_cmd
  let env := (← getEnv).setExporting true
  let some (.defnInfo native) := env.find? ``nativeAbbrev | throwError "no native abbreviation"
  let some (.defnInfo abbrevInfo) := env.find? ``successor | throwError "missing abbreviation"
  let some (.defnInfo compiled) := env.find? ``ExplicitDefinitionFixture.twice |
    throwError "missing protected definition"
  unless native.hints == abbrevInfo.hints && native.value.equal abbrevInfo.value &&
      getReducibilityStatusCore env abbrevInfo.name == .reducible &&
      getReducibilityStatusCore env compiled.name == .semireducible &&
      isProtected env compiled.name && !isProtected env abbrevInfo.name do
    throwError "wrong visibility or reducibility"
  for (n, kind) in [(abbrevInfo.name, DeclarationKind.abbreviation),
      (compiled.name, .compiledDefinition)] do
    let some entry := (checkedTheorems env).find? (·.declaration == n) |
      throwError "missing compiled declaration"
    unless entry.kind == kind && matchesRegistration env entry && !isNoncomputable env n &&
        !Meta.isInstanceCore env n && entry.registration?.isNone do
      throwError "incorrect compiled declaration kind"
    for wrong in [DeclarationKind.abbreviation, .noncomputableAbbrev, .compiledDefinition,
        .compiledInstance, .exposedDefinition] do
      if wrong != kind && matchesRegistration env { entry with kind := wrong } then
        throwError "accepted a different declaration kind"
  let some chosenEntry := (checkedTheorems env).find? (·.declaration == ``chosen) |
    throwError "missing noncomputable abbreviation"
  unless chosenEntry.kind == .noncomputableAbbrev && matchesRegistration env chosenEntry &&
      isNoncomputable env ``chosen && getReducibilityStatusCore env ``chosen == .reducible &&
      !matchesRegistration env { chosenEntry with kind := .abbreviation } do
    throwError "wrong noncomputable abbreviation mode"
  let some thm := env.find? ``withBinding | throwError "missing theorem"
  let .letE _ _ value (.app (.app _ (.bvar 0)) _) true := thm.type.getForallBody |
    throwError "typed local binding was lost"
  unless value.isAppOf ``successor do throwError "wrong bound function"
  let .ok source := Parser.runParserCategory env `command
    "explicit_def computable @[expose] protected test : Nat := Nat.zero end_def" |
    throwError "could not parse the definition"
  for altered in [source.setArg 1 source[1][0], source.setArg 6 source[6][0],
      source.setArg 6 (mkNullNode #[mkAtom "protected"])] do
    if (checkedTheoremSite? altered).isSome || hasTrustedTheoremDispatch env altered then
      throwError "accepted a malformed definition mode or visibility"

/-- error: priority-independent definition: expected data -/
#guard_msgs in
explicit_abbrev badAbbrev : True := True.intro end_def

section

local syntax (priority := low) "explicit_abbrev " ident explicitBody : command

/-- error: priority-independent theorem: unsupported command dispatch -/
#guard_msgs in
explicit_abbrev ambiguous (n : Nat) : Nat := n end_def

end

@[expose] noncomputable def native (n : Nat) : Nat := Nat.succ n

explicit_def noncomputable
/-- A noncomputable function with a visible, explicitly specified body. -/
@[expose] next (n : Nat) : Nat := Nat.succ n
end_def

explicit_theorem @[simp]
next_eq (n : Nat) : Eq.{1} Nat (ExplicitDefinitionFixture.next n) (Nat.succ n) :=
  rfl.{1} Nat (ExplicitDefinitionFixture.next n)
end_theorem

example (n : Nat) : next n = Nat.succ n := by dsimp only [next_eq]

run_cmd
  let env := (← getEnv).setExporting true
  let some (.defnInfo d) := env.find? ``next | throwError "the definition is hidden"
  let some (.defnInfo original) := env.find? ``native | throwError "missing native control"
  unless d.type.equal original.type && d.value.equal original.value &&
      d.hints == original.hints && d.safety == original.safety && isNoncomputable env d.name &&
      getReducibilityStatusCore env d.name == getReducibilityStatusCore env original.name &&
      !Meta.isInstanceCore env d.name do
    throwError "wrong metadata or implementation for an exposed definition"
  let some entry := (checkedTheorems env).find? (·.declaration == d.name) |
    throwError "missing exposed definition"
  unless entry.kind == .exposedDefinition && entry.registration?.isNone &&
      matchesRegistration env entry && defeqAttr.hasTag env ``next_eq &&
      backwardDefeqAttr.hasTag env ``next_eq do
    throwError "missing definition or reflexivity evidence"
  if matchesRegistration env { entry with kind := .dataInstance } ||
      matchesRegistration env { entry with kind := .proof } ||
      matchesRegistration env { entry with value := mkConst ``Nat.zero } then
    throwError "accepted forged definition evidence"

/-- error: priority-independent definition: expected data -/
#guard_msgs in
explicit_def noncomputable @[expose] rejectedProof : True := True.intro end_def

private def secret : Nat := 3

/-- error: priority-independent theorem: an exported definition cannot use a private name -/
#guard_msgs in
explicit_def noncomputable @[expose] privateDependency : Nat :=
  private ExplicitDefinitionFixture.secret
end_def

run_cmd
  let env ← getEnv
  let rejected := [`ExplicitDefinitionFixture.rejectedProof,
    `ExplicitDefinitionFixture.privateDependency, `ExplicitDefinitionFixture.badAbbrev,
    `ExplicitDefinitionFixture.ambiguous]
  for n in rejected do
    if env.contains n || (checkedTheorems env).any (·.declaration == n) then
      throwError "rejected definition left a declaration or receipt"

explicit_def noncomputable
@[expose] nextByFix (base : Nat)
    let lt := LT.lt.{0} Nat instLTNat;
    let step := fun n : Nat => fun rec : (∀ m : Nat, (lt m n) → Nat) => Nat.add base n; :
    Nat → Nat :=
  WellFounded.Nat.fix.{1, 1} Nat (fun n : Nat => Nat) (fun n : Nat => n) step
end_def

explicit_nat_fix_eq ExplicitDefinitionFixture.nextByFix

example (base n : Nat) : nextByFix base n = Nat.add base n := by rw [nextByFix]

run_cmd
  let some #[name] ← liftTermElabM <| Meta.getEqnsFor? ``nextByFix |
    throwError "missing the one-step equation"
  unless getReducibilityStatusCore (← getEnv) ``nextByFix == .irreducible &&
      name == ``nextByFix.eq_1 &&
      (← liftTermElabM <| Meta.getUnfoldEqnFor? ``nextByFix) == some ``nextByFix.eq_def do
    throwError "wrong native equations"

/-- error: expected a fresh explicit natural-number recursion with the identity measure -/
#guard_msgs in
explicit_nat_fix_eq ExplicitDefinitionFixture.nextByFix

/-- error: expected a fresh explicit natural-number recursion with the identity measure -/
#guard_msgs in
explicit_nat_fix_eq ExplicitDefinitionFixture.next

end ExplicitDefinitionFixture

namespace ExplicitLawFixture

explicit_class (iff := witness_iff) Witness (p : Prop) : Prop where
  ok : p
end_class

-- Exercise lazy congruence generation before this module has been imported by a consumer.
#guard_msgs (drop info) in
#check Witness.hcongr_1

#guard_msgs (drop info) in
#check Witness.mk.hcongr_1

class Measure (α : Type) where
  read : α → Nat

instance first : Measure Nat := ⟨fun _ => 0⟩
instance (priority := 1100) second : Measure Nat := ⟨fun _ => 1⟩

explicit_class
/-- Two specified measurements agree on every input. -/
(iff := agreement_iff)
Agreement (α : Type 0) [left : ExplicitLawFixture.Measure α] [right : ExplicitLawFixture.Measure α]
    let read := ExplicitLawFixture.Measure.read α; : Prop where
  /-- Agreement at an individual input. -/
  protected same : ∀ x : α, Eq.{1} Nat (read left x) (read right x)
end_class

example : @Agreement Nat first first := @Agreement.mk Nat first first (fun _ => rfl)
example (h : @Agreement Nat first second) : False := Nat.zero_ne_one (@Agreement.same Nat
  first second h 0)
example (h : @Agreement Nat second first) : False :=
  Nat.zero_ne_one ((@agreement_iff Nat second first).mp h 0).symm

attribute [local instance 2000] first in
example (h : @Agreement Nat first second) : False :=
  Nat.zero_ne_one ((@agreement_iff Nat first second).mp h 0)

/-- error: priority-independent class: expected a proof field -/
#guard_msgs in
explicit_class (iff := badData_iff) BadData : Prop where
  data : Nat
end_class

/-- error: priority-independent class: instance parameter must have a class head -/
#guard_msgs in
explicit_class (iff := badParam_iff) BadParam [x : Nat] : Prop where
  valid : True
end_class

/-- error: `ExplicitLawFixture.agreement_iff` has already been declared -/
#guard_msgs in
explicit_class (iff := agreement_iff) Reuse : Prop where
  law : True
end_class

section

@[local command_elab Mathlib.Elab.PriorityIndependent.ExplicitTheorems.explicitLaw]
private meta def otherLaw : CommandElab := fun _ => throwUnsupportedSyntax

/-- error: priority-independent class: unsupported command dispatch -/
#guard_msgs in
explicit_class (iff := shadow_iff) Shadow : Prop where
  law : True
end_class

end

run_cmd
  let env ← getEnv
  for name in [`BadData, `BadParam, `Reuse, `Shadow] do
    if env.contains (`ExplicitLawFixture ++ name) then throwError "rejected class was retained"
  let some (.inductInfo info) := env.find? ``Agreement | throwError "missing class"
  let instanceBinder := info.type.bindingBody!
  unless instanceBinder.bindingName!.hasMacroScopes &&
      instanceBinder.bindingBody!.bindingName!.hasMacroScopes do
    throwError "internal aliases changed the public binder names"

end ExplicitLawFixture

private meta def checkLawReceipt : CommandElabM Unit := do
  let input := Parser.mkInputContext
    "explicit_class (iff := assertion_iff) Assertion (p : Prop) : Prop where ok : p end_class"
    "<law fixture>"
  let opts := Elab.async.set (← getOptions) false
  let action : Frontend.FrontendM Unit := do
    let before ← Frontend.getCommandState
    let scope := before.scopes.head!
    let pmctx : Parser.ParserModuleContext :=
      ⟨before.env, scope.opts, scope.currNamespace, scope.openDecls⟩
    if ← Frontend.processCommand then throw <| IO.userError "missing law"
    let stx := (← get).commands.back!
    let after ← Frontend.getCommandState
    if let some err := after.messages.toArray.find? (·.severity == .error) then
      throw <| IO.userError (← err.toString)
    let env := after.env
    let outputs := verifiedLawOutputs? input pmctx stx env
    let expected := #[`Assertion, `Assertion.mk, `Assertion.rec, `Assertion.recOn,
      `Assertion.casesOn, `Assertion.mk._flat_ctor, `Assertion.ok, `assertion_iff]
    unless outputs == some expected do throw <| IO.userError "incomplete law receipt"
    let changed := Parser.mkInputContext (input.inputString ++ " ") "<law fixture>"
    let wrongOpts := { pmctx with options := pmctx.options.setBool `pp.all true }
    let forged := addProjectionFnInfo env `Assertion.ok ``Nat.succ 0 0 false
    if (verifiedLawOutputs? changed pmctx stx env).isSome ||
        (verifiedLawOutputs? input wrongOpts stx env).isSome ||
        (verifiedLawOutputs? input pmctx stx forged).isSome ||
        (verifiedLawOutputs? input pmctx stx before.env).isSome then
      throw <| IO.userError "accepted a missing or borrowed law receipt"
  let initial := Command.mkState (← getEnv) {} opts
  let commandState := { initial with scopes := initial.scopes.modifyHead fun s =>
    { s with isPublic := true } }
  discard <| action.run ⟨input⟩ |>.run { commandState, parserState := {}, cmdPos := 0 }

run_cmd checkLawReceipt

namespace ExplicitProtectedFixture

@[irreducible] def frozenZero : Nat := Nat.zero
@[irreducible] def frozenTrue : Prop := True

explicit_theorem @[simp] protected rewriteZero :
    Eq.{1} Nat ExplicitProtectedFixture.frozenZero Nat.zero :=
  Eq.refl.{1} Nat Nat.zero
end_theorem

explicit_theorem @[simp] protected rewriteTrue : Iff ExplicitProtectedFixture.frozenTrue True :=
  Iff.rfl True
end_theorem

explicit_theorem visible : True := True.intro end_theorem

/-- error: priority-independent theorem: proof has a different type -/
#guard_msgs in
explicit_theorem @[simp] protected rejected : False := True.intro end_theorem

run_cmd
  let env ← getEnv
  let entries := checkedTheorems env
  unless isProtected env ``ExplicitProtectedFixture.rewriteZero &&
      isProtected env ``ExplicitProtectedFixture.rewriteTrue &&
      !isProtected env ``visible && !isProtected env `ExplicitProtectedFixture.rejected do
    throwError "wrong protected metadata or rollback"
  let some equality := entries.find? (·.declaration == ``ExplicitProtectedFixture.rewriteZero) |
    throwError "missing protected equality receipt"
  unless registrationOutputs? env equality == some #[equality.declaration] do
    throwError "wrong direct simp output"
  let some iffRule := entries.find? (·.declaration == ``ExplicitProtectedFixture.rewriteTrue) |
    throwError "missing protected Iff receipt"
  let some #[origin, helper] := registrationOutputs? env iffRule | throwError "missing Iff helper"
  unless origin == iffRule.declaration && origin.isPrefixOf helper do
    throwError "wrong native Iff helper"
  let .ok source := Parser.runParserCategory env `command
    "explicit_theorem protected marked : True := True.intro end_theorem"
    | throwError "could not parse the original source"
  unless (checkedTheoremSite? source).isSome && requestsProtection source do
    throwError "original protected token was rejected"
  let synthetic := source.setArg 3 (mkNullNode #[mkAtom "protected"])
  if (checkedTheoremSite? synthetic).isSome || hasTrustedTheoremDispatch env synthetic then
    throwError "synthetic protected token was accepted"

end ExplicitProtectedFixture

section

open ExplicitProtectedFixture

/-- error: Unknown identifier `rewriteZero` -/
#guard_msgs in
#check rewriteZero

example : True := visible
example : ExplicitProtectedFixture.frozenZero = 0 := ExplicitProtectedFixture.rewriteZero
example : ExplicitProtectedFixture.frozenZero = 0 := by simp
example : ExplicitProtectedFixture.frozenTrue := by simp

end

/-- error: protected declarations must be in a namespace -/
#guard_msgs in
explicit_theorem protected rootRejected : True := True.intro end_theorem

run_cmd
  if isProtected (← getEnv) `rootRejected then throwError "failed root registration was retained"
