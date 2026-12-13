/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Mathlib.Tactic.Translate.PriorityIndependent
public import Mathlib.Order.Basic

/-! # Source producer receipts for dual translations -/

open Lean Elab Command Frontend Mathlib.Elab.PriorityIndependent

private meta def checkTranslation (source : String) (expected : Option (Array Name)) :
    CommandElabM Unit := do
  let input := Parser.mkInputContext source "<translation producer>"
  let opts := (Elab.async.set (← getOptions) false).setBool `linter.overlappingInstances false
  let opts := opts.setBool `linter.translateGenerateName false
  let run : FrontendM Unit := do
    repeat
      let before ← getCommandState
      let initial := (← get).parserState
      let done ← processCommand
      let stx := (← get).commands.back!
      let after ← getCommandState
      if let some err := (Producer.commandErrors after)[0]? then
        throw <| IO.userError (← err.toString)
      if done then throw <| IO.userError "missing translation test declaration"
      unless stx.isOfKind ``Parser.Command.declaration do continue
      let obs ← IO.ofExcept <| Producer.observe stx before.env after.env
      let check := fun after obs => runCommandElabM <|
        Translations.verifyToDual? input initial stx before after obs
      let records ← check after obs
      unless records.map (·.map (·.declName)) == expected do
        throw <| IO.userError s!"wrong receipts: {toJson records}"
      if let some entries := records then
        unless entries.all (·.site == obs.site) do throw <| IO.userError "wrong producer site"
        unless after.env.isImportedConst ``Pi.instHNot do
          throw <| IO.userError "missing independent downstream candidate"
        let missing := { after with infoState := { after.infoState with trees := {} } }
        if (← check missing obs).isSome then
          throw <| IO.userError "accepted missing invocation evidence"
        let forged := { obs with outputs := obs.outputs.push ``Pi.instHNot }
        if (← check after forged).isSome then
          throw <| IO.userError "accepted an imported candidate as a producer output"
        let badSite := { obs with site := { obs.site with startByte := obs.site.startByte + 1 } }
        if (← check after badSite).isSome then
          throw <| IO.userError "accepted the wrong source position"
        if let some first := entries[0]? then
          let translations := Mathlib.Tactic.ToDual.data.translations
          let corrupt := translations.addEntry after.env (first.declName, { translation := `Nat })
          if (← check { after with env := corrupt } obs).isSome then
            throw <| IO.userError "accepted contradictory translation metadata"
          if entries.size > 1 then
            IO.ofExcept <| obs.checkRecords entries
            if (obs.checkRecords (entries.eraseIdx! 1)).isOk then
              throw <| IO.userError "accepted an omitted generated declaration"
      break
  let state := { Command.mkState (← getEnv) {} opts with infoState := { enabled := true } }
  discard <| run.run ⟨input⟩ |>.run { commandState := state, parserState := {}, cmdPos := 0 }

run_cmd do
  checkTranslation r#"
    public section
    universe u v
    variable {ι : Type u} {π : ι → Type v}
    @[to_dual generatedHNot]
    instance ReceiptFixture.writtenCompl [∀ i, Compl (π i)] : Compl (∀ i, π i) :=
      ⟨fun x i ↦ (x i)ᶜ⟩
  "# (some #[`ReceiptFixture.writtenCompl, `ReceiptFixture.generatedHNot,
    `ReceiptFixture.writtenCompl.eq_1, `ReceiptFixture.generatedHNot.eq_1])
  checkTranslation r#"
    public section
    @[to_dual self (reorder := first second)]
    abbrev ReceiptFixture.selfControl (first second : Nat) : Nat := first + second
  "# (some #[`ReceiptFixture.selfControl])
  checkTranslation r#"
    public section
    @[to_dual self (reorder := first second)]
    private abbrev hiddenControl (first second : Nat) : Nat := first + second
  "# none


private meta def checkSelfAttribute (source : String) (expected : Bool) : CommandElabM Unit := do
  let input := Parser.mkInputContext source "<standalone dual attribute>"
  let opts := Elab.async.set (← getOptions) false
  let opts := opts.setBool `linter.translateRedundant false
    |>.setBool `linter.translateReorder false
  let visit : FrontendM Unit := do
    repeat
      let before ← getCommandState
      let initial := (← get).parserState
      if ← processCommand then throw <| IO.userError "missing standalone attribute"
      let stx := (← get).commands.back!
      let after ← getCommandState
      if let some err := (Producer.commandErrors after)[0]? then
        throw <| IO.userError (← err.toString)
      unless stx.isOfKind ``Parser.Command.«attribute» || stx.isOfKind ``Parser.Command.«in» do
        continue
      let observation ← IO.ofExcept <| Producer.observe stx before.env after.env
      let check := fun state => runCommandElabM <|
        Translations.isCheckedToDualSelfAttribute input initial stx before state observation
      unless (← check after) == expected do
        throw <| IO.userError "wrong standalone dual attribute classification"
      if expected then
        let missing := { after with infoState := { after.infoState with trees := {} } }
        if ← check missing then throw <| IO.userError "accepted missing native attribute evidence"
        if ← check { after with env := before.env } then
          throw <| IO.userError "accepted missing translation metadata"
      break
  let state := { Command.mkState (← getEnv) {} opts with infoState := { enabled := true } }
  discard <| visit.run ⟨input⟩ |>.run { commandState := state, parserState := {}, cmdPos := 0 }

run_cmd do
  checkSelfAttribute r#"
    public section
    abbrev ReceiptFixture.firstSelf (first : Nat) : Nat := first
    abbrev ReceiptFixture.secondSelf (second : Nat) : Nat := second
    attribute [to_dual self] ReceiptFixture.firstSelf ReceiptFixture.secondSelf
  "# true
  checkSelfAttribute r#"
    public section
    abbrev ReceiptFixture.nestedSelf (map : (x y : Nat) → Nat) : Nat := map 0 0
    attribute [to_dual self (reorder := map (x y))] ReceiptFixture.nestedSelf
  "# true
  checkSelfAttribute r#"
    public section
    abbrev ReceiptFixture.wrappedSelf (first : Nat) : Nat := first
    set_option pp.universes true in attribute [to_dual self] ReceiptFixture.wrappedSelf
  "# false

section

local syntax (priority := low) "to_dual" " self" : attr

run_cmd do
  checkSelfAttribute r#"
    public section
    abbrev ReceiptFixture.competingSelf (first : Nat) : Nat := first
    attribute [to_dual self] ReceiptFixture.competingSelf
  "# false

end

private meta def checkNoneAttribute (source : String) (expected : Option Name) :
    CommandElabM Unit := do
  let input := Parser.mkInputContext source "<standalone dual theorem>"
  let opts := (Elab.async.set (← getOptions) false).setBool `linter.translateRedundant false
  let visit : FrontendM Unit := do
    repeat
      let before ← getCommandState
      let initial := (← get).parserState
      if ← processCommand then throw <| IO.userError "missing standalone theorem translation"
      let stx := (← get).commands.back!
      let after ← getCommandState
      if let some err := (Producer.commandErrors after)[0]? then
        throw <| IO.userError (← err.toString)
      unless stx.isOfKind ``Parser.Command.«attribute» || stx.isOfKind ``Parser.Command.«in» do
        continue
      let observation ← IO.ofExcept <| Producer.observe stx before.env after.env
      let check := fun state obs => runCommandElabM <|
        Translations.verifyToDualNoneAttribute? input initial stx before state obs
      let receipt ← check after observation
      unless receipt.map (·.map (·.declName)) == expected.map (#[·]) do
        throw <| IO.userError s!"wrong standalone theorem translation receipt: {toJson receipt}"
      if let some tgt := expected then
        let some records := receipt | throw <| IO.userError "missing generated producer"
        IO.ofExcept <| observation.checkRecords records
        let erased := { after with infoState := { after.infoState with trees := {} } }
        if (← check erased observation).isSome ||
            (← check after { observation with outputs := #[] }).isSome then
          throw <| IO.userError "accepted missing invocation evidence or generated theorem"
        let translations := Mathlib.Tactic.ToDual.data.translations
        let other := translations.addEntry after.env (tgt, { translation := `Nat })
        if (← check { after with env := other } observation).isSome then
          throw <| IO.userError "accepted an incorrect reverse translation"
        let extra := translations.addEntry after.env
          (`missingTranslationProof, { translation := tgt })
        if (← check { after with env := extra } observation).isSome then
          throw <| IO.userError "accepted an unrelated translation entry"
        let range? ← runCommandElabM (findDeclarationRanges? tgt)
        let some range := range? | throw <| IO.userError "missing generated theorem range"
        let corruptRange := { range with selectionRange := range.range }
        let corrupt := declRangeExt.insert after.env tgt corruptRange
        if (← check { after with env := corrupt } observation).isSome then
          throw <| IO.userError "accepted an incorrect generated theorem selection"
      break
  let state := { Command.mkState (← getEnv) {} opts with infoState := { enabled := true } }
  discard <| visit.run ⟨input⟩ |>.run { commandState := state, parserState := {}, cmdPos := 0 }

run_cmd do
  checkNoneAttribute r#"
    public section
    namespace ReceiptFixture
    public theorem generatedNone {A : Type} [leA : LE A] (a b : A)
        (h : @LE.le A leA a b) : @LE.le A leA a b := h
    attribute [to_dual none] ReceiptFixture.generatedNone
  "# (some `ReceiptFixture.generatedNone._to_dual_1)
  checkNoneAttribute r#"
    public section
    def ReceiptFixture.generatedNoneDef (a : Nat) : Nat := a
    attribute [to_dual none] ReceiptFixture.generatedNoneDef
  "# none
  checkNoneAttribute r#"
    public section
    theorem ReceiptFixture.generatedNoneWrapped (P : Prop) (proof : P) : P := proof
    set_option pp.universes true in attribute [to_dual none] ReceiptFixture.generatedNoneWrapped
  "# none

section

local syntax (priority := low) "to_dual" " none" : attr

run_cmd do
  checkNoneAttribute r#"
    public section
    theorem ReceiptFixture.competingNone (P : Prop) (proof : P) : P := proof
    attribute [to_dual none] ReceiptFixture.competingNone
  "# Option.none

end
