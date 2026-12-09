/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Mathlib.Lean.Elab.PriorityIndependent.Aliases
public meta import Mathlib.Tactic.Translate.PriorityIndependent
public import Mathlib.Order.Basic

/-! # Priority-independence checks for alias commands -/

open Lean Elab Command
open Mathlib.Elab.PriorityIndependent

public section

theorem aliasProducerIff (p q : Prop) : (p ∧ q) ↔ (q ∧ p) := and_comm

def aliasProducerDef.{u} (α : Type u) (x : α) : α := x

alias aliasProducerPrior := aliasProducerIff

private theorem aliasProducerPrivate : True := True.intro

end

private meta def checkAlias (source : String) (expected : Option (Array Name)) :
    CommandElabM Unit := do
  let input := Parser.mkInputContext source "<alias producer>"
  let opts := Elab.async.set (← getOptions) false
  let replay : Frontend.FrontendM Unit := do
    repeat
      let before ← Frontend.getCommandState
      let initial ← Frontend.getParserState
      let done ← Frontend.processCommand
      let stx := (← get).commands.back!
      let after ← Frontend.getCommandState
      if let some msg := (Producer.commandErrors after)[0]? then
        throw <| IO.userError (← msg.toString)
      if done then throw <| IO.userError "missing alias fixture command"
      unless stx.isOfKind `Batteries.Tactic.Alias.alias ||
          stx.isOfKind `Batteries.Tactic.Alias.aliasLR do continue
      let obs ← IO.ofExcept <| Producer.observe stx before.env after.env
      let check := fun (result : Command.State) (observed : Producer.Observation) =>
        Frontend.runCommandElabM do
          let plain ← Aliases.verifyAlias? input initial stx before result observed
          if plain.isSome then return plain
          Translations.verifyDualAlias? input initial stx before result observed
      let receipt ← check after obs
      unless receipt.map (·.map (·.declName)) == expected do
        throw <| IO.userError s!"wrong alias receipt for {source}"
      if let some keys := receipt then
        let wrongRange := { obs with site := { obs.site with startByte := obs.site.startByte + 1 } }
        if (← check after wrongRange).isSome then
          throw <| IO.userError "accepted an alias at the wrong source span"
        let missing := { after with infoState := { after.infoState with trees := {} } }
        if (← check missing obs).isSome then
          throw <| IO.userError "accepted an alias without its native handler occurrence"
        for key in keys do
          let wrongEnv ← Frontend.runCommandElabM <| withEnv after.env do
            let some info ← Batteries.Tactic.Alias.getAliasInfo? key.declName |
              throwError "missing alias metadata"
            let wrong := match info with
              | .reverse name => Batteries.Tactic.Alias.AliasInfo.forward name
              | .plain name | .forward name => .reverse name
            Batteries.Tactic.Alias.setAliasInfo wrong key.declName
            getEnv
          if (← check { after with env := wrongEnv } obs).isSome then
            throw <| IO.userError "accepted incorrect direct alias metadata"
          if let some info := Linter.deprecatedAttr.getParam? after.env key.declName then
            for wrong in #[{ info with since? := some "2026-12-08" },
                { info with newName? := some `aliasProducerDef }] do
              let wrongEnv := Linter.deprecatedAttr.ext.addEntry after.env (key.declName, wrong)
              if (← check { after with env := wrongEnv } obs).isSome then
                throw <| IO.userError "accepted incorrect deprecation metadata"
          let data := Mathlib.Tactic.ToDual.data
          let translation := Mathlib.Tactic.Translate.findTranslation? after.env data key.declName
          if let some info := translation then
            let wrong := { info with translation := `foreignAliasOutput }
            let wrongEnv := data.translations.addEntry after.env (key.declName, wrong)
            if (← check { after with env := wrongEnv } obs).isSome then
              throw <| IO.userError "accepted incorrect dual translation metadata"
        let extraEnv ← Frontend.runCommandElabM <| withEnv after.env do
          liftCoreM <| addDecl <| .thmDecl {
            name := `foreignAliasOutput, levelParams := [], type := mkConst ``True,
            value := mkConst ``True.intro }
          getEnv
        let extra ← IO.ofExcept <| Producer.observe stx before.env extraEnv
        if (← check { after with env := extraEnv } extra).isSome then
          throw <| IO.userError "accepted an unaccounted alias output"
      break
  let initial := { Command.mkState (← getEnv) {} opts with infoState := { enabled := true } }
  discard <| replay.run ⟨input⟩ |>.run { commandState := initial, parserState := {}, cmdPos := 0 }

run_cmd do
  checkAlias "public section\nalias plainFixture := aliasProducerPrior" (some #[`plainFixture])
  checkAlias "public section\nalias defFixture := aliasProducerDef" (some #[`defFixture])
  checkAlias "public section\nalias privateTargetFixture := aliasProducerPrivate"
    (some #[`privateTargetFixture])
  checkAlias "public section\nalias ⟨fwd, rev⟩ := aliasProducerIff" (some #[`fwd, `rev])
  checkAlias "public section\nalias ⟨_, reverseOnly⟩ := aliasProducerIff" (some #[`reverseOnly])
  checkAlias "public section\nalias ⟨forwardOnly, _⟩ := aliasProducerIff" (some #[`forwardOnly])
  checkAlias "public section\nalias ⟨_, _⟩ := aliasProducerIff" (some #[])
  checkAlias "namespace TestAlias\nalias secret := aliasProducerIff"
    (some #[mkPrivateName (← getEnv) `TestAlias.secret])
  checkAlias "public section\nnamespace TestAlias\nalias _root_.rootFixture := aliasProducerIff"
    (some #[`rootFixture])
  checkAlias "private alias modifiedFixture := aliasProducerIff" none
  checkAlias "@[inline] alias attributedFixture := aliasProducerDef" none
  checkAlias "public section\n@[deprecated (since := \"2026-12-10\")] \
    alias deprecatedPlain := aliasProducerPrior" (some #[`deprecatedPlain])
  checkAlias "public section\n@[deprecated (since := \"2026-12-10\")] \
    alias ⟨_, deprecatedReverse⟩ := aliasProducerIff" (some #[`deprecatedReverse])
  checkAlias "public section\n@[deprecated (since := \"2026-12-10\"), inline] \
    alias extraAttribute := aliasProducerDef" none
  checkAlias "public section\n@[deprecated aliasProducerIff (since := \"2026-12-10\")] \
    alias explicitReplacement := aliasProducerIff" none
  checkAlias "public section\n@[to_dual aliasProducerDual] \
    alias aliasProducerTranslated := le_of_le_of_eq"
    (some #[`aliasProducerTranslated, `aliasProducerDual])
  checkAlias "public section\n@[to_dual self] alias aliasProducerSelf := LT.lt.le"
    (some #[`aliasProducerSelf])
  checkAlias "public section\n@[to_dual (reorder := hab hbc) AliasTest.reorderedDual] \
    alias AliasTest.reordered := strongLT_of_strongLT_of_le"
    (some #[`AliasTest.reordered, `AliasTest.reorderedDual])
  checkAlias "public section\n@[to_dual (attr := simp) aliasProducerExtraDual] \
    alias aliasProducerExtra := le_of_le_of_eq" none
  checkAlias "public section\n@[to_dual existing aliasProducerIff] \
    alias aliasProducerExisting := aliasProducerPrior" none

section

local syntax (priority := low) "alias " ident " := " ident : command
run_cmd checkAlias "alias contestedParser := aliasProducerIff" none

end

section

local syntax (priority := low) "deprecated" "(" "since" " := " str ")" : attr
run_cmd checkAlias "@[deprecated (since := \"2026-12-10\")] \
  alias contestedAttribute := aliasProducerIff" none

end

private meta def genericDeprecation : Parser.Parser where
  fn := Parser.evalParserConst `Lean.deprecated

@[combinator_formatter genericDeprecation] private meta def genericDeprecation.formatter :=
  PrettyPrinter.Formatter.categoryFormatter `attr

@[combinator_parenthesizer genericDeprecation] private meta def genericDeprecation.parenthesizer :=
  PrettyPrinter.Parenthesizer.parenthesizeCategoryCore `attr 0

section

local syntax (priority := low) genericDeprecation : attr
run_cmd checkAlias "@[deprecated (since := \"2026-12-10\")] \
  alias contestedGenericAttribute := aliasProducerIff" none

end

private meta def declineAlias : CommandElab := fun _ => throwUnsupportedSyntax

section

attribute [local command_elab Batteries.Tactic.Alias.alias] declineAlias
run_cmd checkAlias "alias contestedHandler := aliasProducerIff" none

end
