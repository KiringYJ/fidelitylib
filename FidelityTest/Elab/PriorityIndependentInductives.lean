/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Mathlib.Lean.Elab.PriorityIndependent.Inductives
meta import Mathlib.Tactic.MkIffOfInductiveProp
meta import Lean.DeclarationRange
meta import Lean.ProjFns

/-! # Native inductive, structure, and class provenance -/

open Lean Elab Command Mathlib.Elab.PriorityIndependent.Producer

private meta def checkReceipts (source : String) (expected : Array Name) : CommandElabM Unit := do
  let input := Parser.mkInputContext source "<inductive producer>"
  let opts := Elab.async.set (← getOptions) false
  let run : Frontend.FrontendM Unit := do
    let before ← Frontend.getCommandState
    let scope := before.scopes.head!
    let pmctx : Parser.ParserModuleContext :=
      ⟨before.env, scope.opts, scope.currNamespace, scope.openDecls⟩
    if ← Frontend.processCommand then throw <| IO.userError "missing inductive command"
    let stx := (← get).commands.back!
    let after ← Frontend.getCommandState
    if let some msg := (commandErrors after)[0]? then throw <| IO.userError (← msg.toString)
    let obs ← IO.ofExcept <| observe stx before.env after.env
    let collect := fun input' state (observation : Observation) => observation.receipts <$>
      Frontend.runCommandElabM (authoredInductiveNames input' pmctx stx state observation)
    let keys ← collect input after obs
    unless keys.map (·.declName) == expected.qsort Name.quickLt &&
        keys.all (·.site == obs.site) do
      throw <| IO.userError s!"wrong producer receipts for {source}: {toJson keys}"
    if let some primary := expected[0]? then
      let recursor := mkRecName primary
      let recOn := mkRecOnName primary
      let casesOn := mkCasesOnName primary
      let ctorIdx := mkCtorIdxName primary
      let iffName := primary.decapitalize.appendAfter "_iff"
      let noConfusion := primary.str "noConfusion"
      let noConfusionType := primary.str "noConfusionType"
      let isNoConfusionOutput := fun (name : Name) =>
        name == noConfusionType || (name matches .str _ "noConfusion")
      let isInjectivityOutput := fun (name : Name) =>
        name == primary ++ `mk.inj || name == primary ++ `mk.injEq
      let isSizeOfOutput := fun (name : Name) =>
        name == primary ++ `_sizeOf_1 || name == primary ++ `_sizeOf_inst ||
          name == primary ++ `mk.sizeOf_spec
      let usesCases := fun name =>
        isNoConfusionOutput name || isInjectivityOutput name || isSizeOfOutput name
      let isInheritedDefault := fun (name : Name) => name matches .str _ "_inherited_default"
      if let some defaultFn := expected.find? isInheritedDefault then
        let withoutDefault := { obs with outputs := obs.outputs.filter (· != defaultFn) }
        let remaining := (expected.filter (· != defaultFn)).qsort Name.quickLt
        let altered ← Frontend.runCommandElabM <| withEnv after.env do
          setReducibilityStatus defaultFn .reducible
          return { after with env := ← getEnv }
        unless (← collect input after withoutDefault).map (·.declName) == remaining &&
            (← collect input altered obs).map (·.declName) == remaining do
          throw <| IO.userError "accepted missing or altered inherited default evidence"
      unless obs.outputs.contains recOn && obs.outputs.contains casesOn do
        throw <| IO.userError "missing native recursor wrappers"
      let withoutRecursor := { obs with outputs := obs.outputs.filter (· != recursor) }
      let other := expected.filter fun name =>
        name != recursor && name != recOn && name != casesOn && name != ctorIdx &&
          name != iffName && !usesCases name
      unless (← collect input after withoutRecursor).map (·.declName) == other.qsort Name.quickLt do
        throw <| IO.userError "credited wrappers without an observed kernel recursor"
      let withoutCases := { obs with outputs := obs.outputs.filter (· != casesOn) }
      let independent := expected.filter fun name =>
        name != casesOn && name != ctorIdx && name != iffName && !usesCases name
      unless (← collect input after withoutCases).map (·.declName) ==
          independent.qsort Name.quickLt do
        throw <| IO.userError "credited a constructor index without its casesOn producer"
      let disabled := { pmctx with options := pmctx.options.setBool `genCtorIdx false }
      let noIndex ← Frontend.runCommandElabM <|
        authoredInductiveNames input disabled stx after obs
      unless noIndex == (expected.filter (· != ctorIdx)).qsort Name.quickLt do
        throw <| IO.userError "credited a constructor index under different generation options"
      let differentMetadata ← Frontend.runCommandElabM <| withEnv after.env do
        setReducibilityStatus casesOn .irreducible
        getEnv
      unless (← collect input { after with env := differentMetadata } obs).map (·.declName) ==
          independent.qsort Name.quickLt do
        throw <| IO.userError "accepted different wrapper metadata"
      if expected.contains noConfusion then
        let badMetadata := markNoConfusion after.env noConfusion (.regular 0 0 0)
        let receipts ← collect input { after with env := badMetadata } obs
        unless receipts.map (·.declName) ==
            (expected.filter fun n => !isNoConfusionOutput n && !isInjectivityOutput n).qsort
              Name.quickLt do
          throw <| IO.userError "accepted different no-confusion metadata"
      let flags := #[(`genSizeOf, isSizeOfOutput), (`genInjectivity, isInjectivityOutput)]
      for (option, excluded) in flags do
        if expected.any excluded then
          let disabled := { pmctx with options := pmctx.options.setBool option false }
          let names ← Frontend.runCommandElabM <|
            authoredInductiveNames input disabled stx after obs
          unless names == (expected.filter (!excluded ·)).qsort Name.quickLt do
            throw <| IO.userError s!"credited a helper under different {option} options"
      if let some auto := expected.find? (· matches .str _ "_autoParam") then
        let absent := { obs with outputs := obs.outputs.filter (· != auto) }
        unless (← collect input after absent).map (·.declName) ==
            (expected.filter fun n => n != auto && !usesCases n).qsort Name.quickLt do
          throw <| IO.userError "replayed auxiliaries with unverified autoParam syntax"
        let projection := auto.getPrefix
        let differentProjection := { after with
          env := addProjectionFnInfo after.env projection ``Nat.succ 0 0 false }
        unless (← collect input differentProjection obs).map (·.declName) ==
            (expected.filter fun n => n != auto && n != projection && !usesCases n).qsort
              Name.quickLt do
          throw <| IO.userError "accepted syntax linked to a different constructor field"
      let sizeInst := primary ++ `_sizeOf_inst
      let sizeSpec := primary ++ `mk.sizeOf_spec
      if expected.contains sizeInst then
        let suppressed ← Frontend.runCommandElabM <| withEnv after.env do
          liftCoreM <| Attribute.erase sizeInst `instance
          return { after with env := ← getEnv }
        unless (← collect input suppressed obs).map (·.declName) ==
            (expected.filter fun n => n != sizeInst && n != sizeSpec).qsort Name.quickLt do
          throw <| IO.userError "accepted an erased sizeOf instance"
      let injEq := primary ++ `mk.injEq
      if expected.contains injEq then
        let suppressed ← Frontend.runCommandElabM <| withEnv after.env do
          liftCoreM <| Attribute.erase injEq `simp
          return { after with env := ← getEnv }
        unless (← collect input suppressed obs).map (·.declName) ==
            (expected.filter (· != injEq)).qsort Name.quickLt do
          throw <| IO.userError "accepted an erased injectivity simp rule"
      let missing := { after with infoState := { after.infoState with trees := {} } }
      let wrongSite := { obs with site := { obs.site with startByte := obs.site.startByte + 1 } }
      let wrongInput := Parser.mkInputContext (source ++ "\n/- borrowed -/") "<inductive producer>"
      let withoutPrimary := { obs with outputs := obs.outputs.filter (· != primary) }
      unless (← collect input missing obs).isEmpty &&
          (← collect input after wrongSite).isEmpty &&
          (← collect wrongInput after obs).isEmpty &&
          (← collect input after withoutPrimary).isEmpty do
        throw <| IO.userError "accepted missing or borrowed primary evidence"
      let ranges? ← Frontend.runCommandElabM (Lean.findDeclarationRanges? primary)
      let some ranges := ranges? | throw <| IO.userError "missing primary ranges"
      let borrowedRange := { ranges with selectionRange := ranges.range }
      let withBorrowedRange :=
        { after with env := declRangeExt.insert after.env primary borrowedRange }
      unless (← collect input withBorrowedRange obs).isEmpty do
        throw <| IO.userError "accepted different declaration ranges"
      if expected.contains iffName then
        let wrong := { after with env := declRangeExt.insert after.env iffName ranges }
        unless (← collect input wrong obs).map (·.declName) ==
            (expected.filter (· != iffName)).qsort Name.quickLt do
          throw <| IO.userError "accepted an iff result with the class's range"
      let some sibling := expected[1]? | throw <| IO.userError "missing associated output fixture"
      let amended := { obs with
        outputs := ((obs.outputs.filter (· != sibling)).push ``Nat.succ).push primary }
      let flat := mkFlatCtorOfStructCtorName sibling
      let retained := expected.filter fun name =>
        name != sibling && name != flat && name != iffName && !isInheritedDefault name &&
          !((usesCases name || name matches .str _ "_autoParam") &&
            expected.contains (sibling.str "noConfusion"))
      unless (← collect input after amended).map (·.declName) == retained.qsort Name.quickLt do
        throw <| IO.userError "accepted an imported output or filled a missing output"
      if let some projection := expected.find? (after.env.isProjectionFn ·) then
        let patched := { after with
          env := addProjectionFnInfo after.env projection ``Nat.succ 0 0 false }
        let reliesOnProjection := (getStructureInfo? after.env primary).any
          (!·.parentInfo.isEmpty)
        unless (← collect input patched obs).map (·.declName) ==
            (expected.filter fun name =>
              name != projection &&
                !(reliesOnProjection && (name == flat || isInheritedDefault name))).qsort
                  Name.quickLt do
          throw <| IO.userError "accepted borrowed projection metadata"
      let isAuxParent := fun n => (after.env.getAuxParentProjectionInfo? n).isSome
      if let some aux := expected.find? isAuxParent then
        let patched := { after with env := addAuxParentProjectionInfo after.env aux 5 false }
        unless (← collect input patched obs).map (·.declName) ==
            (expected.filter (· != aux)).qsort Name.quickLt do
          throw <| IO.userError "accepted borrowed auxiliary parent metadata"
      if ← Frontend.processCommand then throw <| IO.userError "missing new sibling fixture"
      let later ← Frontend.getCommandState
      if let some msg := (commandErrors later)[0]? then throw <| IO.userError (← msg.toString)
      let combined ← IO.ofExcept <| observe stx before.env later.env
      unless combined.outputs.contains (primary ++ `unrelatedSibling) do
        throw <| IO.userError "missing new sibling in kernel observation"
      let receipts ← collect input { later with infoState := after.infoState } combined
      unless receipts == keys do throw <| IO.userError "accepted an unrelated new sibling"
  let initial := { Command.mkState (← getEnv) {} opts with infoState := { enabled := true } }
  discard <| run.run ⟨input⟩ |>.run { commandState := initial, parserState := {}, cmdPos := 0 }

public class ReceiptRoot where
  op : Nat → Nat

public class ReceiptLeft extends ReceiptRoot where
  stamp : Bool

public class ReceiptExtra where
  label : Nat

public class ReceiptRight extends ReceiptRoot, ReceiptExtra where
  rule : op 0 = 0

public class ReceiptDefaults where
  seed : Nat
  target : Nat := seed + 1

public class ReceiptDefaultLaw where
  input : Nat
  valid : input = input := by rfl

public class ReceiptDependentDefaults extends ReceiptDefaultLaw where
  target : input = input := valid

public class ReceiptDependency (α : Type u) [Zero α] : Prop where
  holds : True

private meta def checkClassCoverage (declaration : String) (accepted : Bool) :
    CommandElabM Unit := do
  let source := "public section\nuniverse u\n" ++ declaration
  let input := Parser.mkInputContext source "<class fields>"
  let opts := Elab.async.set (← getOptions) false
  let visit : Frontend.FrontendM Unit := do
    for _ in [0:2] do discard Frontend.processCommand
    let before ← Frontend.getCommandState
    let ps ← Frontend.getParserState
    let scope := before.scopes.head!
    let pmctx : Parser.ParserModuleContext :=
      ⟨before.env, scope.opts, scope.currNamespace, scope.openDecls⟩
    if ← Frontend.processCommand then throw <| IO.userError "missing class command"
    let stx := (← get).commands.back!
    let after ← Frontend.getCommandState
    if let some msg := (commandErrors after)[0]? then throw <| IO.userError (← msg.toString)
    let obs ← IO.ofExcept <| observe stx before.env after.env
    let keys := obs.receipts (← Frontend.runCommandElabM <|
      authoredInductiveNames input pmctx stx after obs)
    let check := fun input' keys' =>
      checkedStructureOutputs? input' before after ps stx obs keys'
    unless (check input keys).isSome == accepted do
      throw <| IO.userError s!"wrong class coverage for {declaration}"
    if accepted then
      let altered := Parser.mkInputContext (source.replace "BoxField" "OtherBox") input.fileName
      if (check input keys.pop).isSome || (check altered keys).isSome then
        throw <| IO.userError "accepted stale class source or missing producer evidence"
      let changed := (source.replace "∀  x : α , α" "∀ {x : α}, α").replace " (α) :" "      :"
      if source != changed then
        let swapped := Parser.mkInputContext changed input.fileName
        let (parsed, _, errors) := Parser.parseCommand swapped pmctx ps {}
        unless !errors.hasErrors && parsed.getRange? == stx.getRange? do
          throw <| IO.userError "expected a different class command at the identical span"
        if (checkedStructureOutputs? swapped before after ps parsed obs keys).isSome then
          throw <| IO.userError "accepted different field binders under the same key"
      let proj := `BoxField.toInhabited
      let erased ← Frontend.runCommandElabM <| withEnv after.env do
        liftCoreM <| Attribute.erase proj `instance
        return { after with env := ← getEnv }
      let fewer := obs.receipts (← Frontend.runCommandElabM <|
        authoredInductiveNames input pmctx stx erased obs)
      if fewer.any (·.declName == proj) ||
          (checkedStructureOutputs? input before erased ps stx obs fewer).isSome then
        throw <| IO.userError "accepted a missing parent instance"
  let initial := { Command.mkState (← getEnv) {} opts with infoState := { enabled := true } }
  discard <| visit.run ⟨input⟩ |>.run { commandState := initial, parserState := {}, cmdPos := 0 }

run_cmd do
  let header := "class BoxField (α : Type u) extends Inhabited α where\n"
  checkClassCoverage (header ++ "  value : field_type% (α) [] .{u} ∀  x : α , α end_field") true
  checkClassCoverage
    ("class BoxField (α : Type u) [Zero α] extends Inhabited α where\n" ++
      "  value (α) : field_type% (α z) [] .{u} α end_field") true
  let dependentHeader := "class BoxField (α : Type u) [Zero α] "
  let dependentBody := " extends Inhabited α where\n" ++
    "  value : field_type% (α z h) [] .{u} α end_field"
  checkClassCoverage (dependentHeader ++
    "[field_type% (α z) [] .{u} ReceiptDependency.{u} α z end_field]" ++ dependentBody) true
  checkClassCoverage
    (dependentHeader ++ "[ReceiptDependency α]" ++ dependentBody) false
  checkClassCoverage (header ++
    "  value (α) : field_type% (α) [] .{u} α end_field\n" ++
    "  witness : field_type% (α) [toInhabited value] .{u} " ++
    "Eq.{(u + 1)} α value (Inhabited.default.{(u + 1)} α toInhabited) end_field") true
  checkClassCoverage (header ++ "  protected value : field_type% (α) [] .{u} α end_field") true
  checkClassCoverage (header ++ "  protected value : α") false
  checkClassCoverage (header ++ "  value : α") false
  checkClassCoverage (header ++ "  value : field_type% (α) [] .{u} α end_field := default") false
  checkClassCoverage (header ++ "  value : field_type% (β) [] .{u} β end_field") false

namespace ReceiptCompetingPredicate

scoped syntax (name := competingPredicate) Lean.Parser.Command.inductive : command

end ReceiptCompetingPredicate

private meta def checkPredicateCoverage (declaration : String) (accepted : Bool) :
    CommandElabM Unit := do
  let source := "public section\nuniverse u\n" ++ declaration
  let input := Parser.mkInputContext source "<indexed predicate>"
  let opts := Elab.async.set (← getOptions) false
  let visit : Frontend.FrontendM Unit := do
    for _ in [0:2] do discard Frontend.processCommand
    let before ← Frontend.getCommandState
    let ps ← Frontend.getParserState
    let scope := before.scopes.head!
    let pmctx : Parser.ParserModuleContext :=
      ⟨before.env, scope.opts, scope.currNamespace, scope.openDecls⟩
    if ← Frontend.processCommand then throw <| IO.userError "missing predicate command"
    let stx := (← get).commands.back!
    let after ← Frontend.getCommandState
    if let some msg := (commandErrors after)[0]? then throw <| IO.userError (← msg.toString)
    let obs ← IO.ofExcept <| observe stx before.env after.env
    let keys := obs.receipts (← Frontend.runCommandElabM <|
      authoredInductiveNames input pmctx stx after obs)
    unless !keys.isEmpty && keys.size == obs.outputs.size do
      throw <| IO.userError s!"missing native producer receipts for {declaration}"
    unless (checkedPredicateOutputs? input before after ps stx obs keys).isSome == accepted do
      throw <| IO.userError s!"wrong predicate coverage for {declaration}"
    if accepted then
      let changed := source.replace "Option.some.{u} α x)" "Option.some.{u} α y)"
      let altered := Parser.mkInputContext changed input.fileName
      let (parsed, _, errors) := Parser.parseCommand altered pmctx ps {}
      unless source != changed && !errors.hasErrors && parsed.getRange? == stx.getRange? do
        throw <| IO.userError "expected a different constructor type at the identical span"
      if (checkedPredicateOutputs? altered before after ps parsed obs keys).isSome ||
          (checkedPredicateOutputs? input before after ps stx obs keys.pop).isSome then
        throw <| IO.userError "accepted stale predicate source or missing producer evidence"
      let competing ← Frontend.runCommandElabM <| withEnv before.env do
        liftCoreM <| activateScoped `ReceiptCompetingPredicate
        getEnv
      let parserCount := fun env => (Parser.getParserCategory? env `command).elim 0 fun cat =>
        cat.tables.leadingParsers.length + (cat.tables.leadingTable.getD `inductive []).length
      unless parserCount competing > parserCount before.env do
        throw <| IO.userError "missing competing predicate parser"
      if (checkedPredicateOutputs? input { before with env := competing } after ps
          stx obs keys).isSome then
        throw <| IO.userError "accepted a competing predicate parser"
  let initial := { Command.mkState (← getEnv) {} opts with infoState := { enabled := true } }
  discard <| visit.run ⟨input⟩ |>.run { commandState := initial, parserState := {}, cmdPos := 0 }

run_cmd do
  let header := "inductive ReceiptPredicate (α : Type u) " ++
    "[field_type% (α) [] .{u} Inhabited.{(u + 1)} α end_field] : "
  let result := "field_type% (α i) [] .{u} Option.{u} α → Prop end_field where\n"
  let ctor := "field_type% (α i ReceiptPredicate) [] .{u} "
  -- A bare variable used at every constructor target can be promoted to a parameter.
  let target := "ReceiptPredicate α i (Option.some.{u} α x) end_field"
  let body := "∀ x : α, " ++ target
  checkPredicateCoverage (header ++ result ++ "  | intro : " ++ ctor ++ body) true
  checkPredicateCoverage (header ++ "Option α → Prop where\n  | intro : " ++ ctor ++ body) false
  checkPredicateCoverage
    (header ++ result ++ "  | intro : ∀ x : α, ReceiptPredicate α (some x)") false
  checkPredicateCoverage
    (header ++ result ++ "  | intro (extra : α) : " ++ ctor ++ body) false
  checkPredicateCoverage (header ++ result ++ "  | intro : " ++ ctor ++
    "∀ x : optParam.{(u + 1)} α (Inhabited.default.{(u + 1)} α i), " ++
    target) false

run_cmd do
  checkReceipts
    ("public inductive ReceiptList where\n  | empty\n" ++
      "  | cons : Nat → ReceiptList → ReceiptList\n" ++
      "public def ReceiptList.unrelatedSibling : Nat := 7")
    #[`ReceiptList, `ReceiptList.cons, `ReceiptList.empty, `ReceiptList.rec, `ReceiptList.recOn,
      `ReceiptList.casesOn, `ReceiptList.ctorIdx]
  checkReceipts
    ("public inductive ReceiptIndexed : Nat → Type where\n  | zero : ReceiptIndexed 0\n" ++
      "  | step {n : Nat} : ReceiptIndexed n → ReceiptIndexed (n + 1)\n" ++
      "public def ReceiptIndexed.unrelatedSibling : Nat := 7")
    #[`ReceiptIndexed, `ReceiptIndexed.zero, `ReceiptIndexed.step, `ReceiptIndexed.rec,
      `ReceiptIndexed.recOn, `ReceiptIndexed.casesOn, `ReceiptIndexed.ctorIdx]
  checkReceipts
    ("public structure ReceiptStruct where\n  value : Nat\n  valid : value = value := by rfl\n" ++
      "public def ReceiptStruct.unrelatedSibling : Nat := 7")
    #[`ReceiptStruct, `ReceiptStruct.mk, `ReceiptStruct.rec, `ReceiptStruct.recOn,
      `ReceiptStruct.casesOn, `ReceiptStruct.ctorIdx, `ReceiptStruct.value, `ReceiptStruct.valid,
      `ReceiptStruct.mk._flat_ctor, `ReceiptStruct.noConfusionType, `ReceiptStruct.noConfusion,
      `ReceiptStruct.mk.noConfusion, `ReceiptStruct.valid._autoParam, `ReceiptStruct._sizeOf_1,
      `ReceiptStruct._sizeOf_inst, `ReceiptStruct.mk.sizeOf_spec, `ReceiptStruct.mk.inj,
      `ReceiptStruct.mk.injEq]
  checkReceipts
    ("@[mk_iff] public class ReceiptLaw (α : Type) [Inhabited α] : Prop where\n" ++
      "  valid : ∀ x : α, x = default\n" ++
      "public def ReceiptLaw.unrelatedSibling : Nat := 7")
    #[`ReceiptLaw, `ReceiptLaw.mk, `ReceiptLaw.rec, `ReceiptLaw.recOn, `ReceiptLaw.casesOn,
      `ReceiptLaw.valid, `ReceiptLaw.mk._flat_ctor, `receiptLaw_iff]
  checkReceipts
    ("@[mk_iff] public class TwoLaws : Prop where\n  first : True\n  second : False\n" ++
      "public def TwoLaws.unrelatedSibling : Nat := 7")
    #[`TwoLaws, `TwoLaws.mk, `TwoLaws.rec, `TwoLaws.recOn, `TwoLaws.casesOn,
      `TwoLaws.first, `TwoLaws.second, `TwoLaws.mk._flat_ctor, `twoLaws_iff]
  checkReceipts
    ("@[mk_iff renamed] public class NamedLaw : Prop where\n  valid : True\n" ++
      "public def NamedLaw.unrelatedSibling : Nat := 7")
    #[`NamedLaw, `NamedLaw.mk, `NamedLaw.rec, `NamedLaw.recOn, `NamedLaw.casesOn,
      `NamedLaw.valid, `NamedLaw.mk._flat_ctor]
  checkReceipts
    ("public class ReceiptClass (α : Type) extends Inhabited α where\n  value : Nat\n" ++
      "public def ReceiptClass.unrelatedSibling : Nat := 7")
    #[`ReceiptClass, `ReceiptClass.mk, `ReceiptClass.rec, `ReceiptClass.recOn,
      `ReceiptClass.casesOn, `ReceiptClass.ctorIdx, `ReceiptClass.toInhabited, `ReceiptClass.value,
      `ReceiptClass.mk._flat_ctor, `ReceiptClass.noConfusionType, `ReceiptClass.noConfusion,
      `ReceiptClass.mk.noConfusion]
  checkReceipts
    ("public class ReceiptDiamond extends ReceiptLeft, ReceiptRight\n" ++
      "public def ReceiptDiamond.unrelatedSibling : Nat := 7")
    #[`ReceiptDiamond, `ReceiptDiamond.mk, `ReceiptDiamond.rec, `ReceiptDiamond.recOn,
      `ReceiptDiamond.casesOn, `ReceiptDiamond.ctorIdx, `ReceiptDiamond.toReceiptLeft,
      `ReceiptDiamond.toReceiptExtra,
      `ReceiptDiamond.mk._flat_ctor, `ReceiptDiamond.noConfusionType, `ReceiptDiamond.noConfusion,
      `ReceiptDiamond.mk.noConfusion, `ReceiptDiamond.rule, `ReceiptDiamond.toReceiptRight]
  checkReceipts
    ("public class ReceiptInherited extends ReceiptDefaults\n" ++
      "public def ReceiptInherited.unrelatedSibling : Nat := 7")
    #[`ReceiptInherited, `ReceiptInherited.mk, `ReceiptInherited.rec, `ReceiptInherited.recOn,
      `ReceiptInherited.casesOn, `ReceiptInherited.ctorIdx, `ReceiptInherited.toReceiptDefaults,
      `ReceiptInherited.mk._flat_ctor, `ReceiptInherited.noConfusionType,
      `ReceiptInherited.noConfusion, `ReceiptInherited.mk.noConfusion,
      `ReceiptInherited.target._inherited_default]
  checkReceipts
    ("public class ReceiptAnnotatedDefault extends ReceiptDependentDefaults\n" ++
      "public def ReceiptAnnotatedDefault.unrelatedSibling : Nat := 7")
    #[`ReceiptAnnotatedDefault, `ReceiptAnnotatedDefault.mk, `ReceiptAnnotatedDefault.rec,
      `ReceiptAnnotatedDefault.recOn, `ReceiptAnnotatedDefault.casesOn,
      `ReceiptAnnotatedDefault.ctorIdx, `ReceiptAnnotatedDefault.toReceiptDependentDefaults,
      `ReceiptAnnotatedDefault.mk._flat_ctor, `ReceiptAnnotatedDefault.noConfusionType,
      `ReceiptAnnotatedDefault.noConfusion, `ReceiptAnnotatedDefault.mk.noConfusion,
      `ReceiptAnnotatedDefault.target._inherited_default]
  checkReceipts
    ("public inductive ReceiptProp : Prop where\n  | intro : ReceiptProp\n" ++
      "public def ReceiptProp.unrelatedSibling : Nat := 7")
    #[`ReceiptProp, `ReceiptProp.intro, `ReceiptProp.rec, `ReceiptProp.recOn, `ReceiptProp.casesOn]
  checkReceipts
    "public inductive ReceiptNested where\n  | children : List ReceiptNested → ReceiptNested" #[]
  checkReceipts
    ("mutual\n  inductive ReceiptMutual where\n    | close : NextReceipt → ReceiptMutual\n" ++
      "  inductive NextReceipt where\n    | close : ReceiptMutual → NextReceipt\nend")
    #[]
