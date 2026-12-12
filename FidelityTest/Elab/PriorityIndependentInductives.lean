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
    let collect := fun input' state observation => Frontend.runCommandElabM <|
      authoredInductiveOutputs input' pmctx stx state observation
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
      unless obs.outputs.contains recOn && obs.outputs.contains casesOn do
        throw <| IO.userError "missing native recursor wrappers"
      let withoutRecursor := { obs with outputs := obs.outputs.filter (· != recursor) }
      let other := expected.filter fun name =>
        name != recursor && name != recOn && name != casesOn && name != ctorIdx && name != iffName
      unless (← collect input after withoutRecursor).map (·.declName) == other.qsort Name.quickLt do
        throw <| IO.userError "credited wrappers without an observed kernel recursor"
      let withoutCases := { obs with outputs := obs.outputs.filter (· != casesOn) }
      let independent := expected.filter fun name =>
        name != casesOn && name != ctorIdx && name != iffName
      unless (← collect input after withoutCases).map (·.declName) ==
          independent.qsort Name.quickLt do
        throw <| IO.userError "credited a constructor index without its casesOn producer"
      let disabled := { pmctx with options := pmctx.options.setBool `genCtorIdx false }
      let noIndex ← Frontend.runCommandElabM <|
        authoredInductiveOutputs input disabled stx after obs
      unless noIndex.map (·.declName) == (expected.filter (· != ctorIdx)).qsort Name.quickLt do
        throw <| IO.userError "credited a constructor index under different generation options"
      let differentMetadata ← Frontend.runCommandElabM <| withEnv after.env do
        setReducibilityStatus casesOn .irreducible
        getEnv
      unless (← collect input { after with env := differentMetadata } obs).map (·.declName) ==
          independent.qsort Name.quickLt do
        throw <| IO.userError "accepted different wrapper metadata"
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
      unless (← collect input after amended).map (·.declName) ==
          (expected.filter fun n => n != sibling && n != flat && n != iffName).qsort
            Name.quickLt do
        throw <| IO.userError "accepted an imported output or filled a missing output"
      if let some projection := expected.find? (after.env.isProjectionFn ·) then
        let patched := { after with
          env := addProjectionFnInfo after.env projection ``Nat.succ 0 0 false }
        unless (← collect input patched obs).map (·.declName) ==
            (expected.filter (· != projection)).qsort Name.quickLt do
          throw <| IO.userError "accepted borrowed projection metadata"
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
    ("public structure ReceiptStruct where\n  value : Nat\n  valid : value = 0\n" ++
      "public def ReceiptStruct.unrelatedSibling : Nat := 7")
    #[`ReceiptStruct, `ReceiptStruct.mk, `ReceiptStruct.rec, `ReceiptStruct.recOn,
      `ReceiptStruct.casesOn, `ReceiptStruct.ctorIdx, `ReceiptStruct.value, `ReceiptStruct.valid,
      `ReceiptStruct.mk._flat_ctor]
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
      `ReceiptClass.casesOn, `ReceiptClass.ctorIdx, `ReceiptClass.toInhabited, `ReceiptClass.value]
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
