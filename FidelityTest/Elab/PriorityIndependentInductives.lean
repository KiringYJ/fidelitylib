/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Mathlib.Lean.Elab.PriorityIndependent.Inductives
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
      unless obs.outputs.contains (primary ++ `recOn) do
        throw <| IO.userError "missing uncredited generated recursor wrapper"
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
      let some sibling := expected[1]? | throw <| IO.userError "missing associated output fixture"
      let amended := { obs with
        outputs := ((obs.outputs.filter (· != sibling)).push ``Nat.succ).push primary }
      unless (← collect input after amended).map (·.declName) ==
          (expected.filter (· != sibling)).qsort Name.quickLt do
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
    #[`ReceiptList, `ReceiptList.cons, `ReceiptList.empty, `ReceiptList.rec]
  checkReceipts
    ("public structure ReceiptStruct where\n  value : Nat\n  valid : value = 0\n" ++
      "public def ReceiptStruct.unrelatedSibling : Nat := 7")
    #[`ReceiptStruct, `ReceiptStruct.mk, `ReceiptStruct.rec, `ReceiptStruct.value,
      `ReceiptStruct.valid]
  checkReceipts
    ("public class ReceiptClass (α : Type) extends Inhabited α where\n  value : Nat\n" ++
      "public def ReceiptClass.unrelatedSibling : Nat := 7")
    #[`ReceiptClass, `ReceiptClass.mk, `ReceiptClass.rec, `ReceiptClass.toInhabited,
      `ReceiptClass.value]
  checkReceipts
    "public inductive ReceiptNested where\n  | children : List ReceiptNested → ReceiptNested" #[]
  checkReceipts
    ("mutual\n  inductive ReceiptMutual where\n    | close : NextReceipt → ReceiptMutual\n" ++
      "  inductive NextReceipt where\n    | close : ReceiptMutual → NextReceipt\nend")
    #[]
