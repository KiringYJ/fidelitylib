/-
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Gabriel Ebner, Yi-Jing Tseng
-/
module

public meta import Lean.Elab.Extra
public meta import Lean.PrettyPrinter.Delaborator.Builtins
public meta import Mathlib.Data.Nat.Monus.Defs
import Mathlib.Tactic.Linter.Header

/-!
# Elaboration of arithmetic operator trees

Slash admits installed division operations outside the native natural and integer carriers.
Exact division retains its unit witness. Euclidean quotients use their named operations.
The enclosing tree can supply a type for ambiguous numerals.
Order comparisons mixing `Fin k` with `Nat` use the natural representatives.
To compare after modular reduction, supply a `Fin k` operand explicitly.
Subtraction checks the original operands before inserting coercions. Natural-number operands
use named monus, and their signed difference requires an explicit cast.
The tree and its coercion analysis follow the official Lean elaborator in `Lean.Elab.Extra`.
-/

public meta section

namespace Mathlib.Elab.OperatorTree

open Lean Meta Elab Term

/-- Additional rules for unary operations and powers, installed by the algebraic notation module. -/
structure Rules where
  /-- Select a binary operation using the tree's common type and its elaborated operands. -/
  binOp? : Option Expr → Expr → Expr → Expr → TermElabM (Option Expr) := fun _ _ _ _ => pure none
  /-- Select a unary operation using the tree's common type and its elaborated operand. -/
  unOp? : Option Expr → Expr → Expr → TermElabM (Option Expr) := fun _ _ _ => pure none

/-- The native quotient carriers cannot be operands of slash, including through type aliases. -/
private def isNativeDivisionOperand (carrier : Expr) : MetaM Bool := do
  let carrier ← withTransparency .all <| whnf carrier
  return carrier.isConstOf ``Nat || carrier.isConstOf ``Int

/-- A metavariable can still change a carrier whose head is stuck on a reduction.
The parameters of an inductive carrier such as `Fin ?n` do not change its head. -/
private def divisionCarrierStuck (carrier : Expr) : MetaM Bool := do
  let carrier ← withTransparency .all <| whnf carrier
  unless carrier.hasExprMVar do return false
  match carrier.getAppFn with
  | .fvar _ | .forallE .. | .sort _ => return false
  | .const name _ =>
    match ← getConstInfo name with
    | .inductInfo _ | .opaqueInfo _ | .axiomInfo _ | .quotInfo _ => return false
    | _ => return true
  | _ => return true

/-- These carriers use the exact quotient with an invertibility witness, also for pointwise
functions. On a Euclidean domain this keeps the Euclidean quotient at its named operation. -/
private partial def usesCheckedExactDivision (carrier : Expr) : MetaM Bool := do
  let env ← getEnv
  for className in #[`GroupWithZero, `EuclideanDomain] do
    if env.contains className then
      if let .some _ ← trySynthInstance (← mkAppM className #[carrier]) then
        return true
  let reduced ← whnf carrier
  if reduced.isConstOf ``Rat then return true
  match reduced with
  | .forallE name domain body bi =>
    withLocalDecl name bi domain fun x => usesCheckedExactDivision (body.instantiate1 x)
  | _ => return false

private def checkedDivisionOp? (carrier : Expr) : MetaM (Option Expr) := do
  unless (← getEnv).contains `Checked.div do return none
  let .some monoid ← trySynthInstance (← mkAppM `Monoid #[carrier]) | return none
  return some (← mkAppOptM `Checked.div #[some carrier, some monoid])

private def ambientBinaryOp? (cls op : Name) (lhsType rhsType : Expr) : MetaM (Option Expr) := do
  let resultLevel ← mkFreshLevelMVar
  let levels := [← getDecLevel lhsType, ← getDecLevel rhsType, resultLevel]
  let resultType ← mkFreshExprMVar (mkSort (.succ resultLevel))
  let type := mkApp3 (mkConst cls levels) lhsType rhsType resultType
  let .some division ← trySynthInstance type | return none
  return some (mkApp4 (mkConst op levels) lhsType rhsType resultType division)

/-- Select a division on resolved operand types. Checked domains take precedence over ordinary
instance search. Otherwise a monoid can divide by a proved unit when it has no ambient division. -/
private def divisionOp? (lhsType rhsType : Expr) : MetaM (Option Expr) := do
  let homogeneous ← withNewMCtxDepth <| isDefEqGuarded lhsType rhsType
  if homogeneous && (← getEnv).contains `EReal.div then
    if ← withNewMCtxDepth <| isDefEqGuarded lhsType (mkConst `EReal) then
      return some (mkConst `EReal.div)
  if homogeneous && (← getEnv).contains `ENNReal.div then
    if ← withNewMCtxDepth <| isDefEqGuarded lhsType (mkConst `ENNReal) then
      return some (mkConst `ENNReal.div)
  if homogeneous && (← usesCheckedExactDivision lhsType) then
    return ← checkedDivisionOp? lhsType
  if let some op ← ambientBinaryOp? ``HDiv ``HDiv.hDiv lhsType rhsType then return some op
  if homogeneous then checkedDivisionOp? lhsType else pure none

open Lean.PrettyPrinter.Delaborator SubExpr

private def withDivisionInstances {α : Type} (k : DelabM α) : DelabM α :=
  withNewMCtxDepth do
    -- A section term can retain its local declarations without registered local instances.
    let lctx ← getLCtx
    withLCtx lctx #[] <| withLocalInstances (lctx.decls.toList.filterMap id) k

/-- The printer spends at most 2,000 Lean heartbeats on speculative unit synthesis.
`Core.Context.maxHeartbeats` uses the unscaled allocation count. -/
private def divisionPrintHeartbeatLimit : Nat := 2_000_000

/-- Check that slash can reconstruct the omitted proof of the denominator's domain. -/
private def divisionProofAvailable (op lhs rhs : Expr) : MetaM Bool := do
  let ctx ← readThe Core.Context
  let spent := Nat.monus (← IO.getNumHeartbeats) ctx.initHeartbeats
  let limit := spent + divisionPrintHeartbeatLimit
  -- Leave enough of a finite caller budget for rendering the named operation on failure.
  if ctx.maxHeartbeats != 0 && ctx.maxHeartbeats < limit + divisionPrintHeartbeatLimit then
    return false
  withoutModifyingState <| withTheReader Core.Context ({ · with maxHeartbeats := limit }) <|
      withOptions (fun opts => pp.notation.set opts false) do
    try
      TermElabM.run' <| withoutErrToSorry do
        let app ← elabAppArgs op #[] #[Arg.expr lhs, Arg.expr rhs] none
          (explicit := false) (ellipsis := false) (resultIsOutParamSupport := false)
        synthesizeSyntheticMVarsNoPostponing
        let some proof := (← instantiateMVars app).getAppArgs.back? | return false
        return !proof.hasMVar && !proof.hasSorry
    catch ex =>
      if ex.isInterrupt then throw ex
      return false

/-- Display checked exact division when slash reconstructs the same operation and domain. -/
@[delab app.Checked.div] def delabDiv : Delab :=
  whenNotPPOption getPPExplicit <| whenPPOption getPPNotation <| withOverApp 5 do
  let #[carrier, monoid, lhs, rhs, _] := (← getExpr).getAppArgs | failure
  guard (← withDivisionInstances do
    if ← isNativeDivisionOperand carrier then return false
    let some selected ← divisionOp? carrier carrier | return false
    unless selected.getAppFn.isConstOf `Checked.div do return false
    unless ← withTransparency .instances <| isDefEqGuarded monoid selected.getAppArgs[1]! do
      return false
    divisionProofAvailable selected lhs rhs)
  `($(← withNaryArg 2 delab) / $(← withNaryArg 3 delab))

private def delabExtendedDiv (head : Name) : Delab :=
  whenNotPPOption getPPExplicit <| whenPPOption getPPNotation <| withOverApp 3 do
    let #[lhs, rhs, _] := (← getExpr).getAppArgs | failure
    guard (← withDivisionInstances do
      let some selected ← divisionOp? (← inferType lhs) (← inferType rhs) | return false
      unless selected.isConstOf head do return false
      divisionProofAvailable selected lhs rhs)
    `($(← withNaryArg 0 delab) / $(← withNaryArg 1 delab))

/-- Keep explicit carrier information: in particular, never print
`sub ↑u ↑v h` as bare ENNReal subtraction. Otherwise use the named
application if the current context cannot reconstruct the witness. -/
@[delab app.EReal.sub] def delabERealSub : Delab :=
  whenNotPPOption getPPExplicit <| whenPPOption getPPNotation <| withOverApp 3 do
    let #[lhs, rhs, _] := (← getExpr).getAppArgs | failure
    guard (← withDivisionInstances do
      divisionProofAvailable (mkConst `EReal.sub) lhs rhs)
    let arg (i : Nat) : DelabM Term := withNaryArg i do
      let e ← getExpr
      let t ← delab
      if e.isFVar then return t
      `(($t : $(mkIdent `EReal)))
    `($(← arg 0) - $(← arg 1))

/-- Display ordinary signed extended-real division when slash can reconstruct its domain. -/
@[delab app.EReal.div] def delabERealDiv : Delab := delabExtendedDiv `EReal.div

/-- Display ordinary nonnegative extended-real division when slash can reconstruct its domain. -/
@[delab app.ENNReal.div] def delabENNRealDiv : Delab := delabExtendedDiv `ENNReal.div

/-- Display an ambient quotient with slash when instance inference selects it. -/
@[app_delab HDiv.hDiv] def delabHDiv : Delab :=
  (whenNotPPOption getPPExplicit <| whenPPOption getPPNotation <| withOverApp 6 do
    let #[lhsType, rhsType, _, inst, _, _] := (← getExpr).getAppArgs | failure
    guard (← withDivisionInstances do
      if (← isNativeDivisionOperand lhsType) || (← isNativeDivisionOperand rhsType) then
        return false
      let some selected ← divisionOp? lhsType rhsType | return false
      unless selected.getAppFn.isConstOf ``HDiv.hDiv do return false
      withTransparency .instances <| isDefEqGuarded inst selected.getAppArgs[3]!)
    `($(← withNaryArg 4 delab) / $(← withNaryArg 5 delab)))
  <|> (withOptionAtCurrPos `pp.notation false <| withOptionAtCurrPos `pp.fieldNotation false delabApp)

/-- Internal elaboration target for a slash at a boundary of a coercion tree. -/
syntax (name := checkedDiv) "checked_div% " term:max term:max : term

private def rejectNativeDivision (lhsType rhsType : Expr) : TermElabM Unit := do
  if (← isNativeDivisionOperand lhsType) || (← isNativeDivisionOperand rhsType) then
    throwError "division notation is unavailable for Nat or Int operands"

private def applyDivisionOp (op lhs rhs : Expr) : TermElabM Expr :=
  elabAppArgs op #[] #[Arg.expr lhs, Arg.expr rhs] none
    (explicit := false) (ellipsis := false) (resultIsOutParamSupport := false)

/-- Elaborate slash on the original operand types first. When they have no division together,
try the ordinary coercions to a common nonnative carrier. -/
@[term_elab checkedDiv]
def elabCheckedDiv : TermElab := fun stx expectedType? => withSynthesizeLight do
  let lhs ← elabTerm stx[1] none
  let rhs ← elabTerm stx[2] none
  let lhsType ← inferType lhs
  let rhsType ← inferType rhs
  rejectNativeDivision lhsType rhsType
  let expectedType? ← expectedType?.mapM instantiateMVars
  let lhsUnknown ← isMVarApp lhsType
  let rhsUnknown ← isMVarApp rhsType
  if lhsUnknown && rhsUnknown then
    discard <| isDefEqGuarded lhsType rhsType
    if let some expectedType := expectedType? then
      unless ← isMVarApp expectedType do
        discard <| isDefEqGuarded lhsType expectedType
    if ← isMVarApp lhsType then tryPostpone
  else if (lhsUnknown && lhs.isFVar) || (rhsUnknown && rhs.isFVar) then
    tryPostpone
  if (← isMVarApp lhsType) || (← isMVarApp rhsType) then
    discard <| isDefEqGuarded lhsType rhsType
  if (← isMVarApp lhsType) || (← isMVarApp rhsType) then
    synthesizeSyntheticMVarsUsingDefault
  let lhsType ← instantiateMVars lhsType
  let rhsType ← instantiateMVars rhsType
  rejectNativeDivision lhsType rhsType
  if (← divisionCarrierStuck lhsType) || (← divisionCarrierStuck rhsType) then
    tryPostpone
    throwError "cannot infer the operand types for division"
  if let some op ← divisionOp? lhsType rhsType then
    rejectNativeDivision lhsType rhsType
    return ← applyDivisionOp op lhs rhs
  if lhsType.hasExprMVar || rhsType.hasExprMVar then tryPostpone
  let candidates := expectedType?.toArray ++ #[lhsType, rhsType]
  for carrier in candidates do
    if (← divisionCarrierStuck carrier) || (← isNativeDivisionOperand carrier) then continue
    if let some (op, lhs, rhs) ← observing? <| withoutErrToSorry do
      let lhs ← ensureHasType (some carrier) lhs
      let rhs ← ensureHasType (some carrier) rhs
      let some op ← divisionOp? carrier carrier | throwUnsupportedSyntax
      pure (op, lhs, rhs)
    then
      rejectNativeDivision (← inferType lhs) (← inferType rhs)
      return ← applyDivisionOp op lhs rhs
  throwError "division notation has no operation for {lhsType} and {rhsType}"

private inductive BinOpKind where
  | regular   -- `binop%`
  | lazy      -- `binop_lazy%`
  | leftact   -- `leftact%`
  | rightact  -- `rightact%`
deriving BEq

private inductive Tree where
  /--
  Leaf of the tree.
  We store the `infoTrees` generated when elaborating `val`. These trees become
  subtrees of the infotree nodes generated for `op` nodes.
  -/
  | term (ref : Syntax) (infoTrees : PersistentArray InfoTree) (val : Expr)
  /--
  `ref` is the original syntax that expanded into `binop%/...`.
  -/
  | binop (ref : Syntax) (kind : BinOpKind) (f : Expr) (lhs rhs : Tree)
  /--
  `ref` is the original syntax that expanded into `unop%`.
  -/
  | unop (ref : Syntax) (f : Expr) (arg : Tree)
  /--
  Used for assembling the info tree. We store this information
  to make sure "go to definition" behaves similarly to notation defined without using `binop%`
  helper elaborator.
  -/
  | macroExpansion (macroName : Name) (stx stx' : Syntax) (nested : Tree)
  | sourceCarrier (carrier : Expr) (nested : Tree)


private partial def toTree (s : Syntax) : TermElabM Tree := do
  /-
  Remark: we used to use `expandMacros` here, but this is a bad idiom
  because we do not record the macro expansion information in the info tree.
  We now manually expand the notation in the `go` function, and save
  the macro declaration names in the `op` nodes.
  -/
  let result ← go s
  synthesizeSyntheticMVars (postpone := .yes)
  return result
where
  go (s : Syntax) := do
    match s with
    | `(binop% $f $lhs $rhs) => processBinOp s .regular f lhs rhs
    | `(binop_lazy% $f $lhs $rhs) => processBinOp s .lazy f lhs rhs
    | `(unop% $f $arg) => processUnOp s f arg
    | `(leftact% $f $lhs $rhs) => processBinOp s .leftact f lhs rhs
    | `(rightact% $f $lhs $rhs) => processBinOp s .rightact f lhs rhs
    | `(($h:hygieneInfo $e)) =>
      if hasCDot e h.getHygieneInfo then
        processLeaf s
      else
        go e
    | _ =>
      withRef s do
        match (← liftMacroM <| expandMacroImpl? (← getEnv) s) with
        | some (macroName, s?) =>
          let s' ← liftMacroM <| liftExcept s?
          withPushMacroExpansionStack s s' do
            return .macroExpansion macroName s s' (← go s')
        | none => processLeaf s
  -- Binary operators keep both operand trees, except the acted-on side of an action.
  processBinOp (ref : Syntax) (kind : BinOpKind) (f lhs rhs : Syntax) := do
    let some f ← resolveId? f | throwUnknownConstantAt f f.getId
    if f.isConstOf ``HDiv.hDiv then
      let term ← withRef ref <| elabTerm (← `(checked_div% $(⟨lhs⟩) $(⟨rhs⟩))) none
      return .term ref (← getResetInfoTrees) term
    -- treat corresponding argument as leaf for `leftact/rightact`
    let lhs ← if kind == .leftact then processLeaf lhs else go lhs
    let rhs ← if kind == .rightact then processLeaf rhs else go rhs
    return .binop ref kind f lhs rhs
  -- Unary operators keep their operand tree.
  processUnOp (ref : Syntax) (f arg : Syntax) := do
    let some f ← resolveId? f | throwUnknownConstantAt f f.getId
    return .unop ref f (← go arg)
  -- Leaves are elaborated without an expected type, as in the official elaborator.
  processLeaf (s : Syntax) := do
    let e ← elabTerm s none
    let info ← getResetInfoTrees
    return .term s info e

-- Auxiliary function used at `analyze`
private def hasCoe (fromType toType : Expr) : TermElabM Bool := do
  if (← getEnv).contains ``CoeT then
    withLocalDeclD `x fromType fun x => do
    match ← coerceSimple? x toType with
    | .some _ => return true
    | .none   => return false
    | .undef  => return false -- TODO: should we do something smarter here?
  else
    return false

private structure AnalyzeResult where
  max?            : Option Expr := none
  /-- `true` if there are two types `α` and `β` where we don't have coercions in any direction. -/
  hasUncomparable : Bool := false
  /-- `true` if there are any leaf terms with an unknown type (according to `isUnknown`). -/
  hasUnknown      : Bool := false

private def isUnknown : Expr → Bool
  | .mvar ..        => true
  | .app f _        => isUnknown f
  | .letE _ _ _ b _ => isUnknown b
  | .mdata _ b      => isUnknown b
  | _               => false

-- A modular cast need not preserve order. Choose the natural carrier before
-- trying coercions in either direction, including inside arithmetic subtrees.
private def mixedFinNat (a b : Expr) : MetaM Bool := withReducible do
  if a == b then return false
  let a ← whnf a
  if a.isConstOf ``Nat then return (← whnf b).isAppOfArity ``Fin 1
  if a.isAppOfArity ``Fin 1 then return (← whnf b).isConstOf ``Nat
  return false

private def analyze (t : Tree) (expectedType? : Option Expr) (orderComparison := false) :
    TermElabM AnalyzeResult := do
  let max? ←
    match expectedType? with
    | none => pure none
    | some expectedType =>
      let expectedType := (← instantiateMVars expectedType).cleanupAnnotations
      if isUnknown expectedType then pure none else pure (some expectedType)
  (go t *> get).run' { max? }
where
   go (t : Tree) : StateRefT AnalyzeResult TermElabM Unit := do
     unless (← get).hasUncomparable do
       match t with
       | .macroExpansion _ _ _ nested | .sourceCarrier _ nested => go nested
       | .binop _ .leftact  _ _ rhs => go rhs
       | .binop _ .rightact _ lhs _ => go lhs
       | .binop _ _ _ lhs rhs => go lhs; go rhs
       | .unop _ _ arg => go arg
       | .term _ _ val =>
         let type := (← instantiateMVars (← inferType val)).cleanupAnnotations
         if isUnknown type then
           modify fun s => { s with hasUnknown := true }
         else
           match (← get).max? with
           | none     => modify fun s => { s with max? := type }
           | some max =>
             /-
             Prevent assignment of metavariables in the candidate types. Abort on stuck
             constraints before unfolding, as in the pinned Lean operator elaborator.
             This preserves coercions such as Nat → Int and Name → Option ?m without
             expensive unfolding or premature default-instance assignments.
             -/
             unless (← withNewMCtxDepth <|
                 withConfig (fun config => { config with isDefEqStuckEx := true }) <|
                   isDefEqGuarded max type) do
               if orderComparison then
                 if ← mixedFinNat max type then
                   modify fun s => { s with max? := some (mkConst ``Nat) }
                   return ()
               if (← hasCoe type max) then
                 return ()
               else if (← hasCoe max type) then
                 modify fun s => { s with max? := type }
               else
                 trace[Elab.binop] "uncomparable types: {max}, {type}"
                 modify fun s => { s with hasUncomparable := true }


/-- Apply an operation to elaborated operands, allowing its default proof arguments to run. -/
def checkedApp (name : Name) (args : Array Expr) : TermElabM Expr := do
  elabAppArgs (← mkConstWithFreshMVarLevels name) #[] (args.map Arg.expr)
    none (explicit := false) (ellipsis := false) (resultIsOutParamSupport := false)

/-- Find the declared carrier through aliases, preserving the distinction between
`ENNReal` and an explicitly chosen `WithTop` carrier. -/
private partial def hasSubCarrierHead (ty : Expr) (n : Name) : MetaM Bool := do
  let ty ← withReducible <| whnf ty
  if ty.isConstOf n then return true
  let some unfolded ← withTransparency .default (unfoldDefinition? ty) | return false
  hasSubCarrierHead unfolded n

private def isSubCarrier (ty : Expr) (n : Name) : MetaM Bool := do
  unless (← getEnv).contains n do return false
  withNewMCtxDepth do
    unless ← isDefEqGuarded ty (mkConst n) do return false
    hasSubCarrierHead ty n

private def isNatSubOperand (ty : Expr) : MetaM Bool := do
  return (← withTransparency .all <| whnf ty).isConstOf ``Nat

private def natSubTag := `Mathlib.Elab.OperatorTree.naturalSubtraction

/-- Recognize the diagnostic raised by subtraction notation on a natural operand. -/
def isNatSubtractionDiagnostic (msg : MessageData) : Bool :=
  msg.hasTag (· == natSubTag)

private def natSubMessage : MessageData :=
  .tagged natSubTag
    "no subtraction notation on Nat; use Nat.monus or cast explicitly to a signed carrier"

private def rejectNatSub : TermElabM Unit := throwError natSubMessage

/-- Print official saturating arithmetic using the named natural operation, when available. -/
@[app_delab Nat.pred] def delabNatPred : Delab :=
  whenNotPPOption getPPExplicit <| whenPPOption getPPNotation <| withOverApp 1 do
    guard ((← getEnv).contains `Nat.monus)
    `($(mkIdent `Nat.monus) $(← withNaryArg 0 delab) 1)

/-- Keep official natural subtraction visible as monus in printed proof states. -/
@[app_delab Nat.sub] def delabCoreNatSub : Delab :=
  whenNotPPOption getPPExplicit <| whenPPOption getPPNotation <| withOverApp 2 do
    guard ((← getEnv).contains `Nat.monus)
    `($(mkIdent `Nat.monus) $(← withNaryArg 0 delab) $(← withNaryArg 1 delab))

private def delabExplicitSub : Delab :=
  withOptions (fun opts => pp.explicit.set (pp.fieldNotation.set opts false) true) delabApp

/-- A natural-number subtraction instance has to be supplied explicitly. -/
@[app_delab Sub.sub] def delabNatSub : Delab := withOverApp 4 do
  let #[carrier, _, _, _] := (← getExpr).getAppArgs | failure
  guard (← isNatSubOperand carrier)
  delabExplicitSub

/-- Preserve explicit natural instances and extended-real operations whose subtraction
notation is checked or unavailable. -/
@[app_delab HSub.hSub] def delabExtendedHSub : Delab := withOverApp 6 do
  let #[lhsType, rhsType, _, inst, lhs, rhs] := (← getExpr).getAppArgs | failure
  if (← isNatSubOperand lhsType) || (← isNatSubOperand rhsType) then
    return ← delabExplicitSub
  let suppress ← withDivisionInstances do
    if (← isSubCarrier lhsType `ENNReal) || (← isSubCarrier rhsType `ENNReal) then return true
    unless (← getEnv).contains `EReal.sub do return false
    return (← isSubCarrier lhsType `EReal) && (← isSubCarrier rhsType `EReal)
  if suppress then
    return ← withOptionAtCurrPos `pp.notation false <|
      withOptionAtCurrPos `pp.fieldNotation false delabApp
  whenNotPPOption getPPExplicit <| whenPPOption getPPNotation do
    -- Bare coercion syntax needs an expected type. Put the carrier on a natural cast
    -- so that printed subtraction can be elaborated even outside its original context.
    let natCast (e : Expr) := e.isAppOfArity ``Nat.cast 3 || e.isAppOfArity ``Int.ofNat 1
    guard (natCast lhs || natCast rhs)
    let reconstructs ← withDivisionInstances do
      let some selected ← ambientBinaryOp? ``HSub ``HSub.hSub lhsType rhsType | return false
      unless ← withTransparency .instances <| isDefEqGuarded inst selected.getAppArgs[3]! do
        return false
      for (e, carrier) in #[(lhs, lhsType), (rhs, rhsType)] do
        if natCast e then
          let .some cast ← coerceSimple? e.appArg! carrier | return false
          unless ← isDefEqGuarded e cast do return false
      return true
    unless reconstructs do return ← delabExplicitSub
    let arg (e : Expr) (i carrierIdx : Nat) : DelabM Term := do
      unless natCast e do return ← withNaryArg i delab
      let term ← withNaryArg i <| withAppArg delab
      let carrier ← withNaryArg carrierIdx delab
      `(($term : $carrier))
    `($(← arg lhs 4 0) - $(← arg rhs 5 1))

-- These synthetic nodes have no surface syntax. The tactic checks run after class defaults.
run_cmd do
  for key in [`Mathlib.Elab.OperatorTree.validateSub, `Mathlib.Elab.OperatorTree.validateSubRoot,
      `Mathlib.Elab.OperatorTree.checkedSubRoot] do
    modifyEnv fun env => Lean.Parser.addSyntaxNodeKind env key

private def checkNatSubApp (app : Expr) : MetaM Unit := do
  unless app.isAppOfArity ``HSub.hSub 6 do return
  let args := app.getAppArgs
  let natural ← withConfig (fun c => { c with zetaDelta := true }) do
    return (← isNatSubOperand (← instantiateMVars args[0]!)) ||
      (← isNatSubOperand (← instantiateMVars args[1]!))
  if natural then
    throwError natSubMessage

/-- Whether solving carrier metavariables could still affect the natural subtraction check. -/
private def carrierCanChange (ty : Expr) : MetaM Bool := do
  let ty ← if !ty.hasExprMVar && ty.hasFVar then zetaReduce ty else pure ty
  unless ty.hasExprMVar do return false
  let carrier ← withTransparency .all <| whnf ty
  if carrier.isForall || carrier.isSort then return false
  match carrier.getAppFn.constName?.bind (← getEnv).find? with
  | some (.inductInfo info) => return info.name == ``Nat
  | _ => return true

private def hasSubtractionCheck (value : Expr) : Bool :=
  (value.find? fun e => (annotation? `Mathlib.Elab.OperatorTree.guardApplication e).isSome ||
    (annotation? `Mathlib.Elab.OperatorTree.guardOperand e).isSome ||
    (annotation? `Mathlib.Elab.OperatorTree.guardSourceCarrier e).isSome).isSome

/-- The saved source carrier is erased only after the enclosing term has fixed it. -/
private def validatedSubtractions (value : Expr) (strip : Bool) : MetaM Expr := do
  let value ← instantiateMVars value
  unless hasSubtractionCheck value do return value
  let appTag := annotation? `Mathlib.Elab.OperatorTree.guardApplication
  let operandTag := annotation? `Mathlib.Elab.OperatorTree.guardOperand
  let sourceTag := annotation? `Mathlib.Elab.OperatorTree.guardSourceCarrier
  Meta.transform value (post := fun e => do
    if let some app := appTag e then
      checkNatSubApp app
      if strip && app.isAppOfArity ``HSub.hSub 6 then
        let args := app.getAppArgs
        unless (← carrierCanChange args[0]!) || (← carrierCanChange args[1]!) do
          return .done app
    if let some operand := operandTag e then
      let ty ← inferType operand
      if ← withConfig (fun c => { c with zetaDelta := true }) (isNatSubOperand ty) then
        throwError natSubMessage
      if strip && !(← carrierCanChange ty) then return .done operand
    if let some (.letE _ _ carrier body true) := sourceTag e then
      if ← withConfig (fun c => { c with zetaDelta := true }) (isNatSubOperand carrier) then
        throwError natSubMessage
      if strip && !body.hasLooseBVar 0 && !(← carrierCanChange carrier) then
        return .done (body.instantiate1 carrier)
    return .done e)

/-- Preserve Lean's recovery value for rejected notation. For deferred checks that abstracted
local recursive auxiliaries, retain the lambda shape so the proxy drops its auxiliary arguments. -/
private def checkedSubtractionValue (value : Expr) (checkWitnesses : MetaM Unit := pure ())
    (recoverAuxiliaries := false) : MetaM Expr := do
  try
    checkWitnesses
    validatedSubtractions value true
  catch ex =>
    let .error _ message := ex | throw ex
    unless isNatSubtractionDiagnostic message do throw ex
    unless (← Core.getMessageLog).toList.any
        (fun m => m.severity == .error && isNatSubtractionDiagnostic m.data) do
      unless recoverAuxiliaries do throw ex
      logException ex
    if recoverAuxiliaries then
      -- Keep the abstraction so instantiating the proxy can beta-reduce its auxiliary arguments.
      lambdaTelescope value fun args body => do
        mkLambdaFVars args (← mkLabeledSorry (← inferType body) true true)
    else
      mkLabeledSorry (← inferType value) true true

/-- Inspect surviving source subtraction under its binders after available assignments. -/
def checkNatSubtraction (value : Expr) : MetaM Unit := do
  discard <| validatedSubtractions value false

private def validateSubEq (check : Expr → MetaM Unit) : TermElab := fun _ expected? => do
  let some ty := expected? | throwUnsupportedSyntax
  let ty := ty.consumeMData
  unless ty.isAppOfArity ``Eq 3 do throwUnsupportedSyntax
  let value := ty.appArg!
  check value
  mkEqRefl value

/-- Inspect a single subtraction as soon as ordinary class synthesis has run. -/
@[term_elab validateSub] def elabValidateSub : TermElab := validateSubEq checkNatSubApp

private def subWitnessName : Name := `Mathlib.Elab.OperatorTree.subWitness
private def subCarrierWitness : Name := `Mathlib.Elab.OperatorTree.subCarrierWitness
private def trackSubWitnesses : Name := `Mathlib.Elab.OperatorTree.trackSubWitnesses

private def finallyOwnerKey := `Mathlib.Elab.OperatorTree.finallyOwner

/-- Request declaration-scoped witness tracking for a command containing a `where ... finally`. -/
def trackFinallyOwners (opts : Options) : Options := opts.set finallyOwnerKey Name.anonymous

/-- Carry the native top-level declaration name into its local recursive helpers and saved contexts. -/
def withFinallyOwner {α : Type} {m} [MonadFunctorT TermElabM m] (x : m α) : m α :=
  monadMap (m := TermElabM) (fun task => do
    let some (.anonymous : Name) := (← getOptions).get? finallyOwnerKey | return ← task
    let some name ← getDeclName? | return ← task
    withOptions (·.set finallyOwnerKey name) task) x

private def currentWitnessName : MetaM Name := do
  return subWitnessName ++ ((← getOptions).get? finallyOwnerKey).getD Name.anonymous

/-- Track source subtractions even if ordinary elaboration later discards the containing term.
The metavariable context restores the witness list on backtracking. -/
def withSubtractionWitnesses {α : Type} {m} [MonadFunctorT TermElabM m] (x : m α) : m α :=
  withFinallyOwner <| monadMap (m := TermElabM) (withOptions (·.setBool trackSubWitnesses true)) x

private def previousSubWitnessName : Name := `Mathlib.Elab.OperatorTree.previousSubWitness

/-- Identify the subtraction witnesses already present at the start of elaboration. -/
def subtractionWitnessHead : MetaM (Option MVarId) := do
  return (← getMCtx).findUserName? (← currentWitnessName)

/-- Revisit source subtractions in their original local contexts after inference. -/
def checkSubtractionWitnesses (start : Option MVarId) : MetaM Unit := do
  let mut current ← subtractionWitnessHead
  repeat
    if current == start then break
    let some witness := current | break
    let .mdata metadata ty ← witness.getType | break
    unless ty.isAppOfArity ``Eq 3 do break
    witness.withContext <| withRef (metadata.getSyntax subWitnessName) do
      let value := ty.appArg!
      if metadata.getBool subCarrierWitness then
        let carrier ← instantiateMVars value
        if ← withConfig (fun c => { c with zetaDelta := true }) (isNatSubOperand carrier) then
          throwError natSubMessage
      else
        checkNatSubtraction (mkAnnotation `Mathlib.Elab.OperatorTree.guardApplication value)
    let previous := metadata.getName previousSubWitnessName
    current := if previous.isAnonymous then none else some ⟨previous⟩

private def mkSubtractionWitness (value : Expr) (isSourceCarrier := false) : TermElabM Expr := do
  let type ← mkEq value value
  unless (← getOptions).getBool trackSubWitnesses do
    return ← mkFreshExprMVar type .syntheticOpaque
  let previous := (← subtractionWitnessHead).map (·.name) |>.getD .anonymous
  let metadata := KVMap.empty
    |>.setName previousSubWitnessName previous
    |>.setSyntax subWitnessName ((mkAtom "-").copyHeadTailInfoFrom (← getRef))
    |>.setBool subCarrierWitness isSourceCarrier
  mkFreshExprMVar (some (.mdata metadata type)) .syntheticOpaque (← currentWitnessName)

private def rememberSourceCarrier (carrier : Expr) : TermElabM Unit := do
  let witness ← mkSubtractionWitness carrier (isSourceCarrier := true)
  witness.mvarId!.assign (← mkEqRefl carrier)

private def scheduleSubCheck (value : Expr) : TermElabM Unit := do
  let ref ← getRef
  let stx : Term := ⟨(Syntax.node .none `Mathlib.Elab.OperatorTree.validateSub #[]).copyHeadTailInfoFrom ref⟩
  let code ← `(by exact $stx)
  let witness ← mkSubtractionWitness value
  registerSyntheticMVar ref witness.mvarId! (.tactic code (← saveContext) .term false)

/-- A postponed term, tactic, or coercion may still supply a marked operand. Ordinary type
holes must remain available to unification in the rest of the declaration. `getMVars` also
follows delayed assignments. -/
private def awaitsOperandElaboration (value : Expr) : TermElabM Bool := do
  (← getMVars value).anyM fun id => do
    let some decl ← getSyntheticMVarDecl? id | return false
    return !(decl.kind matches .typeClass ..)

/-- Present the original type or structure field to tactics and to later dependent fields.
The scheduled check retains the annotated expression. -/
private def eraseSubtractionChecks (value : Expr) : MetaM Expr := do
  unless hasSubtractionCheck value do return value
  Meta.transform value (post := fun e => do
    if let some body := annotation? `Mathlib.Elab.OperatorTree.guardApplication e <|>
        annotation? `Mathlib.Elab.OperatorTree.guardOperand e then
      return .done body
    if let some (.letE _ _ carrier body true) :=
        annotation? `Mathlib.Elab.OperatorTree.guardSourceCarrier e then
      if !body.hasLooseBVar 0 then return .done (body.instantiate1 carrier)
    return .done e)

private def finishNatSubtractionCheckCore (value : Expr) (preserveShape waitForCarriers : Bool)
    (witnessStart : Option (Option MVarId)) (inheritedAuxiliaries := false) : TermElabM Expr := do
  let head ← subtractionWitnessHead
  let needsWitnessCheck := witnessStart.any (· != head)
  let value ← instantiateMVars value
  unless needsWitnessCheck || value.hasExprMVar do
    return ← checkedSubtractionValue value
  unless needsWitnessCheck || hasSubtractionCheck value || (← awaitsOperandElaboration value) do
    return value
  -- Lean assigns local recursive functions after it synthesizes tactics. Abstract just those
  -- placeholders so the check can run, then supply the same functions to the checked term.
  let auxiliaries ← (value.collectMVars {}).result.filterM isLetRecAuxMVar
  let arguments := auxiliaries.map mkMVar
  let checked ← mkLambdaFVars arguments value
  -- `optParam α value` carries the expression in the goal and reduces to its ordinary type α.
  -- It is available in public declarations even when the elaborator was imported privately.
  let target ← mkAppM ``optParam #[← inferType checked, checked]
  let start := witnessStart.map (fun s => (mkIdent (s.map (·.name) |>.getD .anonymous)).raw) |>.getD .missing
  let initial := if waitForCarriers then Syntax.missing else (mkIdent `initial).raw
  let abstracted := if inheritedAuxiliaries || !arguments.isEmpty then (mkIdent `abstracted).raw else .missing
  let args := #[start, initial, abstracted]
  let trigger := (mkNode `Mathlib.Elab.OperatorTree.validateSubRoot args).raw
    |>.copyHeadTailInfoFrom (← getRef)
  let code ← `(by skip)
  let result ← mkTacticMVar target (code.raw.setArg 1 trigger) .term (delayOnMVars := waitForCarriers)
  if preserveShape then return ← eraseSubtractionChecks value
  -- The ordinary result type and unregistered proxy preserve declaration shapes and term info.
  let proxy ← mkFreshExprMVar (← inferType value) .syntheticOpaque
  proxy.mvarId!.assign (mkAppN result arguments)
  return proxy

open Lean.Elab.Tactic in
/-- Run after ordinary tactics and defaults. A postponed `do` or `by` can introduce a local
recursive function during this pass. Wait for remaining operand carriers only after that
function is visible and can be abstracted. -/
@[tactic validateSubRoot] def elabValidateSubRoot : Tactic := fun stx => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  unless target.isAppOfArity ``optParam 2 do throwUnsupportedSyntax
  let start := if stx[0].isIdent then
    some (if stx[0].getId.isAnonymous then none else some (⟨stx[0].getId⟩ : MVarId)) else none
  let abstracted := stx[2].isIdent
  let recover := abstracted && (← readThe Term.Context).errToSorry
  let value ← checkedSubtractionValue target.appArg! (start.forM checkSubtractionWitnesses) recover
  if stx[1].isIdent && hasSubtractionCheck value then
    goal.assign (← finishNatSubtractionCheckCore value false true start abstracted)
  else
    goal.assign value
  replaceMainGoal []

/-- Check a term after inference while keeping requested binder and field shapes visible. -/
def finishNatSubtractionCheck (value : Expr) (preserveShape := false)
    (witnessStart : Option (Option MVarId) := none) : TermElabM Expr :=
  finishNatSubtractionCheckCore value preserveShape false witnessStart

/-- Attach the completed-term check while preserving the incoming expected type. -/
@[term_elab checkedSubRoot] def elabCheckedSubRoot : TermElab := fun stx expected? => withSubtractionWitnesses do
  let start ← subtractionWitnessHead
  finishNatSubtractionCheck (← elabTerm stx[0] expected?) (preserveShape := stx.getNumArgs == 2)
    (witnessStart := some start)

/-- Wrap declaration RHS syntax for the completed-term check. -/
def withNatSubtractionCheck (rhs : Syntax) (preserveShape := false) : Syntax :=
  let args := if preserveShape then #[rhs, .missing] else #[rhs]
  (Syntax.node .none `Mathlib.Elab.OperatorTree.checkedSubRoot args).copyHeadTailInfoFrom rhs

private def keepsSubtractionWitnesses : TermElabM Bool := do
  return !(← read).ignoreTCFailures && (← getOptions).getBool trackSubWitnesses

/-- Retain an operand whose source carrier may be assigned after automatic coercion. -/
private def markSubOperand (e : Expr) : TermElabM Expr := do
  let carrier ← instantiateMVars (← inferType e)
  if ← carrierCanChange carrier then
    if ← keepsSubtractionWitnesses then
      rememberSourceCarrier carrier
    else
      return mkAnnotation `Mathlib.Elab.OperatorTree.guardOperand e
  return e

/-- Inspect operand carriers *before* asking the application elaborator to coerce
them. Do not use the expected result alone to reinterpret two known operands. -/
private def extendedSub? (maxType? : Option Expr) (f lhs rhs : Expr) :
    TermElabM (Option Expr) := do
  unless f.isConstOf ``HSub.hSub do return none
  let l ← instantiateMVars (← inferType lhs)
  let r ← instantiateMVars (← inferType rhs)
  if (← isNatSubOperand l) || (← isNatSubOperand r) then rejectNatSub
  if (← isSubCarrier l `ENNReal) || (← isSubCarrier r `ENNReal) then
    throwError "no subtraction notation on ENNReal; use ENNReal.monus or cast explicitly to EReal"
  if (← getEnv).contains `EReal.sub then
    let lE ← isSubCarrier l `EReal
    let rE ← isSubCarrier r `EReal
    if lE != rE && !isUnknown l && !isUnknown r then
      if (← ambientBinaryOp? ``HSub ``HSub.hSub l r).isSome then return none
    let mut checked := lE || rE
    if !checked && isUnknown l && isUnknown r then
      if let some ty := maxType? then
        checked := ← isSubCarrier ty `EReal
    if checked then return some (← checkedApp `EReal.sub #[lhs, rhs])
  -- Tactic attributes elaborate schematic patterns such as `_ - _` without resolving instances.
  if !(← read).ignoreTCFailures && ((← carrierCanChange l) || (← carrierCanChange r)) then
    let operands := #[Arg.expr (← markSubOperand lhs), Arg.expr (← markSubOperand rhs)]
    let application ← elabAppArgs f #[] operands none
      (explicit := false) (ellipsis := false) (resultIsOutParamSupport := false)
    scheduleSubCheck application
    if ← keepsSubtractionWitnesses then return some application
    -- Keep the guard in non-tracking elaboration contexts.
    return some (mkAnnotation `Mathlib.Elab.OperatorTree.guardApplication application)
  return none

private def isOrderComparison (f : Expr) : Bool :=
  f.isConstOf ``LT.lt || f.isConstOf ``LE.le || f.isConstOf ``GT.gt || f.isConstOf ``GE.ge

-- Heterogeneous operators may only reveal a Nat or Fin result after their
-- operands have been elaborated. Check the actual operands of the relation
-- before ordinary application can insert a modular cast.
private def orderOperands (f lhs rhs : Expr) : TermElabM (Expr × Expr) := do
  unless isOrderComparison f do return (lhs, rhs)
  unless ← mixedFinNat (← inferType lhs) (← inferType rhs) do return (lhs, rhs)
  let nat := Lean.mkConst ``Nat
  return (← ensureHasType nat lhs, ← ensureHasType nat rhs)

private def mkBinOp (rules : Rules) (maxType? : Option Expr) (lazy : Bool)
    (f lhs rhs : Expr) : TermElabM Expr := do
  if let some result ← extendedSub? maxType? f lhs rhs then return result
  if let some result ← rules.binOp? maxType? f lhs rhs then return result
  let (lhs, rhs) ← orderOperands f lhs rhs
  let rhs ← if lazy then mkFunUnit rhs else pure rhs
  elabAppArgs f #[] #[Arg.expr lhs, Arg.expr rhs] none
    (explicit := false) (ellipsis := false) (resultIsOutParamSupport := false)

private def mkUnOp (rules : Rules) (maxType? : Option Expr) (f arg : Expr) : TermElabM Expr := do
  if let some result ← rules.unOp? maxType? f arg then return result
  elabAppArgs f #[] #[Arg.expr arg] none
    (explicit := false) (ellipsis := false) (resultIsOutParamSupport := false)

/-- Construct the expression of an operator tree. `maxType?` is the uniform type of the tree,
when the analysis determined one; it resolves pending operand types of checked operations. -/
private def toExprCore (rules : Rules) (t : Tree) (maxType? : Option Expr) : TermElabM Expr := do
  match t with
  | .term _ trees e =>
    modifyInfoState (fun s => { s with trees := s.trees ++ trees }); return e
  | .binop ref kind f lhs rhs =>
    withRef ref <|
      withTermInfoContext' .anonymous ref do
        mkBinOp rules maxType? (kind == .lazy) f (← toExprCore rules lhs maxType?)
          (← toExprCore rules rhs maxType?)
  | .unop ref f arg =>
    withRef ref <|
      withTermInfoContext' .anonymous ref do
        mkUnOp rules maxType? f (← toExprCore rules arg maxType?)
  | .sourceCarrier carrier nested =>
    let value ← toExprCore rules nested maxType?
    if ← keepsSubtractionWitnesses then
      rememberSourceCarrier carrier
      return value
    return mkAnnotation `Mathlib.Elab.OperatorTree.guardSourceCarrier
      (.letE `originalSubCarrier (← inferType carrier) carrier (value.liftLooseBVars 0 1) true)
  | .macroExpansion macroName stx stx' nested =>
    withRef stx <|
      withTermInfoContext' macroName stx <|
        withMacroExpansion stx stx' <|
          toExprCore rules nested maxType?

/--
Auxiliary function to decide whether we should coerce `f`'s argument to `maxType` or not.
- `f` is a binary operator.
- `lhs == true` (`lhs == false`) if are trying to coerce the left-argument (right-argument).
This function assumes `f` is a heterogeneous operator (e.g., `HAdd.hAdd`, `HMul.hMul`, etc).
It returns true IF
- `f` is a constant of the form `Cls.op` where `Cls` is a class name, and
- `maxType` is of the form `C ...` where `C` is a constant, and
- There are more than one default instance. That is, it assumes the class `Cls` for the
heterogeneous operator `f`, and
  always has the monomorphic instance. (e.g., for `HAdd`, we have `instance [Add α] : HAdd α α α`),
  and
- If `lhs == true`, then there is a default instance of the form `Cls _ (C ..) _`, and
- If `lhs == false`, then there is a default instance of the form `Cls (C ..) _ _`.

The motivation is to support default instances such as
```
@[default_instance high]
instance [Mul α] : HMul α (Array α) (Array α) where
  hMul a as := as.map (a * ·)

#eval 2 * #[3, 4, 5]
```
If the type of an argument is unknown we should not coerce it to `maxType` because it would prevent
the default instance above from being even tried.
-/
private def hasHeterogeneousDefaultInstances (f : Expr) (maxType : Expr)
    (lhs : Bool) : MetaM Bool := do
  let .const fName .. := f | return false
  let .const typeName .. := maxType.getAppFn | return false
  let className := fName.getPrefix
  let defInstances ← getDefaultInstances className
  if defInstances.length ≤ 1 then return false
  for (instName, _) in defInstances do
    if let .app (.app (.app _heteroClass lhsType) rhsType) _resultType :=
        (← getConstInfo instName).type.getForallBody then
      if  lhs && rhsType.isAppOf typeName then return true
      if !lhs && lhsType.isAppOf typeName then return true
  return false

/--
Return `true` if polymorphic function `f` has a homogeneous instance of `maxType`.
The coercions to `maxType` only makes sense if such instance exists.

For example, suppose `maxType` is `Int`, and `f` is `HPow.hPow`. Then,
adding coercions to `maxType` only make sense if we have an instance `HPow Int Int Int`.
-/
private def hasHomogeneousInstance (f maxType : Expr) : TermElabM Bool := do
  let .const fName .. := f | return false
  let className := fName.getPrefix
  try
    let inst ← mkAppM className #[maxType, maxType, maxType]
    return (← trySynthInstance inst) matches .some _
  catch _ =>
    return false

mutual
  /--
  Try to coerce elements in the `t` to `maxType` when needed.
  If the type of an element in `t` is unknown we only coerce it to `maxType` if `maxType` does not
  have heterogeneous
  default instances. This extra check is approximated by `hasHeterogeneousDefaultInstances`.

  Remark: If `maxType` does not implement heterogeneous default instances, we do want to assign
  unknown types `?m` to
  `maxType` because it produces better type information propagation. Our test suite has many tests
  that would break if
  we don't do this. For example, consider the term
  ```
  eq_of_isEqvAux a b hsz (i+1) (Nat.succ_le_of_lt h) heqv.2
  ```
  `Nat.succ_le_of_lt h` type depends on `i+1`, but `i+1` only reduces to `Nat.succ i` if we know
  that `1` is a `Nat`.
  There are several other examples like that in our test suite, and one can find them by just
  replacing the
  `← hasHeterogeneousDefaultInstances f maxType lhs` test with `true`


  Remark: if `hasHeterogeneousDefaultInstances` implementation is not good enough we should refine
  it in the future.
-/
  private partial def applyCoe (rules : Rules) (t : Tree) (maxType : Expr) (isPred : Bool) :
      TermElabM Tree := do
    go t none false isPred
  where
    go (t : Tree) (f? : Option Expr) (lhs : Bool) (isPred : Bool) : TermElabM Tree := do
      match t with
      | .binop ref .leftact f lhs rhs =>
        return .binop ref .leftact f lhs (← go rhs none false false)
      | .binop ref .rightact f lhs rhs =>
        return .binop ref .rightact f (← go lhs none false false) rhs
      | .binop ref kind f lhs rhs =>
        if f.isConstOf ``HSub.hSub then
          if (← isSubCarrier maxType `ENNReal) || (← isSubCarrier maxType `EReal) then
            -- Analyze each operand as an expression in its own right. For example
            -- `(u + v) - x` must not push an EReal coercion into `u + v` when
            -- u and v are ENNReal. Conversely `(u + v : EReal)` is explicit.
            let r ← withRef ref do
              let l ← toExpr rules lhs none
              let r ← toExpr rules rhs none
              if (← isSubCarrier maxType `ENNReal) &&
                  isUnknown (← instantiateMVars (← inferType l)) &&
                  isUnknown (← instantiateMVars (← inferType r)) then
                throwError "no subtraction notation on ENNReal"
              mkBinOp rules (some maxType) (kind == .lazy) f l r
            return .term ref (← getResetInfoTrees) r
          if (← getEnv).contains `ENNReal then
            if ← hasCoe (mkConst `ENNReal) maxType then
              -- Probe only; do not commit assignments, default instances, or
              -- duplicate infotrees from this inspection to ordinary elaboration.
              for arg in #[lhs, rhs] do
                let bad ← withoutModifyingState do
                  try
                    let e ← withoutErrToSorry <| toExpr rules arg none
                    isSubCarrier (← instantiateMVars (← inferType e)) `ENNReal
                  catch ex =>
                    if ex.isInterrupt then throw ex
                    return false
                if bad then throwError "no subtraction notation on ENNReal"
        /-
          We only keep applying coercions to `maxType` if `f` is predicate or
          `f` has a homogeneous instance with `maxType`. See `hasHomogeneousInstance` for additional
          details.

          Remark: We assume `binrel%` elaborator is only used with homogeneous predicates.
        -/
        if (← pure isPred <||> hasHomogeneousInstance f maxType) then
          return .binop ref kind f (← go lhs f true false) (← go rhs f false false)
        else
          let r ← withRef ref do
            mkBinOp rules none (kind == .lazy) f (← toExpr rules lhs none) (← toExpr rules rhs none)
          let infoTrees ← getResetInfoTrees
          return .term ref infoTrees r
      | .unop ref f arg =>
        return .unop ref f (← go arg none false false)
      | .term ref trees e =>
        let type := (← instantiateMVars (← inferType e)).cleanupAnnotations
        trace[Elab.binop] "visiting {e} : {type} =?= {maxType}"
        if isUnknown type then
          if let some f := f? then
            if (← hasHeterogeneousDefaultInstances f maxType lhs) then
              -- See comment at `hasHeterogeneousDefaultInstances`
              return t
        if (← isDefEqGuarded maxType type) then
          return t
        else
          trace[Elab.binop] "added coercion: {e} : {type} => {maxType}"
          withRef ref do
            let operand ← if f?.any (·.isConstOf ``HSub.hSub) then markSubOperand e else pure e
            return .term ref trees (← mkCoe maxType operand)
      | .sourceCarrier carrier nested => return .sourceCarrier carrier (← go nested f? lhs isPred)
      | .macroExpansion macroName stx stx' nested =>
        withRef stx <| withPushMacroExpansionStack stx stx' do
          return .macroExpansion macroName stx stx' (← go nested f? lhs isPred)

  private partial def toExpr (rules : Rules) (tree : Tree) (expectedType? : Option Expr) :
      TermElabM Expr := do
    let r ← analyze tree expectedType?
    trace[Elab.binop] "hasUncomparable: {r.hasUncomparable}, \
      hasUnknown: {r.hasUnknown}, maxType: {r.max?}"
    if r.hasUncomparable || r.max?.isNone then
      let result ← toExprCore rules tree none
      ensureHasType expectedType? result
    else
      let result ← toExprCore rules (← applyCoe rules tree r.max?.get! (isPred := false)) r.max?
      unless r.hasUnknown do
        -- Record the resulting maxType calculation.
        -- We can do this when all the types are known, since in this case `hasUncomparable` is
        -- valid.
        -- If they're not known, recording maxType like this can lead to heterogeneous operations
        -- failing to elaborate.
        discard <| isDefEqGuarded (← inferType result) r.max?.get!
      trace[Elab.binop] "result: {result}"
      ensureHasType expectedType? result

end

-- An explicit coercion can take its carrier from context. Keep postponing it during
-- the probe until that carrier is known.
private def elabOperandProbeCoe (elaborate : TermElab) : TermElab := fun stx expectedType? => do
  withReader ({ · with mayPostpone := true }) <| tryPostponeIfNoneOrMVar expectedType?
  elaborate stx expectedType?

/-- Keep only an independently elaborated carrier whose metavariables, constants and local
variables still exist after restoring the enclosing elaborator state. -/
private def retainedSubCarrier? (ty : Expr) (context : MetavarContext)
    (callerEnv : Environment) (callerLCtx : LocalContext) : MetaM (Option Expr) := do
  let carrier ← instantiateMVars (← zetaReduce ty)
  unless ← carrierCanChange carrier do return none
  unless (← getMVars carrier).all (context.decls.contains ·) &&
      (collectLevelMVars {} carrier).result.all (context.lDecls.contains ·) &&
      carrier.getUsedConstants.all (callerEnv.contains ·) &&
      (carrier.find? fun e => e.isFVar && !callerLCtx.contains e.fvarId!).isNone do return none
  return some carrier

/-- Check each subtraction operand in its own right, before the surrounding tree
can insert coercions into it. Probing an operand must not solve its metavariables
or record infotrees: a numeral can still receive its carrier from this tree. -/
private def checkNatSubOperands (rules : Rules) (t : Tree) : TermElabM Tree := do
  match t with
  | .macroExpansion n ref stx t =>
    return .macroExpansion n ref stx (← checkNatSubOperands rules t)
  | .unop ref f t => return .unop ref f (← checkNatSubOperands rules t)
  | .term .. | .sourceCarrier .. => return t
  | .binop ref kind f lhs rhs =>
    let lhs ← checkNatSubOperands rules lhs
    let rhs ← checkNatSubOperands rules rhs
    let mut result := Tree.binop ref kind f lhs rhs
    if f.isConstOf ``HSub.hSub then
      for arg in #[lhs, rhs] do
        let context ← getMCtx
        let callerEnv ← getEnv
        let callerLCtx ← getLCtx
        let (bad, original?) ← withoutModifyingState <| withEnableInfoTree false do
          try
            let e ← match arg with
              | .term _ _ e => pure e
              | _ => withoutErrToSorry <| toExpr rules arg none
            let ty ← instantiateMVars (← inferType e)
            let original? ← match arg with
              | .term .. => pure none
              | _ => retainedSubCarrier? ty context callerEnv callerLCtx
            unless isUnknown ty do return (← isNatSubOperand ty, original?)
            if (← read).ignoreTCFailures then return (false, original?)
            let mvars ← getMVars e
            let pending := (← get).pendingMVars.filter (mvars.contains ·)
            let delayed ← pending.anyM fun id => do
              let some decl ← getSyntheticMVarDecl? id | return false
              return decl.kind matches .postponed ..
            unless delayed do return (false, original?)
            modify fun s => { s with pendingMVars := pending }
            -- Nested elaborators can request defaults. Keep both probe changes
            -- local to the current elaboration branch, including in asynchronous proofs.
            let env := PersistentEnvExtension.modifyState (asyncMode := .local)
              defaultInstanceExtension (← getEnv) fun (entries, _) => (entries, {})
            let env := termElabAttribute.ext.ext.modifyState (asyncMode := .local) env fun s =>
              match s.stateStack with
              | [] => s
              | top :: stack =>
                let key := ``coeNotation
                let elabs := (top.state.table.findD key []).map fun entry =>
                  if entry.declName == ``Lean.Elab.Term.elabCoe then
                    { entry with value := elabOperandProbeCoe entry.value }
                  else entry
                let state := { top.state with table := top.state.table.insert key elabs }
                { s with stateStack := { top with state } :: stack }
            withEnv env do
              Core.setMessageLog {}
              withoutErrToSorry <| withoutPostponing <| synthesizeSyntheticMVars (postpone := .yes)
              if (← Core.getMessageLog).hasErrors then return (false, none)
              let ty ← instantiateMVars ty
              return (← isNatSubOperand ty, ← retainedSubCarrier? ty context callerEnv callerLCtx)
          catch ex =>
            if ex.isInterrupt || ex.isMaxHeartbeat then throw ex
            return (false, none)
        if bad then withRef ref rejectNatSub
        if let some carrier := original? then result := .sourceCarrier carrier result
    return result

private def toCheckedTree (rules : Rules) (s : Syntax) : TermElabM Tree := do
  checkNatSubOperands rules (← toTree s)

/-- With no surrounding carrier, two standalone numerals should report the Nat diagnostic
before ordinary instance synthesis produces a second error. Nested subtraction remains deferred. -/
private def checkStandaloneSubNumerals (tree : Tree) (expectedType? : Option Expr) :
    TermElabM Unit := do
  let .binop _ _ f (.term _ _ lhs) (.term _ _ rhs) := tree | return
  unless f.isConstOf ``HSub.hSub && lhs.isAppOfArity ``OfNat.ofNat 3 &&
      rhs.isAppOfArity ``OfNat.ofNat 3 do return
  if (← read).ignoreTCFailures then return
  let expectedType? ← expectedType?.mapM instantiateMVars
  unless expectedType?.all isUnknown do return
  tryPostpone
  let natural ← withoutModifyingState do
    let application ← elabAppArgs f #[] #[Arg.expr lhs, Arg.expr rhs] none
      (explicit := false) (ellipsis := false) (resultIsOutParamSupport := false)
    synthesizeSyntheticMVarsUsingDefault
    let args := application.getAppArgs
    return (← isNatSubOperand (← instantiateMVars args[0]!)) &&
      (← isNatSubOperand (← instantiateMVars args[1]!))
  if natural then rejectNatSub

/-- Elaborate an operator tree, using the expected type to guide coercions. -/
def elabOp (rules : Rules) : TermElab := fun stx expectedType? => withSynthesizeLight do
  let tree ← toCheckedTree rules stx
  checkStandaloneSubNumerals tree expectedType?
  toExpr rules tree expectedType?

/-- Elaborate the ordinary binary operator notation `binop%`. -/
@[term_elab Lean.Parser.Term.binop] def elabBinOp : TermElab := elabOp {}

/-- Elaborate `binop_lazy%`, passing the right operand as a thunk. -/
@[term_elab Lean.Parser.Term.binop_lazy] def elabBinOpLazy : TermElab := elabOp {}

/-- Elaborate `leftact%`, where the left operand acts on the right operand. -/
@[term_elab Lean.Parser.Term.leftact] def elabLeftact : TermElab := elabOp {}

/-- Elaborate `rightact%`, where the right operand acts on the left operand. -/
@[term_elab Lean.Parser.Term.rightact] def elabRightact : TermElab := elabOp {}

/-- Elaborate unary operators through the common operator tree. -/
@[term_elab Lean.Parser.Term.unop] def elabUnOp : TermElab := elabOp {}

/--
Elaboration functions for `binrel%` and `binrel_no_prop%` notations.
We use the infrastructure for `binop%` to make sure we propagate information between the left and
right hand sides
of a binary relation.

- `binrel% R x y` elaborates `R x y` using the `binop%/...` expression trees in both `x` and `y`.
  It is similar to how `binop% R x y` elaborates but with a significant difference:
  it does not use the expected type when computing the types of the operands.
- `binrel_no_prop% R x y` elaborates `R x y` like `binrel% R x y`, but if the resulting type for `x`
and `y`
  is `Prop` they are coerced to `Bool`.
  This is used for relations such as `==` which do not support `Prop`, but we still want
  to be able to write `(5 > 2) == (2 > 1)` for example.
-/
def elabBinRelCore (rules : Rules) (noProp : Bool) (stx : Syntax)
    (expectedType? : Option Expr) : TermElabM Expr := do
  match (← resolveId? stx[1]) with
  | some f => withSynthesizeLight do
    /-
    We used to use `withSynthesize (mayPostpone := true)` here instead of `withSynthesizeLight`
    here.
    It seems too much to apply default instances at binary relations. For example, we cannot
    elaborate
    ```
    def as : List Int := [-1, 2, 0, -3, 4]
    #eval as.map fun a => ite (a ≥ 0) [a] []
    ```
    The problem is that when elaborating `a ≥ 0` we don't know yet that `a` is an `Int`.
    Then, by applying default instances, we apply the default instance to `0` that forces it to
    become an `Int`,
    and Lean infers that `a` has type `Nat`.
    Then, later we get a type error because `as` is `List Int` instead of `List Nat`.
    This behavior is quite counterintuitive since if we avoid this elaborator by writing
    ```
    def as : List Int := [-1, 2, 0, -3, 4]
    #eval as.map fun a => ite (GE.ge a 0) [a] []
    ```
    everything works.
    However, there is a drawback of using `withSynthesizeLight` instead of `withSynthesize
    (mayPostpone := true)`.
    The following cannot be elaborated
    ```
    have : (0 == 1) = false := rfl
    ```
    We get a type error at `rfl`. `0 == 1` only reduces to `false` after we have applied the default
    instances that force
    the numeral to be `Nat`. We claim this is defensible behavior because the same happens if we do
    not use this elaborator.
    ```
    have : (BEq.beq 0 1) = false := rfl
    ```
    We can improve this failure in the future by applying default instances before reporting a type
    mismatch.
    -/
    let lhsStx := stx[2]
    let rhsStx := stx[3]
    let lhs ← withRef lhsStx <| toCheckedTree rules lhsStx
    let rhs ← withRef rhsStx <| toCheckedTree rules rhsStx
    let tree := .binop stx .regular f lhs rhs
    let r ← analyze tree none (isOrderComparison f)
    trace[Elab.binrel] "hasUncomparable: {r.hasUncomparable}, \
      hasUnknown: {r.hasUnknown}, maxType: {r.max?}"
    if r.hasUncomparable || r.max?.isNone then
      -- Use default elaboration strategy + `toBoolIfNecessary`
      let lhs ← toExprCore rules lhs none
      let rhs ← toExprCore rules rhs none
      let lhs ← withRef lhsStx <| toBoolIfNecessary lhs
      let rhs ← withRef rhsStx <| toBoolIfNecessary rhs
      let (lhs, rhs) ← orderOperands f lhs rhs
      let lhsType ← inferType lhs
      let rhs ← withRef rhsStx <| ensureHasType lhsType rhs
      elabAppArgs f #[] #[Arg.expr lhs, Arg.expr rhs] expectedType?
        (explicit := false) (ellipsis := false) (resultIsOutParamSupport := false)
    else
      let mut maxType := r.max?.get!
      -- Coerce `Prop` to `Bool` for `binrel_no_prop%`; see `toBoolIfNecessary`.
      if noProp then
        if (← withNewMCtxDepth <| isDefEq maxType (mkSort Level.zero)) then
          maxType := Lean.mkConst ``Bool
      let result ← toExprCore rules (← applyCoe rules tree maxType (isPred := true)) (some maxType)
      trace[Elab.binrel] "result: {result}"
      return result
  | none   => throwUnknownConstantAt stx[1] stx[1].getId
where
  /-- If `noProp == true` and `e` has type `Prop`, then coerce it to `Bool`. -/
  toBoolIfNecessary (e : Expr) : TermElabM Expr := do
    if noProp then
      -- We use `withNewMCtxDepth` to make sure metavariables are not assigned
      if (← withNewMCtxDepth <| isDefEq (← inferType e) (mkSort Level.zero)) then
        return (← ensureHasType (Lean.mkConst ``Bool) e)
    return e

/-- Elaborate `binrel%` by coordinating coercions between the operands. -/
@[term_elab Lean.Parser.Term.binrel] def elabBinRel : TermElab := elabBinRelCore {} false

/-- Elaborate `binrel_no_prop%`, coercing propositional operands to `Bool`. -/
@[term_elab Lean.Parser.Term.binrel_no_prop] def elabBinRelNoProp : TermElab :=
  elabBinRelCore {} true

end Mathlib.Elab.OperatorTree
