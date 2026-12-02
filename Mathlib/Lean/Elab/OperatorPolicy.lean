/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Lean.Elab.BuiltinTerm
public meta import Lean.Elab.Declaration
public meta import Lean.Elab.LetRec
public import Lean.Elab.Term
public meta import Lean.Elab.BuiltinCommand
import all Lean.Elab.BuiltinCommand
public meta import Lean.Elab.BuiltinEvalCommand
import all Lean.Elab.BuiltinEvalCommand
public meta import Lean.Elab.Tactic.Guard
public meta import Lean.Elab.Tactic.Omega
public meta import Mathlib.Lean.Elab.MonusOmega
public import Mathlib.Lean.Elab.OperatorTree
import Mathlib.Tactic.Linter.Header

/-!
# Instance inference boundary for retired arithmetic operations

Slash uses installed division operations and the unit evidence required by checked exact division.
Euclidean quotients use their named operations. Slash rejects natural and integer operands.
Binary subtraction rejects natural operands before inserting coercions. Natural monus is written
`∸`; cast operands explicitly for signed subtraction. The native quotient instances, natural
subtraction instance, and retired rational operators are excluded from ordinary inference.

Instance-attribute erasures do not survive imports. These exported command elaborators apply
the same selective erasure in each importing module before delegating directly to Lean's
original elaborator. No declaration or kernel object in the official toolchain is modified.

This is an instance-inference boundary for the covered standard commands, not an all-source
semantic enforcement mechanism. Explicit references to retired constants and custom command
elaborators that directly elaborate terms or add declarations require a separate dependency audit.
-/

public meta section

namespace Mathlib.OperatorPolicy

open Lean Elab Command

/-- Remove the core instances implementing the retired operations. -/
def suppressRetiredInstances : CommandElabM Unit := do
  modifyEnv fun env => Meta.instanceExtension.modifyState env fun state =>
    #[`instSubNat, `Nat.instDiv, `Int.instDiv, `Rat.instInv, `Rat.instDiv, `Rat.instPowInt,
      `Lean.Grind.instFieldRat].foldl
      (fun state name => state.eraseCore name) state

-- Preserve native implicit lambda insertion, including after macro expansion of the authored term.
private def withoutWrapperLambda (node : Syntax) : Syntax :=
  (.node .none ``Parser.Term.explicit #[mkAtom "@", node] : Syntax).copyHeadTailInfoFrom node

private def checkedTerm (term : Syntax) : Syntax :=
  withoutWrapperLambda (Mathlib.Elab.OperatorTree.withNatSubtractionCheck term)

-- Later binders can use their predecessors' types before validation finishes.
private def checkedType (term : Syntax) : Syntax :=
  withoutWrapperLambda <|
    Mathlib.Elab.OperatorTree.withNatSubtractionCheck term (preserveShape := true)

/-- Check the type and term-valued default of an ordinary declaration or variable binder. -/
private def withCheckedBinder (b : Syntax) : Syntax := Id.run do
  if b.isOfKind ``Parser.Term.instBinder then return b.modifyArg 2 checkedType
  unless b.isOfKind ``Parser.Term.explicitBinder || b.isOfKind ``Parser.Term.implicitBinder ||
      b.isOfKind ``Parser.Term.strictImplicitBinder do return b
  let b := b.modifyArg 2 fun ty => if ty.getNumArgs == 2 then ty.modifyArg 1 checkedType else ty
  unless b.isOfKind ``Parser.Term.explicitBinder && b[3][0].isOfKind ``Parser.Term.binderDefault do
    return b
  return b.modifyArg 3 fun opt => opt.modifyArg 0 fun d => d.modifyArg 1 checkedTerm

private def checkedBinders (bs : Syntax) := bs.setArgs (bs.getArgs.map withCheckedBinder)

private def checkedOptType (opt : Syntax) : Syntax := Id.run do
  if opt.isOfKind ``Parser.Term.typeSpec then return opt.modifyArg 1 checkedType
  if opt[0].isOfKind ``Parser.Term.typeSpec then
    return opt.modifyArg 0 fun s => s.modifyArg 1 checkedType
  if opt.getNumArgs == 2 && opt[0].isAtom && opt[0].getAtomVal == ":" then
    return opt.modifyArg 1 checkedType
  return opt

private def checkedAlts (alts : Syntax) : Syntax :=
  alts.modifyArg 0 fun group => group.setArgs (group.getArgs.map fun a =>
    if a.isOfKind ``Parser.Term.matchAlt then a.modifyArg 3 checkedTerm else a)

private def checkedLetRecDecl (d : Syntax) : Syntax :=
  if !d.isOfKind ``Parser.Term.letRecDecl then d else
  d.modifyArg 2 fun decl => decl.modifyArg 0 fun body => Id.run do
    let body := body.modifyArg 1 checkedBinders |>.modifyArg 2 checkedOptType
    if body.isOfKind ``Parser.Term.letIdDecl || body.isOfKind ``Parser.Term.letPatDecl then
      return body.modifyArg 4 checkedTerm
    if body.isOfKind ``Parser.Term.letEqnsDecl then return body.modifyArg 3 checkedAlts
    return body

/-- Check local recursive definitions before Lean lifts them. This includes `where` declarations,
which Lean expands to `let rec`. -/
@[term_elab Lean.Parser.Term.letrec]
def elabCheckedLetRec : Term.TermElab := fun stx expected? => do
  let stx := stx.modifyArg 1 fun ds => ds.modifyArg 0 fun args =>
    args.setArgs (args.getArgs.map checkedLetRecDecl)
  Term.elabLetRec stx expected?

private def rootByOption := `Mathlib.OperatorPolicy.declarationByRanges

/-- Keep the literal declaration `by` visible to Lean's incremental theorem elaborator. -/
@[term_elab Lean.Parser.Term.byTactic, builtin_incremental]
def elabDeclarationBy : Lean.Elab.Term.TermElab := fun stx expected? => do
  let some (roots : Syntax) := (← getOptions).get? rootByOption | throwUnsupportedSyntax
  let some r := stx.getRange? | throwUnsupportedSyntax
  unless roots.getArgs.any (fun s => s.getRange? == some r) do throwUnsupportedSyntax
  Mathlib.Elab.OperatorTree.withSubtractionWitnesses do
    let start ← Mathlib.Elab.OperatorTree.subtractionWitnessHead
    let value ← Lean.Elab.Term.withTermInfoContext' ``Lean.Elab.Term.elabByTactic stx
        (expectedType? := expected?) do Lean.Elab.Term.elabByTactic stx expected?
    Mathlib.Elab.OperatorTree.finishNatSubtractionCheck value (witnessStart := some start)

private def checkedVal (val : Syntax) : StateT (Array Syntax) MacroM Syntax := do
  -- Lean recognizes this literal proof when registering definitional simp lemmas.
  if val matches `(declVal| := rfl) then return val
  if val.isOfKind ``Parser.Command.declValSimple then
    let rhs := val[1]
    if rhs.isOfKind ``Parser.Term.byTactic then
      if let some r := rhs.getRange? then
        modify (·.push (.node (.synthetic r.start r.stop true) .anonymous #[]))
        return val
    return val.modifyArg 1 checkedTerm
  if val.isOfKind ``Parser.Command.declValEqns then
    return val.modifyArg 0 fun a => a.modifyArg 0 checkedAlts
  if val.isOfKind ``Parser.Command.whereStructInst then
    -- Expand the record as Lean does so that later fields can constrain earlier ones.
    -- Keep the trailing `where` and `finally` on the declaration for the native elaborator.
    let simple ← liftM (m := MacroM) <| withRef val do
      let `(Parser.Command.whereStructInst| where%$kw $[$fields];* $[$_:whereDecls]?) := val
        | Macro.throwUnsupported
      let record ← `(Parser.Term.structInst| { $fields,* })
      let tail := val[1].getTailInfo? <|> val[0].getTailInfo?
      let range : SourceInfo := match kw.getPos?, tail with
        | some start, some (.original _ _ trailing _) => .synthetic start trailing.stopPos true
        | _, _ => .none
      let rhs : Term := ⟨checkedTerm (record.raw.setInfo range)⟩
      `(declVal| := $rhs)
    return simple.raw.setArg 3 val[2]
  return val

private def checkedDeclaration (decl : Syntax) : StateT (Array Syntax) MacroM Syntax := do
  unless decl.isOfKind ``Parser.Command.declaration do return decl
  let body := decl[1]
  let args ← body.getArgs.mapM fun s => do
    if s.isOfKind ``Parser.Command.declSig || s.isOfKind ``Parser.Command.optDeclSig then
      return s.modifyArg 0 checkedBinders |>.modifyArg 1 checkedOptType
    if s.isOfKind ``Parser.Command.contractDeclVal then return s.setArg 2 (← checkedVal s[2])
    if s.isOfKind nullKind && s[0].isOfKind ``Parser.Command.declValSimple then
      return s.setArg 0 (← checkedVal s[0])
    checkedVal s
  return decl.setArg 1 (body.setArgs args)

private def withCheckedDeclarations (p : StateT (Array Syntax) MacroM Syntax)
    (run : CommandElab) : CommandElabM Unit := do
  let (stx, roots) ← liftMacroM (p.run #[])
  if roots.isEmpty then run stx else
    withScope (fun s => { s with opts := s.opts.set rootByOption (mkNullNode roots) }) (run stx)

/-- Elaborate a declaration with the retired instances removed. -/
@[command_elab Lean.Parser.Command.declaration, builtin_incremental]
def elabDeclaration : CommandElab := fun stx => do
  suppressRetiredInstances
  withCheckedDeclarations (checkedDeclaration stx) Lean.Elab.Command.elabDeclaration

/-- Apply the retired-instance policy before elaborating a mutual block. -/
@[command_elab Lean.Parser.Command.mutual, builtin_incremental]
def elabMutual : CommandElab := fun stx => do
  suppressRetiredInstances
  withCheckedDeclarations (do
    let ds ← stx[1].getArgs.mapM checkedDeclaration
    return stx.setArg 1 (stx[1].setArgs ds)) Lean.Elab.Command.elabMutual

-- This synthetic syntax has no surface parser.
run_cmd modifyEnv fun env => Lean.Parser.addSyntaxNodeKind env `Mathlib.OperatorPolicy.checkedQuery

open Meta Term Mathlib.Elab.OperatorTree in
/-- Check the term, its type, and any subtraction discarded during query elaboration. -/
@[term_elab checkedQuery] def elabCheckedQuery : TermElab := fun stx expected? =>
  withSubtractionWitnesses do
    let mode := stx[1].getId
    let start ← subtractionWitnessHead
    let e ← if mode == `eval then do
        let ty ← expected?.getDM mkFreshTypeMVar
        let e ← elabTermEnsuringType stx[0] ty
        elabTermForEval.synthesizeWithHinting ty
        pure e
      else do
        let e ← elabTerm stx[0] expected?
        synthesizeSyntheticMVarsNoPostponing (ignoreStuckTC := mode == `check)
        pure e
    try
      checkSubtractionWitnesses start
      checkNatSubtraction e
      checkNatSubtraction (← inferType e)
    catch ex =>
      if mode == `failure then throw ex
      let .error _ msg := ex | throw ex
      unless msg.hasTag (· == `Mathlib.Elab.OperatorTree.naturalSubtraction) do throw ex
      unless (← Core.getMessageLog).toList.any (fun entry => entry.severity == .error &&
          entry.data.hasTag (· == `Mathlib.Elab.OperatorTree.naturalSubtraction)) do
        logException ex
      throwAbortCommand
    return e

private def checkedQueryTerm (term : Syntax) (mode : Name) : Syntax :=
  let node := Syntax.node .none `Mathlib.OperatorPolicy.checkedQuery #[term, mkIdent mode]
  withoutWrapperLambda (node.copyHeadTailInfoFrom term)

private def checkQuery (stx : Syntax) (mode : Name) : Syntax :=
  if (mode == `check || mode == `failure) && stx[1].isIdent then stx
  else stx.setArg 1 (checkedQueryTerm stx[1] mode)

private def runChecked (stx : Syntax) (monad : Name) : CommandElabM Unit := do
  let seq : TSyntax ``Lean.Parser.Term.doSeq := ⟨stx[1]⟩
  let action ← withRef stx `(discard do $seq)
  let expected := mkApp (mkConst monad) (mkConst ``Unit)
  elabEvalCore false stx[0] (checkedQueryTerm action `guard) expected

/-- Run `#synth` in the instance environment with retired instances removed. -/
@[command_elab Lean.Parser.Command.synth]
def elabSynth : CommandElab := fun stx => do
  suppressRetiredInstances
  Lean.Elab.Command.elabSynth (checkQuery stx `guard)

/-- Apply the retired-instance policy before elaborating the term in `#check`. -/
@[command_elab Lean.Parser.Command.check]
def elabCheck : CommandElab := fun stx => do
  suppressRetiredInstances
  Lean.Elab.Command.elabCheck (checkQuery stx `check)

/-- Apply the retired-instance policy before checking the expected failure of a term. -/
@[command_elab Lean.Parser.Command.check_failure]
def elabCheckFailure : CommandElab := fun stx => do
  suppressRetiredInstances
  Lean.Elab.Command.elabCheckFailure (checkQuery stx `failure)

/-- Elaborate the term in `#eval` after removing retired instances. -/
@[command_elab Lean.Parser.Command.eval]
def elabEval : CommandElab := fun stx => do
  suppressRetiredInstances
  Lean.Elab.Command.elabEval (checkQuery stx `eval)

/-- Elaborate the term in `#eval!` under the retired-instance policy. -/
@[command_elab Lean.Parser.Command.evalBang]
def elabEvalBang : CommandElab := fun stx => do
  suppressRetiredInstances
  Lean.Elab.Command.elabEvalBang (checkQuery stx `eval)

/-- Apply the retired-instance policy before elaborating a `run_cmd` action. -/
@[command_elab Lean.runCmd]
def elabRunCmd : CommandElab := fun stx => do
  suppressRetiredInstances
  runChecked stx ``CommandElabM

/-- Apply the retired-instance policy before elaborating a `run_elab` action. -/
@[command_elab Lean.runElab]
def elabRunElab : CommandElab := fun stx => do
  suppressRetiredInstances
  runChecked stx ``Term.TermElabM

/-- Apply the retired-instance policy before elaborating a `run_meta` action. -/
@[command_elab Lean.runMeta]
def elabRunMeta : CommandElab := fun stx => do
  suppressRetiredInstances
  runChecked stx ``MetaM

/-- Elaborate the binders of a `variable` command with the retired instances removed. -/
@[command_elab Lean.Parser.Command.variable]
def elabVariable : CommandElab := fun stx => do
  suppressRetiredInstances
  Lean.Elab.Command.elabVariable (stx.modifyArg 1 checkedBinders)

/-- Apply the retired-instance policy before elaborating the term to reduce. -/
@[command_elab Lean.reduceCmd]
def elabReduce : CommandElab
  | `(#reduce%$tk $cfg $term) => do
    suppressRetiredInstances
    let cfg ← Lean.Elab.Command.elabReduceConfig cfg
    let mode := if cfg.ignoreStuckTC then `check else `guard
    Lean.Elab.Command.elabReduce.go tk (checkedQueryTerm term mode) cfg
  | _ => throwUnsupportedSyntax

/-- Apply the retired-instance policy before elaborating an initialization declaration. -/
@[command_elab Lean.Parser.Command.initialize]
def elabInitialize : CommandElab := fun stx => do
  suppressRetiredInstances
  Lean.Elab.Command.elabInitialize stx

/-- Elaborate the condition tested by `#guard` under the retired-instance policy. -/
@[command_elab Lean.Parser.Command.guardCmd]
def elabGuard : CommandElab := fun stx => do
  suppressRetiredInstances
  Lean.Elab.Tactic.GuardExpr.evalGuardCmd (checkQuery stx `guard)

open Meta Term Tactic.GuardExpr Mathlib.Elab.OperatorTree in
/-- Check both operands after the usual joint type inference of `#guard_expr`. -/
@[command_elab Lean.Parser.Command.guardExprCmd]
def elabGuardExpr : CommandElab
  | `(command| #guard_expr $lhs $eq:equal $rhs) => do
    suppressRetiredInstances
    runTermElabM fun _ => withSubtractionWitnesses do
      let start ← subtractionWitnessHead
      let some kind := equal.toMatchKind eq | throwUnsupportedSyntax
      -- Keep the elaboration order of `elabAndEvalMatchKind`: each side can constrain the other.
      let ok ← withoutErrToSorry do
        let left ← elabTerm lhs none
        let right ← elabTerm rhs none
        discard <| isDefEqGuarded (← inferType left) (← inferType right)
        synthesizeSyntheticMVarsNoPostponing
        let left ← instantiateMVars left
        let right ← instantiateMVars right
        let ok ← kind.isEq left right
        checkSubtractionWitnesses start
        for operand in #[left, right] do
          checkNatSubtraction operand
          checkNatSubtraction (← inferType operand)
        return ok
      unless ok do throwError "Failed: `{lhs}` is not {kind.toStringDescr} `{rhs}`"
  | _ => throwUnsupportedSyntax

open Meta Tactic in
/-- The official `omega` solver uses core integer division to prove facts about remainder.
Give the solver a goal-local instance, with configuration elaborated under the
ordinary instance policy. -/
@[tactic Lean.Parser.Tactic.omega]
def elabOmega : Tactic
  | `(tactic| omega%$tk $cfg:optConfig) => do
    withReducibleAndInstances (evalAssumption tk) <|> do
      let cfg ← Lean.Elab.Tactic.Omega.elabOmegaConfig cfg
      if (← getErasedInstances).contains `Int.instDiv then
        evalTactic (← `(tactic| letI : Div Int := Int.instDiv))
      if cfg.splitNatSub then addNatMonusFacts
      Lean.Elab.Tactic.Omega.omegaTactic cfg
  | _ => throwUnsupportedSyntax

end Mathlib.OperatorPolicy
