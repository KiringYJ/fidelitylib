/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Lean.Elab.BuiltinTerm
public meta import Lean.Elab.Declaration
public meta import Lean.Elab.LetRec
import all Lean.Elab.MutualInductive
public import Lean.Elab.Term
public meta import Lean.Elab.BuiltinCommand
import all Lean.Elab.BuiltinCommand
public meta import Lean.Elab.BuiltinEvalCommand
import all Lean.Elab.BuiltinEvalCommand
public meta import Lean.Elab.Tactic.Guard
public meta import Lean.Elab.Tactic.Omega
public meta import Lean.Meta.Tactic.Grind.Attr
public meta import Mathlib.Lean.Elab.MonusOmega
public import Mathlib.Lean.Elab.OperatorTree
import Mathlib.Tactic.Linter.Header

/-!
# Instance inference boundary for retired operations

Slash uses installed division operations and the unit evidence required by checked exact division.
Euclidean quotients use their named operations. Slash rejects natural and integer operands.
Binary subtraction rejects natural operands before inserting coercions. Natural monus is written
`∸`; cast operands explicitly for signed subtraction. The native quotient instances, natural
subtraction instance, retired rational operators, and Batteries `Union`/`Inter` instances on
`List` (along with their `simp`/`grind` lemmas elaborated against those instances) are excluded
from ordinary inference and automation. Named `List.union` and `List.inter` remain available.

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

/-- Remove the core and external instances implementing retired operations, along with
imported `simp` and `grind` lemmas elaborated against retired `List` set-operator instances. -/
def suppressRetiredInstances : CommandElabM Unit := do
  modifyEnv fun env =>
    let env := Meta.instanceExtension.modifyState env fun state =>
      #[`instSubNat, `Nat.instDiv, `Int.instDiv, `Rat.instInv, `Rat.instDiv, `Rat.instPowInt,
        `Lean.Grind.instFieldRat, `List.instUnionOfBEq_batteries,
        `List.instInterOfBEq_batteries].foldl
        (fun state name => state.eraseCore name) state
    let retiredListLemmas := #[`List.nil_union, `List.cons_union, `List.mem_union_iff,
      `List.mem_inter_iff]
    let env := Meta.simpExtension.modifyState env fun state =>
      retiredListLemmas.foldl (fun state name => state.eraseCore (.decl name)) state
    Meta.Grind.grindExt.modifyState env fun state =>
      { state with
          ematch := retiredListLemmas.foldl (fun ematch name => ematch.erase (.decl name))
            state.ematch }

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
private def withCheckedBinder (b : Syntax) (checkBareInstances := true) : Syntax := Id.run do
  if b.isOfKind ``Parser.Term.instBinder then
    if !checkBareInstances && b[2].isIdent then return b
    return b.modifyArg 2 checkedType
  unless b.isOfKind ``Parser.Term.explicitBinder || b.isOfKind ``Parser.Term.implicitBinder ||
      b.isOfKind ``Parser.Term.strictImplicitBinder do return b
  let b := b.modifyArg 2 fun ty => if ty.getNumArgs == 2 then ty.modifyArg 1 checkedType else ty
  unless b.isOfKind ``Parser.Term.explicitBinder && b[3][0].isOfKind ``Parser.Term.binderDefault do
    return b
  return b.modifyArg 3 fun opt => opt.modifyArg 0 fun d => d.modifyArg 1 checkedTerm

private def checkedBinders (bs : Syntax) := bs.setArgs (bs.getArgs.map (withCheckedBinder ·))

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
  Mathlib.Elab.OperatorTree.withFinallyOwner <| Term.elabLetRec stx expected?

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

run_cmd modifyEnv fun env => Lean.Parser.addSyntaxNodeKind env `Mathlib.OperatorPolicy.checkFinallySubtractions

open Meta Tactic Mathlib.Elab.OperatorTree in
/-- Recheck this declaration's source operands after the native `finally` tactic assigns its holes. -/
@[tactic checkFinallySubtractions, builtin_incremental]
def evalFinallySubtractions : Tactic := fun stx => do
  withSubtractionWitnesses do
    evalTactic stx[0]
    try checkSubtractionWitnesses none
    catch ex =>
      let .error ref msg := ex | throw ex
      let pos := (← getFileMap).toPosition (ref.getPos?.getD 0)
      unless isNatSubtractionDiagnostic msg && (← Core.getMessageLog).toList.any
          (fun m => m.severity == .error && m.pos == pos && isNatSubtractionDiagnostic m.data) do
        throw ex
      throwAbortCommand

private structure DeclarationChecks where
  byRanges : Array Syntax := #[]
  hasFinally : Bool := false

private def checkedFinally (opt : Syntax) : StateT DeclarationChecks MacroM Syntax := do
  let clause := opt[0][2][0]
  let ts := clause[1]
  unless clause.isOfKind ``Parser.Term.whereFinally && ts.getNumArgs > 0 do return opt
  modify fun s => { s with hasFinally := true }
  let checked := (Syntax.node .none `Mathlib.OperatorPolicy.checkFinallySubtractions #[ts])
    |>.copyHeadTailInfoFrom ts
  return opt.modifyArg 0 fun w => w.modifyArg 2 fun c => c.modifyArg 0 fun f => f.setArg 1 checked

private def checkedVal (val : Syntax) : StateT DeclarationChecks MacroM Syntax := do
  -- Lean recognizes this literal proof when registering definitional simp lemmas.
  if val matches `(declVal| := rfl) then return val
  if val.isOfKind ``Parser.Command.declValSimple then
    let val := val.setArg 3 (← checkedFinally val[3])
    let rhs := val[1]
    if rhs.isOfKind ``Parser.Term.byTactic then
      if let some r := rhs.getRange? then
        let range := Syntax.node (.synthetic r.start r.stop true) .anonymous #[]
        modify fun s => { s with byRanges := s.byRanges.push range }
        return val
    return val.modifyArg 1 checkedTerm
  if val.isOfKind ``Parser.Command.declValEqns then
    let a := val[0].modifyArg 0 checkedAlts
    return val.setArg 0 (a.setArg 2 (← checkedFinally a[2]))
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
    return simple.raw.setArg 3 (← checkedFinally val[2])
  return val

private def checkedSignature (sig : Syntax) : Syntax :=
  sig.modifyArg 0 checkedBinders |>.modifyArg 1 checkedOptType

-- The native elaborator reads the leading binder overrides before elaborating any types.
-- Only bare identifiers that may expand to new instance types need a term wrapper.
private def checkedMemberSignature (checkBareInstances : Bool) (params : Array Name)
    (sig : Syntax) : Syntax := Id.run do
  let binders := sig[0].getArgs
  let firstType := if !checkBareInstances then 0 else binders.findIdx fun binder =>
    match Lean.Elab.Command.typelessBinder? binder with
    | some (ids, _) => !ids.all (fun id => params.contains id.getId)
    | none => true
  let binders := binders.mapIdx fun i binder =>
    if i < firstType then binder else withCheckedBinder binder checkBareInstances
  return (sig.setArg 0 (sig[0].setArgs binders)).modifyArg 1 checkedOptType

private def paramNames (sig : Syntax) : Array Name :=
  sig[0].getArgs.flatMap fun binder =>
    if binder.isIdent then #[binder.getId]
    else if binder.isOfKind ``Parser.Term.instBinder then
      if binder[1][0].isIdent then #[binder[1][0].getId] else #[]
    else binder[1].getArgs.filterMap fun id => if id.isIdent then some id.getId else none

private def checkedCtor (checkSig : Syntax → Syntax) (ctor : Syntax) : Syntax :=
  if ctor.isOfKind ``Parser.Command.ctor then ctor.modifyArg 4 checkSig else ctor

private def checkedFieldDefault (opt : Syntax) : Syntax :=
  if opt[0].isOfKind ``Parser.Term.binderDefault then
    opt.modifyArg 0 fun d => d.modifyArg 1 checkedTerm
  else opt

private def checkedStructField (checkSig : Syntax → Syntax) (field : Syntax) : Syntax :=
  if field.isOfKind ``Parser.Command.structSimpleBinder then
    field.modifyArg 2 checkSig |>.modifyArg 3 checkedFieldDefault
  else if field.isOfKind ``Parser.Command.structExplicitBinder then
    field.modifyArg 3 checkSig |>.modifyArg 4 checkedFieldDefault
  else if field.isOfKind ``Parser.Command.structImplicitBinder ||
      field.isOfKind ``Parser.Command.structInstBinder then
    field.modifyArg 3 checkSig
  else field

private def checkedInductiveMembers (body : Syntax) (checkBareInstances : Bool) : Syntax :=
  let checkSig := checkedMemberSignature checkBareInstances (paramNames body[2])
  if body.isOfKind ``Parser.Command.inductive || body.isOfKind ``Parser.Command.coinductive ||
      body.isOfKind ``Parser.Command.classInductive then
    body.modifyArg 4 fun ctors => ctors.setArgs (ctors.getArgs.map (checkedCtor checkSig))
  else if body.isOfKind ``Parser.Command.structure then
    body.modifyArg 4 fun whereOpt => whereOpt.modifyArg 2 fun fields =>
      fields.modifyArg 0 fun entries => entries.setArgs (entries.getArgs.map (checkedStructField checkSig))
  else body

private def hasIdentifierMacros : CommandElabM Bool := do
  return !(macroAttribute.getEntries (← getEnv) identKind).isEmpty

private def checkedDeclaration (checkBareInstances : Bool) (decl : Syntax) :
    StateT DeclarationChecks MacroM Syntax := do
  unless decl.isOfKind ``Parser.Command.declaration do return decl
  let body := checkedInductiveMembers decl[1] checkBareInstances
  let args ← body.getArgs.mapM fun s => do
    if s.isOfKind ``Parser.Command.declSig || s.isOfKind ``Parser.Command.optDeclSig then
      return checkedSignature s
    if s.isOfKind ``Parser.Command.contractDeclVal then return s.setArg 2 (← checkedVal s[2])
    if s.isOfKind nullKind && s[0].isOfKind ``Parser.Command.declValSimple then
      return s.setArg 0 (← checkedVal s[0])
    checkedVal s
  return decl.setArg 1 (body.setArgs args)

private def withCheckedDeclarations (p : StateT DeclarationChecks MacroM Syntax)
    (run : CommandElab) : CommandElabM Unit := do
  let (stx, checks) ← liftMacroM (p.run {})
  if checks.byRanges.isEmpty && !checks.hasFinally then return ← run stx
  withScope (fun s =>
    let opts := if checks.hasFinally then Mathlib.Elab.OperatorTree.trackFinallyOwners s.opts
      else s.opts
    { s with opts := opts.set rootByOption (mkNullNode checks.byRanges) }) (run stx)

open Mathlib.Elab.OperatorTree in
private def naturalSubtractionErrorCount (log : MessageLog) : Nat :=
  let countTaggedError (n : Nat) (msg : Message) :=
    if msg.severity == .error && isNatSubtractionDiagnostic msg.data then n + 1 else n
  log.unreported.foldl countTaggedError (log.reported.foldl countTaggedError 0)

-- Native recovery can install declarations after a deferred source subtraction check fails.
-- Preserve diagnostics and restore the environment when that policy rejects this declaration.
private def withSubtractionRecovery (run : CommandElabM Unit) : CommandElabM Unit := do
  let before ← get
  try run
  finally
    let messages := (← get).messages
    if messages.hasErrors &&
        naturalSubtractionErrorCount before.messages < naturalSubtractionErrorCount messages then
      setEnv before.env

/-- Elaborate a declaration with the retired instances removed. -/
@[command_elab Lean.Parser.Command.declaration, builtin_incremental]
def elabDeclaration : CommandElab := fun stx => do
  suppressRetiredInstances
  let checkBareInstances ← hasIdentifierMacros
  withSubtractionRecovery <|
    withCheckedDeclarations (checkedDeclaration checkBareInstances stx) Lean.Elab.Command.elabDeclaration

/-- Apply the retired-instance policy before elaborating a mutual block. -/
@[command_elab Lean.Parser.Command.mutual, builtin_incremental]
def elabMutual : CommandElab := fun stx => do
  suppressRetiredInstances
  let checkBareInstances ← hasIdentifierMacros
  withSubtractionRecovery <|
    withCheckedDeclarations (do
      let ds ← stx[1].getArgs.mapM (checkedDeclaration checkBareInstances)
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
      unless isNatSubtractionDiagnostic msg do throw ex
      unless (← Core.getMessageLog).toList.any (fun entry => entry.severity == .error &&
          isNatSubtractionDiagnostic entry.data) do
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
  let checkBareInstances ← hasIdentifierMacros
  let names ← if checkBareInstances then
    (← getScope).varDecls.flatMapM getBracketedBinderIds
  else pure #[]
  let binders := stx[1].getArgs.map fun binder =>
    let rebindsVariable := binder[2].isIdent && names.contains binder[2].getId
    withCheckedBinder binder (checkBareInstances && !rebindsVariable)
  Lean.Elab.Command.elabVariable (stx.setArg 1 (stx[1].setArgs binders))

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
