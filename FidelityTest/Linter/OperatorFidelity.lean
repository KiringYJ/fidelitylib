/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.Tactic.Linter.OperatorFidelity
import all Mathlib.Tactic.Linter.OperatorFidelity
import all Aesop.Util.Basic
import all Batteries.Data.BinomialHeap.Basic
import Mathlib.Lean.ContextInfo
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Nat.Monus
import Mathlib.Data.Nat.Monus.Lemmas
import Mathlib.Data.List.Basic
public import Mathlib.Lean.Expr.Basic
public import Init.Data.String.Lemmas.Pattern.Memcmp
import Mathlib.Util.AtomM
import Mathlib.Tactic.ClickSuggestions.SectionState
import all Mathlib.Tactic.Translate.UnfoldBoundary
import all Std.Data.HashSet.Basic
import all Lean.Expr
import all Lean.Util.Sorry
import all Mathlib.Lean.Elab.Tactic.Meta
import all Lean.Elab.Tactic.Meta
import all Lean.Elab.Term.TermElabM
import all Lean.Meta.Basic
import all Lean.CoreM
import all Init.Data.Array.Basic
import all Init.Data.List.Control
import all Init.System.ST
import all Init.System.IO

/-!
# Tests for the operator-fidelity linter
-/

open Lean Elab Command
open Mathlib.Linter.OperatorFidelity

namespace OperatorFidelityTest

class ScopedCertificate : Prop where
  witness : ∃ _ : Nat, True

set_option linter.defProp false in
@[instance_reducible] private def scopedCertificate (a b : Nat) : ScopedCertificate :=
  ⟨⟨Nat.div a b, trivial⟩⟩

private def useScopedCertificate (_ : ScopedCertificate) : Nat := 1

def scopedProofUse (a b : Nat) : Nat := useScopedCertificate (scopedCertificate a b)

/--
info: scopedCertificate: Nat.div from scopedCertificate (Mathlib.Linter.OperatorFidelity.SourceOwnership.project)
-/
#guard_msgs (whitespace := lax) in
#operator_fidelity with_proofs in FidelityTest.Linter.OperatorFidelity

private def coveredPair (n : Nat) : Nat × Nat := (n, 1)

def selectedLawfulField (a : Nat) : Nat := (coveredPair (Nat.div a 0)).2

def selectedNativeQuotient (a : Nat) : Nat := (coveredPair (Nat.div a 0)).1

/--
error: Operator-fidelity semantic audit failed:

      selectedNativeQuotient: data: Nat.div
-/
#guard_msgs (whitespace := lax) in
#operator_fidelity in FidelityTest.Linter.OperatorFidelity

def badDirect (q : Rat) : Rat := Rat.inv q

private def badPrivateAlias (q : Rat) : Rat := badDirect q

def badDisguisedAlias (q : Rat) : Rat := badPrivateAlias q

-- Exercise the same two-layer selection with this negative fixture as the support package.
-- The public alias reaches the forbidden data through another alias. The certificate is proof-only.
/--
info: scopedCertificate: Nat.div from scopedCertificate (Mathlib.Linter.OperatorFidelity.SourceOwnership.project)
---
error: Operator-fidelity semantic audit failed:

      badDirect: data: Rat.inv
-/
#guard_msgs (whitespace := lax) in
run_cmd do
  let env ← getEnv
  let owners := #[``badDisguisedAlias, ``scopedProofUse]
  let selected ← liftCoreM <| addPackageSupport env owners env.mainModule
  enforceSemanticAudit selected (reportProofs := true)

def badConstructor (n : Int) (d : Nat) : Rat := mkRat n d

def BadPredicate (q : Rat) : Prop := Rat.inv q = q

structure Package where
  value : Rat
  law : True

def badPackage : Package where
  value := Rat.div 1 0
  law := True.intro

opaque consumeRetiredProof : Rat.inv 0 = 0 → True

opaque consumeProof {P : Prop} : P → True

set_option linter.defProp false in
def proofUsesRetiredOperator : True := consumeRetiredProof Rat.inv_zero

set_option linter.defProp false in
def proofUsesOfficialRetiredOperator : True := consumeProof Rat.inv_zero

private theorem retiredWitness : ∃ q : Rat, q = 0 := ⟨Rat.inv 0, Rat.inv_zero⟩

theorem inheritedRetiredWitness : ∃ q : Rat, q = 0 := retiredWitness

def goodPackage : Package where
  value := Rat.normalize 1 2 (by decide)
  law := True.intro

structure ProofPackage where
  value : Rat
  law : Rat.inv value = Rat.inv (value + 0)

def proofPackage : ProofPackage where
  value := Rat.normalize 1 2 (by decide)
  law := congrArg Rat.inv (Rat.add_zero _).symm

def goodArithmetic (q r : Rat) : Rat := q * r + 1

def goodNormalize : Rat := Rat.normalize 3 4 (by decide)

def goodRationalRounding (q : Rat) : Int × Int := (q.floor, q.ceil)

def badRationalRoundingArgument (q r : Rat) : Int := (Rat.div q r).floor

def goodUnitsInverse (u : Ratˣ) : Rat := ↑u⁻¹

structure MixedOperations where
  selected : Rat → Rat
  unusedRetired : Rat → Rat

def mixedOperations : MixedOperations where
  selected q := q * q
  unusedRetired := Rat.inv

def goodSelectedProjection (q : Rat) : Rat := mixedOperations.selected q

def badConditionalProjection (p : Bool) : Rat → Rat :=
  (if p then mixedOperations else ⟨Rat.inv, Rat.neg⟩).selected

def goodConditionalProjection (p : Bool) : Rat → Rat :=
  (if p then mixedOperations else ⟨Rat.neg, Rat.inv⟩).selected

def goodDependentProjection (q : Rat) : Rat → Rat :=
  (if h : q = 0 then mixedOperations else
    ⟨Rat.neg, fun r => (fun (_ : q ≠ 0) => Rat.inv r) h⟩).selected

def unknownProjection (transform : MixedOperations → MixedOperations) : Rat → Rat :=
  (transform mixedOperations).selected

def badReducibleChoice : Nat :=
  (if Nat.div 8 2 = 4 then (⟨0, 0⟩ : PProd Nat Nat) else ⟨1, 1⟩).snd

private def pairWithCertificate (_ : (0 : Nat) = 0) : PProd Nat Nat := ⟨0, 7⟩

def projectionWithOfficialCertificate : Nat := (pairWithCertificate (Nat.div_zero 1)).snd

structure CertifiedNat where
  value : Nat
  certificate : ∃ _ : Nat, True

structure WithDiscardedCertificate where
  value : Nat
  payload : CertifiedNat

def projectionWithUnusedCertificate (a b : Nat) : Nat :=
  (⟨0, ⟨0, ⟨Nat.div a b, trivial⟩⟩⟩ : WithDiscardedCertificate).value

private theorem ignoreNat (_ : Nat) : True := trivial

theorem proofWithStuckProjection (transform : PProd Nat Nat → PProd Nat Nat) (a b : Nat) :
    True := ignoreNat (transform ⟨Nat.div a b, 0⟩).snd

theorem proofWithCoreExact (a b : Nat) (h : b ∣ a) : True :=
  ignoreNat (a.divExact b h)

meta def tacticWithRetiredComputation (a b : Nat) : Lean.Elab.Tactic.Tactic := fun _ =>
  if Nat.div a b = 0 then pure () else throwError "expected a zero quotient"

meta def checkerWithRetiredComputation (a b : Nat) : Lean.Core.CoreM Unit :=
  if Nat.div a b = 0 then pure () else throwError "expected a zero quotient"

meta def checkerWithRetiredDefault (a b : Nat) (q : Nat := Nat.div a b) : Lean.Core.CoreM Unit :=
  if q = 0 then pure () else throwError "expected a zero quotient"

def checksSyntaxWithRetiredComputation (_ : Expr) (a b : Nat) : Lean.Meta.MetaM Bool :=
  pure (Nat.div a b == 0)

def dataWithRetiredDefault (a b : Nat) (q : Nat := Nat.div a b) : Nat := q

meta def tacticWithRetiredSignature (a b : Nat) (_ : Nat.div a b = 0) :
    Lean.Elab.Tactic.Tactic := fun _ => pure ()

meta def tacticReturningData (_ : Expr) (a b : Nat) : Lean.Elab.Tactic.TacticM Nat :=
  pure (Nat.div a b)

private inductive SyntaxPayload
  | term : Lean.Syntax.Term → SyntaxPayload

private structure WrappedSyntaxPayload where
  stx : Option SyntaxPayload

private structure MixedPayload where
  stx : Lean.Syntax.Term
  value : Nat

private meta def tacticReturningSyntax (stx : Lean.Syntax.Term) (a b : Nat) :
    Lean.Meta.MetaM WrappedSyntaxPayload :=
  pure ⟨if Nat.div a b = 0 then some (.term stx) else none⟩

private meta def tacticReturningMixedData (stx : Lean.Syntax.Term) (a b : Nat) :
    Lean.Meta.MetaM MixedPayload :=
  pure ⟨stx, Nat.div a b⟩

meta def tacticReturningSyntaxPair (stx : Syntax) (a b : Nat) :
    Lean.Meta.MetaM (Syntax × Expr) :=
  pure (stx, mkNatLit (Nat.div a b))

meta def tacticReturningMixedPair (stx : Syntax) (a b : Nat) :
    Lean.Meta.MetaM (Syntax × Nat) :=
  pure (stx, Nat.div a b)

private abbrev MixedCompilerM (α : Type) := Lean.Meta.MetaM (α × Nat)

meta def tacticReturningMixedAlias (stx : Syntax) (a b : Nat) : MixedCompilerM Syntax :=
  show Lean.Meta.MetaM (Syntax × Nat) from pure (stx, Nat.div a b)

meta def tacticWithMathematicalState (stx : Syntax) (a b : Nat) :
    StateT Nat Lean.Meta.MetaM Syntax := fun _ => pure (stx, Nat.div a b)

meta section

private structure CompilerResult where
  term : Expr

private abbrev CompilerM := StateT Unit MetaM

private partial def recursiveCompiler (a b n : Nat) : CompilerM CompilerResult :=
  if n == 0 then pure ⟨mkNatLit (Nat.div a b)⟩ else recursiveCompiler a b (n ∸ 1)

end

local macro "supplyRetiredQuotient" "(" a:term "," b:term ")" : tactic =>
  `(tactic| exact Nat.div $a $b)

def emittedQuotient (a b : Nat) : Nat := by supplyRetiredQuotient (a, b)

-- These are the elaborated applications of the original native `/` notation, including the
-- adapter from `Div` to `HDiv` and an alias of the natural-number instance.
private abbrev nativeNatInstance := Nat.instDiv

def oldNatNotation (a b : Nat) : Nat :=
  @HDiv.hDiv Nat Nat Nat (@instHDiv Nat nativeNatInstance) a b

def OldIntPredicate (a b : Int) : Prop :=
  @HDiv.hDiv Int Int Int (@instHDiv Int Int.instDiv) a b = a

def badCheckedWrapper (a b : Nat) (_ : b ≠ 0) : Nat := Nat.div a b

def badExactQuotient (a b : Nat) (h : b ∣ a) : Nat := a.divExact b h

def badGuardedExactQuotient (a b : Nat) (_ : b ≠ 0) (h : b ∣ a) : Nat :=
  a.divExact b h

theorem nativeProofUse : True := consumeProof (Nat.div_zero 1)

theorem retiredIff : True ∧ True ↔ True := ⟨fun _ => nativeProofUse, fun h => ⟨h, h⟩⟩

theorem proofThroughIff : True := retiredIff.mp ⟨trivial, trivial⟩

theorem sharedCaller : True := nativeProofUse

def proofArgumentValue (_ : ∃ _ : Nat, True) : Nat := 0

theorem proofArgumentInStatement (a b : Nat) :
    proofArgumentValue ⟨Nat.div a b, trivial⟩ = 0 := rfl

def goodNatWorker (a b : Nat) (h : b ≠ 0) : Nat :=
  Nat.div.go b (Nat.pos_of_ne_zero h) a.succ a (Nat.lt_succ_self _)

def goodLcm (a b : Nat) : Nat := a.lcm b

def badLcmArgument (a b : Nat) : Nat := (Nat.div a b).lcm b

def goodSqrt (a : Nat) : Nat := a.sqrt

def badSqrtArgument (a b : Nat) : Nat := (Nat.div a b).sqrt

def goodBinaryLog (a : Nat) : Nat := a.log2

def badBinaryLogArgument (a b : Nat) : Nat := (Nat.div a b).log2

def goodMergeSort (xs : List Nat) : List Nat := xs.mergeSort (fun a b => decide (a ≤ b))

def badMergeSortComparator (n : Nat) (xs : List Nat) : List Nat :=
  xs.mergeSort (fun a b => decide (Nat.div a n ≤ b))

def goodBitwise (a b : Nat) : Nat := Nat.land a (Nat.shiftRight a b)

def badBitwiseArgument (a b : Nat) : Nat := Nat.land (Nat.div a b) (Nat.shiftRight a b)

def badShiftArgument (a b : Nat) : Nat := Nat.shiftRight a (Nat.div a b)

def badQuotientArgument (a b : Nat) (hb : b ≠ 0) : Nat :=
  Nat.euclideanDiv (Nat.div a b) b hb

def goodRemainders (a b : Nat) (x y : Int) : Nat × Int := (a % b, x % y)

private meta def assertContains (roots : Array Name) (root : Name) (context : String) :
    CommandElabM Unit :=
  unless roots.contains root do
    throwError "{context}: expected {root}, found {roots}"

private meta def assertEmpty (roots : Array Name) (context : String) : CommandElabM Unit :=
  unless roots.isEmpty do
    throwError "{context}: expected no roots, found {roots}"

/-- Check semantic boundaries and proof dependencies on elaborated test declarations. -/
elab "#guard_operator_fidelity" : command => do
  -- A shared theorem can itself be an audit target. No caller may borrow another
  -- caller's visited set, even when the intermediate theorem was inspected first.
  let callers := #[``nativeProofUse, ``retiredIff, ``proofThroughIff, ``sharedCaller]
  for order in #[callers, callers.reverse] do
    let uses ← liftTermElabM <| collectProofUses order
    for caller in callers do
      unless uses.any (fun u => u.declaration == caller && u.root == ``Nat.div &&
          u.sourceDeclaration == ``Nat.instDiv && u.ownership == .officialToolchain) do
        throwError "missing transitive proof source for {caller}"
  let direct ← liftTermElabM <| auditDeclaration ``badDirect
  assertContains direct.dataRoots ``Rat.inv "direct definition"

  let disguised ← liftTermElabM <| auditDeclaration ``badDisguisedAlias
  assertContains disguised.dataRoots ``Rat.inv "private indirect alias"

  let nativeNat ← liftTermElabM <| auditDeclaration ``oldNatNotation
  assertContains nativeNat.dataRoots ``Nat.div "native division through the HDiv adapter"
  let nativeInt ← liftTermElabM <| auditDeclaration ``OldIntPredicate
  assertContains nativeInt.statementRoots ``Int.ediv "native integer division in a predicate"
  for name in #[``badCheckedWrapper, ``badExactQuotient, ``badGuardedExactQuotient] do
    let result ← liftTermElabM <| auditDeclaration name
    assertContains result.dataRoots ``Nat.div s!"unchecked implementation of {name}"
  let proofUse ← liftTermElabM <| auditDeclaration ``nativeProofUse
  assertEmpty proofUse.statementRoots "faithful proposition using an official theorem"
  unless proofUse.proofUses.any (fun use => use.root == ``Nat.div &&
      use.ownership == .officialToolchain && use.sourceDeclaration == ``Nat.div_zero) do
    throwError "expected a proof dependency from Nat.div_zero, found {reprStr proofUse.proofUses}"
  for name in #[``proofThroughIff, ``proofArgumentInStatement] do
    let result ← liftTermElabM <| auditDeclaration name
    if result.hasActionableFinding then
      throwError "the proof-only use in {name} must not count as a semantic dependency"
    unless result.proofUses.any (fun use => use.root == ``Nat.div) do
      throwError "expected a proof dependency on Nat.div in {name}"
  for name in #[``proofWithStuckProjection, ``proofWithCoreExact] do
    let result ← liftTermElabM <| auditDeclaration name
    if result.hasActionableFinding || !(result.proofUses.any (fun use => use.root == ``Nat.div)) then
      throwError "expected a complete proof-only finding for {name}, found {reprStr result.proofUses}"
  for name in #[``tacticWithRetiredComputation, ``checkerWithRetiredComputation,
      ``checkerWithRetiredDefault,
      ``tacticReturningSyntax, ``tacticReturningSyntaxPair] do
    let result ← liftTermElabM <| auditDeclaration name
    if result.hasActionableFinding || !result.proofUses.any (fun use =>
        use.root == ``Nat.div && use.sourceDeclaration == name && use.ownership == .project) then
      throwError "expected the native division in {name} to be a project proof dependency"
  let tacticSignature ← liftTermElabM <| auditDeclaration ``tacticWithRetiredSignature
  assertContains tacticSignature.statementRoots ``Nat.div "retired operator in a tactic signature"
  let dataDefault ← liftTermElabM <| auditDeclaration ``dataWithRetiredDefault
  assertContains dataDefault.statementRoots ``Nat.div "retired operator in a mathematical default"
  for name in #[``checksSyntaxWithRetiredComputation, ``tacticReturningData,
      ``tacticReturningMixedData, ``tacticReturningMixedPair,
      ``tacticReturningMixedAlias, ``tacticWithMathematicalState, ``emittedQuotient] do
    let result ← liftTermElabM <| auditDeclaration name
    assertContains result.dataRoots ``Nat.div s!"retired operator in data produced by {name}"
  let implementation := Compiler.mkUnsafeRecName ``recursiveCompiler
  let generated ← liftTermElabM <| auditDeclaration implementation
  if generated.hasActionableFinding || !generated.proofUses.any (fun use =>
      use.root == ``Nat.div && use.sourceDeclaration == implementation &&
        use.ownership == .generatedProject) then
    throwError "expected a complete proof dependency in the generated compiler implementation"
  let lcmArgument ← liftTermElabM <| auditDeclaration ``badLcmArgument
  assertContains lcmArgument.dataRoots ``Nat.div "retired operator in a lawful operation's argument"
  liftTermElabM do
    let some equations ← Meta.getEqnsFor? ``Nat.lcm | throwError "expected a generated lcm equation"
    let hasProofUse ← equations.anyM fun name => do
      let result ← auditDeclaration name
      return !result.hasActionableFinding && result.proofUses.any (·.root == ``Nat.div)
    unless hasProofUse do
      throwError "expected the implementation equation to contribute a proof dependency"
  let roundingArgument ← liftTermElabM <| auditDeclaration ``badRationalRoundingArgument
  assertContains roundingArgument.dataRoots ``Rat.div "retired operator in the floor argument"
  let sqrtArgument ← liftTermElabM <| auditDeclaration ``badSqrtArgument
  assertContains sqrtArgument.dataRoots ``Nat.div "retired operator in the square root argument"
  let binaryLogArgument ← liftTermElabM <| auditDeclaration ``badBinaryLogArgument
  assertContains binaryLogArgument.dataRoots ``Nat.div "retired operator in the binary log argument"
  let mergeSortComparator ← liftTermElabM <| auditDeclaration ``badMergeSortComparator
  assertContains mergeSortComparator.dataRoots ``Nat.div "retired operator in the sort comparator"
  let quotientArgument ← liftTermElabM <| auditDeclaration ``badQuotientArgument
  assertContains quotientArgument.dataRoots ``Nat.div
    "retired operator in the guarded quotient argument"
  let branch ← liftTermElabM <| auditDeclaration ``badConditionalProjection
  assertContains branch.dataRoots ``Rat.inv "operator selected in one conditional branch"
  let choice ← liftTermElabM <| auditDeclaration ``badReducibleChoice
  assertContains choice.dataRoots ``Nat.div "operator in a reducible conditional's guard"
  let certificate ← liftTermElabM <| auditDeclaration ``projectionWithOfficialCertificate
  if certificate.hasActionableFinding || !certificate.proofUses.any (fun use =>
      use.root == ``Nat.div && use.sourceDeclaration == ``Nat.div_zero &&
        use.ownership == .officialToolchain) then
    throwError "expected a complete proof dependency from the projection's certificate"
  let unused ← liftTermElabM <| auditDeclaration ``projectionWithUnusedCertificate
  if unused.hasActionableFinding || !unused.proofUses.any (·.root == ``Nat.div) then
    throwError "expected a complete proof dependency from the discarded proof field"
  let projectedLaw ← liftTermElabM <| Meta.withLocalDeclD `pkg (mkConst ``ProofPackage) fun pkg =>
    auditExpression (.proj ``ProofPackage 1 pkg)
  if projectedLaw.hasActionableFinding || !projectedLaw.proofUses.any (·.root == ``Rat.inv) then
    throwError "expected the selected proof field's type to contribute a proof dependency"
  let natType := mkConst ``Nat
  let quotient := mkApp2 (mkConst ``Nat.div) (mkNatLit 6) (mkNatLit 2)
  let quotientEq := mkApp3 (mkConst ``Eq [.succ .zero]) natType quotient quotient
  let certificateTerm := mkApp2 (mkConst ``Eq.refl [.succ .zero]) natType quotient
  let inner := mkApp (Expr.lam `h quotientEq (mkConst ``True.intro) .default) certificateTerm
  let nested := mkApp (Expr.lam `u (mkConst ``Unit) inner .default) (mkConst ``Unit.unit)
  let nestedProof ← liftTermElabM <| auditExpression nested .proof
  if nestedProof.hasActionableFinding || !nestedProof.proofUses.any (fun use => use.root == ``Nat.div) then
    throwError "expected the proof dependency inside the nested beta redex"
  for name in #[``badBitwiseArgument, ``badShiftArgument] do
    let result ← liftTermElabM <| auditDeclaration name
    assertContains result.dataRoots ``Nat.div s!"retired operator in an argument to {name}"
  let unknown ← liftTermElabM <| auditDeclaration ``unknownProjection
  unless unknown.incomplete do throwError "unresolved projection must fail closed"
  let kernelProjection := fun i => Expr.proj ``MixedOperations i (mkConst ``mixedOperations)
  let selected ← liftTermElabM <| auditExpression (kernelProjection 0)
  unless !selected.hasActionableFinding do throwError "kernel projection included an unused field"
  let retired ← liftTermElabM <| auditExpression (kernelProjection 1)
  assertContains retired.dataRoots ``Rat.inv "kernel projection of a retired operator"
  let localLet ← liftTermElabM <| show MetaM AuditResult from
    Lean.Meta.withLetDecl `q (mkConst ``Nat) (mkApp2 (mkConst ``Nat.div) (mkNatLit 8) (mkNatLit 2))
      auditExpression
  assertContains localLet.dataRoots ``Nat.div "retired operator in a local let"

  let deep := (List.range 140).foldl
    (fun body i => .lam (.mkSimple s!"x{i}") (.const ``Nat []) body .default)
    (mkConst ``badDisguisedAlias)
  let deepResult ← liftTermElabM <| auditExpression deep
  unless deepResult.incomplete do
    throwError "deep private alias traversal must fail closed on exhaustion"

  let constructor ← liftTermElabM <| auditDeclaration ``badConstructor
  assertContains constructor.dataRoots ``mkRat "fallback constructor"

  let predicate ← liftTermElabM <| auditDeclaration ``BadPredicate
  assertContains predicate.statementRoots ``Rat.inv "predicate body"
  assertEmpty predicate.dataRoots "predicate body classification"

  let badStructure ← liftTermElabM <| auditDeclaration ``badPackage
  assertContains badStructure.dataRoots ``Rat.div "structure data field"

  let lawfulStructure ← liftTermElabM <| auditDeclaration ``goodPackage
  assertEmpty lawfulStructure.statementRoots "lawful structure statement"
  assertEmpty lawfulStructure.dataRoots "lawful structure data"

  -- The law is independently stated even though a proof of it is erased from the data.
  let law ← liftTermElabM <| auditDeclaration ``ProofPackage.law
  assertContains law.statementRoots ``Rat.inv "independent structure law"
  let goodStructure ← liftTermElabM <| auditDeclaration ``proofPackage
  assertEmpty goodStructure.statementRoots "proof-field container statement"
  assertEmpty goodStructure.dataRoots "proof-field container data"
  unless goodStructure.proofUses.any (fun use => use.root == ``Rat.inv &&
      use.ownership == .project) do
    throwError "law proof: expected a project-owned proof dependency on Rat.inv, found \
      {reprStr goodStructure.proofUses}"

  let directProof ← liftTermElabM <| auditDeclaration ``proofUsesRetiredOperator
  unless directProof.proofUses.any (fun use => use.root == ``Rat.inv &&
      use.ownership == .project) do
    throwError "direct theorem: expected a project-owned proof dependency on Rat.inv, found \
      {reprStr directProof.proofUses}"

  let officialStatement ← liftTermElabM <| auditDeclaration ``Rat.inv_zero
  assertContains officialStatement.statementRoots ``Rat.inv "official theorem statement"

  let inheritedProof ← liftTermElabM <| auditDeclaration ``inheritedRetiredWitness
  assertEmpty inheritedProof.statementRoots "inherited theorem statement"
  assertEmpty inheritedProof.dataRoots "inherited theorem data"
  unless inheritedProof.proofUses.any (fun use => use.root == ``Rat.inv &&
      use.ownership == .project && use.sourceDeclaration == ``retiredWitness) do
    throwError "theorem body: expected a project-owned proof dependency on Rat.inv"

  let officialProof ← liftTermElabM <| auditDeclaration ``proofUsesOfficialRetiredOperator
  unless officialProof.proofUses.any (fun use => use.root == ``Rat.inv &&
      use.ownership == .officialToolchain && use.sourceDeclaration == ``Rat.inv_zero) do
    throwError "official proof caller: expected an official-toolchain dependency on Rat.inv, found \
      {reprStr officialProof.proofUses}"

  for (name, context) in #[
      (``goodArithmetic, "lawful rational arithmetic"),
      (``goodNormalize, "Rat.normalize"),
      (``goodRationalRounding, "rational floor and ceiling"),
      (``goodUnitsInverse, "Units inversion"),
      (``goodNatWorker, "positive-divisor Euclidean algorithm"),
      (``goodLcm, "least common multiple"),
      (``goodSqrt, "integer square root"),
      (``goodBinaryLog, "binary length minus one"),
      (``goodMergeSort, "stable list sorting"),
      (``goodBitwise, "bitwise and and right shift"),
      (``goodRemainders, "native remainders"),
      (``goodConditionalProjection, "selected operations across a conditional"),
      (``goodDependentProjection, "selected operations across a dependent conditional"),
      (``goodSelectedProjection, "projection-selected structure data")] do
    let result ← liftTermElabM <| auditDeclaration name
    if result.incomplete then
      throwError "{context}: the audit must complete for this lawful declaration"
    assertEmpty result.statementRoots context
    assertEmpty result.dataRoots context

#guard_operator_fidelity

end OperatorFidelityTest

open Lean Elab Command Mathlib.Linter.OperatorFidelity

namespace NatMonusAuditTest

private def direct := Nat.sub
private def partialApplication (a : Nat) := Nat.sub a
private def beforeCast (a b : Nat) : Int := (Nat.sub a b : Nat)
private abbrev oldInstance := instSubNat
private def fromSub (a b : Nat) := @Sub.sub Nat oldInstance a b
private def fromHSub (a b : Nat) := @HSub.hSub Nat Nat Nat (@instHSub Nat oldInstance) a b

@[instance_reducible] private def ownMonus : Monus Nat where
  monus := Nat.sub
  monus_le_iff _ _ _ := Nat.sub_le_iff_le_add'
private def fromOwnMonus (a b : Nat) := @Monus.monus _ _ _ ownMonus a b
private def monusNotation (a b : Nat) := a ∸ b
private def badArgument (a b : Nat) := Nat.monus (Nat.pred a) b
private def discarded (a b : Nat) := ((1, Nat.sub a b) : Nat × Nat).1
private def selected (a b : Nat) := ((1, Nat.sub a b) : Nat × Nat).2
private def rawPredicate (a b : Nat) : Prop := Nat.pred a = b
private opaque consumeProof {P : Prop} : P → True
private theorem proofOfPred (a : Nat) : True := consumeProof (Nat.pred_le a)
private theorem proofOfSub (a : Nat) : True := consumeProof (Nat.sub_self a)

private def signed (a b : Nat) := (a : Int) - (b : Int)
private def guardedDivision (a b : Nat) (hb : 0 < b) :=
  Nat.div.go b hb a.succ a (Nat.lt_succ_self _)
private def arithmetic (a b : Nat) (i j : Int) := (a.gcd b, a % b, i + j, i % j)
private def indexes (a b : Fin 7) := (a - b, -b, a.rev)
private def indexPred (a : Fin 7) (h : a ≠ 0) := a.pred h
private def shifted (a : Fin (n + m)) (h : m ≤ a) := a.subNat m h
private def words (a b : UInt32) (x y : BitVec 3) := (a - b, x - y, -a, -x)
private def suffix (s : String.Slice) (n : Nat) := s.drop n
private def badSuffix (s : String.Slice) (n : Nat) := s.drop (Nat.pred n)
private def slice (a : Array Nat) (i j : Nat) := a.extract i j
private def badSlice (a : Array Nat) (i j : Nat) := a.extract (Nat.sub i j) j
private def sourceColumn (fm : FileMap) (p : String.Pos.Raw) := (fm.toPosition p).column
private def badSourceColumn (fm : FileMap) (a b : Nat) := (fm.toPosition ⟨Nat.sub a b⟩).column
private def badSearchEquality (xs : Array Nat) (n : Nat) :=
  @Array.finIdxOf? Nat ⟨fun a b => Nat.sub a b == n⟩ xs n
private def badEraseKey (m : Std.HashMap Nat Nat) (a b : Nat) := m.erase (Nat.sub a b)
private def badInsertedValue (xs : Array Nat) (a b : Nat) := xs.insertIdx 0 (Nat.sub a b)
private def sortWithMonus (xs : Array Nat) := xs.qsort (· < ·) 0 (xs.size ∸ 1)
private def sortWithCoreDefault (xs : Array Nat) := xs.qsort (· < ·)
private def badWord (a : Nat) (x : BitVec 4) := BitVec.ofNat 4 (Nat.pred a) - x
private def badRemainder (a b : Nat) := Nat.sub a b % b
private def customHSub (_ : Unit) := @HSub.hSub Nat Nat Nat ⟨Nat.add⟩

set_option maxHeartbeats 0 in
run_elab
  for name in #[``Nat.monus, ``monusNotation, ``discarded, ``signed, ``guardedDivision,
      ``arithmetic, ``indexes, ``indexPred, ``shifted, ``words, ``slice, ``suffix, ``sourceColumn,
      ``sortWithMonus, ``customHSub] do
    let r ← auditDeclaration name
    if r.hasActionableFinding then
      throwError "{name}: expected lawful data, found {r.dataRoots}, {r.statementRoots}, \
        {r.incompleteReason}"
  for name in #[``direct, ``partialApplication, ``beforeCast, ``fromSub, ``fromHSub, ``ownMonus,
      ``fromOwnMonus, ``selected, ``badSlice, ``badSourceColumn, ``badSearchEquality,
      ``badEraseKey, ``badInsertedValue, ``sortWithCoreDefault, ``badRemainder] do
    let r ← auditDeclaration name
    unless r.dataRoots.contains ``Nat.sub && !r.incomplete do
      throwError "{name}: expected a data dependency on Nat.sub"
  for name in #[``badArgument, ``badWord, ``badSuffix] do
    let r ← auditDeclaration name
    unless r.dataRoots.contains ``Nat.pred && !r.incomplete do
      throwError "{name}: expected a data dependency on Nat.pred"
  let pred ← auditDeclaration ``rawPredicate
  unless pred.statementRoots.contains ``Nat.pred && !pred.incomplete do
    throwError "expected a natural predecessor in the predicate"
  for (name, root) in #[(``proofOfPred, ``Nat.pred), (``proofOfSub, ``Nat.sub)] do
    let r ← auditDeclaration name
    if r.hasActionableFinding || !r.proofUses.any
        (fun u => u.root == root && u.ownership == .officialToolchain) then
      throwError "{name}: expected an official proof dependency on {root}"
  let some eqns ← Lean.Meta.getEqnsFor? ``Nat.monus | throwError "missing natural monus equations"
  for eqn in eqns do
    let r ← auditDeclaration eqn
    if r.hasActionableFinding then throwError "implementation equation {eqn} flagged as data"

open Lean.Meta in
run_elab
  let memo : AuditMemo := ⟨← IO.mkRef {}, ← IO.mkRef (some 8), true⟩
  let key : AuditVisit := ⟨.anonymous, .project, .data, false⟩
  let argument ← mkFreshExprMVar (some (mkConst ``Nat))
  argument.mvarId!.assign (mkNatLit 3)
  let (_, first) ← (withCachedAuditVisit memo (mkNatLit 5) key 8 do
    auditExprMemo memo .anonymous .project .data argument 7
    auditExprMemo memo .anonymous .project .data (mkNatLit 4) 7).run {}
  if first.hasActionableFinding then throwError "expected a clean first visit"
  let bad := mkApp2 (mkConst ``Nat.sub) (mkNatLit 4) (mkNatLit 1)
  let (_, second) ← (withCachedAuditVisit memo (mkNatLit 5) key 8
    (auditExprMemo memo .anonymous .project .data bad 7)).run first
  unless second.dataRoots.contains ``Nat.sub do
    throwError "an enclosing visit was cached after visiting a metavariable"

end NatMonusAuditTest

open Lean Meta Elab Command Mathlib.Linter.OperatorFidelity

namespace NatMetadataAuditTest

private meta def keepExpr {p : Prop} (_ : p) (e : Expr) := e

private meta def recursiveExpr (tag : Name) (e : Expr) : Nat → Option Expr
  | 0 => if tag.isAnonymous then some e else none
  | n + 1 => if e.isApp then recursiveExpr tag e n else some (keepExpr (Nat.sub_self n) e)

private meta def recursiveNat (extra : Nat) (e : Expr) : Nat → Nat
  | 0 => Nat.sub extra 1
  | n + 1 => if e.isApp then recursiveNat (extra + 1) e n else n

private meta def numericResult (n : Nat) : StateRefT NameSet MetaM Nat := pure (Nat.sub n 1)

private meta def numericState (n : Nat) : StateRefT Nat MetaM Expr := do
  set (Nat.sub n 1)
  pure (mkNatLit n)

private meta def numericQuestion (n m : Nat) : StateT AuditResult MetaM Bool :=
  pure (Nat.sub n m == 0)

private meta opaque codeActionsFor : Nat → Server.RequestM (Array Server.LazyCodeAction) :=
  fun _ => pure #[]

private meta def unregisteredProvider : Server.CodeActionProvider := fun params _ =>
  codeActionsFor (Nat.sub params.range.start.line 1)

set_option maxHeartbeats 0 in
run_elab
  let metadataWorker := (``recursiveExpr).str "_f"
  let r ← auditDeclaration metadataWorker
  if r.hasActionableFinding || !r.proofUses.any
      (fun u => u.root == ``Nat.sub && u.ownership == .officialToolchain) then
    throwError "{metadataWorker}: expected elaboration code with an official subtraction proof"
  for numeric in #[(``recursiveNat).str "_f", ``numericResult, ``numericState, ``numericQuestion,
      ``unregisteredProvider] do
    let r ← auditDeclaration numeric
    unless !r.incomplete && r.dataRoots.contains ``Nat.sub do
      throwError "{numeric}: missing subtraction in mathematical data"

private def asList (f : Array Nat → Array Nat) (n m : Nat) := (f #[Nat.sub n m]).toList
private def unchanged (f : Array Nat → Array Nat) (xs : Array Nat) := (f xs).toList
private def unrelated (n m : Nat) := ((#[1], Nat.sub n m) : Array Nat × Nat).1.toList

private def cleanFilter (xs : Array Nat) := xs.filter (fun n => n == 0)
private def badFilter (xs : Array Nat) (m : Nat) := xs.filter (fun n => Nat.sub n m == 0)
private def badFilterBound (xs : Array Nat) (n m : Nat) := xs.filter (· == 0) (Nat.sub n m)
private def eraseAt (xs : Array Nat) (i : Nat) := xs.eraseIdxIfInBounds i
private def eraseAtWithSub (xs : Array Nat) (n m : Nat) := xs.eraseIdxIfInBounds (Nat.sub n m)
private def setInserter (cmp : Nat → Nat → Ordering) := @Std.TreeSet.insert Nat cmp
private def setInserterWithSub := @Std.TreeSet.insert Nat (fun a b => compare (Nat.sub a b) b)
private def roundedFloatLiteral : Float := 9007199254740993
private def decimalFloatLiteral : Float := 0.00001
private def computedFloat (n m : Nat) := Float.ofNat (Nat.pred (Nat.sub n m))
private def customFloatNumeral (n m : Nat) :=
  @OfNat.ofNat Float 17 ⟨(Nat.pred (Nat.sub n m)).toUInt64.toFloat⟩
private def customDecimal (n m : Nat) :=
  @OfScientific.ofScientific Float ⟨fun _ _ _ => Float.ofNat (Nat.pred (Nat.sub n m))⟩ 1 true 5

private def syntheticInput (f : Nat → Expr) (n : Nat) := (f (Nat.sub n 1)).isSyntheticSorry
private def rawExprHash (e : Expr) := hash e
private def hashInputWithSub (mk : Nat → Expr) (n m : Nat) := hash (mk (Nat.sub n m))
private def hashLetWithPred (body : Expr) (n : Nat) :=
  hash (Expr.letE .anonymous body (.bvar (Nat.pred n)) body false)

-- The same packing expression in a project declaration must expose its own subtraction.
private def projectBinderData (t b : Expr) :=
  Expr.mkDataForBinder 0 (max t.data.looseBVarRange.toNat
    (@HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) b.data.looseBVarRange.toNat 1)) 0
    false false false false

example (outside body limit : Nat) :
    max outside (body ∸ 1) ≤ limit ↔ outside ≤ limit ∧ body ≤ limit + 1 := by
  rw [Nat.max_le, Nat.monus_le_iff_le_add]

private def universeParameters (e : Expr) := (collectLevelParams {} e).params
private def universeParameterInput (f : Nat → Expr) (n m : Nat) :=
  (collectLevelParams {} (f (Nat.sub n m))).params

private def spineInput (f : Nat → Expr) (n : Nat) := (f (Nat.sub n 1)).getAppArgs

private def powerOfTwoSize (n : Nat) := n.nextPowerOfTwo
private def badPowerOfTwoSize (n : Nat) := (Nat.sub n 1).nextPowerOfTwo

@[instance_reducible] private def subtractingMonad : Monad (StateM Nat) :=
  { (inferInstance : Monad (StateM Nat)) with pure := fun a s => (a, Nat.sub s 1) }

private def badForIn (xs : Array Nat) : Nat := Id.run <|
  xs.forIn' 0 fun x _ a => pure (.yield (Nat.sub a x))

private def badLast (n : Nat) := #[Nat.sub n 1].back?

private def foldWithMonad (xs : Array Nat) : StateM Nat Nat :=
  @Array.foldlM Nat Nat (StateM Nat) subtractingMonad (fun a b s => (a + b, s)) 0 xs 0 xs.size

private def replaceWithArgument (mk : Nat → String) (n : Nat) (s : String) :=
  s.replace (mk (Nat.sub n 1)) " "

private def partiallyAppliedReplace (s p r : String) :=
  let replace : String → String := s.replace p
  replace r

private def offsetFold (n m : Nat) (xs : Lean.PersistentArray Nat) :=
  xs.foldl (· + ·) 0 (Nat.sub n m)

private def persistentEntries (xs : Lean.PersistentArray Nat) := xs.toList
private def badText (n m : Nat) := String.ofList (List.replicate (Nat.sub n m) 'π')
private def decoded (n m : Nat) := (badText n m).toList
private def byteLength (n m : Nat) := (badText n m).toSlice.utf8ByteSize
private def compared (n m : Nat) :=
  String.Slice.Pattern.Internal.memcmpStr (badText n m) "" 0 0 0
    (by exact Nat.zero_le _) (by decide)
private def splitWithSub (s : String) (n m : Nat) :=
  s.splitToList (fun _ => Nat.sub n m == 0)
private def parseWithSub (f : Nat → String) (n m : Nat) := (f (Nat.sub n m)).toNat?
private def parseSlice (s : String.Slice) := s.toNat?
private def parseSliceWithSub (f : Nat → String.Slice) (n m : Nat) := (f (Nat.sub n m)).toNat?
private unsafe def importAction (imports : Array Import) (act : Environment → IO Nat) :=
  withImportModules imports {} act
private unsafe def importActionWithSub (n m : Nat) :=
  withImportModules #[] {} fun _ => pure (Nat.sub n m)
private unsafe def importModulesWithSub (f : Nat → Array Import) (n m : Nat) :=
  withImportModules (f (Nat.sub n m)) {} fun _ => pure 0
private unsafe def importOptionsWithSub (f : Nat → Options) (n m : Nat) :=
  withImportModules #[] (f (Nat.sub n m)) fun _ => pure 0
private unsafe def importTrustWithSub (f : Nat → UInt32) (n m : Nat) :=
  withImportModules #[] {} (fun _ => pure 0) (f (Nat.sub n m))
private def selectedElement (l : List (Fin 3)) (i : Fin l.length) := (l.get i).val
private def selectedElementWithProof (l : List (Fin 3)) (n : Nat) (h : n < l.length) :=
  (l.get ⟨n, Nat.lt_of_le_of_lt (Nat.sub_le n 0) h⟩).val
private def selectedElementWithSub (f : Nat → List (Fin 3)) (hf : ∀ k, 0 < (f k).length)
    (n m : Nat) := ((f (Nat.sub n m)).get ⟨0, hf _⟩).val
private def selectedIndexWithSub (l : List (Fin 3)) (n m : Nat) (h : n < l.length) :=
  (l.get ⟨Nat.sub n m, Nat.lt_of_le_of_lt (Nat.sub_le n m) h⟩).val
private def selectedFrom (l : List (Fin 3)) (i : Fin l.length) (_ : Nat) := l.get i
private def selectedThroughWrapperWithSub (l : List (Fin 3)) (n m : Nat) (h : n < l.length) :=
  (selectedFrom l ⟨n, Nat.lt_of_le_of_lt (Nat.sub_le n 0) h⟩ (Nat.sub n m)).val
private def pathComponents (p : System.FilePath) := p.normalize.components
private def pathComponentsWithSub (f : Nat → System.FilePath) (n m : Nat) :=
  (f (Nat.sub n m)).normalize.components
private def crlfWithSub (f : Nat → String) (n m : Nat) := (f (Nat.sub n m)).crlfToLf
private def positionWithSub (map : FileMap) (n m : Nat) :=
  (map.ofPosition ⟨Nat.sub n m, 0⟩).byteIdx
private def mapWithSub (n m : Nat) : Std.HashMap Nat Nat :=
  ({} : Std.HashMap Nat Nat).insert (Nat.sub n m) 0
private def innerMapWithSub (n m : Nat) := (mapWithSub n m).inner
private def timedWithSub (n m : Nat) : BaseIO (Nat × Aesop.Nanos) :=
  Aesop.time (pure (Nat.sub n m))
private def alterWithSub (n m : Nat) : Std.HashMap Nat Nat :=
  ({} : Std.HashMap Nat Nat).alter 0 fun _ => some (Nat.sub n m)
private def searchWithSub (xs : Array Nat) (n m : Nat) : Bool :=
  Id.run <| xs.anyM fun _ => pure (Nat.sub n m == 0)
private def mapWithHashSub (n m : Nat) : Nat :=
  letI : Hashable Nat := ⟨fun k => UInt64.ofNat (Nat.sub (n + k) m)⟩
  (({} : Std.HashMap Nat Nat).insert 0 0).size
private def inRange (r : Std.Legacy.Range) (i : Nat) : Prop := i ∈ r
private def inRangeWithSub (r : Std.Legacy.Range) (n m : Nat) : Prop := Nat.sub n m ∈ r
private def messageWithSub (f : Nat → Expr) (n m : Nat) : MessageData :=
  MessageData.ofExpr (f (Nat.sub n m))
private def looseVarInput (f : Nat → Expr) (n m : Nat) : Bool :=
  (f (Nat.sub n m)).hasLooseBVars
private def positionPairWithSub (map : FileMap) (stop : String.Pos.Raw) (n m : Nat) : MessageData :=
  toMessageData (map.toPosition ⟨Nat.sub n m⟩, map.toPosition stop)
private def setWithSub (n m : Nat) : Std.HashSet Nat :=
  ({} : Std.HashSet Nat).insert (Nat.sub n m)
private def zipWithSub (xs ys : Array Nat) : Array Nat :=
  xs.zipWith (fun a b => Nat.sub a b) ys
private def arrayOfFnWithSub (n m : Nat) : Array Nat :=
  Array.ofFn (n := n) fun i => Nat.sub i.val m
private def pushInfoWithSub (trees : PersistentArray InfoTree) (f : Nat → InfoTree)
    (n m : Nat) : PersistentArray InfoTree :=
  trees.push (f (Nat.sub n m))
private def projectionIndexWithSub (info : StructureInfo) (n m : Nat) : Option Name :=
  info.getProjFn? (Nat.sub n m)
private meta def traceActionWithSub (n m : Nat) : MetaM Nat :=
  withTraceNode `traceTest (fun _ => pure .nil) (pure (Nat.sub n m))
private meta def traceMessageWithSub (f : Nat → Expr) (n m : Nat) : MetaM Nat :=
  withTraceNode `traceTest (fun _ => pure (MessageData.ofExpr (f (Nat.sub n m)))) (pure 0)
private meta def postprocessWithSub (goal : MVarId) (f : Nat → Expr) (n m : Nat) : MetaM Nat := do
  postprocessAppMVars `apply goal #[f (Nat.sub n m)] #[.default]
  pure 0
private def foldNatWithSub (bound n m : Nat) : Nat :=
  Id.run <| Nat.foldM bound (fun i _ acc => pure (acc + Nat.sub (n + i) m)) 0
private meta def localDeclWithSub (f : Nat → Expr) (n m : Nat) : MetaM Nat :=
  withLocalDeclD `x (f (Nat.sub n m)) fun _ => pure 0
private meta def coercionWithSub (f : Nat → Expr) (type : Expr) (n m : Nat) : MetaM Nat := do
  discard <| coerceSimple? (f (Nat.sub n m)) type
  pure 0
private meta def translatedExprWithSub (cfg : Mathlib.Tactic.UnfoldBoundary.UnfoldBoundaries)
    (n m : Nat) : MetaM Nat := do
  return (← cfg.insertBoundaries (.bvar (Nat.sub n m)) `fixture).getAppNumArgs
private meta def appWithSub (f : Nat → Expr) (n m : Nat) : Term.TermElabM Nat := do
  discard <| Term.elabAppArgs (f (Nat.sub n m)) #[] #[] none
    (explicit := false) (ellipsis := false) (resultIsOutParamSupport := false)
  pure 0
private def infoTreesWithSub (f : Nat → PersistentArray InfoTree) (n m : Nat) :=
  (f (Nat.sub n m)).append default
private meta def simpWithSubConfig (n m : Nat) : MetaM Simp.Context :=
  Simp.mkContext { maxSteps := Nat.sub n m }
private meta def simpWithSubDefinition := SimpTheorems.addConst {} ``Nat.sub
private meta def simpWithPredProof := SimpTheorems.addConst {} ``Nat.pred_le
private def badKey (n m : Nat) := Name.num `key (Nat.sub n m)
private def insertFVarIdsWithSub (s : Std.HashSet FVarId) (n m : Nat) :=
  s.insertMany #[⟨badKey n m⟩]
private def appendNamesLeftWithSub (s : NameSet) (n m : Nat) :=
  (NameSet.empty.insert (badKey n m)).append s
private def appendNamesRightWithSub (s : NameSet) (n m : Nat) :=
  s.append (NameSet.empty.insert (badKey n m))
private def registryStructure (env : Environment) (n m : Nat) := getStructureInfo? env (badKey n m)
private def registryField (env : Environment) (n m : Nat) := getFieldInfo? env ``Prod (badKey n m)
private def registryTag (ext : TagDeclarationExtension) (env : Environment) (n m : Nat) :=
  ext.isTagged env (badKey n m)
private def registryMap (ext : MapDeclarationExtension Nat) (env : Environment) (n m : Nat) :=
  ext.contains env (badKey n m)
private def unknownEnvironment (f : Nat → Environment) (n m : Nat) :=
  getStructureInfo? (f (Nat.sub n m)) ``Prod
private def unknownTag (f : Nat → TagDeclarationExtension) (env : Environment) (n m : Nat) :=
  (f (Nat.sub n m)).isTagged env ``Prod (asyncMode := .mainOnly)
private def registryMatcher (env : Environment) (n m : Nat) :=
  Meta.getMatcherInfoCore? env (badKey n m)
private meta def registrySimp (n m : Nat) : CoreM Nat :=
  return if (← getSimpExtension? (Name.num `key (Nat.sub n m))).isSome then 1 else 0

set_option maxHeartbeats 0 in
run_elab
  for n in #[``unchanged, ``unrelated, ``cleanFilter, ``eraseAt, ``setInserter, ``universeParameters,
      ``parseSlice, ``pathComponents, ``roundedFloatLiteral, ``decimalFloatLiteral, ``powerOfTwoSize,
      ``persistentEntries, ``importAction, ``selectedElement, ``selectedElementWithProof,
      ``partiallyAppliedReplace, ``inRange,
      ``Lean.Name.isBlackListed, ``Lean.getFieldsToParents,
      Compiler.mkUnsafeRecName ``Expr.numeral?] do
    let r ← auditDeclaration n
    if r.hasActionableFinding then
      throwError "{n} produced a spurious finding: {r.dataRoots}, {r.incompleteReason}"
  let selection ← auditDeclaration ``selectedElementWithProof
  unless selection.proofUses.any (·.root == ``Nat.sub) do
    throwError "the element selection lost its index bound's proof dependency"
  for n in #[``asList, ``spineInput, ``syntheticInput, ``universeParameterInput,
      ``badFilter, ``badFilterBound, ``eraseAtWithSub, ``setInserterWithSub, ``badPowerOfTwoSize,
      ``looseVarInput,
      ``badForIn, ``badLast, ``foldWithMonad,
      ``replaceWithArgument, ``offsetFold, ``decoded, ``byteLength, ``compared,
      ``splitWithSub, ``parseWithSub, ``parseSliceWithSub, ``importActionWithSub,
      ``importModulesWithSub, ``importOptionsWithSub, ``importTrustWithSub,
      ``selectedElementWithSub, ``selectedIndexWithSub, ``selectedThroughWrapperWithSub,
      ``pathComponentsWithSub, ``crlfWithSub,
      ``positionWithSub, ``mapWithSub, ``innerMapWithSub, ``timedWithSub,
      ``mapWithHashSub, ``alterWithSub, ``searchWithSub, ``messageWithSub, ``infoTreesWithSub,
      ``positionPairWithSub, ``setWithSub, ``zipWithSub, ``traceActionWithSub, ``traceMessageWithSub,
      ``postprocessWithSub, ``arrayOfFnWithSub, ``pushInfoWithSub, ``projectionIndexWithSub,
      ``foldNatWithSub, ``localDeclWithSub, ``coercionWithSub, ``translatedExprWithSub, ``appWithSub,
      ``simpWithSubConfig, ``simpWithSubDefinition,
      ``insertFVarIdsWithSub, ``appendNamesLeftWithSub, ``appendNamesRightWithSub,
      ``registryStructure, ``registryField, ``registryTag, ``registryMap, ``registryMatcher,
      ``registrySimp, ``unknownEnvironment, ``unknownTag] do
    let r ← auditDeclaration n
    unless !r.incomplete && r.dataRoots.contains ``Nat.sub do
      throwError "{n} lost an argument dependency: {r.dataRoots}, {r.incompleteReason}"
  for n in #[``computedFloat, ``customFloatNumeral, ``customDecimal] do
    let r ← auditDeclaration n
    unless !r.incomplete && r.dataRoots.contains ``Nat.sub && r.dataRoots.contains ``Nat.pred do
      throwError "{n} lost the computation used to construct its numeral: {r.dataRoots}"
  for (n, roots) in #[(``rawExprHash, #[]), (``hashInputWithSub, #[``Nat.sub]),
      (``hashLetWithPred, #[``Nat.pred]), (``projectBinderData, #[``Nat.sub])] do
    let r ← auditDeclaration n
    unless !r.incomplete && r.statementRoots.isEmpty && r.dataRoots == roots do
      throwError "{n} produced unexpected binder metadata dependencies: {r.dataRoots}"
    if n == ``rawExprHash && !r.proofUses.any (fun use =>
        use.root == ``Nat.sub && use.ownership == .officialToolchain) then
      throwError "the expression hash lost its toolchain proof dependency"
  let membership ← auditDeclaration ``inRangeWithSub
  unless !membership.incomplete && membership.statementRoots.contains ``Nat.sub do
    throwError "range membership lost its subject's dependency"
  let result ← auditDeclaration ``simpWithPredProof
  unless !result.hasActionableFinding && result.proofUses.any (fun use =>
      use.sourceDeclaration == ``Nat.pred_le && use.ownership == .officialToolchain) do
    throwError "the named simp theorem lost its official proof dependency"

def ownedObligation (n : Nat) : {m : Nat // Nat.sub m 0 = n} := ⟨n, (Nat.sub_zero n).trans rfl⟩

theorem declaredDecrementBound (n : Nat) : Nat.sub n 1 ≤ n := Nat.sub_le n 1

-- These names differ from the generated `_proof_<i>(_<j>)*` shape.
theorem _proof (n : Nat) : Nat.sub n 1 ≤ n := Nat.sub_le n 1
theorem _proof_a (n : Nat) : Nat.sub n 1 ≤ n := Nat.sub_le n 1
theorem _proof_1_ (n : Nat) : Nat.sub n 1 ≤ n := Nat.sub_le n 1

-- A generated proof helper states an obligation of the term that created it. Commands such as
-- `#grind_lint` can leave one without an owning declaration.
run_meta
  let nat := mkConst ``Nat
  let one := mkNatLit 1
  let type ← Meta.withLocalDeclD `n nat fun n => do
    let decrement := mkApp6 (mkConst ``HSub.hSub [.zero, .zero, .zero]) nat nat nat
      (mkApp2 (mkConst ``instHSub [.zero]) nat (mkConst ``instSubNat)) n one
    Meta.mkForallFVars #[n] (← Meta.mkAppM ``LE.le #[decrement, n])
  let proof ← Meta.withLocalDeclD `n nat fun n =>
    Meta.mkLambdaFVars #[n] (mkApp2 (mkConst ``Nat.sub_le) n one)
  let some orphan := (← Meta.mkAuxTheorem type proof).getAppFn.constName? |
    throwError "expected a generated proof helper"
  let env ← getEnv
  let owned := (env.find? ``ownedObligation).elim #[] fun info =>
    info.value!.getUsedConstants.filter (isGeneratedProofHelper env)
  unless owned.size == 1 do throwError "expected one abstracted obligation, found {owned}"
  for helper in owned.push orphan do
    unless isGeneratedProofHelper env helper do
      throwError "{helper} was not recognized as a generated proof helper"
    let r ← auditDeclaration helper
    unless !r.hasActionableFinding && r.proofUses.any (·.root == ``Nat.sub) do
      throwError "{helper} lost its obligation's proof dependency: {r.statementRoots}"
  let r ← auditDeclaration orphan
  unless r.proofUses.any (fun use =>
      use.root == ``Nat.sub && use.ownership == .officialToolchain) do
    throwError "the official subtraction in the orphan obligation lost its ownership"
  for name in #[``ownedObligation, ``declaredDecrementBound, ``_proof, ``_proof_a, ``_proof_1_] do
    if isGeneratedProofHelper env name then
      throwError "{name} was mistaken for a generated proof helper"
    let r ← auditDeclaration name
    unless r.statementRoots.contains ``Nat.sub do
      throwError "{name} lost its statement dependency: {r.statementRoots}"

example (r : Std.Legacy.Range) (n : Nat) :
    n ∈ r ↔ ∃ k : Nat, r.start + r.step * k = n ∧ n < r.stop := by
  change (r.start ≤ n ∧ n < r.stop ∧ (n ∸ r.start) % r.step = 0) ↔ _
  constructor
  · rintro ⟨hstart, hstop, hmod⟩
    obtain ⟨k, hk⟩ := Nat.dvd_iff_mod_eq_zero.mpr hmod
    exact ⟨k, by rw [← hk, Nat.add_monus_cancel_of_le hstart], hstop⟩
  · rintro ⟨k, rfl, hstop⟩
    refine ⟨Nat.le_add_right _ _, hstop, ?_⟩
    rw [Nat.add_monus_cancel_left, Nat.mul_mod_right]

-- Every application of arity three has the same second argument from either end.
example (e : Expr) (h : e.getAppNumArgs = 3) : e.getArg! 1 = e.getRevArg! 1 := by
  simp only [Expr.getArg!, h]

example (xs : Array α) : xs.back? = xs.toList.getLast? := (Array.getLast?_toList xs).symm

example [Monad m] (xs : Array α) (b : β) (f : (x : α) → x ∈ xs → β → m (ForInStep β)) :
    xs.forIn' b f = forIn' xs.toList b (fun x h a => f x (Array.mem_toList_iff.mp h) a) := by
  rw [Array.forIn'_toList]
  rfl

example (xs : Array α) : xs.reverse.toList = xs.toList.reverse := Array.toList_reverse
example (xs : Array α) (p : α → Bool) : xs.find? p = xs.toList.find? p := Array.find?_toList.symm
example [BEq α] [Hashable α] (s : Std.HashSet α) (p : α → Bool) :
    s.all p = s.inner.toList.all (fun e => p e.1) :=
  (Std.HashMap.all_toList (m := s.inner) (p := fun k _ => p k)).symm

example (xs : Array Nat) : xs.toList.toArray = xs := Array.toArray_toList
example (n m : Nat) : n.nextPowerOfTwo = m ↔
    n ≤ m ∧ m.isPowerOfTwo ∧ ∀ k, n ≤ k → k.isPowerOfTwo → m ≤ k := Nat.nextPowerOfTwo_eq_iff
example : Nat.nextPowerOfTwo 0 = 1 :=
  Nat.nextPowerOfTwo_eq_iff.mpr
    ⟨Nat.zero_le _, Nat.isPowerOfTwo_one, fun _ _ h => Nat.pos_of_isPowerOfTwo h⟩
example [Monad m] (f : β → α → m β) (xs : Array α) (b : β) (i j : Nat) :
    xs.foldlM f b i j = (xs.extract i j).toList.foldlM f b := by
  rw [Array.foldlM_start_stop (start := i) (stop := j), Array.foldlM_toList]
example (s : String) : String.ofList s.toList = s := String.ofList_toList
example (s : String.Slice) : s.utf8ByteSize = s.copy.toByteArray.size :=
  String.Slice.utf8ByteSize_eq_size_toByteArray_copy

universe u v w

private theorem firstM_go_eq_list {α : Type u} {β : Type v} {m : Type v → Type w}
    [Alternative m] (f : α → m β) (xs : Array α) (i : Nat) :
    Array.firstM.go f xs i = (xs.toList.drop i).firstM f := by
  rw [Array.firstM.go]
  split <;> rename_i h
  · have hl : i < xs.toList.length := by simpa only [Array.length_toList] using h
    rw [firstM_go_eq_list f xs (i + 1), List.drop_eq_getElem_cons hl]
    rfl
  · rw [List.drop_eq_nil_of_le (by simpa only [Array.length_toList] using Nat.le_of_not_gt h)]
    rfl
termination_by xs.size ∸ i
decreasing_by exact Nat.monus_succ_lt_self _ _ (by assumption)

example {α : Type u} {β : Type v} {m : Type v → Type w} [Alternative m]
    (f : α → m β) (xs : Array α) : xs.firstM f = xs.toList.firstM f := firstM_go_eq_list f xs 0

example (xs : Array Nat) (p : Nat → Bool) (i j : Nat) :
    (xs.filter p i j).toList = (xs.extract i j).toList.filter p := by
  calc
    _ = ((xs.extract i j).filter p).toList := by
      unfold Array.filter Array.foldl
      rw [Array.foldlM_start_stop (start := i) (stop := j)]
    _ = _ := Array.toList_filter

structure Parent where
  value : Nat

structure Child extends Parent where
  marker : Bool

private def localMatch (x : Option Nat) (f : Nat → Nat) : Nat :=
  match x with
  | some a => f a
  | none => 0

run_meta
  let env ← getEnv
  unless auxRecExt.isTagged env ``Nat.recOn && !auxRecExt.isTagged env ``Nat.add do
    throwError "incorrect imported tag"
  unless noConfusionExt.contains env ``Nat.noConfusion && !noConfusionExt.contains env ``Nat.add do
    throwError "incorrect imported declaration-map membership"
  unless auxRecExt.isTagged (auxRecExt.tag env ``localMatch) ``localMatch do
    throwError "incorrect local tag"
  unless docStringExt.contains (docStringExt.insert env ``localMatch "sample") ``localMatch do
    throwError "incorrect local declaration-map membership"
  let info ← getConstInfo ``localMatch
  unless info.value!.getUsedConstants.any (fun n =>
      (Meta.getMatcherInfoCore? env n).any (·.altInfos.size == 2)) do
    throwError "the two-alternative matcher was not found"
  unless getFieldsToParents env ``Child == #[`toParent] do throwError "wrong embedded parent"
  let some parent := getFieldInfo? env ``Child `toParent | throwError "missing registered field"
  unless parent.subobject? == some ``Parent do throwError "incorrect registered parent"
  unless (getFieldInfo? env ``Prod `fst).isSome && (getFieldInfo? env ``Prod `missing).isNone do
    throwError "incorrect lookup in an imported structure"
  unless (getStructureInfo? env `NotDeclaredHere).isNone do throwError "unknown structure"
  unless (Meta.getMatcherInfoCore? env ``Nat.add).isNone do throwError "incorrect matcher lookup"
  let pair ← mkAppM ``Prod.mk #[mkNatLit 4, mkNatLit 7]
  let fst ← mkAppM ``Prod.fst #[pair]
  let snd ← mkAppM ``Prod.snd #[pair]
  unless (← fst.reduceProjStruct?) == some (mkNatLit 4) &&
      (← snd.reduceProjStruct?) == some (mkNatLit 7) do throwError "incorrect projected field"
  for e in #[fst.appFn!, mkApp snd (mkNatLit 2), mkApp fst.appFn! (mkNatLit 3)] do
    unless (← e.reduceProjStruct?).isNone do throwError "unexpected reduced projection"
  let missing := mkApp snd.appFn! pair.appFn!
  let failed ← try
    discard <| missing.reduceProjStruct?
    pure false
  catch ex =>
    pure ((← ex.toMessageData.toString).contains "does not have enough arguments")
  unless failed do throwError "missing constructor field was accepted"
  let wrapped := mkApp3 (mkConst ``OfNat.ofNat [.zero]) (mkConst ``Nat) (mkNatLit 17) (mkNatLit 0)
  unless wrapped.numeral? == some 17 && wrapped.appFn!.numeral?.isNone do
    throwError "incorrect numeral argument"

end NatMetadataAuditTest

example [Monad m] [MonadLiftT BaseIO m] (x : m α) : Aesop.time x = (do
    let start ← IO.monoNanosNow
    let a ← x
    let stop ← IO.monoNanosNow
    pure (a, (⟨stop ∸ start⟩ : Aesop.Nanos))) := rfl

example (t : Lean.PersistentArray α) (a : α) :
    ({ t with tail := t.tail.push a, size := t.size + 1 } : Lean.PersistentArray α).size ∸ 1 =
      t.size := rfl

section

open Batteries.BinomialHeap.Imp

private def heapOfSiblings : HeapNode α → Heap α → Heap α
  | .nil, acc => acc
  | .node value child sibling, acc => heapOfSiblings sibling (.cons sibling.rank value child acc)

private theorem heapOfSiblings_eq (s : HeapNode α) (acc : Heap α) :
    HeapNode.toHeap.go s s.rank acc = heapOfSiblings s acc := by
  induction s generalizing acc with
  | nil => rfl
  | node value child sibling _ ih => exact ih (.cons sibling.rank value child acc)

example (s : HeapNode α) : s.toHeap = heapOfSiblings s .nil := heapOfSiblings_eq s _

end

namespace ContextTransportAuditTest

open Lean Meta Elab Command Mathlib.Linter.OperatorFidelity

private theorem metaMapBind {α β γ : Type} (f : β → γ) (p : MetaM α) (g : α → MetaM β) :
    f <$> (p >>= g) = (p >>= fun a => f <$> g a) := by
  funext mc ms cc cs w
  change ((p mc ms cc cs >>= (fun a => g a mc ms cc cs)) >>= fun b => pure (f b)) w =
    (p mc ms cc cs >>= fun a => (g a mc ms cc cs >>= fun b => pure (f b))) w
  change EST.bind (EST.bind (p mc ms cc cs) (fun a => g a mc ms cc cs))
      (fun b => EST.pure (f b)) w =
    EST.bind (p mc ms cc cs) (fun a => EST.bind (g a mc ms cc cs)
      (fun b => EST.pure (f b))) w
  unfold EST.bind
  cases h : p mc ms cc cs w <;> rfl

example (mvarId : MVarId) (tacticCode : Syntax) (ctx : Term.Context) (s : Term.State) :
    Lean.Elab.runTactic' mvarId tacticCode ctx s =
      Prod.fst <$> Lean.Elab.runTactic mvarId tacticCode ctx s := by
  unfold Lean.Elab.runTactic' Lean.Elab.runTactic Term.TermElabM.run'
  rw [metaMapBind]


example {α : Type u} {β : Type v} (b₁ b₂ : BEq α) (h₁ h₂ : Hashable α)
    (r : PersistentHashMap.Node α β) :
    @PersistentHashMap.root α β b₁ h₁ (@PersistentHashMap.mk α β b₁ h₁ r) =
      @PersistentHashMap.root α β b₂ h₂ (@PersistentHashMap.mk α β b₂ h₂ r) := rfl

private meta def laterAction (n : Nat) : CommandElabM Nat := do
  let x ← pure n
  return Nat.pred x

private meta def numericGoal (f : Nat → MVarId) (n : Nat) : MetaM MetavarDecl :=
  (f (Nat.pred n)).getDecl

private meta def customBind (n : Nat) (k : Nat → CommandElabM Nat) : CommandElabM Nat :=
  let inst : Bind CommandElabM := ⟨fun x y => if Nat.pred n == 0 then x >>= y else x >>= y⟩
  @Bind.bind CommandElabM inst Nat Nat (pure n) k

private meta def nonemptyCache (key : Expr) (f : Nat → MessageData) (n : Nat) :
    PersistentHashMap Expr MessageData := ⟨.entries #[.entry key (f (Nat.pred n))]⟩

private meta def atomPair (n : Nat) : Mathlib.Tactic.AtomM (Nat × Expr) :=
  pure (Nat.pred n, mkNatLit 0)

private meta def namedText (n : Nat) : MetaM (Name × String) :=
  pure (`answer, toString (Nat.pred n))

private meta def booleanArithmetic (_e : Expr) (n : Nat) : MetaM Bool :=
  pure (Nat.pred n == 0)

private meta def compilerKey (env : Environment) (n : Nat) : Bool :=
  (Compiler.getImplementedBy? env (.num `key (Nat.pred n))).isSome

private meta def initializerKey (env : Environment) (n : Nat) : Bool :=
  (getInitFnNameFor? env (.num `key (Nat.pred n))).isSome

private meta def sortingKey {α : Type} (n : Nat) (k : Nat → α) :
    MetaM (Mathlib.Tactic.ClickSuggestions.Result α) :=
  pure { filtered := none, unfiltered := default, key := k (Nat.pred n), pattern := default }

private meta def syntaxSortingKey (n : Nat) : MetaM (Mathlib.Tactic.ClickSuggestions.Result Expr) :=
  pure { filtered := none, unfiltered := default, key := mkNatLit (Nat.pred n), pattern := default }

private meta def concreteTransport {α : Type} (_e : Expr) (n : Nat)
    (k : Nat → CommandElabM α) : CommandElabM α :=
  k (Nat.pred n)

-- The typeclass context alone must not exempt arithmetic passed to the continuation.
private meta def polymorphicTransport {m : Type → Type} [_m : Monad m] [_lift : MonadLiftT MetaM m]
    [_ctrl : MonadControlT MetaM m] {α : Type} (_e : Expr) (n : Nat) (k : Nat → m α) : m α :=
  k (Nat.pred n)

set_option maxHeartbeats 0 in
run_elab
  for n in #[``laterAction, ``numericGoal, ``customBind, ``nonemptyCache,
      ``concreteTransport, ``polymorphicTransport, ``booleanArithmetic, ``atomPair, ``namedText,
      ``initializerKey, ``compilerKey, ``sortingKey] do
    let r ← auditDeclaration n
    unless !r.incomplete && r.dataRoots.contains ``Nat.pred do
      throwError "{n}: missing arithmetic in the supplied action, dictionary, or operand"
  let metadata ← auditDeclaration ``syntaxSortingKey
  if metadata.hasActionableFinding || !metadata.proofUses.any (·.root == ``Nat.pred) then
    throwError "expected the expression sorting key to carry elaboration metadata"

private meta def numericalPostprocessor (ctx : Elab.ContextInfo) (info : TacticInfo) (goal : MVarId)
    (code : Syntax) (n : Nat) : CommandElabM (List Nat) :=
  ctx.runTacticCode info goal code ⟨Nat, fun _ => pure (Nat.pred n)⟩

/--
error: Operator-fidelity semantic audit failed:

      numericalPostprocessor: data: Nat.pred
-/
#guard_msgs (whitespace := lax) in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let ds ← liftCoreM <| Batteries.Tactic.Lint.getDeclsInPackage `Mathlib.Lean.ContextInfo
  let imports := ds.filter fun n => (env.getModuleIdxFor? n).isSome
  enforceSemanticAudit (imports.push ``numericalPostprocessor)

end ContextTransportAuditTest

namespace Lean.Expr

private def appSpineArgs : Expr → List Expr
  | .app f a => appSpineArgs f ++ [a]
  | _ => []

private theorem appNumAux_eq (e : Expr) (n : Nat) :
    getAppNumArgsAux e n = (appSpineArgs e).length + n := by
  induction e generalizing n with
  | app f a ihf _ =>
    rw [getAppNumArgsAux, ihf, appSpineArgs, List.length_append]
    simp only [List.length_cons, List.length_nil]
    omega
  | _ => simp [getAppNumArgsAux, appSpineArgs]

private theorem fillArgs_eq (e : Expr) (as : Array Expr)
    (h : (appSpineArgs e).length ≤ as.size) :
    (getAppArgsAux e as ((appSpineArgs e).length ∸ 1)).toList =
      appSpineArgs e ++ as.toList.drop (appSpineArgs e).length := by
  induction e generalizing as with
  | app f a ihf _ =>
    simp only [appSpineArgs, List.length_append, List.length_cons, List.length_nil,
      Nat.zero_add] at h ⊢
    rw [show (appSpineArgs f).length + 1 ∸ 1 = (appSpineArgs f).length by omega,
      getAppArgsAux]
    change (getAppArgsAux f (as.set! (appSpineArgs f).length a)
      ((appSpineArgs f).length ∸ 1)).toList = _
    rw [ihf _ (by rw [Array.size_set!]; omega), Array.toList_set!, List.drop_set]
    simp only [Nat.lt_irrefl, ite_false]
    change f.appSpineArgs ++ (as.toList.drop f.appSpineArgs.length).set
      (f.appSpineArgs.length ∸ f.appSpineArgs.length) a = _
    rw [Nat.monus_self]
    rw [List.drop_eq_getElem_cons (l := as.toList)
      (by simpa only [Array.length_toList] using Nat.lt_of_succ_le h)]
    simp [List.append_assoc]
  | _ => simp [getAppArgsAux, appSpineArgs]

private theorem getAppArgs_toList_eq (e : Expr) : e.getAppArgs.toList = appSpineArgs e := by
  unfold getAppArgs getAppNumArgs
  rw [appNumAux_eq, Nat.add_zero]
  change (getAppArgsAux e (.replicate (appSpineArgs e).length (mkSort Level.zero))
    ((appSpineArgs e).length ∸ 1)).toList = _
  rw [fillArgs_eq _ _ (by simp)]
  simp

example (f a : Expr) :
    (Expr.app f a).getAppArgs = f.getAppArgs.push a := by
  apply Array.ext'
  simp [getAppArgs_toList_eq, appSpineArgs]

end Lean.Expr

namespace Lean.Expr
private def revArgs : Expr → List Expr
  | .app f a => a :: revArgs f
  | _ => []

private theorem arityAux (e : Expr) (n : Nat) :
    getAppNumArgsAux e n = (revArgs e).length + n := by
  induction e generalizing n <;> simp [getAppNumArgsAux, revArgs, *, Nat.add_assoc, Nat.add_comm]

private theorem revArgs_lookup (e : Expr) (i : Nat) (h : i < (revArgs e).length) :
    e.getRevArg! i = (revArgs e)[i] := by
  induction e generalizing i <;> simp [revArgs] at h
  case app f a ih _ =>
    cases i with
    | zero => rfl
    | succ j =>
      exact ih j (by simpa using h)

example (e : Expr) : e.isSyntheticSorry =
    (e.isAppOf ``sorryAx && ((revArgs e).reverse[1]?).any (·.isConstOf ``Bool.true)) := by
  have ar : e.getAppNumArgs = (revArgs e).length := by simp [getAppNumArgs, arityAux]
  by_cases h : 2 ≤ (revArgs e).length
  · have h₁ : 1 < (revArgs e).reverse.length := by rw [List.length_reverse]; omega
    have h₂ : (revArgs e).length ∸ 1 ∸ 1 < (revArgs e).length := by omega
    have ha : e.getArg! 1 (revArgs e).length = (revArgs e).reverse[1] := by
      rw [getArg!]
      change e.getRevArg! ((revArgs e).length ∸ 1 ∸ 1) = _
      rw [revArgs_lookup e _ h₂, List.getElem_reverse]
      rfl
    simp only [isSyntheticSorry, ar, h, decide_true, Bool.and_true,
      getElem?_pos (revArgs e).reverse 1 h₁, Option.any_some, ha]
  · have h₁ : ¬ 1 < (revArgs e).reverse.length := by rw [List.length_reverse]; omega
    simp [isSyntheticSorry, ar, h, getElem?_neg (revArgs e).reverse 1 h₁]
end Lean.Expr

open Lean Elab Command Mathlib.Linter.OperatorFidelity

namespace ListUnionInterAuditTest

private abbrev oldListUnion := @List.instUnionOfBEq_batteries
private abbrev oldListInter := @List.instInterOfBEq_batteries

@[instance_reducible] private def badDirectUnionInst : Union (List Nat) :=
  List.instUnionOfBEq_batteries
@[instance_reducible] private def badDirectInterInst : Inter (List Nat) :=
  List.instInterOfBEq_batteries

private def badProjectedUnion (l₁ l₂ : List Nat) : List Nat :=
  @Union.union (List Nat) List.instUnionOfBEq_batteries l₁ l₂

private def badProjectedInter (l₁ l₂ : List Nat) : List Nat :=
  @Inter.inter (List Nat) List.instInterOfBEq_batteries l₁ l₂

private def badAliasProjectedUnion (l₁ l₂ : List Nat) : List Nat :=
  @Union.union (List Nat) (oldListUnion (α := Nat)) l₁ l₂

private def badAliasProjectedInter (l₁ l₂ : List Nat) : List Nat :=
  @Inter.inter (List Nat) (oldListInter (α := Nat)) l₁ l₂

private def BadInterPredicate (l₁ l₂ : List Nat) : Prop :=
  @Inter.inter (List Nat) List.instInterOfBEq_batteries l₁ l₂ = []

private theorem badBatteriesUnionProof {x : Nat} {l₁ l₂ : List Nat} :
    x ∈ l₁.union l₂ ↔ x ∈ l₁ ∨ x ∈ l₂ :=
  List.mem_union_iff

private theorem badBatteriesInterProof {x : Nat} {l₁ l₂ : List Nat} :
    x ∈ l₁.inter l₂ ↔ x ∈ l₁ ∧ x ∈ l₂ :=
  List.mem_inter_iff

private def goodNamedUnion (l₁ l₂ : List Nat) : List Nat := l₁.union l₂
private def goodNamedInter (l₁ l₂ : List Nat) : List Nat := l₁.inter l₂

private theorem goodSimpUnionProof {x : Nat} {l₁ l₂ : List Nat} :
    x ∈ l₁.union l₂ ↔ x ∈ l₁ ∨ x ∈ l₂ := by simp

private theorem goodGrindUnionProof {x : Nat} {l₁ l₂ : List Nat} :
    x ∈ l₁.union l₂ ↔ x ∈ l₁ ∨ x ∈ l₂ := by grind

private theorem goodSimpInterProof {x : Nat} {l₁ l₂ : List Nat} :
    x ∈ l₁.inter l₂ ↔ x ∈ l₁ ∧ x ∈ l₂ := by simp

private theorem goodGrindInterProof {x : Nat} {l₁ l₂ : List Nat} :
    x ∈ l₁.inter l₂ ↔ x ∈ l₁ ∧ x ∈ l₂ := by grind

set_option maxHeartbeats 0 in
run_elab
  for name in #[``badDirectUnionInst, ``badProjectedUnion, ``badAliasProjectedUnion] do
    let r ← auditDeclaration name
    unless !r.incomplete && r.dataRoots.contains `List.instUnionOfBEq_batteries do
      throwError "{name}: expected complete data dependency on List.instUnionOfBEq_batteries, \
        found incomplete={r.incomplete} ({r.incompleteReason}), data={r.dataRoots}"
  for name in #[``badDirectInterInst, ``badProjectedInter, ``badAliasProjectedInter] do
    let r ← auditDeclaration name
    unless !r.incomplete && r.dataRoots.contains `List.instInterOfBEq_batteries do
      throwError "{name}: expected complete data dependency on List.instInterOfBEq_batteries, \
        found incomplete={r.incomplete} ({r.incompleteReason}), data={r.dataRoots}"
  let pred ← auditDeclaration ``BadInterPredicate
  unless !pred.incomplete && pred.statementRoots.contains `List.instInterOfBEq_batteries do
    throwError "BadInterPredicate: expected complete statement dependency on \
      List.instInterOfBEq_batteries, found incomplete={pred.incomplete}, stmt={pred.statementRoots}"
  for (name, root) in #[(``badBatteriesUnionProof, `List.instUnionOfBEq_batteries),
      (``badBatteriesInterProof, `List.instInterOfBEq_batteries)] do
    let r ← auditDeclaration name
    if r.hasActionableFinding || !r.proofUses.any
        (fun u => u.root == root && u.ownership == .external) then
      throwError "{name}: expected an external proof dependency on {root}, found \
        {reprStr r.proofUses}"
  for name in #[``goodNamedUnion, ``goodNamedInter, ``goodSimpUnionProof, ``goodGrindUnionProof,
      ``goodSimpInterProof, ``goodGrindInterProof] do
    let r ← auditDeclaration name
    let hasListProof := r.proofUses.any fun u =>
      u.root == `List.instUnionOfBEq_batteries || u.root == `List.instInterOfBEq_batteries
    if r.hasActionableFinding || hasListProof then
      throwError "{name}: expected zero List Union/Inter dependencies, found \
        incomplete={r.incomplete}, stmt={r.statementRoots}, data={r.dataRoots}, \
        proof={reprStr r.proofUses}"

end ListUnionInterAuditTest
