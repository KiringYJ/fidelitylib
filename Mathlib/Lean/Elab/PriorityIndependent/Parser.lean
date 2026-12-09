/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Mathlib.Lean.Elab.PriorityIndependent
public meta import Lean.PrettyPrinter.Formatter
public meta import Lean.PrettyPrinter.Parenthesizer
meta import Lean.Elab.App
meta import Lean.Meta.Check
meta import Lean.Util.Sorry

/-!
# Checking competing parsers for a single term keyword

The opt-in form `checked_keyword%[word]` checks the leading parser registrations for one literal
keyword in the active term grammar. The closing bracket fixes the end of the operand. Each
registration runs in the original parser context before the Pratt parser discards lower-priority
results. For each flat reading, all active macro handlers run in isolated branches. A handler may
decline the syntax or expand it to one previously resolved constant. Other expansions, term
elaborator dispatch, and unsettled elaboration block a coherence verdict.
-/

public meta section

namespace Mathlib.Elab.PriorityIndependent.Keyword

open Lean Parser Elab Term Meta

private def unsupported : Syntax := .node .none `unsupportedKeywordReading #[]

private def readingsFn : ParserFn := fun c initial => Id.run do
  if c.quotDepth != 0 then return initial.mkError "expected a keyword outside a quotation"
  let some cat := getParserCategory? c.env `term | return initial.mkError "unknown term grammar"
  let tokenState := tokenFn [] c initial
  if tokenState.hasError then return tokenState
  let atom := tokenState.stxStack.back
  let .atom _ _ := atom | return tokenState.mkError "expected a literal term keyword"
  let (_, .ok (.atom _ "]")) := peekToken c tokenState |
    return tokenState.mkError "expected exactly one keyword before ']'"
  let (start, indexedParsers) := indexed cat.tables.leadingTable c initial cat.behavior
  let mut readings := #[atom]
  for (p, _) in cat.tables.leadingParsers ++ indexedParsers do
    let attempt := runLongestMatchParser none start.lhsPrec p.fn c start
    if attempt.recoveredErrors.size != start.recoveredErrors.size then
      readings := readings.push unsupported
    else if attempt.hasError then
      if attempt.pos != start.pos then readings := readings.push unsupported
    else
      let stx := attempt.stxStack.back
      if attempt.pos == tokenState.pos && !stx.isOfKind choiceKind && stx.getArgs == #[atom] then
        readings := readings.push stx
      else
        readings := readings.push unsupported
  return tokenState.popSyntax.pushSyntax (.node .none nullKind readings)

/-- Collect all active leading parsers for a single bracket-delimited term keyword. -/
def keywordReadings : Parser where
  fn := adaptCacheableContextFn (fun ctx => { ctx with prec := 0 }) readingsFn

@[combinator_formatter keywordReadings] def keywordReadings.formatter :=
  PrettyPrinter.Formatter.visitAtom .anonymous
@[combinator_parenthesizer keywordReadings] def keywordReadings.parenthesizer :=
  PrettyPrinter.Parenthesizer.visitToken

private def settled (e : Expr) : Bool := !e.hasMVar && !e.hasSorry

-- Follow Lean.Elab.expandMacroImpl?'s single-handler behavior before it picks the first success.
private def expandHandler? (handler : KeyedDeclsAttribute.AttributeEntry Macro) (stx : Syntax) :
    MacroM (Option Syntax) := do
  try
    return some (← withFreshMacroScope (handler.value stx))
  catch
    | .unsupportedSyntax => return none
    | ex => throw ex

-- Only a handler that explicitly declined yields none. Other unsupported cases fail the branch.
private def elaborateHandler (handler : KeyedDeclsAttribute.AttributeEntry Macro)
    (stx : Syntax) (expectedType? : Option Expr) :
    TermElabM (Option ChoiceOutcome) := withRef stx <| withoutModifyingState <|
    withEnableInfoTree false <| withoutErrToSorry <| withNewMCtxDepth do
  let env ← getEnv
  let some expanded ← liftMacroM (expandHandler? handler stx) | return none
  let .ident _ _ _ resolved := expanded | failure
  let declarations := resolved.filterMap fun
    | .decl name fields => some (name, fields)
    | .namespace _ => none
  let [(name, [])] := declarations | failure
  unless (macroAttribute.getEntries env identKind).isEmpty &&
      (termElabAttribute.getEntries env identKind).map (·.declName) == [``Term.elabIdent] do
    failure
  let pending := (← get).pendingMVars
  let value ← withMacroExpansion stx expanded <| elabTerm expanded expectedType?
  let value ← instantiateMVars value
  let type ← instantiateMVars (← inferType value)
  unless (← get).pendingMVars == pending && value.isConstOf name && settled value &&
      settled type do failure
  if let some expected := expectedType? then
    unless ← isDefEq type expected do failure
  if (← Core.getMessageLog).hasErrors then failure
  return some { route := [stx.getKind, handler.declName], value, type }

/-- Check the readings collected at this occurrence and return a coherent elaborated term. -/
private def checkReadings (stx : Syntax) (expectedType? : Option Expr) : TermElabM Expr := do
  let expectedType? ← expectedType?.mapM instantiateMVars
  unless expectedType?.all settled do
    throwError "priority-independent keyword: unresolved expected type"
  for decl in ← getLCtx do
    unless settled (← instantiateMVars decl.type) &&
        (← decl.value?.mapM instantiateMVars).all settled do
      throwError "priority-independent keyword: unresolved local context"
  let site : ChoiceSite := ⟨← mkFreshId, stx[0]⟩
  let mut capture : ChoiceCapture := ⟨site, #[], none⟩
  let env ← getEnv
  let incomplete := some m!"unsupported or incomplete keyword reading"
  for reading in stx.getArgs[1:] do
    let handlers := macroAttribute.getEntries env reading.getKind
    if reading == unsupported || handlers.isEmpty then
      capture := { capture with incomplete }
      continue
    unless (termElabAttribute.getEntries env reading.getKind).isEmpty do
      capture := { capture with incomplete }
    for handler in handlers do
      unless handler.isBuiltin do recordExtraModUseFromDecl handler.declName (isMeta := true)
      try
        let some outcome ← elaborateHandler handler reading expectedType? | continue
        -- Recheck under the original environment after restoring the branch state.
        withoutModifyingState <| withNewMCtxDepth do
          Meta.check outcome.value
          unless ← isDefEq (← inferType outcome.value) outcome.type do failure
        capture := { capture with outcomes := capture.outcomes.push outcome }
      catch ex =>
        if ex.isInterrupt then throw ex
        capture := { capture with incomplete }
  match (← decide capture).decision with
  | .coherent value => return value
  | .ambiguous first second =>
    if first.route.head! == second.route.head! then
      throwError "priority-independent keyword: distinct macro meanings for {first.route.head!}\n  \
        {first.route[1]!}\n  {second.route[1]!}"
    throwError "priority-independent keyword: distinct meanings\n  {first.route.head!}\n  \
      {second.route.head!}"
  | .noInterpretation => throwError "priority-independent keyword: no admissible interpretation"
  | .unknown reason => throwError "priority-independent keyword: {reason}"

/-- Check the meaning of a single literal keyword against all its active term parser readings. -/
scoped syntax (name := checkedKeyword) "checked_keyword%[" keywordReadings "]" : term

/-- Elaborate the alternatives captured before the native parser's priority comparison. -/
@[term_elab checkedKeyword] def elabCheckedKeyword : TermElab := fun stx expected? =>
  withRef stx[1][0] <| checkReadings stx[1] expected?

end Mathlib.Elab.PriorityIndependent.Keyword
