/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public meta import Mathlib.Lean.Elab.PriorityIndependent.Parser

/-! # Single-token parser priority and scoped readings -/

open Lean Elab Term
open scoped Mathlib.Elab.PriorityIndependent.Keyword

namespace KeywordTest

notation (name := firstWord) (priority := 200) "keywordValue" => Bool.true

namespace OtherReading

scoped notation (name := secondWord) (priority := 100) "keywordValue" => Bool.false

end OtherReading

example : checked_keyword%[keywordValue] = true := rfl

section

open scoped OtherReading

example : keywordValue = true := rfl

/--
error: priority-independent keyword: distinct meanings
  KeywordTest.OtherReading.secondWord
  KeywordTest.firstWord
-/
#guard_msgs in
example : Bool := checked_keyword%[keywordValue]

end

example : checked_keyword%[keywordValue] = true := rfl

namespace Coherent

@[expose] public def again : Bool := true

scoped notation (name := same) (priority := 100) "keywordValue" => again

end Coherent

open scoped Coherent in
example : checked_keyword%[keywordValue] = true := rfl

namespace Unsupported

scoped notation (name := computed) (priority := 100) "keywordValue" => Bool.not false

end Unsupported

open scoped Unsupported in
/-- error: priority-independent keyword: unsupported or incomplete keyword reading -/
#guard_msgs in
example : Bool := checked_keyword%[keywordValue]

namespace Unindexed

-- This parser has no first-token index. Lean also tries it when parsing a leading term.
public meta def word : Parser.Parser where
  fn := Parser.symbolFn "keywordValue"

@[combinator_formatter word] public meta def word.formatter :=
  PrettyPrinter.Formatter.visitAtom .anonymous
@[combinator_parenthesizer word] public meta def word.parenthesizer :=
  PrettyPrinter.Parenthesizer.visitToken

scoped syntax (name := fallbackWord) (priority := 100) word : term
@[macro fallbackWord] public meta def expandFallback : Macro := fun _ => `(Bool.false)

end Unindexed

open scoped Unindexed in
/--
error: priority-independent keyword: distinct meanings
  KeywordTest.Unindexed.fallbackWord
  KeywordTest.firstWord
-/
#guard_msgs in
example : Bool := checked_keyword%[keywordValue]

namespace Dispatch

syntax (name := oneKind) "handlerWord" : term

@[macro oneKind] public meta def readTrue : Macro := fun _ => `(Bool.true)
public meta def readFalse : Macro := fun _ => `(Bool.false)
public meta def readAgain : Macro := fun _ => `(Coherent.again)
public meta def decline : Macro := fun stx => do
  unless (← getRef).getKind == stx.getKind do Macro.throwError "wrong macro reference"
  Macro.throwUnsupported
public meta def broken : Macro := fun _ => Macro.throwError "broken reading"

section

attribute [local macro oneKind] readFalse decline

-- Native dispatch skips the most recent handler's unsupported-syntax exception.
example : handlerWord = false := rfl

/--
error: priority-independent keyword: distinct macro meanings for KeywordTest.Dispatch.oneKind
  KeywordTest.Dispatch.readFalse
  KeywordTest.Dispatch.readTrue
-/
#guard_msgs in
example : Bool := checked_keyword%[handlerWord]

end

section

attribute [local macro oneKind] readAgain decline

example : checked_keyword%[handlerWord] = true := rfl

end

section

attribute [local macro oneKind] broken readAgain

-- The first native success hides the error thrown by a lower handler.
example : handlerWord = true := rfl

/-- error: priority-independent keyword: unsupported or incomplete keyword reading -/
#guard_msgs in
example : Bool := checked_keyword%[handlerWord]

end

end Dispatch

end KeywordTest
