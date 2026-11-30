/-
Copyright (c) 2019 Simon Hudon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Simon Hudon, Keeley Hoek, Floris van Doorn, Chris Bailey
-/
module

public import Mathlib.Init
/-!
# Definitions for `String`

This file defines a bunch of functions for the `String` datatype.
-/

@[expose] public section

/-- Determine if a unicode character is part of the ASCII subset.

ASCII characters have code points in the range U+0000-U+007F.
(Note: [the Unicode standard](https://www.unicode.org/Public/draft/charts/CodeCharts.pdf)) does
not mention ASCII and instead calls this subset "C0 Controls and Basic Latin".)
-/
def Char.isAscii (c : Char) : Bool := c.toNat < 0x80

namespace String

/-- Construct the string consisting of `n` copies of the character `c`. -/
def replicate (n : Nat) (c : Char) : String :=
  ofList (List.replicate n c)

/-- Pad `s` with copies of `c` on the left until its length is at least `n`. -/
def leftpad (n : Nat) (c : Char := ' ') (s : String) : String :=
  String.replicate (n ∸ s.length) c ++ s

/-- Pad `s : String` with repeated occurrences of `c : Char` on the right until it's of length `n`.
  If `s` is initially larger than `n`, just return `s`. -/
def rightpad (n : Nat) (c : Char := ' ') (s : String) : String :=
  s ++ String.replicate (n ∸ s.length) c

/-- `s.IsPrefix t` checks if the string `s` is a prefix of the string `t`. -/
def IsPrefix : String → String → Prop
  | d1, d2 => List.IsPrefix d1.toList d2.toList

/-- `s.IsSuffix t` checks if the string `s` is a suffix of the string `t`. -/
def IsSuffix : String → String → Prop
  | d1, d2 => List.IsSuffix d1.toList d2.toList

/-- `String.mapTokens c f s` tokenizes `s : string` on `c : char`, maps `f` over each token, and
then reassembles the string by intercalating the separator token `c` over the mapped tokens. -/
def mapTokens (c : Char) (f : String → String) (s : String) : String :=
  (String.singleton c).intercalate ((s.toList.splitOnP (· = c)).map fun t => f (String.ofList t))

/-- Produce the head character from the string `s`, if `s` is not empty, otherwise `'A'`. -/
def head (s : String) : Char :=
  s.front

end String
