/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-! # Positions, truncation and first visits in finite walks -/

open SimpleGraph SimpleGraph.Walk

namespace WalkPositions

variable {V : Type*} {G : SimpleGraph V} {a b c d : V}

/--
error: Application type mismatch: The argument
  n
has type
  ℕ
but is expected to have type
  Fin (p.length + 1)
in the application
  p.getVert n
-/
#guard_msgs in
example (p : G.Walk a b) (n : ℕ) : V := p.getVert n

/--
error: Application type mismatch: The argument
  p.length + 1
has type
  ℕ
but is expected to have type
  Fin (p.length + 1)
in the application
  p.getVert (p.length + 1)
-/
#guard_msgs in
example (p : G.Walk a b) : V := p.getVert (p.length + 1 : ℕ)

/--
error: Type mismatch
  nil.snd
has type
  ¬nil.Nil → V
but is expected to have type
  V
-/
#guard_msgs in
example : V := (nil : G.Walk a a).snd

/--
error: Type mismatch
  nil.penultimate
has type
  ¬nil.Nil → V
but is expected to have type
  V
-/
#guard_msgs in
example : V := (nil : G.Walk a a).penultimate

example (p : G.Walk a b) : Fin (p.length + 1) → V := p.getVert

example (p : G.Walk a b) : p.getVert (Fin.last _) = b := p.getVert_last

example (p : G.Walk a b) (n : ℕ) (hn : n ≤ p.length) :
    p.getVert ⟨n, Nat.lt_succ_of_le hn⟩ = p.support[n]'(by simpa using hn) :=
  p.getVert_eq_support_getElem hn

example (p : G.Walk a b) : ¬ ∃ i : Fin (p.length + 1), i.val = p.length + 1 :=
  fun ⟨i, h⟩ ↦ (Nat.ne_of_lt i.isLt) h

example (i : Fin 1) : (nil : G.Walk a a).getVert i = a := rfl

example : ¬ Nonempty (Fin (nil : G.Walk a a).length) := fun ⟨i⟩ ↦ Fin.elim0 i

example (h : G.Adj a b) : h.toWalk.snd not_nil_cons = b ∧
    h.toWalk.penultimate not_nil_cons = a ∧ h.toWalk.darts.length = 1 := ⟨rfl, rfl, rfl⟩

-- A Fin numeral already denotes a position. It does not validate a natural index.
example (h : G.Adj a b) : h.toWalk.getVert (2 : Fin 2) = a := rfl

example (h : G.Adj a b) :
    let p := cons h h.symm.toWalk
    (0 : Fin (p.length + 1)) ≠ Fin.last p.length ∧ p.getVert 0 = p.getVert (Fin.last _) :=
  ⟨by change (0 : Fin 3) ≠ Fin.last 2; decide, rfl⟩

example (h : G.Adj a b) (k : G.Adj b c) (l : G.Adj c d) :
    let p := h.toWalk.append (cons k l.toWalk)
    p.support = [a, b, c, d] ∧ p.getVert ⟨1, by change 1 < 4; decide⟩ = b ∧
      (p.darts[1]'(by change 1 < 3; decide)).toProd = (b, c) ∧
      (p.reverse.darts[0]'(by change 0 < 3; decide)).toProd = (d, c) ∧
      p.reverse.getVert 0 = d ∧ p.reverse.getVert (Fin.last _) = a :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

example (h : G.Adj a b) (k : G.Adj b c) (l : G.Adj c d) :
    let p := h.toWalk.append (cons k l.toWalk)
    (p.take 0).support = [a] ∧ (p.drop 0).support = [a, b, c, d] ∧
      (p.take 3).support = [a, b, c, d] ∧ (p.drop 3).support = [d] :=
  ⟨rfl, rfl, rfl, rfl⟩

example (h : G.Adj a b) : (h.toWalk.take 3).support = [a, b] ∧
    (h.toWalk.drop 3).support = [b] := ⟨rfl, rfl⟩

example (n : ℕ) : ((nil : G.Walk a a).take n).support = [a] ∧
    ((nil : G.Walk a a).drop n).support = [a] := by cases n <;> exact ⟨rfl, rfl⟩

private def fold (i : Fin 3) : Bool := i == 1

private def path : ((⊤ : SimpleGraph Bool).comap fold).Walk 0 2 :=
  cons (v := 1) (show fold 0 ≠ fold 1 by decide)
    (cons (show fold 1 ≠ fold 2 by decide) nil)

private def image := path.map (Hom.comap fold ⊤)

example : image.support = [false, true, false] := rfl

example : (image.take 2).length = 2 ∧ (image.drop 2).length = 0 ∧
    (image.takeUntil false (by decide)).length = 0 ∧
    (image.dropUntil false (by decide)).length = 2 := ⟨rfl, rfl, rfl, rfl⟩

end WalkPositions
