/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

import Mathlib.Algebra.Algebra.Rat
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.Data.Fintype.Basic
meta import Lean.Meta.Instances

/-! # Native declarations at the priority-independence boundary

Exercise ordinary clients of the migrated declarations. These examples check the exported
interface. The source audit checks the choices made when the declarations were elaborated.
-/

open CategoryTheory

section

variable {C : Type u} [Category.{v} C]

example (X : C) : (𝟭 C).obj X = X := rfl

example (X : C) (P : C → Prop) (h : P X) : P ((𝟭 C).obj X) := by
  simpa only [Functor.id_obj] using h

example {X Y : C} (f : X ⟶ Y) : (𝟭 C).map f = f := Functor.id_map f

end

section

variable {R S : Type*} [Semiring R] [Semiring S] [Algebra ℚ R] [Algebra ℚ S]

example (f : R →+* S) (q : ℚ) : f (algebraMap ℚ R q) = algebraMap ℚ S q := by
  simp only [RingHom.map_rat_algebraMap]

example (r : ℚ) (x : R) : r • x = algebraMap ℚ R r * x := Algebra.smul_def r x

end

section

variable {M : Type*} [Mul M] [Zero M] [IsLeftCancelMulZero M] {a b c : M}

example (ha : a ≠ 0) (h : a * b = a * c) : b = c := mul_left_cancel₀ ha h

end

example {M : Type*} [MulZeroClass M] [IsLeftCancelMulZero M] {a b c : M}
    (ha : a ≠ 0) : a * b = a * c ↔ b = c := by
  simp only [mul_eq_mul_left_iff, ha, or_false]

-- Both the unfolding equation and the first equation must expose the same recurrence.
example : @seqOfForallFinsetExistsAux.eq_def = @seqOfForallFinsetExistsAux.eq_1 := rfl

open Lean in
run_cmd do
  let env ← getEnv
  for name in [``Fintype.prodLeft, ``Fintype.prodRight] do
    unless getReducibilityStatusCore env name == .instanceReducible &&
        !Meta.isInstanceCore env name do
      throwError "unexpected reducibility or global instance registration for {name}"
