/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.LinearAlgebra.TensorProduct.Defs

/-! # The tensor product interface after importing its definitions -/

open scoped TensorProduct

section

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
  [Module R M] [Module R N]

example (m : M) (n : N) : TensorProduct.mk R M N m n = m ⊗ₜ[R] n := rfl

example (r : R) (m : M) (n : N) : (r • m) ⊗ₜ[R] n = m ⊗ₜ[R] (r • n) :=
  TensorProduct.smul_tmul r m n

example (f g : M ⊗[R] N →+ ℕ) (h : ∀ m n, f (m ⊗ₜ[R] n) = g (m ⊗ₜ[R] n))
    (x : M ⊗[R] N) : f x = g x := by
  induction x with
  | tmul m n => exact h m n
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end

-- The unsafe printer describes the chosen representative, including precedence boundaries.
/-- info: ["0", "2 ⊗ₜ 3", "(2 ⊗ₜ 3)", "2 ⊗ₜ 3 + 4 ⊗ₜ 5", "(2 ⊗ₜ 3 + 4 ⊗ₜ 5)"] -/
#guard_msgs in
#eval show List String from
  let x := (2 : ℕ) ⊗ₜ[ℕ] (3 : ℕ)
  let y := (4 : ℕ) ⊗ₜ[ℕ] (5 : ℕ)
  let render := fun (a : ℕ ⊗[ℕ] ℕ) (p : Nat) => (reprPrec a p).pretty
  [render 0 101, render x 100, render x 101, render (x + y) 65, render (x + y) 66]
