/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Kernel classes and supplied sections

The inverse of the first isomorphism takes its values directly in the quotient.
Computing it from an explicitly supplied section gives the same class.
-/

section Ring

variable {A B : Type*} [Ring A] [Semiring B] (f : A →+* B) (hf : Function.Surjective f)

example (y : B) :
    (RingHom.quotientKerEquivOfSurjective hf).symm y =
      Function.surjInv (f := RingHom.kerLift f)
        (show Function.Surjective (RingHom.kerLift f) from fun b ↦ by
          obtain ⟨a, rfl⟩ := hf b
          exact ⟨Ideal.Quotient.mk _ a, rfl⟩) y := rfl

example {g g' : B → A} (hg : Function.RightInverse g f) (hg' : Function.RightInverse g' f)
    (y : B) : Ideal.Quotient.mk (RingHom.ker f) (g y) = Ideal.Quotient.mk _ (g' y) := by
  rw [← RingHom.quotientKerEquivOfRightInverse.Symm.apply hg,
    ← RingHom.quotientKerEquivOfRightInverse.Symm.apply hg',
    RingHom.quotientKerEquivOfRightInverse_eq hg hf,
    RingHom.quotientKerEquivOfRightInverse_eq hg' hf]

end Ring

section Algebra

variable {R A B : Type*} [CommSemiring R] [Ring A] [Semiring B] [Algebra R A] [Algebra R B]
  (f : A →ₐ[R] B) (hf : Function.Surjective f)

example (y : B) :
    (Ideal.quotientKerAlgEquivOfSurjective hf).symm y =
      (RingHom.quotientKerEquivOfSurjective (f := f.toRingHom) hf).symm y := rfl

example {g : B → A} (hg : Function.RightInverse g f) (y : B) :
    (Ideal.quotientKerAlgEquivOfSurjective hf).symm y = Ideal.Quotient.mk _ (g y) := by
  rw [← Ideal.quotientKerAlgEquivOfRightInverse_eq hg hf]
  rfl

end Algebra
