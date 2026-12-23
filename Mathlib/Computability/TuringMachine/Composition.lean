/-
Copyright (c) 2025 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey, Yi-Jing Tseng
-/
module

public import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Util.OpenTheorem

/-! # Composition of polynomial-time stack machines -/

public section

namespace Turing

/-- Polynomial-time computation is closed under composition with a shared intermediate encoding.

Identify the first machine's output stack with the second machine's input stack, transporting
symbols through their equivalences with `βΓ`. Use disjoint labels and the product of the state
spaces. Replace each halt of the first program by a jump to the second main label.
The first machine's `haltList` leaves its other stacks empty and restores its initial state,
so the second starts in precisely its `initList` configuration.

Since each program has finitely many labels and finite statements, some constant `b` bounds
the number of pushes per step of the first machine. For input length `n` and time bounds
`p`, `q`, the intermediate length is at most `n + b * p(n)`, even if the input and output
stacks coincide. Thus `p(n) + q(n + b * p(n))` is a polynomial bound. -/
@[unproved]
theorem TM2ComputableInPolyTime.comp
    {α β γ αΓ βΓ γΓ : Type} {eα : α → List αΓ} {eβ : β → List βΓ}
    {eγ : γ → List γΓ} {f : α → β} {g : β → γ} (h1 : TM2ComputableInPolyTime eα eβ f)
    (h2 : TM2ComputableInPolyTime eβ eγ g) :
    Nonempty (TM2ComputableInPolyTime eα eγ (g ∘ f)) := by sorry

end Turing
