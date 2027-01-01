import Mathlib.Probability.Kernel.Composition.RadonNikodym

/-!
# Kernel Radon–Nikodym domains

Joint versions represent row germs. Tests cover countable sources without a singleton
assumption, countably generated targets, and independence from values on null sets.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

section Domains

variable {α β : Type*} [SigmaAlgebra α] [SigmaAlgebra β]
  (κ η : Kernel α β)

example [Countable α] [IsFiniteKernel κ] [IsFiniteKernel η] :
    ∃ f, κ.IsRNDeriv η f ∧ ∀ a, f a ∈ κ.rnDeriv η a :=
  Kernel.exists_isRNDeriv_mem κ η

example [SigmaAlgebra.CountablyGenerated β] [IsFiniteKernel κ] [IsFiniteKernel η] (a : α) :
    κ.singularPart η a = (κ a).singularPart (η a) ∧
      κ.rnDeriv η a = (κ a).rnDeriv (η a) :=
  ⟨Kernel.singularPart_eq_singularPart_measure a, Kernel.rnDeriv_eq_rnDeriv_measure a⟩

example {f g : α → β → ℝ≥0∞} (hf : κ.IsRNDeriv η f) (hg : κ.IsRNDeriv η g) (a : α) :
    (η a).withDensity (f a) = (η a).withDensity (g a) :=
  hf.withDensity_eq_of_isRNDeriv hg a

example [IsFiniteKernel κ] {f : α → β → ℝ≥0∞} (hf : κ.IsRNDeriv η f) :
    ∃ d : α → β → ℝ, Measurable (Function.uncurry d) ∧ (∀ a x, 0 ≤ d a x) ∧
      κ.IsRNDeriv η (fun a x ↦ ENNReal.ofReal (d a x)) ∧
      ∀ a x, f a x ≠ ∞ → ENNReal.ofReal (d a x) = f a x :=
  hf.exists_real_version

/--
error: failed to synthesize instance of type class
  κ.HasUniqueRNDeriv η

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : ∀ a, Filter.Germ (ae (η a)) ℝ≥0∞ := κ.rnDeriv η

/--
error: failed to synthesize instance of type class
  κ.HasSingularPart η

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : Kernel α β := κ.singularPart η

/--
error: Function expected at
  κ.rnDeriv η a
but this term has type
  (ae (η a)).Germ ℝ≥0∞

Note: Expected a function because this term is being applied to the argument
  x
-/
#guard_msgs in
example [κ.HasUniqueRNDeriv η] (a : α) (x : β) : ℝ≥0∞ := κ.rnDeriv η a x

end Domains

-- Two jointly measurable versions over an infinite atom can disagree everywhere.
example : ∃ κ : Kernel Unit Bool, κ.HasSingularPart κ ∧ ¬ κ.HasUniqueRNDeriv κ := by
  let ν : Measure Bool := ∞ • Measure.dirac false
  let κ := Kernel.const Unit ν
  have h₁ : κ.IsRNDeriv κ 1 := Kernel.IsRNDeriv.self κ
  have h₂ : κ.IsRNDeriv κ (fun _ _ ↦ 2) := by
    refine ⟨measurable_const, fun a ↦ ⟨measurable_const, 0, .zero_left, ?_⟩⟩
    change ν = 0 + ν.withDensity (fun _ ↦ 2)
    rw [zero_add, withDensity_const]
    simp [ν, smul_smul]
  have hs : κ.HasSingularPart κ := by
    refine ⟨fun a ↦ (h₁.row a).haveLebesgueDecomposition, ?_⟩
    exact measurable_of_countable _
  refine ⟨κ, hs, fun h ↦ ?_⟩
  have he : (1 : Bool → ℝ≥0∞) =ᵐ[ν] fun _ ↦ 2 := h.ae_eq_of_isRNDeriv h₁ h₂ ()
  have : NeZero ν := ⟨fun hν ↦ by
    simpa [ν] using congrArg (fun m : Measure Bool ↦ m Set.univ) hν⟩
  obtain ⟨_, hne⟩ := he.exists
  simp at hne

-- Changing the density on a reference-null singleton can introduce an infinite value.
-- A finite real representative still recovers the density on the atom.
example : ∃ (κ : Kernel Unit Bool) (_ : IsFiniteKernel κ) (f : Unit → Bool → ℝ≥0∞),
    κ.IsRNDeriv κ f ∧
    f () true = ∞ ∧ f () ∈ κ.rnDeriv κ () ∧
    ∃ d : Unit → Bool → ℝ, κ.IsRNDeriv κ (fun a x ↦ ENNReal.ofReal (d a x)) ∧ d () false = 1 := by
  let κ := Kernel.const Unit (Measure.dirac false)
  let f := fun (_ : Unit) (b : Bool) ↦ if b then (∞ : ℝ≥0∞) else 1
  have hf : κ.IsRNDeriv κ f := by
    refine ⟨measurable_of_countable _, fun a ↦
      (Measure.IsRNDeriv.self (κ a)).congr (measurable_of_countable _) ?_⟩
    simp [κ, f, Filter.EventuallyEq]
  obtain ⟨d, _, hn, hr, he⟩ := hf.exists_real_version
  refine ⟨κ, inferInstance, f, hf, rfl, hf.mem_rnDeriv (), d, hr, ?_⟩
  have h : ENNReal.ofReal (d () false) = 1 := he () false ENNReal.one_ne_top
  rw [← ENNReal.toReal_ofReal (hn () false), h, ENNReal.toReal_one]
