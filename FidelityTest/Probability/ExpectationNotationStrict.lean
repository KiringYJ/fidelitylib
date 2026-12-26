import Mathlib.Probability.Independence.Integration

/-!
# Element lookup is not reread as an expectation

The expectation of `X` under a measure `P` is the integral `∫ ω, X ω ∂P`, which names `P`; the
notation `𝔼[X]` is reserved for the ambient measure `volume`. No notation reads an adjacent
`P[X]` as an integral, so with `ProbabilityTheory` open, a list lookup whose index cannot be
shown valid is reported as a lookup error, and `P[X]` for a measure `P` is an element lookup.
-/

open MeasureTheory ProbabilityTheory

/-! An invalid lookup is diagnosed as a lookup error. -/

/--
error: failed to prove index is valid, possible solutions:
  - Use `have`-expressions to prove the index is valid
  - Use `a[i]!` notation instead, runtime check is performed, and 'Panic' error message is produced if index is not valid
  - Use `a[i]?` notation instead, result is an `Option` type
  - Use `a[i]'h` notation instead, where `h` is a proof that index is valid
l : List ℕ
i : ℕ
⊢ i < l.length
-/
#guard_msgs in
example (l : List ℕ) (i : ℕ) : ℕ := l[i]

/-! A measure followed by a bracket is an element lookup, which a measure does not support. -/

/--
error: failed to synthesize instance of type class
  GetElem (Measure Ω) (Ω → ℝ) ?_ ?_

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example {Ω : Type*} [SigmaAlgebra Ω] (P : Measure Ω) (X : Ω → ℝ) : ℝ := P[X]

/-! The expectation under a named measure, and under `volume`. -/

example {Ω : Type*} [SigmaAlgebra Ω] (P : Measure Ω) (X : Ω → ℝ) (h : Integrable X P) :
    ∫ ω, X ω ∂P = integral P X h.bochnerIntegralExists :=
  rfl

example {Ω : Type*} [MeasureSpace Ω] (X : Ω → ℝ) (h : Integrable X) :
    𝔼[X] = ∫ ω, X ω ∂volume :=
  rfl

/-- error: expected a proof of BochnerIntegralExists for this function and measure -/
#guard_msgs (substring := true) in
noncomputable example {Ω : Type*} [MeasureSpace Ω] (X : Ω → ℝ) : ℝ := 𝔼[X]

/-- A zero factor gives a product integral even though the other factor has
no expectation. -/
example :
    ¬ BochnerIntegralExists (fun _ : ℕ ↦ (1 : ℝ)) Measure.count ∧
      HasBochnerIntegral (fun _ : ℕ ↦ (0 : ℝ) * 1) 0 Measure.count := by
  have hi : ProbabilityTheory.IndepFun (fun _ : ℕ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ)) Measure.count := by
    rw [ProbabilityTheory.IndepFun_iff]
    rintro _ _ ⟨s, _, rfl⟩ ⟨t, _, rfl⟩
    by_cases hs : (0 : ℝ) ∈ s <;> by_cases ht : (1 : ℝ) ∈ t <;> simp [Set.preimage, hs, ht]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hfin := (integrable_const_iff.mp h.integrable).resolve_left one_ne_zero
    exact hfin.measure_univ_lt_top.ne (by simp)
  · exact (hi.hasBochnerIntegral_bilin_iff aestronglyMeasurable_const aestronglyMeasurable_const
      (ContinuousLinearMap.mul ℝ ℝ) 1 one_ne_zero (by simp [norm_mul])).mpr
        (Or.inl ⟨Or.inl .rfl, rfl⟩)
