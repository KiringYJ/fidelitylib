import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The Kullback-Leibler divergence of σ-finite measures

These tests ensure that the Kullback-Leibler divergence is the I-divergence of σ-finite measures,
so that a measure of infinite mass no longer turns the mass correction into the value `0`, and that
measures that are not σ-finite have no divergence.
-/

open MeasureTheory InformationTheory

/-! The divergence needs σ-finite measures. -/

/--
error: failed to synthesize instance of type class
  SigmaFinite μ
-/
#guard_msgs (substring := true) in
noncomputable example {α : Type*} [SigmaAlgebra α] (μ ν : Measure α) : ENNReal := klDiv μ ν

/-! The zero measure has divergence `ν univ` from `ν`, which is `∞` for Lebesgue measure and
for the counting measure on `ℕ`. Their former divergence was `0`, because the mass correction
`ν.real univ` is `0` for a measure of infinite mass. -/

example : klDiv (0 : Measure ℝ) volume = ⊤ := by
  simp

example : klDiv (0 : Measure ℕ) Measure.count = ⊤ := by
  simp [Measure.count_apply_infinite Set.infinite_univ]

/-! For finite measures, the divergence is the corrected integral of the log-likelihood ratio. -/

example {α : Type*} [SigmaAlgebra α] (μ ν : Measure α) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {d : α → ENNReal} (hd : μ.IsRNDeriv ν d) (h : μ ≪ ν)
    (h_int : Integrable (fun x ↦ Real.log (d x).toReal) μ) :
    klDiv μ ν =
      ENNReal.ofReal (∫ x, Real.log (d x).toReal ∂μ + ν.real Set.univ - μ.real Set.univ) :=
  klDiv_of_ac_of_integrable hd h h_int

/-! A σ-finite measure has divergence `0` from itself. -/

example : klDiv (volume : Measure ℝ) volume = 0 := klDiv_self _

/-! Different density versions produce the same extended logarithm and divergence. -/

example {α : Type*} [SigmaAlgebra α] {μ ν : Measure α} [SigmaFinite μ] [SigmaFinite ν]
    {d e : α → ENNReal} (hd : μ.IsRNDeriv ν d) (he : μ.IsRNDeriv ν e) :
    (ENNReal.log ∘ d) =ᵐ[ν] ENNReal.log ∘ e :=
  Filter.Germ.eventuallyEq_of_mem hd.mem_llr he.mem_llr

example {α : Type*} [SigmaAlgebra α] {μ ν : Measure α} [SigmaFinite μ] [SigmaFinite ν]
    {d e : α → ENNReal} (hd : μ.IsRNDeriv ν d) (he : μ.IsRNDeriv ν e) (h : μ ≪ ν) :
    ∫⁻ x, ENNReal.ofReal (klFun (d x).toReal) ∂ν =
      ∫⁻ x, ENNReal.ofReal (klFun (e x).toReal) ∂ν := by
  rw [← klDiv_eq_lintegral_klFun_of_ac hd h, ← klDiv_eq_lintegral_klFun_of_ac he h]

/-! The log-likelihood ratio preserves both infinite endpoints. -/

example {α : Type*} [SigmaAlgebra α] (ν : Measure α) :
    (fun _ : α ↦ (⊥ : EReal)) ∈ llr 0 ν := by
  simpa [Function.comp_def] using (Measure.IsRNDeriv.zero ν).mem_llr

example {α : Type*} [SigmaAlgebra α] (ν : Measure α) [Semifinite ν] :
    letI := Measure.haveLebesgueDecomposition_withDensity ν
      (f := fun _ ↦ ⊤) measurable_const
    (fun _ : α ↦ (⊤ : EReal)) ∈ llr (ν.withDensity (fun _ ↦ ⊤)) ν := by
  let := Measure.haveLebesgueDecomposition_withDensity ν (f := fun _ ↦ ⊤) measurable_const
  simpa [Function.comp_def] using
    (Measure.IsRNDeriv.of_withDensity ν (f := fun _ ↦ ⊤) measurable_const).mem_llr
