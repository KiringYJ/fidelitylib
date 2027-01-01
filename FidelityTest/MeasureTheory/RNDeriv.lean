/-
Copyright (c) 2027 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Domains of the Lebesgue decomposition and the Radon–Nikodym derivative

An infinite atom can admit distinct densities of the same measure. It does not
prevent uniqueness when it lies outside the positive set of the density.
-/

open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal

namespace RNDerivDomain

section Inference

variable {α : Type*} [SigmaAlgebra α] (μ ν : Measure α)

example [HasUniqueRNDeriv μ ν] : HaveLebesgueDecomposition μ ν := inferInstance

example [Semifinite ν] [HaveLebesgueDecomposition μ ν] : μ.HasUniqueRNDeriv ν := inferInstance

example [SigmaFinite μ] [HaveLebesgueDecomposition μ ν] : μ.HasUniqueRNDeriv ν := inferInstance

example [SigmaFinite μ] [Semifinite ν] [HaveLebesgueDecomposition μ ν] :
    μ.HasUniqueRNDeriv ν := inferInstance

example [HasUniqueRNDeriv μ ν] {f : α → ℝ≥0∞} (hf : Measurable f) :
    f ∈ μ.rnDeriv ν ↔ μ.IsRNDeriv ν f :=
  mem_rnDeriv_iff hf

/--
error: failed to synthesize instance of type class
  μ.HaveLebesgueDecomposition ν

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : Measure α := μ.singularPart ν

/--
error: failed to synthesize instance of type class
  μ.HasUniqueRNDeriv ν

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example : Germ (ae ν) ℝ≥0∞ := μ.rnDeriv ν

/--
error: failed to synthesize instance of type class
  μ.HasUniqueRNDeriv ν

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example [HaveLebesgueDecomposition μ ν] : Germ (ae ν) ℝ≥0∞ := μ.rnDeriv ν

/--
error: failed to synthesize instance of type class
  μ.HasUniqueRNDeriv ν

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example [Semifinite ν] : μ.HasUniqueRNDeriv ν := inferInstance

/--
error: failed to synthesize instance of type class
  μ.HaveLebesgueDecomposition ν

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
example [SigmaFinite μ] : μ.HaveLebesgueDecomposition ν := inferInstance

end Inference

noncomputable section

private def atom : Measure Unit := ∞ • Measure.dirac ()

private lemma atom_two : atom.IsRNDeriv atom (fun _ ↦ 2) := by
  have h := IsRNDeriv.of_withDensity atom (measurable_const (a := (2 : ℝ≥0∞)))
  rwa [withDensity_const, atom, ← smul_assoc, smul_eq_mul, ENNReal.mul_top (by norm_num)] at h

example : atom.IsRNDeriv atom 1 ∧ atom.IsRNDeriv atom (fun _ ↦ 2) ∧
    ¬ atom.HasUniqueRNDeriv atom := by
  refine ⟨IsRNDeriv.self _, atom_two, fun h ↦ ?_⟩
  have he := h.ae_eq_of_isRNDeriv (IsRNDeriv.self atom) atom_two
  simp [EventuallyEq, atom] at he

example : (0 : Unit → ℝ≥0∞) ∈ (0 : Measure Unit).rnDeriv atom :=
  (IsRNDeriv.zero atom).mem_rnDeriv

-- An infinite density can be unique even though the weighted measure is not semifinite.
example : (fun _ : Unit ↦ (∞ : ℝ≥0∞)) ∈ atom.rnDeriv (Measure.dirac ()) ∧
    ¬ Semifinite (atom.acPart (Measure.dirac ())) := by
  have h := IsRNDeriv.of_withDensity (Measure.dirac ()) (measurable_const (a := (∞ : ℝ≥0∞)))
  rw [withDensity_const] at h
  change atom.IsRNDeriv (Measure.dirac ()) (fun _ ↦ ∞) at h
  have := h.haveLebesgueDecomposition
  refine ⟨h.mem_rnDeriv, fun hs ↦ ?_⟩
  have ht := (h.semifinite_acPart_iff.1 hs).2
  simp at ht

-- Counting measure on the reals, with an additional infinite atom at zero.
private def ref : Measure ℝ := Measure.count + ∞ • Measure.dirac 0

private lemma not_semifinite_ref : ¬ Semifinite ref := by
  intro h
  obtain ⟨t, ht, _, hp, hf⟩ := h.exists_subset_measure_lt_top {0} (measurableSet_singleton _)
    (by simp [ref])
  obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hp.ne'
  have he : x = 0 := ht hx
  subst x
  simpa [ref] using (measure_mono (singleton_subset_iff.2 hx)).trans_lt hf

private lemma restrict_ref : ref.restrict {0}ᶜ = (Measure.count : Measure ℝ).restrict {0}ᶜ := by
  have hz : (∞ • Measure.dirac (0 : ℝ)).restrict {0}ᶜ = 0 := restrict_eq_zero.2 (by simp)
  rw [ref, restrict_add, hz, add_zero]

private lemma not_sFinite_restrict_ref : ¬ SFinite (ref.restrict {0}ᶜ) := by
  rw [restrict_ref]
  intro h
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion
    (μ := (Measure.count : Measure ℝ).restrict {0}ᶜ) (As := fun a : ℝ ↦ ({a} : Set ℝ))
    (fun a ↦ measurableSet_singleton a) (fun a b hab ↦ Set.disjoint_singleton.2 hab)
  apply Cardinal.not_countable_real
  refine (hc.insert (0 : ℝ)).mono fun x _ ↦ ?_
  by_cases hx : x = 0
  · exact Or.inl hx
  · right
    rw [mem_ofPred_eq, Measure.restrict_apply (measurableSet_singleton _),
      inter_eq_self_of_subset_left (singleton_subset_iff.2 (by simpa using hx))]
    simp

example : ¬ Semifinite ref ∧ ¬ SFinite (ref.restrict {0}ᶜ) ∧
    (ref.restrict {0}ᶜ).HasUniqueRNDeriv ref := by
  refine ⟨not_semifinite_ref, not_sFinite_restrict_ref, ?_⟩
  have hs := (measurableSet_singleton (0 : ℝ)).compl
  have h := (IsRNDeriv.self ref).restrict hs
  rw [h.hasUniqueRNDeriv_iff]
  have he : {x | 0 < ({0}ᶜ : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) x} = {0}ᶜ := by
    ext x
    by_cases hx : x = 0 <;> simp [Set.indicator, hx]
  rw [he, restrict_ref]
  exact Semifinite.restrict hs

end

end RNDerivDomain
