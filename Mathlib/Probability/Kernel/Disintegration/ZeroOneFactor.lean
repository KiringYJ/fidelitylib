/-
Copyright (c) 2027 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Data.Set.Card

/-!
# Infinite multiples of zero-one probabilities

An infinite measure is an infinite multiple of a zero-one probability precisely when
its measurable sets have two classes modulo null sets. The probability need not be Dirac.
We construct it by assigning mass one to every non-null measurable set.
-/

public section

open Set Filter
open scoped ENNReal

namespace MeasureTheory.Measure

variable {Ω : Type*} [SigmaAlgebra Ω]

/-- An infinite measure with no measurable split into two positive sets admits a
zero-one probability with the same null sets, and conversely. -/
theorem zeroOneFactor_iff (ν : Measure Ω) (h : ν univ = ∞) :
    (∃ P : Measure Ω, IsProbabilityMeasure P ∧ IsZeroOneMeasure P ∧ ∞ • P = ν) ↔
      ∀ s, MeasurableSet s → ν s = 0 ∨ ν sᶜ = 0 := by
  classical
  constructor
  · rintro ⟨P, _, _, rfl⟩ s hs
    rcases P.zero_one s with h0 | h1
    · exact Or.inl (by rw [smul_apply, h0, smul_zero])
    · exact Or.inr (by rw [smul_apply, (prob_compl_eq_zero_iff hs).2 h1, smul_zero])
  intro ht
  let m : Set Ω → ℝ≥0∞ := fun s ↦ if ν s = 0 then 0 else 1
  have hm (f : ℕ → Set Ω) (hf : ∀ i, MeasurableSet (f i))
      (hd : Pairwise (fun i j ↦ Disjoint (f i) (f j))) :
      m (⋃ i, f i) = ∑' i, m (f i) := by
    by_cases hall : ∀ i, ν (f i) = 0
    · simp [m, measure_iUnion_null hall, hall]
    obtain ⟨i, hi⟩ := not_forall.mp hall
    have hfull := (ht _ (hf i)).resolve_left hi
    have hu : ν (⋃ j, f j) ≠ 0 := fun hz ↦ hi (measure_mono_null (subset_iUnion f i) hz)
    rw [tsum_eq_single i]
    · simp [m, hu, hi]
    intro j hji
    have hj : ν (f j) = 0 :=
      measure_mono_null (fun _ hx hy ↦ Set.disjoint_left.mp (hd hji) hx hy) hfull
    simp [m, hj]
  let P : Measure Ω := ofMeasurable (fun s _ ↦ m s) (by simp [m]) (fun {_} ↦ hm _)
  have hP (s : Set Ω) (hs : MeasurableSet s) : P s = if ν s = 0 then 0 else 1 :=
    ofMeasurable_apply s hs
  refine ⟨P, ⟨by simp [hP _ MeasurableSet.univ, h]⟩, ⟨fun s hs ↦ ?_⟩, ?_⟩
  · rw [hP s hs]
    split <;> simp
  ext s hs
  rw [smul_apply, smul_eq_mul, hP s hs]
  by_cases hz : ν s = 0
  · simp [hz]
  have he := measure_add_measure_compl (μ := ν) hs
  rw [(ht s hs).resolve_left hz, add_zero, h] at he
  simp [he]

/-- The quotient of measurable events by almost-everywhere equality, realized as the
set of germs of their membership predicates. -/
def eventClasses (ν : Measure Ω) : Set (Germ (ae ν) Prop) :=
  {g | ∃ s : Set Ω, MeasurableSet s ∧ (↑(fun x ↦ x ∈ s) : Germ (ae ν) Prop) = g}

/-- The two classes are represented by the empty set and the whole space.
The nonzero hypothesis ensures these classes are distinct. -/
theorem encard_eventClasses_eq_two_iff (ν : Measure Ω) (h : ν univ ≠ 0) :
    ν.eventClasses.encard = 2 ↔ ∀ s, MeasurableSet s → ν s = 0 ∨ ν sᶜ = 0 := by
  let e : Germ (ae ν) Prop := ↑(fun x ↦ x ∈ (∅ : Set Ω))
  let u : Germ (ae ν) Prop := ↑(fun x ↦ x ∈ (univ : Set Ω))
  have hne : u ≠ e := fun he ↦ h (ae_eq_empty.mp (Germ.coe_eq.mp he))
  have hsub : ({u, e} : Set (Germ (ae ν) Prop)) ⊆ ν.eventClasses := by
    rintro g (rfl | hg)
    · exact ⟨univ, .univ, rfl⟩
    · exact ⟨∅, .empty, (mem_singleton_iff.mp hg).symm⟩
  have hmem (s : Set Ω) :
      (↑(fun x ↦ x ∈ s) : Germ (ae ν) Prop) ∈ ({u, e} : Set (Germ (ae ν) Prop)) ↔
        ν s = 0 ∨ ν sᶜ = 0 := by
    rw [mem_insert_iff, mem_singleton_iff, or_comm, ← ae_eq_empty, ← ae_eq_univ]
    exact or_congr Germ.coe_eq Germ.coe_eq
  constructor
  · intro hc s hs
    have hfin : ({u, e} : Set (Germ (ae ν) Prop)).Finite := (finite_singleton e).insert u
    have he := hfin.eq_of_subset_of_encard_le hsub (by rw [hc, encard_pair hne])
    apply (hmem s).mp
    rw [he]
    exact ⟨s, hs, rfl⟩
  intro ht
  have he : ν.eventClasses = {u, e} := by
    refine Subset.antisymm ?_ hsub
    rintro _ ⟨s, hs, rfl⟩
    exact (hmem s).mpr (ht s hs)
  rw [he, encard_pair hne]

/-- The intrinsic two-class test for the zero-one factor of an infinite measure. -/
theorem zeroOneFactor_iff_encard_eventClasses_eq_two (ν : Measure Ω) (h : ν univ = ∞) :
    (∃ P : Measure Ω, IsProbabilityMeasure P ∧ IsZeroOneMeasure P ∧ ∞ • P = ν) ↔
      ν.eventClasses.encard = 2 :=
  (zeroOneFactor_iff ν h).trans (encard_eventClasses_eq_two_iff ν (h ▸ ENNReal.top_ne_zero)).symm

end MeasureTheory.Measure
