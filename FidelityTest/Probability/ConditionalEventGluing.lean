/-
Copyright (c) 2027 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import FidelityTest.Probability.Kernel.CondCDFDomain
import Mathlib.MeasureTheory.Measure.FiniteCutRecovery
import Mathlib.MeasureTheory.Measure.Localizable
import Mathlib.Probability.Independence.ConditionalEvent

/-!
# Finite-cut recovery without measurable gluing

On two copies of the reals count every point, with the power set as ambient σ-algebra.
Condition on the countable-cocountable σ-algebra. The first copy and its complement give
the two split counting measures. Singleton tests see every point and force the indicator
of the first copy, which is not measurable for the conditioning σ-algebra.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

noncomputable section

namespace Counterexample.ConditionalEventGluing

/-- Counting measure on a power set has essential unions given by ordinary unions. -/
lemma localizable_count (α : Type*) [SigmaAlgebra α] [DiscreteSigmaAlgebra α] :
    Localizable (Measure.count : Measure α) where
  toSemifinite := inferInstance
  exists_essentialUnion S _ := by
    refine ⟨⋃₀ S, .of_discrete, fun s hs ↦ ae_of_all _ fun x hx ↦ ?_, ?_⟩
    · exact mem_sUnion.mpr ⟨s, hs, hx⟩
    intro v _ hv
    refine ae_of_all _ fun x hx ↦ ?_
    obtain ⟨s, hs, hxs⟩ := mem_sUnion.mp hx
    exact Measure.ae_count_iff.mp (hv s hs) x hxs

section

variable {α : Type*} [m : SigmaAlgebra α] [MeasurableSingletonClass α]

private lemma measurable_of_localizable_count (h : Localizable (Measure.count : Measure α))
    (A : Set α) : MeasurableSet A := by
  obtain ⟨u, hu, hupper, hleast⟩ := h.exists_essentialUnion ((fun a ↦ {a}) '' A)
    (by rintro _ ⟨a, _, rfl⟩; exact measurableSet_singleton a)
  suffices u = A by rwa [← this]
  ext a
  constructor
  · intro ha
    by_contra hn
    have hsub : u ≤ᵐ[(Measure.count : Measure α)] ({a} : Set α)ᶜ := by
      refine hleast _ (measurableSet_singleton _).compl ?_
      rintro _ ⟨b, hb, rfl⟩
      exact ae_of_all _ fun x hx ↦ by
        obtain rfl := mem_singleton_iff.mp hx
        exact fun he ↦ hn ((mem_singleton_iff.mp he) ▸ hb)
    exact Measure.ae_count_iff.mp hsub a ha (mem_singleton a)
  · intro ha
    exact Measure.ae_count_iff.mp (hupper {a} ⟨a, ha, rfl⟩) a (mem_singleton a)

private abbrev ambient (α : Type*) := @Measure.count α ⊤

omit [MeasurableSingletonClass α] in
private lemma trim_count : (ambient α).trim (show m ≤ ⊤ from le_top) = Measure.count := by
  ext s hs
  rw [trim_measurableSet_eq _ hs, Measure.count_apply hs, ambient,
    @Measure.count_apply α ⊤ s trivial]

private lemma recovery (A : Set α) :
    ((ambient α).restrict A |>.trim (show m ≤ ⊤ from le_top)).RecoveredByFiniteCuts
      ((ambient α).trim (show m ≤ ⊤ from le_top)) := by
  rw [trim_count]
  apply Measure.recoveredByFiniteCuts_of_exists_subset
  intro s hs h
  have hm : ∀ x : α, @MeasurableSet α m {x} := measurableSet_singleton
  have hfin : ∀ x : α, Measure.count {x} < ∞ := by simp
  let : SigmaAlgebra α := ⊤
  rw [trim_measurableSet_eq _ hs, Measure.restrict_apply (MeasurableSet.of_discrete)] at h
  obtain ⟨a, has, ha⟩ := nonempty_of_measure_ne_zero h.ne'
  refine ⟨{a}, singleton_subset_iff.mpr has, hm a, ?_, hfin a⟩
  rw [trim_measurableSet_eq _ (hm a), Measure.restrict_apply
    (show @MeasurableSet α ⊤ {a} from .of_discrete),
    inter_eq_self_of_subset_left (singleton_subset_iff.mpr ha), ambient,
    Measure.count_singleton]
  exact zero_lt_one

private lemma measurable_of_version {A : Set α} {g : α → ℝ}
    (h : IsCondEventProb m (ambient α) A g) : MeasurableSet A := by
  have hg : Measurable g := by
    have he : g = h.aestronglyMeasurable.mk g :=
      funext ((@Measure.ae_count_iff α ⊤ _).mp h.aestronglyMeasurable.ae_eq_mk)
    rw [he]
    exact h.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  suffices A = (fun a ↦ ENNReal.ofReal (g a)) ⁻¹' {1} by
    rw [this]
    exact hg.ennreal_ofReal (measurableSet_singleton _)
  ext a
  have he := h.setLIntegral_eq {a} (measurableSet_singleton a)
  let : SigmaAlgebra α := ⊤
  rw [ambient, lintegral_singleton, Measure.count_singleton, mul_one] at he
  change a ∈ A ↔ ENNReal.ofReal (g a) = 1
  rw [he]
  by_cases ha : a ∈ A
  · rw [inter_eq_self_of_subset_left (singleton_subset_iff.mpr ha), Measure.count_singleton]
    simp [ha]
  · simp [ha]

end

open Counterexample.CondCDFFiniteCuts

private abbrev m := (inferInstance : SigmaAlgebra Base)
private abbrev A := {a : Base | height a ≤ 0}

example : Semifinite ((ambient Base).trim (show m ≤ ⊤ from le_top)) := by
  rw [trim_count]
  infer_instance

example : ¬ Localizable ((ambient Base).trim (show m ≤ ⊤ from le_top)) := by
  rw [trim_count]
  exact fun h ↦ not_measurableSet (measurable_of_localizable_count h A)

example : ((ambient Base).restrict A |>.trim (show m ≤ ⊤ from le_top)).RecoveredByFiniteCuts
    ((ambient Base).trim (show m ≤ ⊤ from le_top)) :=
  recovery A

example : @NullMeasurableSet Base ⊤ A (ambient Base) := by
  let : SigmaAlgebra Base := ⊤
  exact MeasurableSet.of_discrete.nullMeasurableSet

example : ¬ HasCondEventProb m (ambient Base) A := by
  intro h
  obtain ⟨_, hg⟩ := h.exists_version
  exact not_measurableSet (measurable_of_version hg)

end Counterexample.ConditionalEventGluing
