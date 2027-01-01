/-
Copyright (c) 2027 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import FidelityTest.Probability.Kernel.CondCDFDomain
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.Independence.ConditionalEventLocalizable

/-!
# Two failures of conditional event probabilities

Condition on the first coordinate of two layers. Counting measure on the true layer
forces every conditional density of the false layer to vanish on each fiber. Lebesgue
measure on the false layer contradicts even the Bochner test on the whole space.
The measure that is zero on countable sets and infinite otherwise admits the unique
Bochner version zero, yet fails the nonnegative test on the whole space.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal unitInterval

noncomputable section

namespace ConditionalEventVisibility

variable {X : Type*} [mX : SigmaAlgebra X]

private abbrev givenFirst (X : Type*) [SigmaAlgebra X] : SigmaAlgebra (X × Bool) :=
  (inferInstance : SigmaAlgebra X).comap Prod.fst

private def lower (X : Type*) : Set (X × Bool) := Prod.snd ⁻¹' {false}

private lemma lower_meas : MeasurableSet (lower X) :=
  measurable_snd (measurableSet_singleton _)

private def layers (ν : Measure X) : Measure (X × Bool) :=
  ν.map (fun x ↦ (x, false)) (by fun_prop) +
    Measure.count.map (fun x ↦ (x, true)) (by fun_prop)

private lemma lower_mass (ν : Measure X) (s : Set X) (hs : MeasurableSet s) :
    layers ν (Prod.fst ⁻¹' s ∩ lower X) = ν s := by
  have hm : MeasurableSet (Prod.fst ⁻¹' s ∩ lower X) :=
    MeasurableSet.inter (measurable_fst hs) lower_meas
  rw [layers, Measure.add_apply, Measure.map_apply hm, Measure.map_apply hm]
  simp [lower, preimage]

private lemma total_lower (ν : Measure X) : layers ν (lower X) = ν univ := by
  simpa using lower_mass ν univ .univ

variable [MeasurableSingletonClass X] {ν : Measure X} [NullSingletonClass ν]

private lemma fiber (ν : Measure X) [NullSingletonClass ν] (x : X) :
    (layers ν).restrict (Prod.fst ⁻¹' {x}) = Measure.dirac (x, true) := by
  have hx : MeasurableSet (Prod.fst ⁻¹' {x} : Set (X × Bool)) :=
    measurable_fst (measurableSet_singleton _)
  rw [layers, Measure.restrict_add, Measure.restrict_map (by fun_prop) hx,
    Measure.restrict_map (by fun_prop) hx]
  simp [preimage, Measure.restrict_singleton, Measure.map_dirac' (by fun_prop :
    Measurable (fun y : X ↦ (y, true)))]

private lemma on_true {p : X × Bool → Prop} (hp : ∀ᵐ z ∂layers ν, p z) (x : X) :
    p (x, true) := by
  have h := ae_restrict_of_ae (s := Prod.fst ⁻¹' {x}) hp
  rw [fiber, ae_dirac_eq] at h
  exact eventually_pure.mp h

private lemma ae_zero {g : X × Bool → ℝ}
    (hg : AEStronglyMeasurable[givenFirst X] g (layers ν))
    (h : ∀ x, g (x, true) = 0) : g =ᵐ[layers ν] 0 := by
  obtain ⟨g', hg', he⟩ := hg
  filter_upwards [he] with z hz
  exact hz.trans ((hg'.factorsThrough (show z.1 = (z.1, true).1 from rfl)).trans
    ((on_true he z.1).symm.trans (h z.1)))

private lemma test_meas (x : X) :
    (Prod.fst ⁻¹' {x} : Set (X × Bool)) ∈ givenFirst X :=
  ⟨_, measurableSet_singleton x, rfl⟩

private lemma bochner_forced_zero {g : X × Bool → ℝ}
    (hg : IsCondExp (givenFirst X) (layers ν) ((lower X).indicator fun _ ↦ (1 : ℝ)) g) :
    g =ᵐ[layers ν] 0 := by
  refine ae_zero hg.aestronglyMeasurable fun x ↦ ?_
  have h : HasBochnerIntegral ((lower X).indicator fun _ ↦ (1 : ℝ)) 0
      ((layers ν).restrict (Prod.fst ⁻¹' {x})) := by
    rw [fiber]
    simpa [lower] using
      HasBochnerIntegral.dirac ((lower X).indicator fun _ ↦ (1 : ℝ)) (x, true)
  have h' := (hg.hasBochnerIntegral_iff (test_meas x) h.integrable).mpr h
  rw [fiber] at h'
  exact (HasBochnerIntegral.dirac g (x, true)).unique h'

private lemma no_density (hν : ν univ ≠ 0) :
    ¬ ∃ g, IsCondEventProb (givenFirst X) (layers ν) (lower X) g := by
  rintro ⟨g, hg⟩
  have h : g =ᵐ[layers ν] 0 := by
    refine ae_zero hg.aestronglyMeasurable fun x ↦ ?_
    have he := hg.setLIntegral_eq _ (test_meas x)
    rw [fiber, lintegral_dirac, lower_mass ν _ (measurableSet_singleton x),
      measure_singleton] at he
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp he) (on_true hg.bounds x).1
  have he := hg.setLIntegral_eq univ (givenFirst X).univ_mem
  have hz : (fun z ↦ ENNReal.ofReal (g z)) =ᵐ[layers ν] 0 := by
    filter_upwards [h] with z hz
    simp [hz]
  rw [Measure.restrict_univ, univ_inter, total_lower, lintegral_congr_ae hz] at he
  exact hν (by simpa using he.symm)

example : ¬ ∃ g, IsCondEventProb (givenFirst I) (layers volume) (lower I) g :=
  no_density (by simp)

example : ¬ ∃ g, IsCondExp (givenFirst I) (layers volume)
    ((lower I).indicator fun _ ↦ (1 : ℝ)) g := by
  rintro ⟨g, hg⟩
  have h₀ : HasBochnerIntegral g 0 (layers volume) :=
    HasBochnerIntegral.zero.congr (bochner_forced_zero hg).symm
  have h₁ : HasBochnerIntegral ((lower I).indicator fun _ ↦ (1 : ℝ))
      ((layers volume).real (lower I)) (layers volume) :=
    (hasBochnerIntegral_one_restrict (by rw [total_lower, measure_univ]; simp)).indicator lower_meas
  have he := hg.integral_eq h₁.integrable
  rw [h₀.integral_eq, h₁.integral_eq, measureReal_def, total_lower, measure_univ] at he
  simp at he

open Counterexample.CondCDF

private instance : NullSingletonClass (diffuseTop X) where
  measure_singleton x := by simp [diffuseTop_apply X (measurableSet_singleton x)]

omit [MeasurableSingletonClass X] in
private lemma zero_on_integrable_tests {t : Set (X × Bool)} (ht : t ∈ givenFirst X)
    (hf : IntegrableOn ((lower X).indicator fun _ ↦ (1 : ℝ)) t (layers (diffuseTop X))) :
    layers (diffuseTop X) (lower X ∩ t) = 0 := by
  have hfin : layers (diffuseTop X) (lower X ∩ t) < ∞ := by
    rw [integrableOn_indicator_iff lower_meas, integrableOn_const_iff] at hf
    exact hf.resolve_left (by simp)
  obtain ⟨s, hs, rfl⟩ := ht
  rw [inter_comm, lower_mass _ _ hs, diffuseTop_apply X hs] at hfin ⊢
  split_ifs <;> simp_all

omit [MeasurableSingletonClass X] in
private lemma bochner_zero :
    IsCondExp (givenFirst X) (layers (diffuseTop X)) ((lower X).indicator fun _ ↦ (1 : ℝ)) 0 := by
  refine ⟨aestronglyMeasurable_zero, fun _ _ _ ↦ integrable_zero _ _ _, fun t ht hf ↦ ?_⟩
  have h : (layers (diffuseTop X)).restrict t (lower X) = 0 := by
    rw [Measure.restrict_apply lower_meas, zero_on_integrable_tests ht hf]
  exact congrArg L1.completedIntegral ((Integrable.toL1_eq_toL1_iff _ _ _ _).mpr (by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with z hz
    rw [indicator_of_notMem hz]; rfl))

example [Uncountable X] :
    HasUniqueCondExp (givenFirst X) (layers (diffuseTop X))
      ((lower X).indicator fun _ ↦ (1 : ℝ)) ∧
    ¬ ∃ g, IsCondEventProb (givenFirst X) (layers (diffuseTop X)) (lower X) g := by
  refine ⟨⟨measurable_fst.comap_le.trans le_eventuallySigmaAlgebra, ⟨0, bochner_zero⟩,
    fun _ _ hg hg' ↦ (bochner_forced_zero hg).trans (bochner_forced_zero hg').symm⟩,
    no_density ?_⟩
  rw [diffuseTop_apply X .univ, ite_eq_right not_countable_univ]
  exact ENNReal.top_ne_zero

omit [MeasurableSingletonClass X] in
private lemma invisible [Uncountable X] :
    layers (diffuseTop X) (lower X) = ∞ ∧
    ∀ t ∈ givenFirst X, layers (diffuseTop X) t < ∞ →
      layers (diffuseTop X) (t ∩ lower X) = 0 := by
  refine ⟨by rw [total_lower, diffuseTop_apply X .univ, ite_eq_right not_countable_univ],
    fun t ht hfin ↦ ?_⟩
  rw [inter_comm]
  exact zero_on_integrable_tests ht ((integrableOn_indicator_iff lower_meas).mpr
    (integrableOn_const ((measure_mono inter_subset_right).trans_lt hfin).ne))

private abbrev subFirst (X : Type*) [SigmaAlgebra X] :
    givenFirst X ≤ (inferInstance : SigmaAlgebra (X × Bool)) :=
  measurable_fst.comap_le

private lemma fiber_mass (x : X) :
    (layers ν).trim (subFirst X) (Prod.fst ⁻¹' {x}) = 1 := by
  rw [trim_measurableSet_eq _ (test_meas x), ← Measure.restrict_apply_univ, fiber, measure_univ]

private lemma localizable_trim [DiscreteSigmaAlgebra X] :
    @Localizable _ (givenFirst X) ((layers ν).trim (subFirst X)) := by
  refine @Localizable.mk _ (givenFirst X) _ (@Semifinite.mk _ (givenFirst X) _ ?_) ?_
  · intro s hs h
    rw [trim_measurableSet_eq _ hs] at h
    obtain ⟨t, _, rfl⟩ := hs
    obtain ⟨z, hz⟩ := nonempty_of_measure_ne_zero h.ne'
    refine ⟨Prod.fst ⁻¹' {z.1}, preimage_mono (singleton_subset_iff.mpr hz), test_meas z.1,
      ?_, ?_⟩ <;> rw [fiber_mass] <;> simp
  · intro S hm
    refine ⟨⋃₀ S, ?_, fun s hs ↦ ae_of_all _ fun _ h ↦ mem_sUnion.mpr ⟨s, hs, h⟩, ?_⟩
    · refine ⟨Prod.fst '' ⋃₀ S, MeasurableSet.of_discrete, ?_⟩
      ext z
      constructor
      · rintro ⟨y, hy, he⟩
        obtain ⟨s, hs, hys⟩ := mem_sUnion.mp hy
        obtain ⟨t, _, rfl⟩ := hm s hs
        exact mem_sUnion.mpr ⟨_, hs, show z.1 ∈ t by rw [← he]; exact hys⟩
      · exact fun hz ↦ mem_image_of_mem _ hz
    rintro v ⟨w, _, rfl⟩ hv
    refine ae_of_all _ fun z hz ↦ ?_
    obtain ⟨s, hs, hzs⟩ := mem_sUnion.mp hz
    obtain ⟨t, _, rfl⟩ := hm s hs
    exact on_true (ae_of_ae_trim (subFirst X) (hv _ hs)) z.1 hzs

private lemma no_recovery [Uncountable X] [DiscreteSigmaAlgebra X] :
    @Localizable _ (givenFirst X) ((layers (diffuseTop X)).trim (subFirst X)) ∧
    ¬ @Measure.RecoveredByFiniteCuts _ (givenFirst X)
      (((layers (diffuseTop X)).restrict (lower X)).trim (subFirst X))
      ((layers (diffuseTop X)).trim (subFirst X)) := by
  refine ⟨localizable_trim, fun h ↦ ?_⟩
  have he := h univ (@MeasurableSet.univ _ (givenFirst X))
  rw [trim_measurableSet_eq _ (@MeasurableSet.univ _ (givenFirst X)), Measure.restrict_apply_univ,
    (invisible (X := X)).1] at he
  apply ENNReal.top_ne_zero
  refine he.trans (le_zero_iff.mp (iSup_le fun t ↦ iSup_le fun ht ↦ iSup_le fun hfin ↦ ?_))
  rw [univ_inter, trim_measurableSet_eq _ ht, Measure.restrict_apply (subFirst X ht)]
  rw [trim_measurableSet_eq _ ht] at hfin
  exact ((invisible (X := X)).2 t ht hfin).le

example [Uncountable X] [DiscreteSigmaAlgebra X] :
    ¬ HasCondEventProb (givenFirst X) (layers (diffuseTop X)) (lower X) := by
  rw [hasCondEventProb_iff_recoveredByFiniteCuts (subFirst X)
    (no_recovery (X := X)).1 lower_meas.nullMeasurableSet]
  exact (no_recovery (X := X)).2

end ConditionalEventVisibility
