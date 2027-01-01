/-
Copyright (c) 2027 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Counterexamples.CondCDF
import Mathlib.NumberTheory.Real.Irrational
import Counterexamples.CondExpKernelCocountable
import Mathlib.Probability.Kernel.Disintegration.CondCDF
import Mathlib.MeasureTheory.Measure.Semifinite

/-!
# Conditional cdf domain tests

Use counting measure on two copies of the reals with the countable-cocountable σ-algebra.
Place a unit atom above each point, at height zero on the first copy and one on the second.
Every ray measure is recovered by finite cuts. A density for the ray ending at zero would
make the first copy measurable.

The second example works even for counting measure on the full power set of an uncountable
space, which is strictly localizable by its partition into singletons. A diffuse measure at an
irrational height disappears on every finite cut. The uniform tail masks it on every higher
ray, so all rational rays have densities but the ray at the cut does not.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

noncomputable section

namespace Counterexample.CondCDFFiniteCuts

/-- Two copies of the real line with the countable-cocountable σ-algebra. -/
def Base := ℝ × Bool

instance : SigmaAlgebra Base := CondExpKernelCocountable.countableCocountable Base

instance : MeasurableSingletonClass Base where
  measurableSet_singleton a := measurableSet_iff_mem.2 (Or.inl (countable_singleton a))

/-- A nonmeasurable choice of height for the atoms. -/
def height (a : Base) : ℝ := if (a : ℝ × Bool).2 then 1 else 0

lemma not_measurableSet : ¬ MeasurableSet {a | height a ≤ 0} := by
  intro h
  have h' : {a | height a ≤ 0}.Countable ∨ {a | height a ≤ 0}ᶜ.Countable :=
    measurableSet_iff_mem.1 h
  apply Cardinal.not_countable_real
  rcases h' with h' | h'
  · refine (h'.preimage (f := fun x : ℝ ↦ ((x, false) : Base))
      (fun _ _ hxy ↦ congrArg Prod.fst hxy)).mono ?_
    intro x _
    change (0 : ℝ) ≤ 0
    exact le_rfl
  · refine (h'.preimage (f := fun x : ℝ ↦ ((x, true) : Base))
      (fun _ _ hxy ↦ congrArg Prod.fst hxy)).mono ?_
    intro x _
    change ¬ (1 : ℝ) ≤ 0
    exact not_le_of_gt zero_lt_one

/-- Count one atom above every point of the base. -/
def joint : Measure (Base × ℝ) := Measure.sum fun a : Base ↦ Measure.dirac (a, height a)

lemma fst_joint : joint.fst = Measure.count := by
  ext s hs
  rw [Measure.fst_apply hs, joint, Measure.sum_apply _ (measurable_fst hs),
    Measure.count, Measure.sum_apply _ hs]
  exact tsum_congr fun a ↦ by
    rw [Measure.dirac_apply' _ (measurable_fst hs), Measure.dirac_apply' _ hs]
    rfl

lemma semifinite_fst_joint : Semifinite joint.fst := by
  rw [fst_joint]
  infer_instance

lemma finite_cuts (x : ℝ) (s : Set Base) (hs : MeasurableSet s) :
    joint.IicSnd x s = ⨆ t : Set Base, ⨆ _ : MeasurableSet t, ⨆ _ : joint.fst t < ∞,
      joint.IicSnd x (s ∩ t) := by
  refine le_antisymm ?_ (iSup_le fun t ↦ iSup_le fun _ ↦ iSup_le fun _ ↦
    measure_mono inter_subset_left)
  rw [Measure.IicSnd_apply joint x hs, joint, Measure.sum_apply _ (hs.prod measurableSet_Iic),
    ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun u ↦ le_iSup_of_le (u : Set Base) (le_iSup_of_le u.measurableSet
    (le_iSup_of_le (show joint.fst (u : Set Base) < ∞ by rw [fst_joint]; simp) ?_))
  rw [Measure.IicSnd_apply _ _ (hs.inter u.measurableSet),
    Measure.sum_apply _ ((hs.inter u.measurableSet).prod measurableSet_Iic)]
  refine (Finset.sum_le_sum ?_).trans (ENNReal.sum_le_tsum u)
  intro a ha
  rw [Measure.dirac_apply' _ (hs.prod measurableSet_Iic),
    Measure.dirac_apply' _ ((hs.inter u.measurableSet).prod measurableSet_Iic)]
  have he : (a, height a) ∈ s ×ˢ Iic x ↔ (a, height a) ∈ (s ∩ ↑u) ×ˢ Iic x :=
    ⟨fun h ↦ ⟨⟨h.1, ha⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
  by_cases h : (a, height a) ∈ s ×ˢ Iic x
  · rw [indicator_of_mem h, indicator_of_mem (he.mp h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt he.mpr h)]

lemma not_isCondCDF (F : Base → StieltjesFunction ℝ) : ¬ IsCondCDF joint F := by
  intro h
  apply not_measurableSet
  have he : {a | height a ≤ 0} = (fun a ↦ ENNReal.ofReal (F a 0)) ⁻¹' {1} := by
    ext a
    have hx := h.setLIntegral 0 (measurableSet_singleton a)
    have hm := (measurableSet_singleton a).prod (measurableSet_Iic (a := (0 : ℝ)))
    rw [fst_joint, lintegral_singleton, Measure.count_singleton, mul_one, joint,
      Measure.sum_apply _ hm, tsum_eq_single a] at hx
    · rw [Measure.dirac_apply' _ hm] at hx
      simp [hx, Set.indicator]
    · intro b hb
      rw [Measure.dirac_apply' _ hm]
      simp [hb]
  rw [he]
  exact (h.measurable 0).ennreal_ofReal (measurableSet_singleton 1)

end Counterexample.CondCDFFiniteCuts

namespace Counterexample.CondCDF

/-- The uniform law on the unit interval immediately to the right of the cut. -/
def tail (t : ℝ) : Measure ℝ := volume.restrict (Ioc t (t + 1))

variable (α : Type*) [SigmaAlgebra α]

open scoped Classical in
/-- This measure vanishes on every countable set and is infinite on each uncountable event. -/
def diffuseTop : Measure α :=
  Measure.ofMeasurable (fun s _ ↦ if s.Countable then 0 else ∞) (by simp) (by
    intro f _ _
    by_cases h : ∀ i, (f i).Countable
    · simp [countable_iUnion h, h]
    · rw [ite_eq_right (mt countable_iUnion_iff.1 h)]
      obtain ⟨i, hi⟩ := not_forall.1 h
      exact (ENNReal.tsum_eq_top_of_eq_top ⟨i, ite_eq_right hi⟩).symm)

open scoped Classical in
lemma diffuseTop_apply {s : Set α} (hs : MeasurableSet s) :
    diffuseTop α s = if s.Countable then 0 else ∞ :=
  Measure.ofMeasurable_apply s hs

/-- The first term is invisible to singleton tests. Every positive tail mass
absorbs it on infinite base sets. -/
def cutJoint (t : ℝ) : Measure (α × ℝ) :=
  (diffuseTop α).primitiveProd (Measure.dirac t) +
    (Measure.count : Measure α).primitiveProd (tail t)

private lemma absorb {s : Set α} (hm : MeasurableSet s) {c : ℝ≥0∞} (hc : c ≠ 0) :
    diffuseTop α s + Measure.count s * c = c * Measure.count s := by
  rw [mul_comm c]
  rcases s.finite_or_infinite with hs | hs
  · rw [diffuseTop_apply α hm, ite_eq_left hs.countable, zero_add]
  · rw [Measure.count_apply_infinite hs, ENNReal.top_mul hc, add_top]

lemma fst_cutJoint (t : ℝ) : (cutJoint α t).fst = Measure.count := by
  ext s hs
  rw [Measure.fst_apply hs, ← prod_univ, cutJoint, Measure.add_apply,
    Measure.primitiveProd_prod _ _ hs .univ, Measure.primitiveProd_prod _ _ hs .univ,
    measure_univ, mul_one, tail, Measure.restrict_apply_univ, Real.volume_Ioc,
    add_sub_cancel_left, ENNReal.ofReal_one, absorb α hs one_ne_zero, one_mul]

lemma cutJoint_ray (t x : ℝ) {s : Set α} (hs : MeasurableSet s) :
    (cutJoint α t).IicSnd x s = diffuseTop α s * (if t ≤ x then 1 else 0) +
      Measure.count s * ENNReal.ofReal (min (t + 1) x - t) := by
  rw [Measure.IicSnd_apply _ _ hs, cutJoint, Measure.add_apply,
    Measure.primitiveProd_prod _ _ hs measurableSet_Iic,
    Measure.primitiveProd_prod _ _ hs measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Iic,
    tail, Measure.restrict_apply measurableSet_Iic, inter_comm, Ioc_inter_Iic, Real.volume_Ioc]
  simp [Set.indicator]

lemma cutJoint_at_cut (t : ℝ) : (cutJoint α t).IicSnd t = diffuseTop α := by
  ext s hs
  rw [cutJoint_ray α t t hs, min_eq_right (by simp : t ≤ t + 1)]
  simp

/-- The ray at the cut has infinite mass but vanishes on all finite marginal cuts. -/
theorem cutJoint_no_finite_recovery [Uncountable α] (t : ℝ) :
    (cutJoint α t).IicSnd t univ = ∞ ∧
      ∀ s, MeasurableSet s → (cutJoint α t).fst s < ∞ → (cutJoint α t).IicSnd t s = 0 := by
  rw [cutJoint_at_cut, fst_cutJoint, diffuseTop_apply α MeasurableSet.univ,
    ite_eq_right not_countable_univ]
  refine ⟨rfl, fun s hs hf ↦ ?_⟩
  rw [diffuseTop_apply α hs, ite_eq_left ((Measure.count_apply_lt_top' hs).1 hf).countable]

theorem rational_density_cutJoint {t : ℝ} (ht : Irrational t) (q : ℚ) :
    ∃ f : α → ℝ≥0∞, Measurable f ∧ (cutJoint α t).fst.withDensity f = (cutJoint α t).IicSnd q := by
  refine ⟨fun _ ↦ ENNReal.ofReal (min (t + 1) q - t), measurable_const, ?_⟩
  ext s hs
  rw [withDensity_apply _ hs, setLIntegral_const, fst_cutJoint, cutJoint_ray α t q hs]
  rcases (ht.ne_rat q).lt_or_gt with h | h
  · rw [ite_eq_left h.le, mul_one, absorb α hs]
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 (lt_min (by simp) h))).ne'
  · rw [ite_eq_right h.not_ge, mul_zero, zero_add, mul_comm]

theorem no_density_cutJoint [MeasurableSingletonClass α] [Uncountable α] (t : ℝ) :
    ¬ ∃ f : α → ℝ≥0∞, Measurable f ∧
      (cutJoint α t).fst.withDensity f = (cutJoint α t).IicSnd t := by
  rintro ⟨f, _, h⟩
  rw [fst_cutJoint, cutJoint_at_cut] at h
  have hval (s : Set α) (hs : MeasurableSet s) :
      ∫⁻ a in s, f a ∂Measure.count = diffuseTop α s := by
    rw [← withDensity_apply _ hs, h]
  have hf : f = 0 := by
    funext a
    simpa [lintegral_singleton, diffuseTop_apply α (measurableSet_singleton a)]
      using hval {a} (measurableSet_singleton a)
  simpa [hf, diffuseTop_apply α MeasurableSet.univ, not_countable_univ] using hval univ .univ

example [Uncountable α] [MeasurableSingletonClass α] {t : ℝ} (ht : Irrational t) :
    Semifinite (cutJoint α t).fst ∧
    (∀ q : ℚ, ∃ d : α → ℝ≥0∞, Measurable d ∧
      (cutJoint α t).fst.withDensity d = (cutJoint α t).IicSnd q) ∧
    ¬ HasUniqueCondCDF (cutJoint α t) := by
  refine ⟨by rw [fst_cutJoint]; infer_instance, rational_density_cutJoint α ht, fun h ↦ ?_⟩
  exact no_density_cutJoint α t (((hasUniqueCondCDF_iff _).1 h).2 t)

example : ¬ SigmaFinite countOnAxis.fst ∧ HasUniqueCondCDF countOnAxis := by
  rw [fst_countOnAxis]
  exact ⟨not_sigmaFinite_count, hasUniqueCondCDF_countOnAxis⟩

example : ¬ Semifinite (volume : Measure (ℝ × ℝ)).fst := by
  intro h
  exact not_sigmaFinite_fst_volume (Semifinite.sigmaFinite_of_sFinite _)

end Counterexample.CondCDF
