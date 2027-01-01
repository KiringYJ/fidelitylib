/-
Copyright (c) 2027 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Measure.Count

/-!
# Semifinite measures

Finite-measure tests detect equality almost everywhere of measurable densities exactly when
every measurable discrepancy of positive measure contains a finite positive part. Unlike
σ-finiteness, this condition needs no countable cover. Counting measure on an uncountable
space with measurable singletons is an example.
-/

public section

open Filter Set
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} {m : SigmaAlgebra α} {μ : Measure α}

/-- Every positive measurable set contains a measurable set of finite positive measure. -/
class Semifinite (μ : Measure α) : Prop where
  exists_subset_measure_lt_top : ∀ s, MeasurableSet s → 0 < μ s →
    ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t < ∞

-- See note [lower instance priority].
instance (priority := 100) SigmaFinite.semifinite [SigmaFinite μ] : Semifinite μ where
  exists_subset_measure_lt_top s hs h := by
    obtain ⟨n, hn⟩ := (Measure.exists_measure_inter_spanningSets_pos s).2 h
    exact ⟨_, inter_subset_left, hs.inter (measurableSet_spanningSets μ n), hn,
      (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ n)⟩

instance Measure.semifinite_count [MeasurableSingletonClass α] :
    Semifinite (Measure.count : Measure α) where
  exists_subset_measure_lt_top s _ h := by
    obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero h.ne'
    exact ⟨{x}, singleton_subset_iff.2 hx, measurableSet_singleton x, by simp, by simp⟩

/-- On a semifinite measure space, finite-measure tests determine a measurable density.
Restricting to a finite positive part of the discrepancy reduces to the finite case. -/
theorem ae_eq_of_forall_setLIntegral_eq_of_semifinite [Semifinite μ] {f g : α → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g)
    (h : ∀ s, MeasurableSet s → μ s < ∞ → ∫⁻ x in s, f x ∂μ = ∫⁻ x in s, g x ∂μ) :
    f =ᵐ[μ] g := by
  rw [EventuallyEq, ae_iff]
  by_contra hne
  obtain ⟨t, ht, htm, hpos, hfin⟩ := Semifinite.exists_subset_measure_lt_top
    _ (measurableSet_eq_fun hf hg).compl (pos_of_ne_zero hne)
  let : IsFiniteMeasure (μ.restrict t) := isFiniteMeasure_restrict.2 hfin.ne
  have he : f =ᵐ[μ.restrict t] g := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hf hg fun s hs _ ↦ ?_
    rw [Measure.restrict_restrict hs]
    exact h _ (hs.inter htm) ((measure_mono inter_subset_right).trans_lt hfin)
  change (μ.restrict t) {x | f x = g x}ᶜ = 0 at he
  rw [Measure.restrict_apply (measurableSet_eq_fun hf hg).compl,
    inter_eq_self_of_subset_right ht] at he
  exact hpos.ne' he

/-- A semifinite s-finite measure is σ-finite. A countable family of finite-measure sets
covers every finite-measure set up to a null set, so its complement is null by semifiniteness. -/
theorem Semifinite.sigmaFinite_of_sFinite (μ : Measure α) [Semifinite μ] [SFinite μ] :
    SigmaFinite μ := by
  let C := {s : Set α | MeasurableSet s ∧ μ s < ∞}
  obtain ⟨D, hD, hc, hcover⟩ :=
    Measure.exists_ae_subset_biUnion_countable μ (C := C) fun _ hs ↦ hs.1
  have hnull : μ (⋃₀ D)ᶜ = 0 := by
    by_contra h
    obtain ⟨t, ht, htm, hp, hf⟩ := Semifinite.exists_subset_measure_lt_top _
      (MeasurableSet.sUnion hc fun _ hs ↦ (hD hs).1).compl (pos_of_ne_zero h)
    exact hp.ne' (measure_mono_null (show t ⊆ t \ ⋃₀ D from fun _ hx ↦ ⟨hx, ht hx⟩)
      (ae_le_set.1 (hcover t ⟨htm, hf⟩)))
  refine Measure.sigmaFinite_of_countable (hc.insert (⋃₀ D)ᶜ) ?_ (by simp)
  rintro s (rfl | hs)
  · simp [hnull]
  · exact (hD hs).2

end MeasureTheory
