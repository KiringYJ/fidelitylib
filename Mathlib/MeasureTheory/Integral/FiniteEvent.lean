/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
module

public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.MeasureTheory.Measure.FiniteEvent
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Additive functions on events of finite measure

An additive function on `μ.FiniteEvent` assigns a value to each measurable set of finite mass.
The estimate in `MeasureTheory.Measure.FiniteEvent.Dominated` controls the extension from
indicators to integrable functions. A change of measure restricts the domain by transporting
the event together with its proof of finiteness.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory.Measure.FiniteEvent

variable {α β ι 𝕜 : Type*} {m : SigmaAlgebra α} {μ ν : Measure α}

/-- Additivity on disjoint events of finite measure. -/
def Additive [AddMonoid β] (T : μ.FiniteEvent → β) : Prop :=
  ∀ s t : μ.FiniteEvent, Disjoint (s : Set α) (t : Set α) → T (s ∪ t) = T s + T t

namespace Additive

section AddMonoid

variable [AddMonoid β] {T : μ.FiniteEvent → β}

theorem zero : Additive (0 : μ.FiniteEvent → β) :=
  fun _ _ _ ↦ (zero_add _).symm

theorem smul [DistribSMul 𝕜 β] (hT : Additive T) (c : 𝕜) :
    Additive (fun s ↦ c • T s) := by
  intro s t h
  simp only [hT s t h, smul_add]

theorem transport (hT : Additive T)
    (h : ∀ s : Set α, MeasurableSet s → ν s ≠ ∞ → μ s ≠ ∞) :
    Additive (fun s : ν.FiniteEvent ↦ T (s.transport h)) :=
  fun s t hd ↦ hT (s.transport h) (t.transport h) hd

theorem of_measure_le (hT : Additive T) (h : μ ≤ ν) :
    Additive (fun s : ν.FiniteEvent ↦ T (s.ofLE h)) :=
  fun s t hd ↦ hT (s.ofLE h) (t.ofLE h) hd

end AddMonoid

theorem map_empty_eq_zero [AddCancelMonoid β] {T : μ.FiniteEvent → β} (hT : Additive T) :
    T ∅ = 0 := by
  have he : (∅ ∪ ∅ : μ.FiniteEvent) = ∅ := FiniteEvent.ext (Set.union_empty _)
  have h := hT ∅ ∅ (by simp)
  rw [he] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem add [AddCommMonoid β] {T T' : μ.FiniteEvent → β} (hT : Additive T)
    (hT' : Additive T') : Additive (T + T') := by
  intro s t h
  simp only [Pi.add_apply, hT s t h, hT' s t h]
  exact add_add_add_comm ..

theorem neg [AddGroup β] {T : μ.FiniteEvent → β} (hT : Additive T) : Additive (-T) := by
  intro s t h
  have he : s ∪ t = t ∪ s := FiniteEvent.ext (Set.union_comm _ _)
  simp only [Pi.neg_apply, he, hT t s h.symm, neg_add_rev]

theorem sub [AddCommGroup β] {T T' : μ.FiniteEvent → β} (hT : Additive T)
    (hT' : Additive T') : Additive (T - T') := by
  rw [sub_eq_add_neg]
  exact hT.add hT'.neg

/-- An additive function takes a finite disjoint union to the sum of the values. -/
theorem map_biUnion [AddCancelCommMonoid β] {T : μ.FiniteEvent → β} (hT : Additive T)
    (s : Finset ι) (S : ι → μ.FiniteEvent)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (S i : Set α) (S j : Set α)) :
    T (biUnion s S) = ∑ i ∈ s, T (S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hT.map_empty_eq_zero]
  | @insert i s hi ih =>
    have hd : Disjoint (S i : Set α) (biUnion s S : Set α) := by
      simp only [coe_biUnion, Set.disjoint_iUnion_right]
      intro j hj
      exact hdisj i (Finset.mem_insert_self ..) j (Finset.mem_insert_of_mem hj)
        (fun hij ↦ hi (hij.symm ▸ hj))
    rw [biUnion_insert, hT _ _ hd, Finset.sum_insert hi, ih]
    exact fun j hj k hk ↦ hdisj j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)

end Additive

/-- A finite scalar multiple of a measure is finite on each of its finite events. -/
noncomputable def smulMeasure (s : μ.FiniteEvent) {c : ℝ≥0∞} (hc : c ≠ ∞) : (c • μ).FiniteEvent :=
  s.transport fun _ _ h ↦ by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top hc h

@[simp]
theorem coe_smulMeasure (s : μ.FiniteEvent) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    (s.smulMeasure hc : Set α) = (s : Set α) :=
  rfl

/-- An event of finite mass for a sum has finite mass for every summand. -/
def ofFinsetSum {s : Finset ι} {M : ι → Measure α} (A : (∑ i ∈ s, M i).FiniteEvent)
    {i : ι} (hi : i ∈ s) : (M i).FiniteEvent :=
  A.ofLE (Finset.single_le_sum (fun _ _ ↦ bot_le) hi)

@[simp]
theorem coe_ofFinsetSum {s : Finset ι} {M : ι → Measure α} (A : (∑ i ∈ s, M i).FiniteEvent)
    {i : ι} (hi : i ∈ s) : (A.ofFinsetSum hi : Set α) = (A : Set α) :=
  rfl

/-- A finitely additive function on events bounded in norm by a multiple of the mass. -/
structure Dominated [SeminormedAddCommGroup β] (T : μ.FiniteEvent → β) (C : ℝ) : Prop where
  /-- The values add over disjoint unions. -/
  additive : Additive T
  /-- The bound is required on each event in the domain. -/
  norm_le : ∀ s, ‖T s‖ ≤ C * μ.real s

namespace Dominated

variable [SeminormedAddCommGroup β] {T T' : μ.FiniteEvent → β} {C C' : ℝ}

theorem zero (hC : 0 ≤ C) : Dominated (0 : μ.FiniteEvent → β) C := by
  refine ⟨Additive.zero, fun s ↦ ?_⟩
  rw [Pi.zero_apply, norm_zero]
  exact mul_nonneg hC measureReal_nonneg

/-- Taking the real mass of each finite event gives an additive function with bound one. -/
theorem measureReal (μ : Measure α) : Dominated (fun s : μ.FiniteEvent ↦ μ.real s) 1 := by
  refine ⟨fun s t h ↦ measureReal_union h t.measurableSet s.measure_ne_top t.measure_ne_top,
    fun s ↦ ?_⟩
  rw [one_mul, Real.norm_of_nonneg measureReal_nonneg]

theorem eq_zero_of_measure_zero {F : Type*} [NormedAddCommGroup F] {U : μ.FiniteEvent → F}
    (hU : Dominated U C) {s : μ.FiniteEvent} (hs : μ s = 0) : U s = 0 := by
  have h := hU.norm_le s
  rw [measureReal_def, hs, ENNReal.toReal_zero, mul_zero] at h
  exact norm_eq_zero.mp (h.antisymm (norm_nonneg _))

theorem of_le (hT : Dominated T C) (h : C ≤ C') : Dominated T C' :=
  ⟨hT.additive, fun s ↦ (hT.norm_le s).trans (mul_le_mul_of_nonneg_right h measureReal_nonneg)⟩

theorem add (hT : Dominated T C) (hT' : Dominated T' C') : Dominated (T + T') (C + C') := by
  refine ⟨hT.additive.add hT'.additive, fun s ↦ ?_⟩
  rw [Pi.add_apply, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hT.norm_le s) (hT'.norm_le s))

theorem neg (hT : Dominated T C) : Dominated (-T) C :=
  ⟨hT.additive.neg, fun s ↦ by simpa using hT.norm_le s⟩

theorem sub (hT : Dominated T C) (hT' : Dominated T' C') : Dominated (T - T') (C + C') := by
  rw [sub_eq_add_neg]
  exact hT.add hT'.neg

theorem smul [SeminormedAddGroup 𝕜] [DistribSMul 𝕜 β] [IsBoundedSMul 𝕜 β]
    (hT : Dominated T C) (c : 𝕜) : Dominated (fun s ↦ c • T s) (‖c‖ * C) := by
  refine ⟨hT.additive.smul c, fun s ↦ (norm_smul_le _ _).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hT.norm_le s) (norm_nonneg _)

theorem of_measure_le (hT : Dominated T C) (h : μ ≤ ν) (hC : 0 ≤ C) :
    Dominated (fun s : ν.FiniteEvent ↦ T (s.ofLE h)) C :=
  ⟨hT.additive.of_measure_le h, fun s ↦ (hT.norm_le (s.ofLE h)).trans
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono s.measure_ne_top (h s)) hC)⟩

theorem add_measure {U : ν.FiniteEvent → β} (hT : Dominated T C) (hU : Dominated U C') :
    Dominated (fun s : (μ + ν).FiniteEvent ↦
      T (s.ofLE (Measure.le_add_right le_rfl)) + U (s.ofLE (Measure.le_add_left le_rfl)))
      (max C C') := by
  refine ⟨(hT.additive.of_measure_le (ν := μ + ν) (Measure.le_add_right le_rfl)).add
    (hU.additive.of_measure_le (Measure.le_add_left le_rfl)), fun s ↦ ?_⟩
  let sμ := s.ofLE (show μ ≤ μ + ν from Measure.le_add_right le_rfl)
  let sν := s.ofLE (show ν ≤ μ + ν from Measure.le_add_left le_rfl)
  have hμ : μ s ≠ ∞ := sμ.measure_ne_top
  have hν : ν s ≠ ∞ := sν.measure_ne_top
  rw [measureReal_add_apply hμ hν, mul_add]
  exact (norm_add_le _ _).trans (add_le_add
    ((hT.of_le (le_max_left C C')).norm_le sμ) ((hU.of_le (le_max_right C C')).norm_le sν))

theorem sub_measure {U : ν.FiniteEvent → β} (hT : Dominated T C) (hU : Dominated U C') :
    Dominated (fun s : (μ + ν).FiniteEvent ↦
      T (s.ofLE (Measure.le_add_right le_rfl)) - U (s.ofLE (Measure.le_add_left le_rfl)))
      (max C C') := by
  simpa only [Pi.neg_apply, sub_eq_add_neg] using hT.add_measure hU.neg

/-- The maximum of the individual bounds controls a sum over different measures. -/
theorem finsetSum_measure {s : Finset ι} (hs : s.Nonempty) {M : ι → Measure α}
    {U : ∀ i, (M i).FiniteEvent → β} {c : ι → ℝ} (hU : ∀ i, Dominated (U i) (c i)) :
    Dominated (fun A : (∑ i ∈ s, M i).FiniteEvent ↦
      ∑ i ∈ s.attach, U i.1 (A.ofFinsetSum i.2)) (s.sup' hs c) := by
  constructor
  · intro A B hd
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦
      (hU i.1).additive (A.ofFinsetSum i.2) (B.ofFinsetSum i.2) hd
  · intro A
    have hfin : ∀ i ∈ s, M i A ≠ ∞ := fun i hi ↦ (A.ofFinsetSum hi).measure_ne_top
    rw [measureReal_def, Measure.finsetSum_apply, ENNReal.toReal_sum hfin, Finset.mul_sum]
    conv_rhs => rw [← Finset.sum_attach]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    exact ((hU i.1).of_le (Finset.le_sup' c i.2)).norm_le (A.ofFinsetSum i.2)

theorem of_smul_measure {c : ℝ≥0∞} {U : (c • μ).FiniteEvent → β} (hU : Dominated U C)
    (hc : c ≠ ∞) :
    Dominated (fun s : μ.FiniteEvent ↦ U (s.smulMeasure hc)) (c.toReal * C) := by
  refine ⟨fun s t hd ↦ hU.additive (s.smulMeasure hc) (t.smulMeasure hc) hd,
    fun s ↦ (hU.norm_le (s.smulMeasure hc)).trans_eq ?_⟩
  rw [coe_smulMeasure, measureReal_ennreal_smul_apply, mul_comm c.toReal C, mul_assoc]

theorem of_measure_le_smul {c : ℝ≥0∞} (hT : Dominated T C) (hc : c ≠ ∞) (h : μ ≤ c • ν)
    (hC : 0 ≤ C) :
    Dominated (fun s : ν.FiniteEvent ↦ T ((s.smulMeasure hc).ofLE h)) (c.toReal * C) :=
  (hT.of_measure_le h hC).of_smul_measure hc

end Dominated

end MeasureTheory.Measure.FiniteEvent
