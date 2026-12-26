/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import FidelityTest.MeasureTheory.DyadicBasis
import Mathlib.MeasureTheory.Integral.Bochner.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.HasIntegral

/-! Cancellation on adjacent intervals in an incomplete real normed space. -/

open MeasureTheory Set UniformSpace
open scoped Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def piece (d : ℝ) (n : ℕ) : Set ℝ :=
  Ioc (d + (1 / 2 : ℝ) ^ (n + 1)) (d + (1 / 2 : ℝ) ^ n)

private lemma disjoint_piece (d : ℝ) : Pairwise (Disjoint on piece d) := by
  have aux {i j : ℕ} (h : i < j) : Disjoint (piece d i) (piece d j) := by
    apply Disjoint.symm
    apply Ioc_disjoint_Ioc_of_le
    exact add_le_add_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) _
  intro i j hij
  exact (lt_or_gt_of_ne hij).elim aux fun h ↦ (aux h).symm

private lemma iUnion_piece (d : ℝ) : ⋃ n : ℕ, piece d n = Ioc d (d + 1) := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨n, h⟩
    exact ⟨lt_trans (lt_add_of_pos_right _ (by positivity)) h.1,
      h.2.trans (add_le_add_right (pow_le_one₀ (by norm_num) (by norm_num)) _)⟩
  · intro h
    have ht : ∃ n : ℕ, d + (1 / 2 : ℝ) ^ n < x := by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr h.1) (show (1 / 2 : ℝ) < 1 by norm_num)
      exact ⟨n, by linarith⟩
    have hmin := Nat.find_spec ht
    cases he : Nat.find ht with
    | zero =>
      rw [he, pow_zero] at hmin
      exact (not_lt_of_ge h.2 hmin).elim
    | succ n =>
      rw [he] at hmin
      exact ⟨n, hmin, le_of_not_gt (Nat.find_min ht (show n < Nat.find ht by rw [he]; omega))⟩

private lemma volume_piece (d : ℝ) (n : ℕ) :
    volume.real (piece d n) = (1 / 2 : ℝ) ^ (n + 1) := by
  unfold piece
  rw [Real.volume_real_Ioc_of_le, pow_succ]
  · ring
  · exact add_le_add_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) n.le_succ) _

private lemma dyadic_integral (d : ℝ) (f : ℝ → E) (u : ℕ → E) {C : ℝ}
    (hu : ∀ n, ‖u n‖ ≤ C) (h : ∀ n, ∀ x ∈ piece d n, f x = u n) :
    ∃ hf : Integrable f (volume.restrict (Ioc d (d + 1))),
      HasSum (fun n ↦ (1 / 2 : ℝ) ^ (n + 1) • (u n : Completion E))
        (L1.completedIntegral (hf.toL1 f)) := by
  have hμ : volume.restrict (Ioc d (d + 1)) =
      Measure.sum (fun n ↦ volume.restrict (piece d n)) := by
    rw [← iUnion_piece, Measure.restrict_iUnion (disjoint_piece d) (fun _ ↦ measurableSet_Ioc)]
  have he (n : ℕ) : f =ᵐ[volume.restrict (piece d n)] fun _ ↦ u n :=
    ae_restrict_of_forall_mem measurableSet_Ioc (h n)
  have hi : Integrable f (volume.restrict (Ioc d (d + 1))) := by
    refine Integrable.of_bound ?_ C ?_
    · rw [hμ, aestronglyMeasurable_sum_measure_iff]
      exact fun n ↦ aestronglyMeasurable_const.congr (he n).symm
    · rw [← iUnion_piece, ae_restrict_iUnion_iff]
      exact fun n ↦ (he n).mono fun x hx ↦ by rw [hx]; exact hu n
  rw [hμ] at hi ⊢
  refine ⟨hi, ?_⟩
  let T : E →L[ℝ] Completion E := Completion.toComplL
  have hT := T.integrable_comp hi
  rw [L1.completedIntegral_apply]
  refine hT.hasBochnerIntegral.hasSum_measure ?_
  intro n
  have : IsFiniteMeasure (volume.restrict (piece d n)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hc := hasBochnerIntegral_const (μ := volume.restrict (piece d n)) (T (u n))
  rw [measureReal_restrict_apply_univ, volume_piece] at hc
  exact hc.congr ((he n).symm.mono fun _ hx ↦ congrArg T hx)

private lemma exists_cancelling_function {E : Type*} [AddGroup E] (u : ℕ → E) :
    ∃ f : ℝ → E, (∀ n, ∀ x ∈ piece 0 n, f x = u n) ∧
      (∀ n, ∀ x ∈ piece 1 n, f x = -u n) ∧ (∀ x ∉ Ioc (0 : ℝ) 2, f x = 0) := by
  classical
  let g (x : ℝ) := if h : ∃ n, x ∈ piece 0 n then u h.choose else 0
  have hg (n : ℕ) (x : ℝ) (hx : x ∈ piece 0 n) : g x = u n := by
    have h : ∃ k, x ∈ piece 0 k := ⟨n, hx⟩
    have he : h.choose = n := by
      by_contra hne
      exact Set.disjoint_left.mp (disjoint_piece 0 hne) h.choose_spec hx
    simp only [g, dite_eq_left h, he]
  refine ⟨fun x ↦ if x ≤ 1 then g x else -g (x - 1), ?_, ?_, ?_⟩
  · intro n x hx
    have hx' : x ∈ Ioc (0 : ℝ) (0 + 1) := by
      rw [← iUnion_piece]
      exact mem_iUnion.mpr ⟨n, hx⟩
    dsimp only
    rw [ite_eq_left (show x ≤ 1 by simpa using hx'.2)]
    exact hg n x hx
  · intro n x hx
    have hx' : 1 < x := lt_trans (lt_add_of_pos_right _ (by positivity)) hx.1
    dsimp only
    rw [ite_eq_right hx'.not_ge]
    congr 1
    apply hg
    obtain ⟨hl, hr⟩ := hx
    constructor <;> linarith
  · have hz (y : ℝ) (hy : y ∉ Ioc (0 : ℝ) 1) : g y = 0 := by
      have hy' : ¬ ∃ n, y ∈ piece 0 n := by
        rw [← mem_iUnion, iUnion_piece, zero_add]
        exact hy
      exact dite_eq_right hy'
    intro x hx
    dsimp only
    split_ifs with h
    · exact hz _ fun hi ↦ hx ⟨hi.1, hi.2.trans one_le_two⟩
    · rw [hz, neg_zero]
      rintro ⟨_, hi⟩
      exact hx ⟨zero_lt_one.trans (not_le.mp h), by linarith⟩

-- A single bounded sequence with no target sum produces both failures of descent.
private theorem cancelling_intervals (u : ℕ → E) {C : ℝ} (hu : ∀ n, ‖u n‖ ≤ C)
    (hnot : ¬ Summable (fun n ↦ (1 / 2 : ℝ) ^ (n + 1) • u n)) :
    ∃ f : ℝ → E, (∀ n, ∀ x ∈ piece 0 n, f x = u n) ∧
      (∀ n, ∀ x ∈ piece 1 n, f x = -u n) ∧ (∀ x ∉ Ioc (0 : ℝ) 2, f x = 0) ∧
      ∃ (hi : Integrable f (volume.restrict (Ioc 0 1)))
        (hi' : Integrable f (volume.restrict (Ioc 1 2))),
        HasSum (fun n ↦ (1 / 2 : ℝ) ^ (n + 1) • (u n : Completion E))
          (L1.completedIntegral (hi.toL1 f)) ∧
        L1.completedIntegral (hi'.toL1 f) = -L1.completedIntegral (hi.toL1 f) ∧
        (∃ h : IntervalIntegralExists f volume 0 2, intervalIntegral f 0 2 volume h = 0) ∧
        ¬ IntervalIntegralExists f volume 0 1 ∧ ¬ IntervalIntegralExists f volume 1 2 := by
  obtain ⟨f, h₁, h₂, hzero⟩ := exists_cancelling_function u
  have hleft := dyadic_integral 0 f u hu h₁
  have hright := dyadic_integral 1 f (fun n ↦ -u n) (C := C)
    (fun n ↦ by rw [norm_neg]; exact hu n) h₂
  rw [zero_add] at hleft
  rw [one_add_one_eq_two] at hright
  obtain ⟨hi, hs⟩ := hleft
  obtain ⟨hi', hs'⟩ := hright
  have heq : L1.completedIntegral (hi'.toL1 f) = -L1.completedIntegral (hi.toL1 f) := by
    apply hs'.unique
    simpa only [Completion.coe_neg, smul_neg] using hs.neg
  have htotal : HasIntervalIntegral f 0 volume 0 2 := by
    rw [hasIntervalIntegral_iff_of_le (by norm_num : (0 : ℝ) ≤ 2),
      ← Ioc_union_Ioc_eq_Ioc zero_le_one one_le_two,
      Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]
    refine ⟨hi.add_measure hi', ?_⟩
    rw [Integrable.completedIntegral_add_measure, heq, add_neg_cancel, Completion.coe_zero]
  have hfail : ¬ IntervalIntegralExists f volume 0 1 := by
    rintro ⟨v, hv⟩
    rw [hasIntervalIntegral_iff_of_le zero_le_one] at hv
    apply hnot
    refine ⟨v, (hasSum_iff_hasSum_compl _ _).mp ?_⟩
    rw [← hv.completedIntegral_eq]
    exact hs.congr_fun fun n ↦ Completion.coe_smul _ _
  exact ⟨f, h₁, h₂, hzero, hi, hi', hs, heq,
    ⟨htotal.intervalIntegralExists, htotal.intervalIntegral_eq⟩, hfail,
    fun h ↦ hfail (htotal.intervalIntegralExists.left_of_trans h)⟩

example (hE : ¬ CompleteSpace E) :
    ∃ f : ℝ → E, IntervalIntegrable f volume 0 1 ∧ IntervalIntegrable f volume 1 2 ∧
      (∃ h : IntervalIntegralExists f volume 0 2, intervalIntegral f 0 2 volume h = 0) ∧
      ¬ IntervalIntegralExists f volume 0 1 ∧ ¬ IntervalIntegralExists f volume 1 2 := by
  have hn := mt (completeSpace_iff_summable_dyadic E).mpr hE
  obtain ⟨u, hu⟩ := not_forall.mp hn
  obtain ⟨hb, hnot⟩ := not_imp.mp hu
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  obtain ⟨f, _, _, _, hi, hi', _, _, h⟩ :=
    cancelling_intervals u (C := C) (fun n ↦ hC _ (mem_range_self n)) hnot
  exact ⟨f, (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hi,
    (intervalIntegrable_iff_integrableOn_Ioc_of_le one_le_two).mpr hi', h⟩

open FidelityTest.DyadicBasis

-- The first half has the infinite-support vector (1/2, 1/4, …) as its completed integral.
-- The translated, negated copy cancels it exactly.
example : ∃ f : ℝ → finiteSequences, (∀ n, ∀ x ∈ piece 0 n, f x = basisVector n) ∧
    (∀ n, ∀ x ∈ piece 1 n, f x = -basisVector n) ∧ (∀ x ∉ Ioc (0 : ℝ) 2, f x = 0) ∧
    ∃ (hi : Integrable f (volume.restrict (Ioc 0 1)))
      (hi' : Integrable f (volume.restrict (Ioc 1 2))),
      (∀ k, (coordinate k).completion (L1.completedIntegral (hi.toL1 f)) =
        ↑((1 / 2 : ℝ) ^ (k + 1))) ∧
      (∀ k, (coordinate k).completion (L1.completedIntegral (hi'.toL1 f)) =
        -↑((1 / 2 : ℝ) ^ (k + 1))) ∧
      (∃ h : IntervalIntegralExists f volume 0 2, intervalIntegral f 0 2 volume h = 0) ∧
      ¬ IntervalIntegralExists f volume 0 1 ∧ ¬ IntervalIntegralExists f volume 1 2 := by
  obtain ⟨f, hl, hr, hz, hi, hi', hs, heq, h⟩ :=
    cancelling_intervals basisVector (fun n ↦ (norm_basisVector n).le) not_summable_basisVector
  refine ⟨f, hl, hr, hz, hi, hi', coordinate_completed_sum hs, fun k ↦ ?_, h⟩
  rw [heq]
  exact (map_neg (coordinate k).completion _).trans
    (congrArg Neg.neg (coordinate_completed_sum hs k))
