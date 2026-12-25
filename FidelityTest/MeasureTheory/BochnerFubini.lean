/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.MeasureTheory.Integral.Bochner.Dyadic
import Mathlib.MeasureTheory.Integral.Bochner.Fubini
import Mathlib.MeasureTheory.Integral.Bochner.Measure
import Mathlib.MeasureTheory.Measure.Count

/-! Fubini distinguishes exceptional sections from sections with no target value on a
positive-measure set. -/

open MeasureTheory Set

noncomputable section

private def exceptional (p : ℕ × ℕ) : ℝ := if p.1 = 0 then 0 else 1

-- All but the first section fail to be integrable. They are null for the outer measure.
example :
    ¬BochnerIntegralExists (fun y ↦ exceptional (1, y)) Measure.count ∧
    HasBochnerIntegral exceptional 0 ((Measure.dirac 0).productBySections Measure.count) := by
  constructor
  · intro h
    have := (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp
      (show Integrable (fun _ : ℕ ↦ (1 : ℝ)) Measure.count from h.integrable)
    exact measure_ne_top (Measure.count : Measure ℕ) univ
      (Measure.count_apply_infinite infinite_univ)
  · have h : HasBochnerSectionIntegrals exceptional 0 (Measure.dirac 0) Measure.count := by
      rw [HasBochnerSectionIntegrals, ae_dirac_eq, Filter.eventually_pure]
      exact HasBochnerIntegral.zero
    have hf : Integrable exceptional ((Measure.dirac 0).productBySections Measure.count) := by
      refine (integrable_zero _ ℝ _).congr ?_
      have h0 : ∀ᵐ x ∂Measure.dirac (0 : ℕ), x = 0 := by simp
      filter_upwards [(Measure.quasiMeasurePreserving_fst
        (ν := (Measure.count : Measure ℕ))).ae h0] with z hz
      simp [exceptional, hz]
    exact (h.hasBochnerIntegral_iff hf).mpr HasBochnerIntegral.zero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- The complete-target construction lives in L¹, with a.e. equality of representatives.
example {α β : Type*} [SigmaAlgebra α] [SigmaAlgebra β] {μ : Measure α} {ν : Measure β}
    [SFinite ν] [CompleteSpace E] {f : α × β → E} (hf : Integrable f (μ.productBySections ν))
    {g : α → E} (hg : HasBochnerSectionIntegrals f g μ ν) :
    hf.bochnerSectionIntegrals hf.ae_bochnerIntegralExists = (hg.integrable hf).toL1 g := by
  apply Lp.ext
  exact ((hf.hasBochnerSectionIntegrals hf.ae_bochnerIntegralExists).ae_eq hg).trans
    (hg.integrable hf).coeFn_toL1.symm

private theorem integral_at_point (u : ℕ → E) (n : ℕ) :
    HasBochnerIntegral u (u n) (Measure.dirac n) := by
  have hc := (SimpleFunc.const ℕ (u n)).hasBochnerIntegral (μ := Measure.dirac n)
    (integrable_const (u n))
  rw [SimpleFunc.integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hc
  exact hc.congr (ae_eq_dirac u).symm

-- For every incomplete target, the two opposite sections cancel in one order of
-- integration. Neither section has a target integral when integrated in the other order.
example (hE : ¬CompleteSpace E) {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hν : ∀ n : ℕ, ν.real {n} = (1 / 2 : ℝ) ^ (n + 1)) :
    let μ := Measure.dirac (0 : ℕ) + Measure.dirac 1
    ∃ f : ℕ × ℕ → E, HasBochnerIntegral f 0 (μ.productBySections ν) ∧
      ¬∃ g, HasBochnerSectionIntegrals f g μ ν := by
  intro μ
  obtain ⟨u, hu⟩ := not_forall.mp (mt (completeSpace_iff_bochnerIntegralExists_dyadic E hν).mpr hE)
  obtain ⟨hb, hn⟩ := not_imp.mp hu
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  let f : ℕ × ℕ → E := fun p ↦ if p.1 = 0 then u p.2 else -u p.2
  have hf : Integrable f (μ.productBySections ν) := by
    refine Integrable.of_bound .of_discrete C (ae_of_all _ fun p ↦ ?_)
    have := hC _ (mem_range_self p.2)
    by_cases hp : p.1 = 0 <;> simpa [f, hp] using this
  refine ⟨f, ?_, ?_⟩
  · have h : HasBochnerSectionIntegrals (f ∘ Prod.swap) 0 ν μ := by
      refine ae_of_all _ fun n ↦ ?_
      have hi := (integral_at_point (fun i ↦ f (i, n)) 0).add_measure
        (integral_at_point (fun i ↦ f (i, n)) 1)
      change HasBochnerIntegral (fun i ↦ f (i, n)) 0 μ
      simpa [μ, f] using hi
    exact (hasBochnerIntegral_prod_swap_iff hf).mp
      ((h.hasBochnerIntegral_iff hf.swap).mpr HasBochnerIntegral.zero)
  · rintro ⟨g, hg⟩
    rw [HasBochnerSectionIntegrals, ae_add_measure_iff, ae_dirac_eq, Filter.eventually_pure] at hg
    exact hn hg.1.bochnerIntegralExists

end
