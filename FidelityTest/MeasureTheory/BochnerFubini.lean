/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.MeasureTheory.Integral.Bochner.Dyadic
import Mathlib.MeasureTheory.Integral.Prod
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

-- One product witness and the a.e. section graph suffice for the checked equality.
example {α β : Type*} [SigmaAlgebra α] [SigmaAlgebra β] {μ : Measure α} {ν : Measure β}
    [SFinite ν] {f : α × β → E} {g : α → E} (hg : HasBochnerSectionIntegrals f g μ ν)
    (hp : BochnerIntegralExists f (μ.productBySections ν)) :
    integral (μ.productBySections ν) f hp =
      integral μ g ((hg.bochnerIntegralExists_iff hp.integrable).mp hp) :=
  integral_prod f hp.integrable hg hp

-- In a complete target, no separate proof of section existence is needed.
example {α β : Type*} [SigmaAlgebra α] [SigmaAlgebra β] {μ : Measure α} {ν : Measure β}
    [SFinite ν] [CompleteSpace E] {f : α × β → E} (hf : Integrable f (μ.productBySections ν)) :
    let g := hf.bochnerSectionIntegrals hf.ae_bochnerIntegralExists
    integral (μ.productBySections ν) f hf.bochnerIntegralExists =
      integral μ g (L1.integrable_coeFn g).bochnerIntegralExists :=
  integral_prod f hf (hf.hasBochnerSectionIntegrals hf.ae_bochnerIntegralExists)

section Swap

variable {α β : Type*} [SigmaAlgebra α] [SigmaAlgebra β] {μ : Measure α} {ν : Measure β}
  [SFinite μ] [SFinite ν]

-- A witness on the rectangle supplies the outer integral and the integral after a swap.
example (s : Set α) (t : Set β) (f : α × β → E) {g : α → E}
    (hg : HasBochnerSectionIntegrals f g (μ.restrict s) (ν.restrict t))
    (hp : BochnerIntegralExists f ((μ.productBySections ν).restrict (s ×ˢ t))) :
    ∃ (ho : BochnerIntegralExists g (μ.restrict s))
      (hs : BochnerIntegralExists (f ∘ Prod.swap) ((ν.productBySections μ).restrict (t ×ˢ s))),
      integral (μ.restrict s) g ho =
        integral ((ν.productBySections μ).restrict (t ×ˢ s)) (f ∘ Prod.swap) hs := by
  have h := setIntegral_prod f hp.integrable hg hp
  have h' := setIntegral_prod_swap s t f hp
  exact ⟨_, _, h.symm.trans h'.symm⟩

-- Neither the product nor the second outer integral is assumed to exist.
example {f : α → β → E} {g : α → E} {k : β → E}
    (hf : Integrable (Function.uncurry f) (μ.productBySections ν))
    (hg : HasBochnerSectionIntegrals (Function.uncurry f) g μ ν)
    (hk : HasBochnerSectionIntegrals (Function.uncurry f ∘ Prod.swap) k ν μ)
    (ho : BochnerIntegralExists g μ) :
    ∃ h : BochnerIntegralExists k ν, integral μ g ho = integral ν k h := by
  have hrev := integral_integral_symm hf hg ho
  have hp := (hg.bochnerIntegralExists_iff hf).mpr ho
  have hprod := integral_prod_symm (Function.uncurry f) hf hk hp
  exact ⟨_, hrev.trans ((integral_prod_swap _ hp).trans hprod)⟩

-- The direct swap theorem only needs the witness from the first order of integration.
example {f : α → β → E} {g : α → E} {k : β → E}
    (hf : Integrable (Function.uncurry f) (μ.productBySections ν))
    (hg : HasBochnerSectionIntegrals (Function.uncurry f) g μ ν)
    (hk : HasBochnerSectionIntegrals (Function.uncurry f ∘ Prod.swap) k ν μ)
    (ho : BochnerIntegralExists g μ) :
    integral μ g ho =
      integral ν k ((hg.swap_iff hk hf).mp ho.choose_spec).bochnerIntegralExists :=
  integral_integral_swap hf hg hk ho

-- In a complete target the section graph proves integrability of the outer function.
example [CompleteSpace E] {f : α → β → E} {g : α → E} {k : β → E}
    (hf : Integrable (Function.uncurry f) (μ.productBySections ν))
    (hg : HasBochnerSectionIntegrals (Function.uncurry f) g μ ν)
    (hk : HasBochnerSectionIntegrals (Function.uncurry f ∘ Prod.swap) k ν μ) :
    integral μ g (hg.integrable hf).bochnerIntegralExists =
      integral ν k (hk.integrable hf.swap).bochnerIntegralExists :=
  integral_integral_swap hf hg hk

/-- error: expected a proof of BochnerIntegralExists for this function and measure -/
#guard_msgs (substring := true) in
example {f : α → β → E} {g : α → E} {k : β → E}
    (hf : Integrable (Function.uncurry f) (μ.productBySections ν))
    (hg : HasBochnerSectionIntegrals (Function.uncurry f) g μ ν)
    (hk : HasBochnerSectionIntegrals (Function.uncurry f ∘ Prod.swap) k ν μ) : True := by
  have := integral_integral_swap hf hg hk
  trivial

-- Even a reversed interval needs only one outer witness.
example {f : ℝ → α → E} {g : ℝ → E} {k : α → E}
    (hf : Integrable (Function.uncurry f) ((volume.restrict (uIoc (1 : ℝ) 0)).productBySections μ))
    (hg : HasBochnerSectionIntegrals (Function.uncurry f) g (volume.restrict (uIoc (1 : ℝ) 0)) μ)
    (hk : ∀ᵐ y ∂μ, HasIntervalIntegral (fun x ↦ f x y) (k y) volume 1 0)
    (ho : IntervalIntegralExists g volume 1 0) :
    ∃ h : BochnerIntegralExists k μ, intervalIntegral g 1 0 volume ho = integral μ k h :=
  ⟨_, intervalIntegral_integral_swap hf hg hk ho⟩

example {F : ℝ → ℝ → E} {a b c d : ℝ} {g k : ℝ → E}
    (hf : IntegrableOn F.uncurry (uIoc a b ×ˢ uIoc c d))
    (hg : ∀ᵐ x ∂volume.restrict (uIoc a b), HasIntervalIntegral (F x) (g x) volume c d)
    (hk : ∀ᵐ y ∂volume.restrict (uIoc c d), HasIntervalIntegral (fun x ↦ F x y) (k y) volume a b)
    (ho : IntervalIntegralExists g volume a b) :
    ∃ h : IntervalIntegralExists k volume c d,
      intervalIntegral g a b volume ho = intervalIntegral k c d volume h :=
  ⟨_, intervalIntegral_intervalIntegral_swap hf hg hk ho⟩

end Swap

-- Compact support suffices without σ-finiteness of the ambient measures.
example {X Y : Type*} [SigmaAlgebra X] [SigmaAlgebra Y]
    [TopologicalSpace X] [TopologicalSpace Y] [OpensSigmaAlgebra X] [OpensSigmaAlgebra Y]
    {ρ : Measure X} {σ : Measure Y} [IsFiniteMeasureOnCompacts ρ] [IsFiniteMeasureOnCompacts σ]
    {f : X → Y → E} {g : X → E} {k : Y → E}
    (hf : Continuous f.uncurry) (h'f : HasCompactSupport f.uncurry)
    (hg : HasBochnerSectionIntegrals f.uncurry g ρ σ)
    (hk : HasBochnerSectionIntegrals (f.uncurry ∘ Prod.swap) k σ ρ)
    (ho : BochnerIntegralExists g ρ) :
    ∃ h : BochnerIntegralExists k σ, integral ρ g ho = integral σ k h :=
  ⟨_, integral_integral_swap_of_hasCompactSupport hf h'f hg hk ho⟩

end
