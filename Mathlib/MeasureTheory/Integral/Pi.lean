/-
Copyright (c) 2023 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integration with respect to a finite product of measures

On a finite product of measure spaces, we show that a product of integrable functions each
depending on a single coordinate is integrable, in `MeasureTheory.integrable_fintype_prod`, and
that its integral is the product of the individual integrals,
in `MeasureTheory.integral_fintype_prod_eq_prod`.
-/

public section

open Fintype MeasureTheory MeasureTheory.Measure

namespace MeasureTheory

variable {𝕜 ι : Type*} [Fintype ι]

namespace Integrable

variable [NormedCommRing 𝕜]

/-- On a finite product space in `n` variables, for a natural number `n`, a product of integrable
functions depending on each coordinate is integrable. -/
theorem fin_nat_prod {n : ℕ} {E : Fin n → Type*}
    {mE : ∀ i, SigmaAlgebra (E i)} {μ : (i : Fin n) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    {f : (i : Fin n) → E i → 𝕜} (hf : ∀ i, Integrable (f i) (μ i)) :
    Integrable (fun (x : (i : Fin n) → E i) ↦ ∏ i, f i (x i)) (Measure.pi μ) := by
  induction n with
  | zero => simp only [Finset.univ_eq_empty, Finset.prod_empty, isFiniteMeasure_iff,
      integrable_const_iff, pi_empty_univ, ENNReal.one_lt_top, or_true]
  | succ n n_ih =>
      have := ((measurePreserving_piFinSuccAbove μ 0).symm)
      rw [← this.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)]
      simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.prod_univ_succ, Fin.insertNth_zero]
      simp only [Fin.zero_succAbove, Function.comp_def]
      have : Integrable (fun (x : (j : Fin n) → E (Fin.succ j)) ↦ ∏ j, f (Fin.succ j) (x j))
          (Measure.pi (fun i ↦ μ i.succ)) :=
        n_ih (fun i ↦ hf _)
      have h := Integrable.mul_prod (hf 0) this
      rw [← Measure.prod_eq_productBySections (μ 0)
        (Measure.pi (fun i : Fin n ↦ μ (Fin.succ i)) :
          Measure ((i : Fin n) → E (Fin.succ i)))] at h
      exact h

/-- On a finite product space, a product of integrable functions depending on each coordinate is
integrable. Version with dependent target. -/
theorem fintype_prod_dep {E : ι → Type*}
    {f : (i : ι) → E i → 𝕜} {mE : ∀ i, SigmaAlgebra (E i)} {μ : (i : ι) → Measure (E i)}
    [∀ i, SigmaFinite (μ i)]
    (hf : ∀ i, Integrable (f i) (μ i)) :
    Integrable (fun (x : (i : ι) → E i) ↦ ∏ i, f i (x i)) (Measure.pi μ) := by
  let e := (equivFin ι).symm
  simp_rw [← (measurePreserving_piCongrLeft _ e).integrable_comp_emb
    (MeasurableEquiv.measurableEmbedding _),
    ← e.prod_comp, MeasurableEquiv.coe_piCongrLeft, Function.comp_def,
    Equiv.piCongrLeft_apply_apply]
  exact .fin_nat_prod (fun i ↦ hf _)

/-- On a finite product space, a product of integrable functions depending on each coordinate is
integrable. -/
theorem fintype_prod {E : Type*}
    {f : ι → E → 𝕜} {mE : SigmaAlgebra E} {μ : ι → Measure E} [∀ i, SigmaFinite (μ i)]
    (hf : ∀ i, Integrable (f i) (μ i)) :
    Integrable (fun (x : ι → E) ↦ ∏ i, f i (x i)) (Measure.pi μ) :=
  Integrable.fintype_prod_dep hf

end Integrable

variable [RCLike 𝕜]

theorem HasBochnerIntegral.fin_nat_prod {n : ℕ} {E : Fin n → Type*}
    {mE : ∀ i, SigmaAlgebra (E i)} {μ : (i : Fin n) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    {f : (i : Fin n) → E i → 𝕜} {v : Fin n → 𝕜} (hf : ∀ i, HasBochnerIntegral (f i) (v i) (μ i)) :
    HasBochnerIntegral (fun x ↦ ∏ i, f i (x i)) (∏ i, v i) (Measure.pi μ) := by
  induction n with
  | zero =>
    have : IsFiniteMeasure (Measure.pi μ) := ⟨by simp⟩
    simpa [measureReal_def] using (hasBochnerIntegral_const (μ := Measure.pi μ) (1 : 𝕜))
  | succ n ih =>
    have hi := Integrable.fin_nat_prod (fun i ↦ (hf i).integrable)
    apply ((measurePreserving_piFinSuccAbove μ 0).symm.hasBochnerIntegral_comp_iff
      hi.aestronglyMeasurable).mp
    have h := (hf 0).prod_smul (ih (fun i ↦ hf i.succ))
    rw [← Measure.prod_eq_productBySections (μ 0)
      (Measure.pi (fun i : Fin n ↦ μ (Fin.succ i)) :
        Measure ((i : Fin n) → E (Fin.succ i)))] at h
    simpa only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ, Fin.zero_succAbove,
      cast_eq, Fin.cons_zero, smul_eq_mul] using! h

theorem HasBochnerIntegral.fintype_prod {E : ι → Type*}
    {mE : ∀ i, SigmaAlgebra (E i)} {μ : (i : ι) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    {f : (i : ι) → E i → 𝕜} {v : ι → 𝕜} (hf : ∀ i, HasBochnerIntegral (f i) (v i) (μ i)) :
    HasBochnerIntegral (fun x ↦ ∏ i, f i (x i)) (∏ i, v i) (Measure.pi μ) := by
  let e := (equivFin ι).symm
  have hi := Integrable.fintype_prod_dep (fun i ↦ (hf i).integrable)
  apply ((measurePreserving_piCongrLeft μ e).hasBochnerIntegral_comp_iff
    hi.aestronglyMeasurable).mp
  simp_rw [← e.prod_comp, MeasurableEquiv.coe_piCongrLeft, Function.comp_def,
    Equiv.piCongrLeft_apply_apply]
  exact HasBochnerIntegral.fin_nat_prod (fun i ↦ hf (e i))

theorem integral_fin_nat_prod_eq_prod {n : ℕ} {E : Fin n → Type*}
    {mE : ∀ i, SigmaAlgebra (E i)} {μ : (i : Fin n) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    (f : (i : Fin n) → E i → 𝕜) (hf : ∀ i, Integrable (f i) (μ i)) :
    integral (Measure.pi μ) (fun x ↦ ∏ i, f i (x i))
      (Integrable.fin_nat_prod hf).bochnerIntegralExists =
        ∏ i, integral (μ i) (f i) (hf i).bochnerIntegralExists :=
  (HasBochnerIntegral.fin_nat_prod fun i ↦
    hasBochnerIntegral_integral (hf i).bochnerIntegralExists).integral_eq

theorem integral_fin_nat_prod_volume_eq_prod {n : ℕ} {E : Fin n → Type*}
    [∀ i, MeasureSpace (E i)] [∀ i, SigmaFinite (volume : Measure (E i))]
    (f : (i : Fin n) → E i → 𝕜) (hf : ∀ i, Integrable (f i)) :
    integral volume (fun (x : (i : Fin n) → E i) ↦ ∏ i, f i (x i))
      (Integrable.fin_nat_prod (μ := fun _ ↦ volume) hf).bochnerIntegralExists =
        ∏ i, integral volume (f i) (hf i).bochnerIntegralExists :=
  integral_fin_nat_prod_eq_prod (μ := fun _ ↦ volume) f hf

theorem integral_fintype_prod_eq_prod {E : ι → Type*} (f : (i : ι) → E i → 𝕜)
    {mE : ∀ i, SigmaAlgebra (E i)} {μ : (i : ι) → Measure (E i)} [∀ i, SigmaFinite (μ i)]
    (hf : ∀ i, Integrable (f i) (μ i)) :
    integral (Measure.pi μ) (fun x ↦ ∏ i, f i (x i))
      (Integrable.fintype_prod_dep hf).bochnerIntegralExists =
        ∏ i, integral (μ i) (f i) (hf i).bochnerIntegralExists :=
  (HasBochnerIntegral.fintype_prod fun i ↦
    hasBochnerIntegral_integral (hf i).bochnerIntegralExists).integral_eq

theorem integral_fintype_prod_volume_eq_prod {E : ι → Type*} (f : (i : ι) → E i → 𝕜)
    [∀ i, MeasureSpace (E i)] [∀ i, SigmaFinite (volume : Measure (E i))]
    (hf : ∀ i, Integrable (f i)) :
    integral volume (fun (x : (i : ι) → E i) ↦ ∏ i, f i (x i))
      (Integrable.fintype_prod_dep (μ := fun _ ↦ volume) hf).bochnerIntegralExists =
        ∏ i, integral volume (f i) (hf i).bochnerIntegralExists :=
  integral_fintype_prod_eq_prod (μ := fun _ ↦ volume) f hf

theorem integral_fintype_prod_eq_pow {E : Type*} (f : E → 𝕜) {mE : SigmaAlgebra E}
    {μ : Measure E} [SigmaFinite μ] (hf : Integrable f μ) :
    integral (Measure.pi (fun _ : ι ↦ μ)) (fun x ↦ ∏ i, f (x i))
      (Integrable.fintype_prod (fun _ ↦ hf)).bochnerIntegralExists = (∫ x, f x ∂μ) ^ card ι := by
  simpa only [Finset.prod_const, card] using
    integral_fintype_prod_eq_prod (fun _ : ι ↦ f) (fun _ ↦ hf)

theorem integral_fintype_prod_volume_eq_pow {E : Type*} (f : E → 𝕜)
    [MeasureSpace E] [SigmaFinite (volume : Measure E)] (hf : Integrable f) :
    integral volume (fun x : ι → E ↦ ∏ i, f (x i))
      (Integrable.fintype_prod (fun _ ↦ hf)).bochnerIntegralExists = (∫ x, f x) ^ card ι :=
  integral_fintype_prod_eq_pow f hf

variable {X : ι → Type*} {mX : ∀ i, SigmaAlgebra (X i)} {μ : (i : ι) → Measure (X i)}
    {E : Type*} [NormedAddCommGroup E]

lemma integrable_comp_eval [∀ i, IsFiniteMeasure (μ i)] {i : ι} {f : X i → E}
    (hf : Integrable f (μ i)) :
    Integrable (fun x ↦ f (x i)) (Measure.pi μ) := by
  refine Integrable.comp_measurable (by fun_prop) ?_
  classical
  rw [Measure.pi_map_eval]
  exact hf.smul_measure <| ENNReal.prod_ne_top (by finiteness)

lemma integrable_eval [∀ i, NormedAddCommGroup (X i)] [∀ i, IsFiniteMeasure (μ i)] {i : ι}
    (h : Integrable id (μ i)) :
    Integrable (fun x ↦ x i) (Measure.pi μ) :=
  integrable_comp_eval h

lemma integral_comp_eval [NormedSpace ℝ E] [∀ i, IsProbabilityMeasure (μ i)] {i : ι} {f : X i → E}
    (hf : BochnerIntegralExists f (μ i)) :
    integral (Measure.pi μ) (fun x ↦ f (x i))
      (hf.choose_spec.comp_measurePreserving (measurePreserving_eval μ i)).bochnerIntegralExists =
        integral (μ i) f hf :=
  ((hasBochnerIntegral_integral hf).comp_measurePreserving (measurePreserving_eval μ i)).integral_eq

lemma integral_eval [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    [∀ i, IsProbabilityMeasure (μ i)] {i : ι} (hf : BochnerIntegralExists id (μ i)) :
    integral (Measure.pi μ) (fun x ↦ x i)
      (hf.choose_spec.comp_measurePreserving (measurePreserving_eval μ i)).bochnerIntegralExists =
        integral (μ i) id hf :=
  integral_comp_eval hf

end MeasureTheory
