/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi-Jing Tseng
-/
import Mathlib.Probability.Martingale.Centering
import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Bochner.FiniteEvent

/-!
# Pairwise existence of conditional expectations

The filtration is trivial at zero and full thereafter. The counting measure on ℕ is
infinite on the first atom. A centered increment has a version there, but its positive
part does not. Delaying a positive increment separates consecutive from arbitrary pairs.
-/

open MeasureTheory Filter Set
open scoped MeasureTheory ENNReal

-- No ambient measure, bound on the stopping time, or vector space structure is needed.
example {Ω ι β : Type*} {m : SigmaAlgebra Ω} [PartialOrder ι] [Nonempty ι]
    [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β]
    {ℱ : Filtration ι m} {f : ι → Ω → β} {τ : Ω → WithTop ι}
    (hf : StronglyAdapted ℱ f) (hτ : IsStoppingTime ℱ τ)
    (hfin : ∀ ω, τ ω ≠ ⊤) (hc : (range τ).Countable) :
    StronglyMeasurable[hτ.sigmaAlgebra] (stoppedValue f τ) :=
  hf.stronglyMeasurable_stoppedValue_of_countable_range hτ hfin hc

section

variable {Ω : Type*} {m : SigmaAlgebra Ω} {ν : Measure Ω} {ℱ : Filtration ℕ m}
  {f g : ℕ → Ω → ℝ}

example (hf : StronglyAdapted ℱ f) (hi : ∀ i, Integrable (f i) ν) :
    Martingale f ℱ ν ↔ ∀ i, IsCondExp (ℱ i) ν (f (i + 1) - f i) 0 :=
  ⟨fun h ↦ h.isCondExp_increment, martingale_of_isCondExp_sub_eq_zero_nat hf hi⟩

example (hf : Submartingale f ℱ ν) (hg : Submartingale g ℱ ν)
    (h : ∀ i j, i ≤ j → ∃ v, IsCondExp (ℱ i) ν ((f ⊔ g) j) v) :
    Submartingale (f ⊔ g) ℱ ν :=
  hf.sup hg fun i j hij _ ↦ h i j hij

example [SigmaFiniteFiltration ν ℱ] (hf : Submartingale f ℱ ν) : Submartingale f⁺ ℱ ν :=
  hf.pos

example (ha : StronglyAdapted ℱ f) (hi : ∀ i, Integrable (f i) ν)
    (h : ∀ i j, i ≤ j → ∃ v, IsCondExp (ℱ i) ν (f j) v)
    (hs : ∀ i, ∃ v, IsCondExp (ℱ i) ν (f (i + 1)) v ∧ v ≤ᵐ[ν] f i) :
    Supermartingale f ℱ ν :=
  supermartingale_nat ha hi hs fun i j hij _ ↦ h i j hij

end

noncomputable section
namespace MartingaleBoundary

private abbrev μ : Measure ℕ := Measure.count

private def filtration : Filtration ℕ (inferInstance : SigmaAlgebra ℕ) where
  seq n := if n = 0 then ⊥ else inferInstance
  mono' := by
    intro i j hij
    by_cases hi : i = 0
    · simp [hi]
    · simp [hi, show j ≠ 0 by omega]
  le' n := by split <;> simp

private def atom (k : ℕ) : ℕ → ℝ := ({k} : Set ℕ).indicator fun _ ↦ 1

private theorem atom_integral (k : ℕ) : HasBochnerIntegral (atom k) 1 μ := by
  let A : μ.FiniteEvent :=
    .ofSet {k} (measurableSet_singleton k) (by simp [μ])
  have h := A.hasBochnerIntegral_indicator (1 : ℝ)
  change HasBochnerIntegral (atom k) (μ.real {k} • (1 : ℝ)) μ at h
  simpa [μ] using h

private theorem no_version (g : ℕ → ℝ) : ¬ IsCondExp ⊥ μ (atom 0) g := by
  intro hg
  obtain ⟨u, hu, hgu⟩ := hg.aestronglyMeasurable
  obtain ⟨v, rfl⟩ := stronglyMeasurable_bot_iff.mp hu
  have hv := (hg.congr_right hgu).integrable (atom_integral 0).integrable
  have hv0 : v = 0 := by
    rcases integrable_const_iff.mp hv with h | h
    · exact h
    · exact False.elim ((measure_lt_top μ univ).ne (Measure.count_apply_infinite infinite_univ))
  subst v
  have hzero : HasBochnerIntegral (atom 0) 0 μ :=
    HasBochnerIntegral.univ_iff.mp (((hg.congr_right hgu).hasBochnerIntegral_iff
      (⊥ : SigmaAlgebra ℕ).univ_mem (atom_integral 0).integrable.integrableOn).mp
        HasBochnerIntegral.zero)
  exact one_ne_zero ((atom_integral 0).unique hzero)

private def signed : ℕ → ℝ := atom 0 - atom 1

private theorem signed_integral : HasBochnerIntegral signed 0 μ := by
  simpa only [signed, sub_self] using (atom_integral 0).sub (atom_integral 1)

private theorem signed_zero : IsCondExp ⊥ μ signed 0 := by
  refine ⟨aestronglyMeasurable_const, fun _ _ _ ↦ (integrable_zero _ _ _).integrableOn,
    fun s hs _ ↦ ?_⟩
  rcases SigmaAlgebra.mem_bot_iff.mp hs with rfl | rfl
  · exact HasBochnerIntegral.empty.completedIntegral_eq.trans
      HasBochnerIntegral.empty.completedIntegral_eq.symm
  · exact HasBochnerIntegral.zero.completedIntegral_eq.trans
      (HasBochnerIntegral.univ_iff.mpr signed_integral).completedIntegral_eq.symm

private def centered : ℕ → ℕ → ℝ
  | 0 => 0
  | _ + 1 => signed

private theorem centered_martingale : Martingale centered filtration μ := by
  have hadp : StronglyAdapted filtration centered := by
    rintro (_ | i)
    · exact stronglyMeasurable_const
    · change StronglyMeasurable signed
      exact StronglyMeasurable.of_discrete
  refine ⟨hadp, ?_, ?_⟩
  · rintro (_ | i) (_ | j) hij
    · exact IsCondExp.zero
    · exact signed_zero
    · omega
    · exact isCondExp_self (hadp (i + 1)).aestronglyMeasurable
  · rintro (_ | i)
    · exact integrable_zero _ _ _
    · exact signed_integral.integrable

-- The positive part is the supremum with the zero martingale.
example : Martingale centered filtration μ ∧ Martingale (0 : ℕ → ℕ → ℝ) filtration μ ∧
    ¬ Submartingale (centered ⊔ 0) filtration μ := by
  refine ⟨centered_martingale, martingale_zero _ _ _, fun h ↦ ?_⟩
  obtain ⟨g, hg, -⟩ := h.2.1 0 1 (by decide)
  have heq : (centered ⊔ 0) 1 = atom 0 := by
    funext n
    by_cases hn : n = 0
    · simp [centered, signed, atom, hn]
    · by_cases hn' : n = 1 <;> simp [centered, signed, atom, hn, hn']
  rw [heq] at hg
  exact no_version g hg

private def delayed : ℕ → ℕ → ℝ
  | 0 | 1 => 0
  | _ + 2 => atom 0

-- All one-step comparisons hold, but the comparison from time 0 to time 2 fails.
example : StronglyAdapted filtration delayed ∧ (∀ i, Integrable (delayed i) μ) ∧
    (∀ i, ∃ g, IsCondExp (filtration i) μ (delayed (i + 1)) g ∧ delayed i ≤ᵐ[μ] g) ∧
    ¬ Submartingale delayed filtration μ := by
  have hm : StronglyMeasurable (atom 0) := StronglyMeasurable.of_discrete
  refine ⟨?_, ?_, ?_, fun h ↦ ?_⟩
  · rintro (_ | _ | i)
    · exact stronglyMeasurable_const
    · exact stronglyMeasurable_const
    · exact hm
  · rintro (_ | _ | i)
    · exact integrable_zero _ _ _
    · exact integrable_zero _ _ _
    · exact (atom_integral 0).integrable
  · rintro (_ | _ | i)
    · exact ⟨0, IsCondExp.zero, .rfl⟩
    · refine ⟨atom 0, isCondExp_self hm.aestronglyMeasurable, .of_forall fun n ↦ ?_⟩
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    · exact ⟨atom 0, isCondExp_self hm.aestronglyMeasurable, .rfl⟩
  · obtain ⟨g, hg, -⟩ := h.2.1 0 2 (by decide)
    exact no_version g hg

end MartingaleBoundary
