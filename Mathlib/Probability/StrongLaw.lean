/-
Copyright (c) 2022 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel
-/
module

public import Mathlib.Data.Nat.Monus.Lemmas
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Integrable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecificLimits.FloorPow
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# The strong law of large numbers

We prove the strong law of large numbers, in `ProbabilityTheory.strong_law_ae`:
If `X n` is a sequence of independent identically distributed integrable random
variables, then `∑ i ∈ range n, X i / n` converges almost surely to `𝔼[X 0]`.
We give here the strong version, due to Etemadi, that only requires pairwise independence.

This file also contains the Lᵖ version of the strong law of large numbers provided by
`ProbabilityTheory.strong_law_Lp` which shows `∑ i ∈ range n, X i / n` converges in Lᵖ to
`𝔼[X 0]` provided `X n` is independent identically distributed and is Lᵖ.

## Implementation

The main point is to prove the result for real-valued random variables, as the general case
of Banach-space-valued random variables follows from this case and approximation by simple
functions. The real version is given in `ProbabilityTheory.strong_law_ae_real`.

We follow the proof by Etemadi
[Etemadi, *An elementary proof of the strong law of large numbers*][etemadi_strong_law],
which goes as follows.

It suffices to prove the result for nonnegative `X`, as one can prove the general result by
splitting a general `X` into its positive part and negative part.
Consider `Xₙ` a sequence of nonnegative integrable identically distributed pairwise independent
random variables. Let `Yₙ` be the truncation of `Xₙ` up to `n`. We claim that
* Almost surely, `Xₙ = Yₙ` for all but finitely many indices. Indeed, `∑ ℙ (Xₙ ≠ Yₙ)` is bounded by
  `1 + 𝔼[X]` (see `sum_prob_mem_Ioc_le` and `tsum_prob_mem_Ioi_lt_top`).
* Let `c > 1`. Along the sequence `n = c ^ k`, then `(∑_{i=0}^{n-1} Yᵢ - 𝔼[Yᵢ])/n` converges almost
  surely to `0`. This follows from a variance control, as
  ```
  ∑_k ℙ (|∑_{i=0}^{c^k - 1} Yᵢ - 𝔼[Yᵢ]| > c^k ε)
    ≤ ∑_k (c^k ε)^{-2} ∑_{i=0}^{c^k - 1} Var[Yᵢ]    (by Markov inequality)
    ≤ ∑_i (C/i^2) Var[Yᵢ]                           (as ∑_{c^k > i} 1/(c^k)^2 ≤ C/i^2)
    ≤ ∑_i (C/i^2) 𝔼[Yᵢ^2]
    ≤ 2C 𝔼[X]                                       (see `sum_variance_truncation_le`)
  ```
* As `𝔼[Yᵢ]` converges to `𝔼[X]`, it follows from the two previous items and Cesàro that, along
  the sequence `n = c^k`, one has `(∑_{i=0}^{n-1} Xᵢ) / n → 𝔼[X]` almost surely.
* To generalize it to all indices, we use the fact that `∑_{i=0}^{n-1} Xᵢ` is nondecreasing and
  that, if `c` is close enough to `1`, the gap between `c^k` and `c^(k+1)` is small.
-/

@[expose] public section


noncomputable section

open MeasureTheory Filter Finset Asymptotics

open Set (indicator)

open scoped Topology MeasureTheory ProbabilityTheory ENNReal NNReal

open scoped Function -- required for scoped `on` notation

namespace ProbabilityTheory

/-! ### Prerequisites on truncations -/


section Truncation

variable {α : Type*}

/-- Truncating a real-valued function to the interval `(-A, A]`. -/
def truncation (f : α → ℝ) (A : ℝ) :=
  indicator (Set.Ioc (-A) A) id ∘ f

variable {m : SigmaAlgebra α} {μ : Measure α} {f : α → ℝ}

theorem _root_.MeasureTheory.AEStronglyMeasurable.truncation (hf : AEStronglyMeasurable f μ)
    {A : ℝ} : AEStronglyMeasurable (truncation f A) μ := by
  apply AEStronglyMeasurable.comp_aemeasurable hf.aemeasurable
  exact (stronglyMeasurable_id.indicator measurableSet_Ioc).aestronglyMeasurable

theorem abs_truncation_le_bound (f : α → ℝ) (A : ℝ) (x : α) : |truncation f A x| ≤ |A| := by
  simp only [truncation, Set.indicator, id, Function.comp_apply]
  split_ifs with h
  · exact abs_le_abs h.2 (neg_le.2 h.1.le)
  · simp [abs_nonneg]

@[simp]
theorem truncation_zero (f : α → ℝ) : truncation f 0 = 0 := by simp [truncation]; rfl

theorem abs_truncation_le_abs_self (f : α → ℝ) (A : ℝ) (x : α) : |truncation f A x| ≤ |f x| := by
  simp only [truncation, indicator, id, Function.comp_apply]
  split_ifs
  · exact le_rfl
  · simp [abs_nonneg]

theorem truncation_eq_self {f : α → ℝ} {A : ℝ} {x : α} (h : |f x| < A) :
    truncation f A x = f x := by
  simp only [truncation, indicator, id, Function.comp_apply, ite_eq_left_iff]
  intro H
  apply H.elim
  simp [(abs_lt.1 h).1, (abs_lt.1 h).2.le]

theorem truncation_eq_of_nonneg {f : α → ℝ} {A : ℝ} (h : ∀ x, 0 ≤ f x) :
    truncation f A = indicator (Set.Ioc 0 A) id ∘ f := by
  ext x
  rcases (h x).lt_or_eq with (hx | hx)
  · simp only [truncation, indicator, hx, Set.mem_Ioc, id, Function.comp_apply]
    by_cases h'x : f x ≤ A
    · have : -A < f x := by linarith [h x]
      simp only [this, true_and]
    · simp only [h'x, and_false]
  · simp only [truncation, indicator, hx, id, Function.comp_apply, ite_self]

theorem truncation_nonneg {f : α → ℝ} (A : ℝ) {x : α} (h : 0 ≤ f x) : 0 ≤ truncation f A x :=
  Set.indicator_apply_nonneg fun _ => h

theorem _root_.MeasureTheory.AEStronglyMeasurable.memLp_truncation [IsFiniteMeasure μ]
    (hf : AEStronglyMeasurable f μ) {A : ℝ} {p : ℝ≥0∞} : MemLp (truncation f A) p μ :=
  MemLp.of_bound hf.truncation |A| (Eventually.of_forall fun _ => abs_truncation_le_bound _ _ _)

theorem _root_.MeasureTheory.AEStronglyMeasurable.integrable_truncation [IsFiniteMeasure μ]
    (hf : AEStronglyMeasurable f μ) {A : ℝ} : Integrable (truncation f A) μ := by
  rw [← memLp_one_iff_integrable]; exact hf.memLp_truncation

theorem _root_.MeasureTheory.Integrable.truncation (hf : Integrable f μ) {A : ℝ} :
    Integrable (truncation f A) μ :=
  hf.mono hf.1.truncation (.of_forall fun x ↦ abs_truncation_le_abs_self f A x)

private theorem hasBochnerIntegral_indicator_pow_comp_iff (hf : AEStronglyMeasurable f μ)
    {A B : ℝ} {n : ℕ} (hn : n ≠ 0) {v : ℝ} :
    HasBochnerIntegral (fun x ↦ indicator (Set.Ioc B A) id (f x) ^ n) v μ ↔
      HasBochnerIntegral (fun y : ℝ ↦ y ^ n) v
        ((μ.map f hf.aemeasurable).restrict (Set.Ioc B A)) := by
  rw [← hasBochnerIntegral_indicator_iff measurableSet_Ioc,
    hasBochnerIntegral_map_iff (g := (Set.Ioc B A).indicator (fun y : ℝ ↦ y ^ n))
      hf.aemeasurable
      (((measurable_id.pow_const n).indicator measurableSet_Ioc).aestronglyMeasurable)]
  simp only [Function.comp_def, indicator, id_eq, ite_pow, zero_pow hn]

theorem hasBochnerIntegral_truncation_pow_iff (hf : AEStronglyMeasurable f μ) {A : ℝ}
    (hA : 0 ≤ A) {n : ℕ} (hn : n ≠ 0) {v : ℝ} :
    HasBochnerIntegral (fun x ↦ truncation f A x ^ n) v μ ↔
      HasIntervalIntegral (fun y ↦ y ^ n) v (μ.map f hf.aemeasurable) (-A) A := by
  rw [hasIntervalIntegral_iff_of_le (neg_nonpos.mpr hA |>.trans hA)]
  exact hasBochnerIntegral_indicator_pow_comp_iff hf hn

theorem hasBochnerIntegral_truncation_pow_iff_of_nonneg (hf : AEStronglyMeasurable f μ)
    {A : ℝ} {n : ℕ} (hn : n ≠ 0) (h'f : 0 ≤ f) {v : ℝ} :
    HasBochnerIntegral (fun x ↦ truncation f A x ^ n) v μ ↔
      HasIntervalIntegral (fun y ↦ y ^ n) v (μ.map f hf.aemeasurable) 0 A := by
  rw [truncation_eq_of_nonneg h'f]
  rcases le_or_gt 0 A with hA | hA
  · rw [hasIntervalIntegral_iff_of_le hA]
    exact hasBochnerIntegral_indicator_pow_comp_iff hf hn
  rw [hasIntervalIntegral_iff_of_ge hA.le]
  have hz : HasBochnerIntegral (fun y : ℝ ↦ y ^ n) 0
      ((μ.map f hf.aemeasurable).restrict (Set.Ioc A 0)) := by
    have h : ∀ᵐ x ∂μ.map f, (0 : ℝ) ≤ x :=
      (ae_map_iff hf.aemeasurable measurableSet_Ici).2 (Eventually.of_forall h'f)
    refine HasBochnerIntegral.zero.congr ?_
    filter_upwards [ae_restrict_of_ae h, ae_restrict_mem measurableSet_Ioc] with x hx hxa
    simp [hxa.2.antisymm hx, zero_pow hn]
  simp only [Set.Ioc_eq_empty_of_le hA.le, Set.indicator_empty', Function.comp_apply,
    Pi.zero_apply, zero_pow hn]
  constructor
  · intro h
    rw [h.unique HasBochnerIntegral.zero, neg_zero]
    exact hz
  · intro h
    rw [neg_eq_zero.mp (h.unique hz)]
    exact HasBochnerIntegral.zero

theorem moment_truncation_eq_intervalIntegral (hf : AEStronglyMeasurable f μ)
    {A : ℝ} (hA : 0 ≤ A) {n : ℕ} (hn : n ≠ 0)
    (hi : Integrable (fun x ↦ truncation f A x ^ n) μ) :
    integral μ _ hi.bochnerIntegralExists =
      intervalIntegral (fun y ↦ y ^ n) (-A) A (μ.map f hf.aemeasurable)
        ((hasBochnerIntegral_truncation_pow_iff hf hA hn).mp
          hi.hasBochnerIntegral).intervalIntegralExists :=
  ((hasBochnerIntegral_truncation_pow_iff hf hA hn).mp
    (hasBochnerIntegral_integral hi.bochnerIntegralExists)).intervalIntegral_eq.symm

theorem moment_truncation_eq_intervalIntegral_of_nonneg (hf : AEStronglyMeasurable f μ)
    {A : ℝ} {n : ℕ} (hn : n ≠ 0) (h'f : 0 ≤ f)
    (hi : Integrable (fun x ↦ truncation f A x ^ n) μ) :
    integral μ _ hi.bochnerIntegralExists =
      intervalIntegral (fun y ↦ y ^ n) 0 A (μ.map f hf.aemeasurable)
        ((hasBochnerIntegral_truncation_pow_iff_of_nonneg hf hn h'f).mp
          hi.hasBochnerIntegral).intervalIntegralExists :=
  ((hasBochnerIntegral_truncation_pow_iff_of_nonneg hf hn h'f).mp
    (hasBochnerIntegral_integral hi.bochnerIntegralExists)).intervalIntegral_eq.symm


theorem hasBochnerIntegral_truncation_iff (hf : AEStronglyMeasurable f μ)
    {A : ℝ} (hA : 0 ≤ A) {v : ℝ} :
    HasBochnerIntegral (truncation f A) v μ ↔
      HasIntervalIntegral id v (μ.map f hf.aemeasurable) (-A) A := by
  simpa only [pow_one] using!
    hasBochnerIntegral_truncation_pow_iff hf hA one_ne_zero (A := A) (v := v)

theorem integral_truncation_eq_intervalIntegral (hf : AEStronglyMeasurable f μ)
    {A : ℝ} (hA : 0 ≤ A) (hi : Integrable (truncation f A) μ) :
    integral μ _ hi.bochnerIntegralExists =
      intervalIntegral id (-A) A (μ.map f hf.aemeasurable)
        ((hasBochnerIntegral_truncation_iff hf hA).mp
          hi.hasBochnerIntegral).intervalIntegralExists :=
  ((hasBochnerIntegral_truncation_iff hf hA).mp
    (hasBochnerIntegral_integral hi.bochnerIntegralExists)).intervalIntegral_eq.symm

theorem hasBochnerIntegral_truncation_iff_of_nonneg (hf : AEStronglyMeasurable f μ)
    {A : ℝ} (h'f : 0 ≤ f) {v : ℝ} :
    HasBochnerIntegral (truncation f A) v μ ↔
      HasIntervalIntegral id v (μ.map f hf.aemeasurable) 0 A := by
  simpa only [pow_one] using!
    hasBochnerIntegral_truncation_pow_iff_of_nonneg hf one_ne_zero h'f (A := A) (v := v)

theorem integral_truncation_eq_intervalIntegral_of_nonneg (hf : AEStronglyMeasurable f μ)
    {A : ℝ} (h'f : 0 ≤ f) (hi : Integrable (truncation f A) μ) :
    integral μ _ hi.bochnerIntegralExists =
      intervalIntegral id 0 A (μ.map f hf.aemeasurable)
        ((hasBochnerIntegral_truncation_iff_of_nonneg hf h'f).mp
          hi.hasBochnerIntegral).intervalIntegralExists :=
  ((hasBochnerIntegral_truncation_iff_of_nonneg hf h'f).mp
    (hasBochnerIntegral_integral hi.bochnerIntegralExists)).intervalIntegral_eq.symm

theorem integral_truncation_le_integral_of_nonneg (hf : Integrable f μ) (h'f : 0 ≤ f) {A : ℝ} :
    integral μ (truncation f A) hf.truncation.bochnerIntegralExists ≤
      integral μ f hf.bochnerIntegralExists := by
  refine integral_mono hf.truncation.bochnerIntegralExists hf.bochnerIntegralExists fun x ↦ ?_
  calc
    truncation f A x ≤ |truncation f A x| := le_abs_self _
    _ ≤ |f x| := abs_truncation_le_abs_self _ _ _
    _ = f x := abs_of_nonneg (h'f x)

/-- If a function is integrable, then the integral of its truncated versions converges to the
integral of the whole function. -/
theorem tendsto_integral_truncation {f : α → ℝ} (hf : Integrable f μ) :
    Tendsto (fun A ↦ integral μ (truncation f A) hf.truncation.bochnerIntegralExists) atTop
      (𝓝 (integral μ f hf.bochnerIntegralExists)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ |f x|)
    (.of_forall fun A ↦ hasBochnerIntegral_integral hf.truncation.bochnerIntegralExists)
    ?_ hf.abs ?_ (hasBochnerIntegral_integral hf.bochnerIntegralExists)
  · filter_upwards with A
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact abs_truncation_le_abs_self _ _ _
  · filter_upwards with x
    apply tendsto_const_nhds.congr' _
    filter_upwards [Ioi_mem_atTop (abs (f x))] with A hA
    exact (truncation_eq_self hA).symm

theorem IdentDistrib.truncation {β : Type*} [SigmaAlgebra β] {ν : Measure β} {f : α → ℝ}
    {g : β → ℝ} (h : IdentDistrib f g μ ν) {A : ℝ} :
    IdentDistrib (truncation f A) (truncation g A) μ ν :=
  h.comp (measurable_id.indicator measurableSet_Ioc)

end Truncation

section StrongLawAeReal

variable {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)]

section MomentEstimates

theorem sum_prob_mem_Ioc_le {X : Ω → ℝ} (hint : Integrable X) (hnonneg : 0 ≤ X) (K N : ℕ) :
    ∑ j ∈ range K, ℙ {ω | X ω ∈ Set.Ioc (j : ℝ) N} ≤ ENNReal.ofReal (𝔼[X] + 1) := by
  classical
  let S (j : ℕ) := {ω | X ω ∈ Set.Ioc (j : ℝ) N}
  have hS (j : ℕ) : NullMeasurableSet (S j) ℙ :=
    hint.aemeasurable.nullMeasurable measurableSet_Ioc
  have hsum : HasBochnerIntegral (∑ j ∈ range K, (S j).indicator fun _ ↦ (1 : ℝ))
      (∑ j ∈ range K, (ℙ : Measure Ω).real (S j)) ℙ :=
    HasBochnerIntegral.sum fun j _ ↦
      (hasBochnerIntegral_indicator_iff₀ (hS j)).mpr
        (hasBochnerIntegral_one_restrict (measure_ne_top _ _))
  have h1 : HasBochnerIntegral (fun _ ↦ (1 : ℝ)) 1 (ℙ : Measure Ω) := by
    simpa using hasBochnerIntegral_const (μ := (ℙ : Measure Ω)) (1 : ℝ)
  have hle : ∑ j ∈ range K, (ℙ : Measure Ω).real (S j) ≤ 𝔼[X] + 1 := by
    refine hsum.mono ((hasBochnerIntegral_integral hint.bochnerIntegralExists).add h1)
      (.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply, Finset.sum_apply, Set.indicator_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hc : ((range K).filter fun j ↦ ω ∈ S j).card ≤ ⌊X ω⌋₊ + 1 := by
      rw [← card_range (⌊X ω⌋₊ + 1)]
      refine card_le_card fun j hj ↦ mem_range.mpr (Nat.lt_succ_of_le ?_)
      exact Nat.le_floor ((mem_filter.mp hj).2.1.le)
    exact (Nat.cast_le.mpr hc).trans (by
      rw [Nat.cast_add, Nat.cast_one]
      exact add_le_add_left (Nat.floor_le (hnonneg ω)) _)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hle)
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ measureReal_nonneg]
  exact le_of_eq (sum_congr rfl fun j _ ↦ (ofReal_measureReal (μ := (ℙ : Measure Ω))
    (s := S j)).symm)

theorem tsum_prob_mem_Ioi_lt_top {X : Ω → ℝ} (hint : Integrable X) (hnonneg : 0 ≤ X) :
    (∑' j : ℕ, ℙ {ω | X ω ∈ Set.Ioi (j : ℝ)}) < ∞ := by
  suffices ∀ K : ℕ, ∑ j ∈ range K, ℙ {ω | X ω ∈ Set.Ioi (j : ℝ)} ≤ ENNReal.ofReal (𝔼[X] + 1) from
    (le_of_tendsto_of_tendsto (ENNReal.tendsto_nat_tsum _) tendsto_const_nhds
      (Eventually.of_forall this)).trans_lt ENNReal.ofReal_lt_top
  intro K
  have A : Tendsto (fun N : ℕ => ∑ j ∈ range K, ℙ {ω | X ω ∈ Set.Ioc (j : ℝ) N}) atTop
      (𝓝 (∑ j ∈ range K, ℙ {ω | X ω ∈ Set.Ioi (j : ℝ)})) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    have : {ω | X ω ∈ Set.Ioi (i : ℝ)} = ⋃ N : ℕ, {ω | X ω ∈ Set.Ioc (i : ℝ) N} := by
      apply Set.Subset.antisymm _ _
      · intro ω hω
        obtain ⟨N, hN⟩ : ∃ N : ℕ, X ω ≤ N := exists_nat_ge (X ω)
        exact Set.mem_iUnion.2 ⟨N, hω, hN⟩
      · simp +contextual only [Set.mem_Ioc, Set.mem_Ioi,
          Set.iUnion_subset_iff, Set.ofPred_subset_ofPred, imp_true_iff]
    rw [this]
    apply tendsto_measure_iUnion_atTop
    intro m n hmn x hx
    exact ⟨hx.1, hx.2.trans (Nat.cast_le.2 hmn)⟩
  apply le_of_tendsto_of_tendsto A tendsto_const_nhds
  exact Eventually.of_forall fun N ↦ sum_prob_mem_Ioc_le hint hnonneg K N

private theorem isUnit_sq_natCast_of_mem_Ioo {k n : ℕ} (j : Ioo k n) :
    IsUnit (((j : ℕ) : ℝ) ^ 2) :=
  ((Nat.cast_ne_zero.mpr (ne_of_gt ((Nat.zero_le k).trans_lt
    (mem_Ioo.mp j.2).1))).isUnit).pow 2

omit [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)] in
private lemma sum_truncation_sq_le {X : Ω → ℝ} (hX : 0 ≤ X) (ω : Ω) (K : ℕ) :
    ∑ j : Ioo 0 K, Checked.inv (((j : ℕ) : ℝ) ^ 2) (by exact isUnit_sq_natCast_of_mem_Ioo j) *
      truncation X j ω ^ 2 ≤ 2 * X ω := by
  rcases (hX ω).eq_or_lt with hx | hx
  · simp [truncation, ← hx, Set.indicator]
  change 0 < X ω at hx
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
    (show ⌈X ω⌉₊ ≠ 0 by simpa [Nat.ceil_eq_zero] using hx)
  have hk' : X ω ≤ (k : ℝ) + 1 := by
    simpa only [hk, Nat.cast_succ] using (Nat.le_ceil (X ω))
  let e : Ioo k K → Ioo 0 K := fun j ↦
    ⟨j, mem_Ioo.mpr ⟨(Nat.zero_le k).trans_lt (mem_Ioo.mp j.2).1, (mem_Ioo.mp j.2).2⟩⟩
  have he : Function.Injective e := fun _ _ h ↦
    Subtype.ext (congrArg (fun i : Ioo 0 K ↦ (i : ℕ)) h)
  calc
    _ = ∑ j : Ioo k K, Checked.inv (((j : ℕ) : ℝ) ^ 2) (isUnit_sq_natCast_of_mem_Ioo j) *
          X ω ^ 2 := by
      symm
      refine Fintype.sum_of_injective e he _ _ ?_ ?_
      · intro j hj
        have hle : (j : ℕ) ≤ k := le_of_not_gt fun h ↦
          hj ⟨⟨j, mem_Ioo.mpr ⟨h, (mem_Ioo.mp j.2).2⟩⟩, rfl⟩
        have hlt : ((j : ℕ) : ℝ) < X ω := Nat.lt_ceil.mp (by rw [hk]; exact Nat.lt_succ_of_le hle)
        simp [truncation_eq_of_nonneg hX, hlt.not_ge]
      · intro j
        have hge : X ω ≤ ((j : ℕ) : ℝ) := Nat.ceil_le.mp (by rw [hk]; exact (mem_Ioo.mp j.2).1)
        simp [e, truncation_eq_of_nonneg hX, Set.indicator, hx, hge]
    _ ≤ 2 / ((k : ℝ) + 1) * X ω ^ 2 := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_Ioo_inv_sq_le k K) (sq_nonneg _)
    _ = X ω / ((k : ℝ) + 1) * (2 * X ω) := by ring
    _ ≤ 1 * (2 * X ω) :=
      mul_le_mul_of_nonneg_right ((div_le_one₀ (by positivity)).mpr hk') (by positivity)
    _ = _ := one_mul _

theorem sum_variance_truncation_le {X : Ω → ℝ} (hint : Integrable X) (hnonneg : 0 ≤ X) (K : ℕ) :
    ∑ j : Ioo 0 K, Checked.inv (((j : ℕ) : ℝ) ^ 2) (by exact isUnit_sq_natCast_of_mem_Ioo j) *
      integral ℙ (fun ω ↦ truncation X j ω ^ 2)
        hint.1.memLp_truncation.integrable_sq.bochnerIntegralExists ≤ 2 * 𝔼[X] := by
  let c (j : Ioo 0 K) := Checked.inv (((j : ℕ) : ℝ) ^ 2) (isUnit_sq_natCast_of_mem_Ioo j)
  have hi (j : Ioo 0 K) : Integrable (fun ω ↦ truncation X j ω ^ 2) :=
    hint.1.memLp_truncation.integrable_sq
  have hsum := HasBochnerIntegral.sum (s := Finset.univ) fun j (_ : j ∈ Finset.univ) ↦
    (hasBochnerIntegral_integral (hi j).bochnerIntegralExists).smul (c j)
  refine hsum.mono ((hasBochnerIntegral_integral hint.bochnerIntegralExists).smul 2) ?_
  filter_upwards with ω
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c] using
    sum_truncation_sq_le hnonneg ω K

end MomentEstimates

/-! Proof of the strong law of large numbers (almost sure version, assuming only
pairwise independence) for nonnegative random variables, following Etemadi's proof. -/
section StrongLawNonneg

/-- The sum of the first `n` truncated variables is integrable. -/
theorem integrable_truncation_sum {X : ℕ → Ω → ℝ} (hident : ∀ i, IdentDistrib (X i) (X 0))
    (n : ℕ) : Integrable (∑ i ∈ range n, truncation (X i) i) :=
  integrable_finsetSum' _ fun i _ ↦ (hident i).aestronglyMeasurable_fst.integrable_truncation

variable (X : ℕ → Ω → ℝ) (hint : Integrable (X 0))
  (hindep : Pairwise (IndepFun on X)) (hident : ∀ i, IdentDistrib (X i) (X 0))
  (hnonneg : ∀ i ω, 0 ≤ X i ω)

include hint hindep hident hnonneg in
/-- The truncation of `Xᵢ` up to `i` satisfies the strong law of large numbers (with respect to
the truncated expectation) along the sequence `c^n`, for any `c > 1`, up to a given `ε > 0`.
This follows from a variance control. -/
theorem strong_law_aux1 {c : ℝ} (c_one : 1 < c) {ε : ℝ} (εpos : 0 < ε) : ∀ᵐ ω, ∀ᶠ n : ℕ in atTop,
    |∑ i ∈ range ⌊c ^ n⌋₊, truncation (X i) i ω -
      integral ℙ _ (integrable_truncation_sum hident ⌊c ^ n⌋₊).bochnerIntegralExists| <
      ε * ⌊c ^ n⌋₊ := by
  /- Let `S n = ∑ i ∈ range n, Y i` where `Y i = truncation (X i) i`. We should show that
    `|S k - 𝔼[S k]| / k ≤ ε` along powers of `c`. By the Borel-Cantelli lemma it suffices to
    show that the complementary probabilities are summable. From Chebyshev’s inequality,
    this will follow from a variance control `∑' Var[S (c^i)] / (c^i)^2 < ∞`. This is checked in
    `I2` using pairwise independence to expand the variance of the sum as the sum of the variances,
    and then a straightforward but tedious computation (essentially boiling down to the fact that
    the sum of `1/(c ^ i)^2` beyond a threshold `j` is comparable to `1/j^2`).
    Note that we have written `c^i` in the above proof sketch, but rigorously one should put integer
    parts everywhere, making things more painful. We write `u i = ⌊c^i⌋₊` for brevity. -/
  have c_pos : 0 < c := zero_lt_one.trans c_one
  have hX : ∀ i, AEStronglyMeasurable (X i) ℙ := fun i =>
    (hident i).symm.aestronglyMeasurable_snd hint.1
  have A : ∀ i, StronglyMeasurable (indicator (Set.Ioc (-i : ℝ) i) id) := fun i =>
    stronglyMeasurable_id.indicator measurableSet_Ioc
  set Y := fun n : ℕ => truncation (X n) n
  set S := fun n => ∑ i ∈ range n, Y i with hS
  let u : ℕ → ℕ := fun n => ⌊c ^ n⌋₊
  have u_mono : Monotone u := fun i j hij => Nat.floor_mono (pow_right_mono₀ c_one.le hij)
  have hu_real (i : ℕ) : 0 < (u i : ℝ) := Nat.cast_pos.mpr (nat_floor_pow_pos_of_one_lt c_one i)
  let reciprocalFloorSquare (i : ℕ) :=
    Checked.inv ((u i : ℝ) ^ 2) ((hu_real i).ne'.isUnit.pow 2)
  have hY (i : ℕ) : VarianceExists (Y i) ℙ := .of_memLp (hX i).memLp_truncation
  have hV (n : ℕ) : VarianceExists (S n) ℙ := .sum fun i _ ↦ hY i
  let vY j := variance (Y j) ℙ (hY j)
  let vS n := variance (S n) ℙ (hV n)
  let mS n := integral ℙ (S n) (hV n).integrable.bochnerIntegralExists
  have I1 : ∀ K, ∑ j : Ioo 0 K, Checked.inv (((j : ℕ) : ℝ) ^ 2)
      (isUnit_sq_natCast_of_mem_Ioo j) * vY j ≤ 2 * 𝔼[X 0] := by
    intro K
    calc
      ∑ j : Ioo 0 K, Checked.inv (((j : ℕ) : ℝ) ^ 2) (isUnit_sq_natCast_of_mem_Ioo j) *
          vY j ≤
          ∑ j : Ioo 0 K, Checked.inv (((j : ℕ) : ℝ) ^ 2) (isUnit_sq_natCast_of_mem_Ioo j) *
            integral ℙ (fun ω ↦ truncation (X 0) j ω ^ 2)
              hint.1.memLp_truncation.integrable_sq.bochnerIntegralExists := by
        gcongr with j
        dsimp only [vY, Y]
        rw [(hident j).truncation.variance_eq (hY j)]
        exact variance_le_expectation_sq (hX 0).memLp_truncation
      _ ≤ 2 * 𝔼[X 0] := sum_variance_truncation_le hint (hnonneg 0) K
  let C := c ^ 5 * (c - 1)⁻¹ ^ 3 * (2 * 𝔼[X 0])
  have I2 : ∀ N, ∑ i ∈ range N, reciprocalFloorSquare i * vS (u i) ≤ C := by
    intro N
    calc
      ∑ i ∈ range N, reciprocalFloorSquare i * vS (u i) =
          ∑ i ∈ range N, reciprocalFloorSquare i * ∑ j ∈ range (u i), vY j := by
        congr 1 with i
        congr 1
        have he := IndepFun.variance_sum (s := range (u i)) (X := Y) (fun j _ ↦ hY j)
          (fun k _ l _ hkl ↦ (hindep hkl).comp (A k).measurable (A l).measurable)
        exact he.trans (Finset.sum_attach _ (fun j ↦ vY j))
      _ = ∑ j ∈ range (u (N ∸ 1)),
          (∑ i ∈ range N with j < u i, reciprocalFloorSquare i) * vY j := by
        simp_rw [mul_sum, sum_mul, sum_sigma']
        refine sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun p ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
        · simp only [mem_sigma, mem_range, mem_filter, and_imp,
            Sigma.forall]
          exact fun a b haN hb ↦ ⟨hb.trans_le <| u_mono <| Nat.le_monus_one_of_lt haN, haN, hb⟩
        all_goals simp
      _ = ∑ j : Ioo 0 (u (N ∸ 1)),
          (∑ i ∈ range N with (j : ℕ) < u i, reciprocalFloorSquare i) * vY j := by
        rw [sum_coe_sort (f := fun j : ℕ ↦
          (∑ i ∈ range N with j < u i, reciprocalFloorSquare i) * vY j)]
        symm
        refine sum_subset (fun j hj ↦ mem_range.mpr (mem_Ioo.mp hj).2) (fun j hj hj' ↦ ?_)
        have hzero : j = 0 := by
          by_contra h
          exact hj' (mem_Ioo.mpr ⟨Nat.pos_of_ne_zero h, mem_range.mp hj⟩)
        simp only [hzero, vY, Y, Nat.cast_zero, truncation_zero, variance_zero, mul_zero]
      _ ≤ ∑ j : Ioo 0 (u (N ∸ 1)), c ^ 5 * (c - 1)⁻¹ ^ 3 *
          Checked.inv (((j : ℕ) : ℝ) ^ 2) (isUnit_sq_natCast_of_mem_Ioo j) * vY j := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_right _ (variance_nonneg _ _ (hY j))
        have hj : 0 < ((j : ℕ) : ℝ) := Nat.cast_pos.mpr (mem_Ioo.mp j.2).1
        simpa only [u, reciprocalFloorSquare, Nat.cast_lt, one_div₀, div_eq_mul_inv₀, one_mul] using
          sum_div_nat_floor_pow_sq_le_div_sq N hj c_one
      _ = c ^ 5 * (c - 1)⁻¹ ^ 3 * ∑ j : Ioo 0 (u (N ∸ 1)),
          Checked.inv (((j : ℕ) : ℝ) ^ 2) (isUnit_sq_natCast_of_mem_Ioo j) * vY j := by
        simp_rw [mul_sum, mul_assoc]
      _ ≤ c ^ 5 * (c - 1)⁻¹ ^ 3 * (2 * 𝔼[X 0]) := by
        apply mul_le_mul_of_nonneg_left (I1 _)
        apply mul_nonneg (pow_nonneg c_pos.le _)
        exact pow_nonneg (inv_nonneg.2 (sub_nonneg.2 c_one.le)) _
  have I3 : ∀ N, ∑ i ∈ range N, ℙ {ω | (u i * ε : ℝ) ≤ |S (u i) ω - mS (u i)|} ≤
      ENNReal.ofReal (ε⁻¹ ^ 2 * C) := by
    intro N
    have hε (i : ℕ) : IsUnit (((u i : ℝ) * ε) ^ 2) :=
      ((mul_pos (hu_real i) εpos).ne'.isUnit).pow 2
    calc
      ∑ i ∈ range N, ℙ {ω | (u i * ε : ℝ) ≤ |S (u i) ω - mS (u i)|} ≤
          ∑ i ∈ range N, ENNReal.ofReal (Checked.div (vS (u i)) ((u i * ε) ^ 2) (hε i)) := by
        gcongr with i _
        exact meas_ge_le_variance_div_sq (hV (u i)) (mul_pos (hu_real i) εpos)
      _ = ENNReal.ofReal (∑ i ∈ range N, Checked.div (vS (u i)) ((u i * ε) ^ 2) (hε i)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => ?_]
        exact div_nonneg (variance_nonneg _ _ (hV (u i))) (sq_nonneg _)
      _ ≤ ENNReal.ofReal (ε⁻¹ ^ 2 * C) := by
        apply ENNReal.ofReal_le_ofReal
        have hεinv : 0 ≤ ε⁻¹ := by positivity
        have hscaled := mul_le_mul_of_nonneg_left (I2 N) (pow_nonneg hεinv 2)
        calc
          _ = ε⁻¹ ^ 2 * ∑ i ∈ range N, reciprocalFloorSquare i * vS (u i) := by
            rw [mul_sum]
            refine sum_congr rfl (fun i _ ↦ ?_)
            dsimp only [reciprocalFloorSquare]
            field_simp
          _ ≤ _ := hscaled
  have I4 : (∑' i, ℙ {ω | (u i * ε : ℝ) ≤ |S (u i) ω - mS (u i)|}) < ∞ :=
    (le_of_tendsto_of_tendsto' (ENNReal.tendsto_nat_tsum _) tendsto_const_nhds I3).trans_lt
      ENNReal.ofReal_lt_top
  filter_upwards [ae_eventually_notMem I4.ne] with ω hω
  simp_rw [mS, S, not_le, mul_comm, Finset.sum_apply] at hω
  exact hω

include hint hindep hident hnonneg in
/-- The truncation of `Xᵢ` up to `i` satisfies the strong law of large numbers
(with respect to the truncated expectation) along the sequence
`c^n`, for any `c > 1`. This follows from `strong_law_aux1` by varying `ε`. -/
theorem strong_law_aux2 {c : ℝ} (c_one : 1 < c) :
    ∀ᵐ ω, (fun n : ℕ => ∑ i ∈ range ⌊c ^ n⌋₊, truncation (X i) i ω -
      integral ℙ _ (integrable_truncation_sum hident ⌊c ^ n⌋₊).bochnerIntegralExists) =o[atTop]
        fun n : ℕ ↦ (⌊c ^ n⌋₊ : ℝ) := by
  obtain ⟨v, -, v_pos, v_lim⟩ :
      ∃ v : ℕ → ℝ, StrictAnti v ∧ (∀ n : ℕ, 0 < v n) ∧ Tendsto v atTop (𝓝 0) :=
    exists_seq_strictAnti_tendsto (0 : ℝ)
  have := fun i => strong_law_aux1 X hint hindep hident hnonneg c_one (v_pos i)
  filter_upwards [ae_all_iff.2 this] with ω hω
  apply Asymptotics.isLittleO_iff.2 fun ε εpos => ?_
  obtain ⟨i, hi⟩ : ∃ i, v i < ε := ((tendsto_order.1 v_lim).2 ε εpos).exists
  filter_upwards [hω i] with n hn
  simp only [Real.norm_eq_abs, Nat.abs_cast]
  exact hn.le.trans (mul_le_mul_of_nonneg_right hi.le (Nat.cast_nonneg _))

include hint hident in
/-- The expectation of the truncated version of `Xᵢ` behaves asymptotically like the whole
expectation. This follows from convergence and Cesàro averaging. -/
theorem strong_law_aux3 :
    (fun n ↦ integral ℙ _ (integrable_truncation_sum hident n).bochnerIntegralExists -
      n * 𝔼[X 0]) =o[atTop] ((↑) : ℕ → ℝ) := by
  have hi (i : ℕ) : Integrable (truncation (X i) i) :=
    (hident i).aestronglyMeasurable_fst.integrable_truncation
  have A : Tendsto (fun i ↦ integral ℙ _ (hi i).bochnerIntegralExists) atTop (𝓝 𝔼[X 0]) := by
    exact ((tendsto_integral_truncation hint).comp tendsto_natCast_atTop_atTop).congr
      fun i ↦ ((hident i).truncation.integral_eq (hi i).bochnerIntegralExists).symm
  convert! Asymptotics.isLittleO_sum_range_of_tendsto_zero (tendsto_sub_nhds_zero_iff.2 A) using 1
  ext1 n
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sub_left_inj]
  exact (HasBochnerIntegral.sum (s := range n)
    (fun i _ ↦ hasBochnerIntegral_integral (hi i).bochnerIntegralExists)).integral_eq

include hint hindep hident hnonneg in
/-- The truncation of `Xᵢ` up to `i` satisfies the strong law of large numbers
(with respect to the original expectation) along the sequence
`c^n`, for any `c > 1`. This follows from the version from the truncated expectation, and the
fact that the truncated and the original expectations have the same asymptotic behavior. -/
theorem strong_law_aux4 {c : ℝ} (c_one : 1 < c) :
    ∀ᵐ ω, (fun n : ℕ => ∑ i ∈ range ⌊c ^ n⌋₊, truncation (X i) i ω - ⌊c ^ n⌋₊ * 𝔼[X 0]) =o[atTop]
    fun n : ℕ => (⌊c ^ n⌋₊ : ℝ) := by
  filter_upwards [strong_law_aux2 X hint hindep hident hnonneg c_one] with ω hω
  have A : Tendsto (fun n : ℕ => ⌊c ^ n⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt c_one)
  convert! hω.add ((strong_law_aux3 X hint hident).comp_tendsto A) using 1
  ext1 n
  simp

include hint hident hnonneg in
/-- The truncated and non-truncated versions of `Xᵢ` have the same asymptotic behavior, as they
almost surely coincide at all but finitely many steps. This follows from a probability computation
and Borel-Cantelli. -/
theorem strong_law_aux5 :
    ∀ᵐ ω, (fun n : ℕ => ∑ i ∈ range n, truncation (X i) i ω - ∑ i ∈ range n, X i ω) =o[atTop]
    fun n : ℕ => (n : ℝ) := by
  have A : (∑' j : ℕ, ℙ {ω | X j ω ∈ Set.Ioi (j : ℝ)}) < ∞ := by
    convert! tsum_prob_mem_Ioi_lt_top hint (hnonneg 0) using 2
    ext1 j
    exact (hident j).measure_mem_eq measurableSet_Ioi
  have B : ∀ᵐ ω, Tendsto (fun n : ℕ => truncation (X n) n ω - X n ω) atTop (𝓝 0) := by
    filter_upwards [ae_eventually_notMem A.ne] with ω hω
    apply tendsto_const_nhds.congr' _
    filter_upwards [hω, Ioi_mem_atTop 0] with n hn npos
    simp only [truncation, indicator, Set.mem_Ioc, id, Function.comp_apply]
    split_ifs with h
    · exact (sub_self _).symm
    · have : -(n : ℝ) < X n ω := by
        apply lt_of_lt_of_le _ (hnonneg n ω)
        simpa only [Right.neg_neg_iff, Nat.cast_pos] using! npos
      simp only [this, true_and, not_le] at h
      exact (hn h).elim
  filter_upwards [B] with ω hω
  convert! isLittleO_sum_range_of_tendsto_zero hω using 1
  ext n
  rw [sum_sub_distrib]

include hint hindep hident hnonneg in
/-- `Xᵢ` satisfies the strong law of large numbers along the sequence
`c^n`, for any `c > 1`. This follows from the version for the truncated `Xᵢ`, and the fact that
`Xᵢ` and its truncated version have the same asymptotic behavior. -/
theorem strong_law_aux6 {c : ℝ} (c_one : 1 < c) :
    ∀ᵐ ω, Tendsto (fun n : ℕ ↦ Checked.div (∑ i ∈ range ⌊c ^ n⌋₊, X i ω) (⌊c ^ n⌋₊ : ℝ)
      (Nat.cast_pos.mpr (nat_floor_pow_pos_of_one_lt c_one n)).ne'.isUnit) atTop (𝓝 𝔼[X 0]) := by
  have H (n : ℕ) : (0 : ℝ) < ⌊c ^ n⌋₊ := Nat.cast_pos.mpr (nat_floor_pow_pos_of_one_lt c_one n)
  filter_upwards [strong_law_aux4 X hint hindep hident hnonneg c_one,
    strong_law_aux5 X hint hident hnonneg] with ω hω h'ω
  rw [← tendsto_sub_nhds_zero_iff, ← Asymptotics.isLittleO_one_iff ℝ]
  have L : (fun n : ℕ => ∑ i ∈ range ⌊c ^ n⌋₊, X i ω - ⌊c ^ n⌋₊ * 𝔼[X 0]) =o[atTop] fun n =>
      (⌊c ^ n⌋₊ : ℝ) := by
    have A : Tendsto (fun n : ℕ => ⌊c ^ n⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt c_one)
    convert! hω.sub (h'ω.comp_tendsto A) using 1
    ext1 n
    simp only [Function.comp_apply, sub_sub_sub_cancel_left]
  convert! L.mul_isBigO
    (isBigO_refl (fun n ↦ Checked.inv (⌊c ^ n⌋₊ : ℝ) (H n).ne'.isUnit) atTop) using 1 <;>
  (ext1 n; field_simp [(H n).ne'])

include hint hindep hident hnonneg in
/-- `Xᵢ` satisfies the strong law of large numbers along all integers. This follows from the
corresponding fact along the sequences `c^n`, and the fact that any integer can be sandwiched
between `c^n` and `c^(n+1)` with comparably small error if `c` is close enough to `1`
(which is formalized in `tendsto_div_of_monotone_of_tendsto_div_floor_pow`). -/
theorem strong_law_aux7 :
    ∀ᵐ ω, Tendsto (fun n : ℕ ↦ (∑ i ∈ range (n + 1), X i ω) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 𝔼[X 0]) := by
  obtain ⟨c, -, cone, clim⟩ :
      ∃ c : ℕ → ℝ, StrictAnti c ∧ (∀ n : ℕ, 1 < c n) ∧ Tendsto c atTop (𝓝 1) :=
    exists_seq_strictAnti_tendsto (1 : ℝ)
  have hseq k := strong_law_aux6 X hint hindep hident hnonneg (cone k)
  filter_upwards [ae_all_iff.2 hseq] with ω hω
  let S (n : ℕ) := ∑ i ∈ range n, X i ω
  have hmono : Monotone S := by
    intro m n hmn
    exact sum_le_sum_of_subset_of_nonneg (range_mono hmn) fun i _ _ => hnonneg i ω
  exact tendsto_div_of_monotone_of_tendsto_div_floor_pow S _ hmono c cone clim hω

end StrongLawNonneg

/-- **Strong law of large numbers**, almost sure version: if `X n` is a sequence of independent
identically distributed integrable real-valued random variables, then `∑ i ∈ range n, X i / n`
converges almost surely to `𝔼[X 0]`. We give here the strong version, due to Etemadi, that only
requires pairwise independence. Superseded by `strong_law_ae`, which works for random variables
taking values in any Banach space. -/
theorem strong_law_ae_real {Ω : Type*} {m : SigmaAlgebra Ω} {μ : Measure Ω}
    (X : ℕ → Ω → ℝ) (hint : Integrable (X 0) μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on X))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ range (n + 1), X i ω) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 (integral μ (X 0) hint.bochnerIntegralExists)) := by
  let mΩ : MeasureSpace Ω := ⟨μ⟩
  -- first get rid of the trivial case where the space is not a probability space
  by_cases h : ∀ᵐ ω, X 0 ω = 0
  · have I : ∀ᵐ ω, ∀ i, X i ω = 0 := by
      rw [ae_all_iff]
      intro i
      exact (hident i).symm.ae_snd (p := fun x ↦ x = 0) measurableSet_eq h
    filter_upwards [I] with ω hω
    simpa [hω] using! (integral_eq_zero_of_ae h).symm
  have : IsProbabilityMeasure μ :=
    hint.isProbabilityMeasure_of_indepFun (X 0) (X 1) h (hindep zero_ne_one)
  -- then consider separately the positive and the negative part, and apply the result
  -- for nonnegative functions to them.
  let pos : ℝ → ℝ := fun x => max x 0
  let neg : ℝ → ℝ := fun x => max (-x) 0
  have posm : Measurable pos := measurable_id'.max measurable_const
  have negm : Measurable neg := measurable_id'.neg.max measurable_const
  have A : ∀ᵐ ω, Tendsto (fun n : ℕ ↦ (∑ i ∈ range (n + 1), (pos ∘ X i) ω) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 (integral μ (pos ∘ X 0) hint.pos_part.bochnerIntegralExists)) :=
    strong_law_aux7 _ hint.pos_part (fun i j hij => (hindep hij).comp posm posm)
      (fun i => (hident i).comp posm) fun i ω => le_max_right _ _
  have B : ∀ᵐ ω, Tendsto (fun n : ℕ ↦ (∑ i ∈ range (n + 1), (neg ∘ X i) ω) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 (integral μ (neg ∘ X 0) hint.neg_part.bochnerIntegralExists)) :=
    strong_law_aux7 _ hint.neg_part (fun i j hij => (hindep hij).comp negm negm)
      (fun i => (hident i).comp negm) fun i ω => le_max_right _ _
  filter_upwards [A, B] with ω hωpos hωneg
  convert! hωpos.sub hωneg using 2
  · simp only [pos, neg, ← sub_div, ← sum_sub_distrib, max_zero_sub_max_neg_zero_eq_self,
      Function.comp_apply]
  · have he : HasBochnerIntegral (X 0)
        (integral μ (pos ∘ X 0) hint.pos_part.bochnerIntegralExists -
          integral μ (neg ∘ X 0) hint.neg_part.bochnerIntegralExists) μ := by
      refine ((hasBochnerIntegral_integral hint.pos_part.bochnerIntegralExists).sub
        (hasBochnerIntegral_integral hint.neg_part.bochnerIntegralExists)).congr ?_
      exact .of_forall fun x ↦ max_zero_sub_max_neg_zero_eq_self _
    exact he.integral_eq

end StrongLawAeReal

section StrongLawVectorSpace

variable {Ω : Type*} {mΩ : SigmaAlgebra Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SigmaAlgebra E]

open Set TopologicalSpace

/-- Preliminary lemma for the strong law of large numbers for vector-valued random variables:
the composition of the random variables with a simple function satisfies the strong law of large
numbers. -/
lemma strong_law_ae_simpleFunc_comp (X : ℕ → Ω → E) (h' : Measurable (X 0))
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on X))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) (φ : SimpleFunc E E) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • (∑ i ∈ range (n + 1), φ (X i ω))) atTop
        (𝓝 (integral μ (φ ∘ X 0)
          (φ.comp (X 0) h').integrable_of_isFiniteMeasure.bochnerIntegralExists)) := by
  -- this follows from the one-dimensional version when `φ` takes a single value, and is then
  -- extended to the general case by linearity.
  refine SimpleFunc.induction (motive := fun ψ ↦ ∀ᵐ ω ∂μ,
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • (∑ i ∈ range (n + 1), ψ (X i ω))) atTop
      (𝓝 (integral μ (ψ ∘ X 0)
        (ψ.comp (X 0) h').integrable_of_isFiniteMeasure.bochnerIntegralExists))) ?_ ?_ φ
  · intro c s hs
    simp only [SimpleFunc.const_zero, SimpleFunc.coe_piecewise, SimpleFunc.coe_const,
      SimpleFunc.coe_zero, piecewise_eq_indicator]
    let F : E → ℝ := indicator s 1
    have F_meas : Measurable F := (measurable_indicator_const_iff 1).2 hs
    let Y : ℕ → Ω → ℝ := fun n ↦ F ∘ (X n)
    have hY : Integrable (Y 0) μ :=
      SimpleFunc.integrable_of_isFiniteMeasure
        ((SimpleFunc.piecewise s hs (SimpleFunc.const _ (1 : ℝ))
          (SimpleFunc.const _ (0 : ℝ))).comp (X 0) h')
    have : ∀ᵐ (ω : Ω) ∂μ,
        Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ range (n + 1), Y i ω)
          atTop (𝓝 (integral μ (Y 0) hY.bochnerIntegralExists)) := by
      simp only [smul_eq_mul, ← div_eq_inv_mul₀]
      apply strong_law_ae_real
      · exact hY
      · exact fun i j hij ↦ IndepFun.comp (hindep hij) F_meas F_meas
      · exact fun i ↦ (hident i).comp F_meas
    filter_upwards [this] with ω hω
    have I : indicator s (Function.const E c) = (fun x ↦ (indicator s (1 : E → ℝ) x) • c) := by
      ext
      rw [← indicator_smul_const_apply]
      congr! 1
      ext
      simp
    have hi : HasBochnerIntegral ((indicator s (Function.const E c)) ∘ X 0)
        ((integral μ (Y 0) hY.bochnerIntegralExists) • c) μ := by
      rw [I]
      exact (integral_eq_iff_hasBochnerIntegral _).mp (integral_smul_const (Y 0) c hY)
    rw [hi.integral_eq, I]
    convert! Tendsto.smul_const hω c using 1
    simp [F, Y, ← sum_smul, smul_smul]
  · rintro φ ψ - hφ hψ
    filter_upwards [hφ, hψ] with ω hωφ hωψ
    convert! hωφ.add hωψ using 1
    · simp [sum_add_distrib]
    · exact congrArg nhds ((hasBochnerIntegral_integral
        (φ.comp (X 0) h').integrable_of_isFiniteMeasure.bochnerIntegralExists).add
          (hasBochnerIntegral_integral
            (ψ.comp (X 0) h').integrable_of_isFiniteMeasure.bochnerIntegralExists)).integral_eq

variable [BorelSpace E]

/-- Preliminary lemma for the strong law of large numbers for vector-valued random variables,
assuming measurability in addition to integrability. This is weakened to ae measurability in
the full version `ProbabilityTheory.strong_law_ae`. -/
lemma strong_law_ae_of_measurable
    (X : ℕ → Ω → E) (hint : Integrable (X 0) μ) (h' : StronglyMeasurable (X 0))
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on X))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ range (n + 1), X i ω)
        atTop (𝓝 (integral μ (X 0) hint.bochnerIntegralExists)) := by
  /- Choose a simple function `φ` such that `φ (X 0)` approximates well enough `X 0` -- this is
  possible as `X 0` is strongly measurable. Then `φ (X n)` approximates well `X n`.
  Then the strong law for `φ (X n)` implies the strong law for `X n`, up to a small
  error controlled by `n⁻¹ ∑_{i=0}^{n-1} ‖X i - φ (X i)‖`. This one is also controlled thanks
  to the one-dimensional law of large numbers: it converges ae to `𝔼[‖X 0 - φ (X 0)‖]`, which
  is arbitrarily small for well-chosen `φ`. -/
  let s : Set E := Set.range (X 0) ∪ {0}
  have zero_s : 0 ∈ s := by simp [s]
  have : SeparableSpace s := h'.separableSpace_range_union_singleton
  have : Nonempty s := ⟨0, zero_s⟩
  -- sequence of approximating simple functions.
  let φ : ℕ → SimpleFunc E E :=
    SimpleFunc.nearestPt (fun k => Nat.casesOn k 0 ((↑) ∘ denseSeq s) : ℕ → E)
  let Y : ℕ → ℕ → Ω → E := fun k i ↦ (φ k) ∘ (X i)
  -- strong law for `φ (X n)`
  have hi (k : ℕ) : Integrable (Y k 0) μ :=
    ((φ k).comp (X 0) h'.measurable).integrable_of_isFiniteMeasure
  have hd (k : ℕ) : Integrable (X 0 - Y k 0) μ := hint.sub (hi k)
  let mY k := integral μ _ (hi k).bochnerIntegralExists
  let mX := integral μ (X 0) hint.bochnerIntegralExists
  have A : ∀ᵐ ω ∂μ, ∀ k,
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ range (n + 1), Y k i ω)
        atTop (𝓝 (mY k)) :=
    ae_all_iff.2 (fun k ↦ strong_law_ae_simpleFunc_comp X h'.measurable hindep hident (φ k))
  -- strong law for the error `‖X i - φ (X i)‖`
  have B : ∀ᵐ ω ∂μ, ∀ k,
      Tendsto (fun n : ℕ ↦ (∑ i ∈ range (n + 1), ‖(X i - Y k i) ω‖) / ((n + 1 : ℕ) : ℝ))
        atTop (𝓝 (integral μ _ (hd k).norm.bochnerIntegralExists)) := by
    apply ae_all_iff.2 (fun k ↦ ?_)
    let G : ℕ → E → ℝ := fun k x ↦ ‖x - φ k x‖
    have G_meas : ∀ k, Measurable (G k) :=
      fun k ↦ (measurable_id.sub_stronglyMeasurable (φ k).stronglyMeasurable).norm
    have I : ∀ k i, (fun ω ↦ ‖(X i - Y k i) ω‖) = (G k) ∘ (X i) := fun k i ↦ rfl
    apply strong_law_ae_real (fun i ω ↦ ‖(X i - Y k i) ω‖)
    · exact (hint.sub ((φ k).comp (X 0) h'.measurable).integrable_of_isFiniteMeasure).norm
    · unfold Function.onFun
      simp_rw [I]
      intro i j hij
      exact (hindep hij).comp (G_meas k) (G_meas k)
    · intro i
      simp_rw [I]
      apply (hident i).comp (G_meas k)
  -- check that, when both convergences above hold, then the strong law is satisfied
  filter_upwards [A, B] with ω hω h'ω
  rw [tendsto_iff_norm_sub_tendsto_zero, tendsto_order]
  refine ⟨fun c hc ↦ Eventually.of_forall (fun n ↦ hc.trans_le (norm_nonneg _)), ?_⟩
  -- start with some positive `ε` (the desired precision), and fix `δ` with `3 δ < ε`.
  intro ε (εpos : 0 < ε)
  obtain ⟨δ, δpos, hδ⟩ : ∃ δ, 0 < δ ∧ δ + δ + δ < ε := ⟨ε/4, by positivity, by linarith⟩
  -- choose `k` large enough so that `φₖ (X 0)` approximates well enough `X 0`, up to the
  -- precision `δ`.
  obtain ⟨k, hk⟩ : ∃ k, integral μ _ (hd k).norm.bochnerIntegralExists < δ := by
    have ht : Tendsto (fun k ↦ integral μ _ (hd k).norm.bochnerIntegralExists) atTop (𝓝 0) := by
      have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (SimpleFunc.tendsto_approxOn_range_L1_enorm h'.measurable hint)
      rw [ENNReal.toReal_zero] at h
      refine h.congr fun k ↦ ?_
      rw [integral_norm_eq_lintegral_enorm (hd k)]
      apply congrArg ENNReal.toReal
      refine lintegral_congr_ae (.of_forall fun x ↦ ?_)
      exact enorm_sub_rev _ _
    exact ((tendsto_order.1 ht).2 δ δpos).exists
  have : ‖mY k - mX‖ < δ := by
    dsimp only [mY, mX]
    rw [norm_sub_rev, ← integral_sub hint.bochnerIntegralExists (hi k).bochnerIntegralExists]
    exact (norm_integral_le_integral_norm _ (hd k).bochnerIntegralExists).trans_lt hk
  -- consider `n` large enough for which the above convergences have taken place within `δ`.
  have I : ∀ᶠ n in atTop, (∑ i ∈ range (n + 1), ‖(X i - Y k i) ω‖) / ((n + 1 : ℕ) : ℝ) < δ :=
    (tendsto_order.1 (h'ω k)).2 δ hk
  have J : ∀ᶠ (n : ℕ) in atTop,
      ‖((n + 1 : ℕ) : ℝ)⁻¹ • (∑ i ∈ range (n + 1), Y k i ω) - mY k‖ < δ := by
    specialize hω k
    rw [tendsto_iff_norm_sub_tendsto_zero] at hω
    exact (tendsto_order.1 hω).2 δ δpos
  filter_upwards [I, J] with n hn h'n
  -- at such an `n`, the strong law is realized up to `ε`.
  calc
  ‖((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ Finset.range (n + 1), X i ω - mX‖
    = ‖((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ Finset.range (n + 1), (X i ω - Y k i ω) +
        (((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ Finset.range (n + 1), Y k i ω - mY k) +
        (mY k - mX)‖ := by
      congr
      simp only [sum_sub_distrib, smul_sub]
      abel
  _ ≤ ‖((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ Finset.range (n + 1), (X i ω - Y k i ω)‖ +
        ‖((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ Finset.range (n + 1), Y k i ω - mY k‖ +
        ‖mY k - mX‖ :=
      norm_add₃_le
  _ ≤ (∑ i ∈ Finset.range (n + 1), ‖X i ω - Y k i ω‖) / ((n + 1 : ℕ) : ℝ) + δ + δ := by
      gcongr
      simp only [norm_smul, norm_inv, RCLike.norm_natCast,
        div_eq_inv_mul₀]
      gcongr
      exact norm_sum_le _ _
  _ ≤ δ + δ + δ := by
      gcongr
      exact hn.le
  _ < ε := hδ

omit [IsProbabilityMeasure μ] in
/-- **Strong law of large numbers**, almost sure version: if `X n` is a sequence of independent
identically distributed integrable random variables taking values in a Banach space,
then `n⁻¹ • ∑ i ∈ range n, X i` converges almost surely to `𝔼[X 0]`. We give here the strong
version, due to Etemadi, that only requires pairwise independence. -/
theorem strong_law_ae (X : ℕ → Ω → E) (hint : Integrable (X 0) μ)
    (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on X))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ range (n + 1), X i ω)
        atTop (𝓝 (integral μ (X 0) hint.bochnerIntegralExists)) := by
  -- First exclude the trivial case where the space is not a probability space
  by_cases h : ∀ᵐ ω ∂μ, X 0 ω = 0
  · have I : ∀ᵐ ω ∂μ, ∀ i, X i ω = 0 := by
      rw [ae_all_iff]
      intro i
      exact (hident i).symm.ae_snd (p := fun x ↦ x = 0) measurableSet_eq h
    filter_upwards [I] with ω hω
    simpa [hω] using (integral_eq_zero_of_ae h).symm
  have : IsProbabilityMeasure μ :=
    hint.isProbabilityMeasure_of_indepFun (X 0) (X 1) h (hindep zero_ne_one)
  -- we reduce to the case of strongly measurable random variables, by using `Y i` which is strongly
  -- measurable and ae equal to `X i`.
  have A : ∀ i, Integrable (X i) μ := fun i ↦ (hident i).integrable_iff.2 hint
  let Y : ℕ → Ω → E := fun i ↦ (A i).1.mk (X i)
  have B : ∀ᵐ ω ∂μ, ∀ n, X n ω = Y n ω :=
    ae_all_iff.2 (fun i ↦ AEStronglyMeasurable.ae_eq_mk (A i).1)
  have Yint : Integrable (Y 0) μ := Integrable.congr hint (AEStronglyMeasurable.ae_eq_mk (A 0).1)
  have C : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ range (n + 1), Y i ω)
        atTop (𝓝 (integral μ (Y 0) Yint.bochnerIntegralExists)) := by
    apply strong_law_ae_of_measurable Y Yint ((A 0).1.stronglyMeasurable_mk)
      (fun i j hij ↦ IndepFun.congr (hindep hij) (A i).1.ae_eq_mk (A j).1.ae_eq_mk)
      (fun i ↦ ((A i).1.identDistrib_mk.symm.trans (hident i)).trans (A 0).1.identDistrib_mk)
  filter_upwards [B, C] with ω h₁ h₂
  have : integral μ (X 0) hint.bochnerIntegralExists =
      integral μ (Y 0) Yint.bochnerIntegralExists :=
    integral_congr_ae (AEStronglyMeasurable.ae_eq_mk (A 0).1) hint.bochnerIntegralExists
  rw [this]
  apply Tendsto.congr (fun n ↦ ?_) h₂
  congr with i
  exact (h₁ i).symm

end StrongLawVectorSpace

section StrongLawLp

variable {Ω : Type*} {mΩ : SigmaAlgebra Ω} {μ : Measure Ω}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [SigmaAlgebra E] [BorelSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- A nonzero variable in a finite-exponent `Lᵖ` space which is independent of another
variable forces the ambient measure to be a probability measure. The zero case is integrable
for any measure. -/
theorem _root_.MeasureTheory.MemLp.integrable_of_indepFun {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≠ ∞) {X Y : Ω → E}
    (hX : MemLp X p μ) (hXY : X ⟂ᵢ[μ] Y) : Integrable X μ := by
  by_cases h : X =ᵐ[μ] 0
  · exact (integrable_zero _ _ _).congr h.symm
  have : IsProbabilityMeasure μ := MemLp.isProbabilityMeasure_of_indepFun X Y
    (zero_lt_one.trans_le hp).ne' hp' hX h hXY
  exact hX.integrable hp

/-- **Strong law of large numbers**, Lᵖ version: if `X n` is a sequence of independent
identically distributed random variables in Lᵖ, then `n⁻¹ • ∑ i ∈ range n, X i`
converges in `Lᵖ` to `𝔼[X 0]`. -/
theorem strong_law_Lp {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) (X : ℕ → Ω → E)
    (hℒp : MemLp (X 0) p μ) (hindep : Pairwise ((· ⟂ᵢ[μ] ·) on X))
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    Tendsto
      (fun n : ℕ ↦ eLpNorm
        (fun ω ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • (∑ i ∈ range (n + 1), X i ω) -
          integral μ (X 0) (hℒp.integrable_of_indepFun hp hp'
            (hindep zero_ne_one)).bochnerIntegralExists) p μ)
      atTop (𝓝 0) := by
  -- First exclude the trivial case where the space is not a probability space
  by_cases h : ∀ᵐ ω ∂μ, X 0 ω = 0
  · have I : ∀ᵐ ω ∂μ, ∀ i, X i ω = 0 := by
      rw [ae_all_iff]
      intro i
      exact (hident i).symm.ae_snd (p := fun x ↦ x = 0) measurableSet_eq h
    have A (n : ℕ) :
        eLpNorm (fun ω ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • (∑ i ∈ range (n + 1), X i ω) -
          integral μ (X 0) (hℒp.integrable_of_indepFun hp hp'
            (hindep zero_ne_one)).bochnerIntegralExists)
          p μ = 0 := by
      simp only [integral_eq_zero_of_ae h, sub_zero]
      apply eLpNorm_eq_zero_of_ae_zero
      filter_upwards [I] with ω hω
      simp [hω]
    simp only [A]
    exact tendsto_const_nhds
  -- Then use ae convergence and uniform integrability
  have : IsProbabilityMeasure μ := MemLp.isProbabilityMeasure_of_indepFun
    (X 0) (X 1) (zero_lt_one.trans_le hp).ne' hp' hℒp h (hindep zero_ne_one)
  have hmeas : ∀ i, AEStronglyMeasurable (X i) μ := fun i =>
    (hident i).aestronglyMeasurable_iff.2 hℒp.1
  have hint : Integrable (X 0) μ := hℒp.integrable hp
  have havg (n : ℕ) :
      AEStronglyMeasurable (fun ω => ((n + 1 : ℕ) : ℝ)⁻¹ • (∑ i ∈ range (n + 1), X i ω)) μ :=
    AEStronglyMeasurable.const_smul (aestronglyMeasurable_fun_sum _ fun i _ => hmeas i) _
  refine tendsto_Lp_finite_of_tendstoInMeasure hp hp' havg (memLp_const _) ?_
    (tendstoInMeasure_of_tendsto_ae havg (strong_law_ae _ hint hindep hident))
  rw [(_ : (fun (n : ℕ) ω => ((n + 1 : ℕ) : ℝ)⁻¹ • (∑ i ∈ range (n + 1), X i ω))
            = fun (n : ℕ) => ((n + 1 : ℕ) : ℝ)⁻¹ • (∑ i ∈ range (n + 1), X i))]
  · apply UniformIntegrable.unifIntegrable
    apply uniformIntegrable_average hp
    exact MemLp.uniformIntegrable_of_identDistrib hp hp' hℒp hident
  · ext n ω
    simp only [Pi.smul_apply, Finset.sum_apply]

end StrongLawLp

end ProbabilityTheory
