/-
Copyright (c) 2025 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

/-!
# Differentiability of sum of functions

We prove some `HasSumUniformlyOn` versions of theorems from
`Mathlib.Analysis.NormedSpace.FunctionSeries`.

We also prove `hasSum_derivWithin` which states that the derivative of a series of functions
is the sum of the derivatives, under suitable conditions we also prove an `iteratedDerivWithin`
version.

-/

public section

open Set TopologicalSpace Filter

open scoped Topology NNReal

section UniformlyOn

variable {α β F : Type*} [NormedAddCommGroup F] [CompleteSpace F] {u : α → ℝ}

theorem HasSumUniformlyOn.of_norm_le_summable {f : α → β → F} (hu : Summable u) {s : Set β}
    (hfu : ∀ n x, x ∈ s → ‖f n x‖ ≤ u n)
    {g : β → F} (hg : ∀ x ∈ s, HasSum (fun n ↦ f n x) (g x)) :
    HasSumUniformlyOn f g s :=
  hasSumUniformlyOn_iff_tendstoUniformlyOn.mpr (tendstoUniformlyOn_tsum hu hfu hg)

theorem HasSumUniformlyOn.of_norm_le_summable_eventually {ι : Type*} {f : ι → β → F} {u : ι → ℝ}
    (hu : Summable u) {s : Set β} (hfu : ∀ᶠ n in cofinite, ∀ x ∈ s, ‖f n x‖ ≤ u n)
    {g : β → F} (hg : ∀ x ∈ s, HasSum (fun n ↦ f n x) (g x)) :
    HasSumUniformlyOn f g s :=
  hasSumUniformlyOn_iff_tendstoUniformlyOn.mpr
    (tendstoUniformlyOn_tsum_of_cofinite_eventually hu hfu hg)

lemma SummableLocallyUniformlyOn.of_locally_bounded_eventually [TopologicalSpace β]
    [LocallyCompactSpace β] {f : α → β → F} {s : Set β} (hs : IsOpen s)
    (hu : ∀ K ⊆ s, IsCompact K → ∃ u : α → ℝ, Summable u ∧
    ∀ᶠ n in cofinite, ∀ k ∈ K, ‖f n k‖ ≤ u n) : SummableLocallyUniformlyOn f s := by
  classical
  have hp (x : β) (hx : x ∈ s) : ∃ a, HasSum (fun n ↦ f n x) a := by
    obtain ⟨u, hsum, hbound⟩ := hu {x} (singleton_subset_iff.mpr hx) isCompact_singleton
    exact Summable.of_norm_bounded_eventually hsum <|
      hbound.mono fun _ hn ↦ hn x (mem_singleton x)
  choose! g hg using hp
  refine ⟨g, ?_⟩
  rw [hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn,
    tendstoLocallyUniformlyOn_iff_forall_isCompact hs]
  intro K hK hKc
  obtain ⟨u, hu1, hu2⟩ := hu K hK hKc
  exact tendstoUniformlyOn_tsum_of_cofinite_eventually hu1 hu2 fun y hy ↦ hg y (hK hy)

lemma SummableLocallyUniformlyOn_of_locally_bounded [TopologicalSpace β] [LocallyCompactSpace β]
    {f : α → β → F} {s : Set β} (hs : IsOpen s)
    (hu : ∀ K ⊆ s, IsCompact K → ∃ u : α → ℝ, Summable u ∧ ∀ n, ∀ k ∈ K, ‖f n k‖ ≤ u n) :
    SummableLocallyUniformlyOn f s := by
  apply SummableLocallyUniformlyOn.of_locally_bounded_eventually hs
  intro K hK hKc
  obtain ⟨u, hu1, hu2⟩ := hu K hK hKc
  exact ⟨u, hu1, by filter_upwards using hu2⟩

end UniformlyOn

variable {ι 𝕜 F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {s : Set 𝕜}

set_option maxHeartbeats 500000 in
-- Comparing the pointwise HasSum limits with the finite-sum derivative net exceeds 200k.
/-- If a series has sum `g` on an open set and the derivative series converges locally
uniformly there, the derivative series has sum `derivWithin g s x` at each point of the set. -/
theorem hasSum_derivWithin {f : ι → 𝕜 → F} {g : 𝕜 → F} (hs : IsOpen s) {x : 𝕜} (hx : x ∈ s)
    (hf : ∀ y ∈ s, HasSum (fun n ↦ f n y) (g y))
    (h : SummableLocallyUniformlyOn (fun n ↦ (derivWithin (fun z ↦ f n z) s)) s)
    (hf2 : ∀ n r, r ∈ s → DifferentiableAt 𝕜 (f n) r) :
    HasSum (fun n ↦ derivWithin (f n) s x) (derivWithin g s x) := by
  obtain ⟨d, hd⟩ := h
  suffices derivWithin g s x = d x by rw [this]; exact hd.hasSum hx
  apply HasDerivWithinAt.derivWithin ?_ (hs.uniqueDiffWithinAt hx)
  apply HasDerivAt.hasDerivWithinAt
  have hfg (y : 𝕜) (hy : y ∈ s) :
      Tendsto (fun t : Finset ι ↦ ∑ i ∈ t, f i y) atTop (nhds (g y)) := by
    simpa only [HasSum, SummationFilter.unconditional_filter] using hf y hy
  apply hasDerivAt_of_tendstoLocallyUniformlyOn hs
    (hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp hd) _ hfg hx
    (f := fun n : Finset ι ↦ fun a ↦ ∑ i ∈ n, f i a)
    (f' := fun n : Finset ι ↦ fun a ↦ ∑ i ∈ n, derivWithin (fun z ↦ f i z) s a)
  · filter_upwards with t r hr using HasDerivAt.fun_sum
      (fun q hq ↦ ((hf2 q r hr).differentiableWithinAt.hasDerivWithinAt.hasDerivAt)
      (hs.mem_nhds hr))

/-- If a sequence of functions `fₙ` is such that `∑ fₙ (z)` is summable for each `z` in an
open set `s`, and for each `1 ≤ k ≤ m`, the series of `k`-th iterated derivatives
`∑ (iteratedDerivWithin k fₙ s) (z)`
is summable locally uniformly on `s`, and each `fₙ` is `m`-times differentiable, then the `m`-th
iterated derivative of the sum is the sum of the `m`-th iterated derivatives. -/
theorem hasSum_iteratedDerivWithin {f : ι → 𝕜 → F} {g : 𝕜 → F} (m : ℕ) (hs : IsOpen s)
    {x : 𝕜} (hx : x ∈ s) (hsum : ∀ t ∈ s, HasSum (fun n : ι ↦ f n t) (g t))
    (h : ∀ k, 1 ≤ k → k ≤ m → SummableLocallyUniformlyOn
      (fun n ↦ (iteratedDerivWithin k (fun z ↦ f n z) s)) s)
    (hf2 : ∀ n k r, k ≤ m → r ∈ s →
      DifferentiableAt 𝕜 (iteratedDerivWithin k (fun z ↦ f n z) s) r) :
    HasSum (fun n ↦ iteratedDerivWithin m (f n) s x) (iteratedDerivWithin m g s x) := by
  induction m generalizing x with
  | zero => simpa using hsum x hx
  | succ m hm =>
    simp_rw [iteratedDerivWithin_succ]
    refine hasSum_derivWithin (f := fun n ↦ iteratedDerivWithin m (f n) s)
      (g := iteratedDerivWithin m g s) hs hx (fun t ht ↦ hm ht
      (fun k hk1 hkm ↦ h k hk1 (by lia)) (fun k r e hr he ↦ hf2 k r e (by lia) he)) ?_
      (fun n r hr ↦ hf2 n m r (by lia) hr)
    exact SummableLocallyUniformlyOn_congr
      (fun _ _ _ ↦ by rw [iteratedDerivWithin_succ]) (h (m + 1) (by lia) (by lia))

theorem summable_of_summableLocallyUniformlyOn_succ {β : Type*} [TopologicalSpace β]
    {f : ℕ → ι → β → F}
    (hsum : ∀ x, Summable fun i ↦ f 0 i x)
    (hlocal : ∀ k, SummableLocallyUniformlyOn (f (k + 1)) (univ : Set β))
    (k : ℕ) (x : β) : Summable (fun i ↦ f k i x) := by
  cases k with
  | zero => exact hsum x
  | succ k => exact (hlocal k).summable (mem_univ x)

/-- A series on an open scalar domain has the iterated derivatives obtained by summing a family
of successive derivatives, provided the original series is pointwise summable and each
derivative series is locally uniformly summable. -/
theorem hasIteratedDerivAt_tsum_subtype {f : ℕ → ι → s → F} (hs : IsOpen s)
    (hderiv : ∀ k i x, HasDerivAt (f k i) (f (k + 1) i x) x Subtype.val)
    (hsum : ∀ x, Summable fun i ↦ f 0 i x)
    (hlocal : ∀ k, SummableLocallyUniformlyOn (f (k + 1)) (univ : Set s))
    (k : ℕ) (x : s) :
    HasIteratedDerivAt k (fun y : s ↦ tsum _ _ (hsum y).hasUniqueSum)
      (tsum _ _ (summable_of_summableLocallyUniformlyOn_succ hsum hlocal k x).hasUniqueSum)
      x Subtype.val := by
  classical
  let g (k : ℕ) (i : ι) : 𝕜 → F := Function.extend Subtype.val (f k i) 0
  have hagree (k : ℕ) (i : ι) (y : s) : g k i y.val = f k i y :=
    Subtype.val_injective.extend_apply _ _ _
  let H (k : ℕ) (x : s) :=
    tsum _ _ (summable_of_summableLocallyUniformlyOn_succ hsum hlocal k x).hasUniqueSum
  let G (k : ℕ) : 𝕜 → F := Function.extend Subtype.val (H k) 0
  have hG (k : ℕ) (x : s) : G k x.val = H k x := Subtype.val_injective.extend_apply _ _ _
  have hg (k : ℕ) (i : ι) (y : s) : HasDerivAt (g k i) (g (k + 1) i y.val) y.val := by
    have hy : HasFDerivAt (fun t : s ↦ g k i t.val)
        (ContinuousLinearMap.toSpanSingleton 𝕜 (f (k + 1) i y)) y Subtype.val := by
      simpa only [hagree] using (hderiv k i y).hasFDerivAt
    rw [hagree]
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      hasFDerivAt_iff_hasDerivAt.mp (hy.of_restrict (coord := id) (x := y) (hs.mem_nhds y.property))
  have hsucc (k : ℕ) (y : s) :
      HasDerivAt (H k) (H (k + 1) y) y Subtype.val := by
    have hlimit : TendstoLocallyUniformlyOn
        (fun t : Finset ι ↦ fun z : 𝕜 ↦ ∑ i ∈ t, g (k + 1) i z)
        (G (k + 1)) atTop s := by
      apply tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe.2
      simp only [hagree, hG]
      obtain ⟨u, hu⟩ := hlocal k
      apply tendstoLocallyUniformlyOn_univ.mp
      exact (hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp hu).congr_right
        (fun _ ht ↦ (hu.tsum_eqOn ht).symm)
    have h : HasDerivAt (G k) (G (k + 1) y.val) y.val :=
      hasDerivAt_of_tendstoLocallyUniformlyOn hs hlimit
        (Eventually.of_forall fun t z hz ↦ HasDerivAt.fun_sum fun i _ ↦ hg k i ⟨z, hz⟩)
        (fun z hz ↦ by
          simpa only [HasSum, SummationFilter.unconditional_filter, hagree k _ ⟨z, hz⟩,
            hG k ⟨z, hz⟩, H] using
            (summable_of_summableLocallyUniformlyOn_succ hsum hlocal k ⟨z, hz⟩).hasSum)
        y.property
    have hpull := h.hasFDerivAt.comp_tendsto (Subtype.val : s → 𝕜)
      (continuous_subtype_val.continuousAt.tendsto.prodMap (tendsto_pure_pure Subtype.val y))
    simpa only [Function.comp_def, id_eq, hG,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (hasFDerivAt_iff_hasDerivAt.mp hpull)
  have hiter (m a : ℕ) :
      HasIteratedDerivAt m (H a) (H (a + m) x) x Subtype.val := by
    induction m generalizing a with
    | zero => rfl
    | succ m ih =>
      refine ⟨H (a + 1), hsucc a x, Or.inr (.of_forall (hsucc a)), ?_⟩
      rw [show a + (m + 1) = a + 1 + m by omega]
      exact ih (a + 1)
  simpa only [Nat.zero_add, H] using hiter k 0
