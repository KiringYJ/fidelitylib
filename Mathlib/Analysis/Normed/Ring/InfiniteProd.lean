/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Infinite products in normed rings

This file proves a dominated convergence theorem for infinite products of terms of the form
`(1 + f n k)` in a complete normed commutative ring, by reducing to the additive version
(Tannery's theorem) via the formal expansion `∏ (1 + f i) = ∑ₛ ∏ᵢ∈ₛ f i`.

## Main results

* `tendsto_tprod_one_add_of_dominated_convergence`: if `f n k → g k` pointwise and
  `‖f n k‖ ≤ bound k` eventually with `bound` summable, then
  `∏' k, (1 + f n k) → ∏' k, (1 + g k)`.
-/

open Filter

open scoped Topology

variable {α R β : Type*} [NormedCommRing R] [NormOneClass R] [CompleteSpace R] {g : β → R}
  {bound : β → ℝ}

/-- Dominated convergence for infinite products: if `f n k → g k` for all `k` and
`‖f n k‖ ≤ bound k` eventually with `bound` summable,
then `∏' k, (1 + f n k) → ∏' k, (1 + g k)`. -/
public theorem tendsto_tprod_one_add_of_dominated_convergence {𝓕 : Filter α} {f : α → β → R}
    (h_sum : Summable bound) (hab : ∀ k, Tendsto (f · k) 𝓕 (𝓝 (g k)))
    (h_bound : ∀ᶠ n in 𝓕, ∀ k, ‖f n k‖ ≤ bound k)
    {F : α → R} (hf : ∀ᶠ n in 𝓕, HasProd (fun k ↦ 1 + f n k) (F n))
    {b : R} (hg : HasProd (fun k ↦ 1 + g k) b) :
    Tendsto F 𝓕 (𝓝 b) := by
  rcases eq_or_neBot 𝓕 with rfl | _
  · simp
  have h_bound_g (k) : ‖g k‖ ≤ bound k :=
    le_of_tendsto ((hab k).norm) (h_bound.mono fun n hn ↦ hn k)
  have hsum_g : Summable (‖g ·‖) := h_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_bound_g
  have hsum {a : β → R} {v : R} (ha : Summable (‖a ·‖))
      (hv : HasProd (fun k ↦ 1 + a k) v) :
      HasSum (fun s : Finset β ↦ ∏ i ∈ s, a i) v := by
    have hs := (summable_finsetProd_of_summable_norm ha).hasSum
    rw [← (hasProd_one_add_of_hasSum_prod hs).unique hv]
    exact hs
  refine tendsto_tsum_of_dominated_convergence (f := fun n s ↦ ∏ i ∈ s, f n i)
    (summable_finsetProd_of_summable_nonneg
      (fun i ↦ (norm_nonneg (g i)).trans (h_bound_g i)) h_sum)
    (tendsto_finsetProd · fun i _ ↦ hab i)
    (h_bound.mono fun n hn s ↦ (Finset.norm_prod_le s (f n)).trans
      (Finset.prod_le_prod₀ (by grind) (by grind))) ?_ (hsum hsum_g hg)
  filter_upwards [h_bound, hf] with n hn hfn
  exact hsum (h_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hn) hfn
