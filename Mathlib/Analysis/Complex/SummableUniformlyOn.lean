/-
Copyright (c) 2025 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

/-!
# Differentiability of uniformly convergent series sums of functions

We collect some results about the differentiability of infinite sums.

-/

public section

lemma SummableLocallyUniformlyOn.differentiableOn {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : ι → ℂ → E} {s : Set ℂ}
    (hs : IsOpen s) (h : SummableLocallyUniformlyOn f s)
    (hf2 : ∀ n r, r ∈ s → DifferentiableAt ℂ (f n) r)
    {g : ℂ → E} (hg : ∀ z ∈ s, HasSum (f · z) (g z)) :
    DifferentiableOn ℂ g s := by
  have hu := h.hasSumLocallyUniformlyOn hg
  refine (hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp hu).differentiableOn ?_ hs
  filter_upwards with t r hr using
    DifferentiableWithinAt.fun_sum fun a ha ↦ (hf2 a r hr).differentiableWithinAt
