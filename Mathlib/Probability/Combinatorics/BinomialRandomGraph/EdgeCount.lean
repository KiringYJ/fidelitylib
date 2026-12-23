/-
Copyright (c) 2026 Yi-Jing Tseng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies, Yi-Jing Tseng
-/
module

public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.Distributions.Binomial
import Mathlib.MeasureTheory.SigmaAlgebra.NCard

/-! # Number of edges in a binomial random graph -/

public section

open MeasureTheory Measure ProbabilityTheory unitInterval

namespace SimpleGraph
variable {V : Type*} {p : I} [Finite V]

/-- The edge count in a binomial random graph has the binomial law with one trial
for each unordered pair of distinct vertices. -/
theorem binomialRandom_map_ncard_edgeSet :
    (G(V, p).map fun G ↦ G.edgeSet.ncard) = Bin((Nat.card V).choose 2, p) := by
  classical
  cases nonempty_fintype V
  have hc : (Sym2.diagSetᶜ : Set (Sym2 V)).ncard = (Nat.card V).choose 2 := by
    rw [Nat.card_eq_fintype_card, ← Sym2.card_diagSet_compl, Fintype.card_eq_nat_card,
      ← Nat.card_coe_set_eq]
  refine (map_congr_measure (g := fun G : SimpleGraph V ↦ G.edgeSet.ncard)
    (binomialRandom_eq_map V p) (by fun_prop) (by fun_prop)).trans ?_
  rw [map_map]
  refine Eq.trans (map_congr (g := Set.ncard) ?_) ?_
  · filter_upwards [setBernoulli_ae_subset] with s hs
    simp only [Function.comp_apply, edgeSet_fromEdgeSet, sdiff_eq_left.mpr
      (Set.subset_compl_iff_disjoint_right.mp hs)]
  · refine ext_of_measureReal_singleton fun n ↦ ?_
    rw [map_ncard_setBernoulli_real_singleton (Set.toFinite _), hc, binomial_real_singleton]

/-- The probability that a binomial random graph has exactly `n` edges. -/
theorem binomialRandom_map_ncard_edgeSet_singleton (n : ℕ) :
    (G(V, p).map fun G ↦ G.edgeSet.ncard) {n} = ((Nat.card V).choose 2).choose n * toNNReal p ^ n *
      toNNReal (σ p) ^ ((Nat.card V).choose 2 ∸ n) := by
  rw [binomialRandom_map_ncard_edgeSet, binomial_singleton]
  apply ENNReal.toReal_eq_toReal_iff' (by simp) (by finiteness) |>.mp
  simp [ENNReal.toReal_ofReal binomial_nonneg]

end SimpleGraph
