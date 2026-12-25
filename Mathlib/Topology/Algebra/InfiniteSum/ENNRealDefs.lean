/-
Copyright (c) 2024 Edward van de Meent. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Edward van de Meent, Yi-Jing Tseng
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Order.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Unconditional sums in the extended nonnegative reals

The supremum of the finite subsums is a limit even when it is infinite. This gives the
summability witness used in the definitions of outer measures and measures without importing
the uniform space structure. See `Mathlib.Topology.Algebra.InfiniteSum.ENNReal` for the sum laws.
-/

public section

open scoped ENNReal

namespace ENNReal

variable {α : Type*} {f : α → ℝ≥0∞}

protected theorem hasSum : HasSum f (⨆ s : Finset α, ∑ a ∈ s, f a) :=
  tendsto_atTop_iSup fun _ _ => Finset.sum_le_sum_of_subset

@[simp]
protected theorem summable : Summable f :=
  ⟨_, ENNReal.hasSum⟩

macro_rules | `(tactic| summability) => `(tactic| exact ENNReal.summable)

end ENNReal
