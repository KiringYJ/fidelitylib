/-
Copyright (c) 2025 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies, Yi-Jing Tseng
-/
module

public import Mathlib.Geometry.Convex.Cone.Basic
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Group.Pointwise

/-! # The convex cone hull of an open set -/

public section

open Set Pointwise

namespace ConvexCone

/-- The interior of the cone hull is itself a cone and contains the open generators.

The topology must be compatible with the scalar action. For example, let `𝕜` be an ordered field
with `t` larger than every rational and topologize its additive group by declaring unions of
cosets of `ℚ` open. The open coset `t + ℚ` generates the strictly positive cone. Every
open set containing `1` contains its coset `1 + ℚ = ℚ`, so it also contains `0`. -/
theorem isOpen_hull {𝕜 E : Type*} [DivisionSemiring 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [MulAction 𝕜 E] [TopologicalSpace E] [SeparatelyContinuousAdd E]
    [ContinuousConstSMul 𝕜 E] {s : Set E} (hs : IsOpen s) : IsOpen (hull 𝕜 s : Set E) := by
  let C := hull 𝕜 s
  let D : ConvexCone 𝕜 E :=
    { carrier := interior (C : Set E)
      smul_mem' := by
        intro c hc x hx
        have hsub : c • (C : Set E) ⊆ C := by
          rintro _ ⟨y, hy, rfl⟩
          exact C.smul_mem hc hy
        apply interior_mono hsub
        rw [interior_smul₀ hc.ne']
        exact ⟨x, hx, rfl⟩
      add_mem' := by
        intro x hx y hy
        have hsub : (C : Set E) + (C : Set E) ⊆ C := by
          rintro _ ⟨u, hu, v, hv, rfl⟩
          exact C.add_mem hu hv
        exact interior_mono hsub (subset_interior_add (add_mem_add hx hy)) }
  exact subset_interior_iff_isOpen.mp <|
    hull_min (C := D) (hs.subset_interior_iff.mpr subset_hull)

end ConvexCone
