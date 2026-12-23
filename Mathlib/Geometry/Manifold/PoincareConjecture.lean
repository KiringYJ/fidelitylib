/-
Copyright (c) 2024 Junyan Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junyan Xu
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Util.Superscript

import Mathlib.Util.OpenTheorem

/-!
# Statement of the generalized Poincaré conjecture

https://en.wikipedia.org/wiki/Generalized_Poincar%C3%A9_conjecture

The topological theorem holds in all dimensions. The smooth question depends on dimension.
The exotic sphere and the exotic open subset below concern two different smooth structures.

The mathlib notation `≃ₕ` stands for a homotopy equivalence, `≃ₜ` stands for a homeomorphism,
and `≃ₘ⟮𝓡 n, 𝓡 n⟯` stands for a diffeomorphism, where `𝓡 n` is the `n`-dimensional Euclidean
space viewed as a model space.
-/

@[expose] public section

open scoped Manifold ContDiff
open Metric (sphere)

local macro:max "ℝ" noWs n:superscript(term) : term => `(EuclideanSpace ℝ (Fin $(⟨n.raw[0]⟩)))
local macro:max "𝕊" noWs n:superscript(term) : term =>
  `(sphere (0 : EuclideanSpace ℝ (Fin ($(⟨n.raw[0]⟩) + 1))) 1)

variable (M : Type*) [TopologicalSpace M]

open ContinuousMap

/-- The generalized topological Poincaré theorem. See
[Milnor, Theorem 3](https://www.maths.ed.ac.uk/~v1ranick/papers/hedrick2.pdf#page=2).

Compactness follows from the hypotheses. For positive `n`, the image of a homotopy inverse
from the sphere lies in a connected union of finitely many open ball charts. This open
manifold is second countable. If `M` were noncompact, the union would be noncompact too,
since a compact open subset of a connected Hausdorff space is the whole space. Its top
homology with mod-two coefficients would vanish, contradicting the factorization of the
homotopy inverse through it. In dimension zero both spaces are discrete. -/
@[unproved]
theorem ContinuousMap.HomotopyEquiv.nonempty_homeomorph_sphere [T2Space M]
    (n : ℕ) [ChartedSpace ℝⁿ M] : M ≃ₕ 𝕊ⁿ → Nonempty (M ≃ₜ 𝕊ⁿ) := by sorry

/-- The topological three-dimensional Poincaré theorem. Apply Moise's smoothing theorem
and Perelman's result, as in
[Milnor's account](https://www.maths.ed.ac.uk/~v1ranick/papers/hedrick2.pdf#page=2). -/
@[unproved]
theorem SimplyConnectedSpace.nonempty_homeomorph_sphere_three
    [T2Space M] [ChartedSpace ℝ³ M] [SimplyConnectedSpace M] [CompactSpace M] :
    Nonempty (M ≃ₜ 𝕊³) := by sorry

/-- Perelman's smooth three-dimensional Poincaré theorem. See
[Morgan–Tian, Corollary 0.2(a)](https://www.claymath.org/wp-content/uploads/2022/03/Ricci-pdf.pdf).
-/
@[unproved]
theorem SimplyConnectedSpace.nonempty_sdiffeomorph_sphere_three
    [T2Space M] [ChartedSpace ℝ³ M] [IsManifold (𝓡 3) ∞ M]
    [SimplyConnectedSpace M] [CompactSpace M] :
    Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ 𝕊³) := by sorry

/-- An exotic seven-sphere exists. See
[Milnor, Theorem 3](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/exotic.pdf). -/
@[unproved]
theorem exists_homeomorph_isEmpty_diffeomorph_sphere_seven :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace ℝ⁷ M)
      (_ : IsManifold (𝓡 7) ∞ M) (_homeo : M ≃ₜ 𝕊⁷),
      IsEmpty (M ≃ₘ⟮𝓡 7, 𝓡 7⟯ 𝕊⁷) := by sorry

/-- A small exotic four-space exists as an open subset of standard four-space, with the
induced smooth structure. See [DeMichelis and Freedman](https://doi.org/10.4310/jdg/1214447810).
-/
@[unproved]
theorem exists_open_nonempty_homeomorph_isEmpty_diffeomorph_euclideanSpace_four :
    ∃ M : TopologicalSpace.Opens ℝ⁴, Nonempty (M ≃ₜ ℝ⁴) ∧
      IsEmpty (M ≃ₘ⟮𝓡 4, 𝓡 4⟯ ℝ⁴) := by sorry

/-- The smooth Poincaré conjecture is true in dimensions 1, 2, 3, 5, 6, 12, 56, and 61.
It fails in dimension four by the existence of an exotic four-sphere.
[Independent Lean verification](https://math.mit.edu/~drew/exotic4sphere/).

It is conjectured that the listed dimensions exhaust the positive cases for `n > 4`.
[Conjecture 1.17](https://annals.math.princeton.edu/2017/186-2/p03). -/
def ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere (n : ℕ) : Prop :=
  ∀ (_ : ChartedSpace ℝⁿ M) (_ : IsManifold (𝓡 n) ∞ M),
    M ≃ₕ 𝕊ⁿ → Nonempty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ 𝕊ⁿ)
