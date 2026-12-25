# Review of the original Wanted statements

[Issue #15](https://github.com/KiringYJ/fidelitylib/issues/15) covered **33 goals in 18 modules**.
The source links pin the original statements with their variables, universes and instances.
The name links lead to the corresponding declarations in Mathlib. At review time, thirteen original
statements and nine corrected statements had proofs. Eleven had registered proof gaps.
The table records that review. Follow each issue for subsequent work or browse
[open proof issues](https://github.com/KiringYJ/fidelitylib/issues?q=is%3Aissue+is%3Aopen+label%3Aproof-completion)
across the library. See [how to track new gaps](../.github/CONTRIBUTING.md#tracking-proof-gaps).

The five initially rejected goals (17, 19, 28–30) now have both formal counterexamples
to the original formulations and proved versions under suitable hypotheses.

At [the pinned Batteries revision](https://github.com/leanprover-community/batteries/blob/f2effa3d803fda822b1f97b806c47cf2adfbcbc2/Batteries/Util/ProofWanted.lean),
a bodyless `proof_wanted` creates a private definition of type `ProofWanted P`.
Its `.Stmt` recovers the proposition without supplying a proof. All 33 such wrappers have
been removed. The [regression test](../FidelityTest/Util/FormerWanted.lean) checks admission,
proof independence and the two-point Jordan counterexample. The generated `Wanted.lean`
remains an empty build target. `Mathlib.Init` still provides the command for the
[tooling smoke test](../MathlibTest/BasicFiles/Init.lean) and downstream use.

| # | Original module under Wanted | Declaration | Disposition and evidence |
|---|---|---|---|
| 1 | [`Analysis/Convex/Cone/Basic`](https://github.com/KiringYJ/fidelitylib/blob/6d2bb8cfb2866e7663dabb65e5f5845a46d57088/Wanted/Analysis/Convex/Cone/Basic.lean) | [`ConvexCone.isOpen_hull`](../Mathlib/Analysis/Convex/Cone/Open.lean) | **Corrected.** Add continuity of each fixed scalar action. The interior of the hull is a cone containing the generators. |
| 2 | [`Analysis/Real/Pi/Chudnovsky`](https://github.com/KiringYJ/fidelitylib/blob/6d2bb8cfb2866e7663dabb65e5f5845a46d57088/Wanted/Analysis/Real/Pi/Chudnovsky.lean) | [`chudnovskySum_eq_pi_inv`](../Mathlib/Analysis/Real/Pi/Chudnovsky.lean) | [#328](https://github.com/KiringYJ/fidelitylib/issues/328) · Milla’s formula with the constant factor outside the sum. |
| 3 | [`CategoryTheory/Limits/Shapes/Countable`](https://github.com/KiringYJ/fidelitylib/blob/6d2bb8cfb2866e7663dabb65e5f5845a46d57088/Wanted/CategoryTheory/Limits/Shapes/Countable.lean) | [`CategoryTheory.Limits.IsCofiltered.preorder_of_cofiltered`](../Mathlib/CategoryTheory/Limits/Constructions/Countable.lean) | **Corrected.** Use the joint universe of objects and arrows. Dualize the directed presentation in Stacks 0032. |
| 4 | [`CategoryTheory/Limits/Shapes/Countable`](https://github.com/KiringYJ/fidelitylib/blob/6d2bb8cfb2866e7663dabb65e5f5845a46d57088/Wanted/CategoryTheory/Limits/Shapes/Countable.lean) | [`CategoryTheory.Limits.IsCofiltered.preorder_of_cofiltered_countable`](../Mathlib/CategoryTheory/Limits/Constructions/Countable.lean) | **Proved.** Count the finite diagrams in a small model of the opposite category times ℕ. |
| 5 | [`CategoryTheory/Limits/Shapes/Countable`](https://github.com/KiringYJ/fidelitylib/blob/6d2bb8cfb2866e7663dabb65e5f5845a46d57088/Wanted/CategoryTheory/Limits/Shapes/Countable.lean) | [`CategoryTheory.Limits.IsCofiltered.hasCofilteredCountableLimits_of_hasSequentialLimits`](../Mathlib/CategoryTheory/Limits/Constructions/Countable.lean) | **Proved.** Compose the initial functor with the sequential one. |
| 6 | [`CategoryTheory/Limits/Shapes/Countable`](https://github.com/KiringYJ/fidelitylib/blob/6d2bb8cfb2866e7663dabb65e5f5845a46d57088/Wanted/CategoryTheory/Limits/Shapes/Countable.lean) | [`CategoryTheory.Limits.IsCofiltered.hasCountableLimits_of_hasFiniteLimits_and_hasSequentialLimits`](../Mathlib/CategoryTheory/Limits/Constructions/Countable.lean) | **Proved.** Construct countable products from finite products, then use equalizers. |
| 7 | [`CategoryTheory/Limits/Shapes/Countable`](https://github.com/KiringYJ/fidelitylib/blob/6d2bb8cfb2866e7663dabb65e5f5845a46d57088/Wanted/CategoryTheory/Limits/Shapes/Countable.lean) | [`CategoryTheory.Limits.IsCofiltered.hasCountableColimits_of_hasFiniteColimits_and_hasSequentialColimits`](../Mathlib/CategoryTheory/Limits/Constructions/Countable.lean) | **Corrected.** Assume sequential colimits. Dualize the finite-subset construction and use coequalizers. |
| 8 | [`Combinatorics/SimpleGraph/StronglyRegular`](https://github.com/KiringYJ/fidelitylib/blob/6d2bb8cfb2866e7663dabb65e5f5845a46d57088/Wanted/Combinatorics/SimpleGraph/StronglyRegular.lean) | [`SimpleGraph.conway_99`](../Mathlib/Combinatorics/SimpleGraph/StronglyRegular.lean) | [#329](https://github.com/KiringYJ/fidelitylib/issues/329) · The existence direction of Conway’s question, with parameters (99, 14, 1, 2). |
| 9 | [`Computability/TuringMachine/Computable`](https://github.com/KiringYJ/fidelitylib/blob/6d2bb8cfb2866e7663dabb65e5f5845a46d57088/Wanted/Computability/TuringMachine/Computable.lean) | [`Turing.TM2ComputableInPolyTime.comp`](../Mathlib/Computability/TuringMachine/Composition.lean) | [#330](https://github.com/KiringYJ/fidelitylib/issues/330) · Share the intermediate stack and bound its length by a constant times the first time bound plus the input length. |
| 10 | [`Data/EReal/Operations`](https://github.com/KiringYJ/fidelitylib/blob/6d2bb8cfb2866e7663dabb65e5f5845a46d57088/Wanted/Data/EReal/Operations.lean) | [`EReal.recENNReal_neg_coe_ennreal`](../Mathlib/Data/EReal/RecENNReal.lean) | **Proved.** Transport in the dependent motive, including the infinite endpoint. |
| 11 | [`Geometry/Euclidean/Volume/Measure`](https://github.com/KiringYJ/fidelitylib/blob/6d2bb8cfb2866e7663dabb65e5f5845a46d57088/Wanted/Geometry/Euclidean/Volume/Measure.lean) | [`MeasureTheory.Measure.addHaarScalarFactor_hausdorffMeasure_eq`](../Mathlib/Geometry/Euclidean/Volume/Hausdorff.lean) | [#331](https://github.com/KiringYJ/fidelitylib/issues/331) · Simon’s normalization converted to diameter cost, including dimension zero. |
| 12 | [`Geometry/Manifold/PoincareConjecture`](https://github.com/KiringYJ/fidelitylib/blob/6d2bb8cfb2866e7663dabb65e5f5845a46d57088/Wanted/Geometry/Manifold/PoincareConjecture.lean) | [`ContinuousMap.HomotopyEquiv.nonempty_homeomorph_sphere`](../Mathlib/Geometry/Manifold/PoincareConjecture.lean) | [#332](https://github.com/KiringYJ/fidelitylib/issues/332) · Topological in every dimension. The docstring explains why compactness follows. |
| 13 | [`Geometry/Manifold/PoincareConjecture`](https://github.com/KiringYJ/fidelitylib/blob/6d2bb8cfb2866e7663dabb65e5f5845a46d57088/Wanted/Geometry/Manifold/PoincareConjecture.lean) | [`SimplyConnectedSpace.nonempty_homeomorph_sphere_three`](../Mathlib/Geometry/Manifold/PoincareConjecture.lean) | [#333](https://github.com/KiringYJ/fidelitylib/issues/333) · Compact simply connected topological 3-manifold. |
| 14 | [`Geometry/Manifold/PoincareConjecture`](https://github.com/KiringYJ/fidelitylib/blob/6d2bb8cfb2866e7663dabb65e5f5845a46d57088/Wanted/Geometry/Manifold/PoincareConjecture.lean) | [`SimplyConnectedSpace.nonempty_sdiffeomorph_sphere_three`](../Mathlib/Geometry/Manifold/PoincareConjecture.lean) | [#334](https://github.com/KiringYJ/fidelitylib/issues/334) · Smooth 3-manifold with its specified smooth structure. |
| 15 | [`Geometry/Manifold/PoincareConjecture`](https://github.com/KiringYJ/fidelitylib/blob/6d2bb8cfb2866e7663dabb65e5f5845a46d57088/Wanted/Geometry/Manifold/PoincareConjecture.lean) | [`exists_homeomorph_isEmpty_diffeomorph_sphere_seven`](../Mathlib/Geometry/Manifold/PoincareConjecture.lean) | [#335](https://github.com/KiringYJ/fidelitylib/issues/335) · Milnor’s exotic 7-sphere, retaining the homeomorphism witness. |
| 16 | [`Geometry/Manifold/PoincareConjecture`](https://github.com/KiringYJ/fidelitylib/blob/6d2bb8cfb2866e7663dabb65e5f5845a46d57088/Wanted/Geometry/Manifold/PoincareConjecture.lean) | [`exists_open_nonempty_homeomorph_isEmpty_diffeomorph_euclideanSpace_four`](../Mathlib/Geometry/Manifold/PoincareConjecture.lean) | [#336](https://github.com/KiringYJ/fidelitylib/issues/336) · A small exotic 4-space with its induced smooth structure. |
| 17 | [`Geometry/Manifold/SmoothEmbedding`](https://github.com/KiringYJ/fidelitylib/blob/6d2bb8cfb2866e7663dabb65e5f5845a46d57088/Wanted/Geometry/Manifold/SmoothEmbedding.lean) | [`Manifold.IsSmoothEmbedding.comp`](../Mathlib/Geometry/Manifold/SmoothEmbedding.lean) | **Corrected.** Assume boundaryless intermediate and target models. The source may have corners. |
| 18 | [`Geometry/Manifold/SmoothEmbedding`](https://github.com/KiringYJ/fidelitylib/blob/6d2bb8cfb2866e7663dabb65e5f5845a46d57088/Wanted/Geometry/Manifold/SmoothEmbedding.lean) | [`Manifold.Diffeomorph.isSmoothEmbedding`](../Mathlib/Geometry/Manifold/SmoothEmbedding.lean) | **Proved.** Compose the identity immersion with the self-diffeomorphism. |
| 19 | [`GroupTheory/GroupAction/Jordan`](https://github.com/KiringYJ/fidelitylib/blob/6d2bb8cfb2866e7663dabb65e5f5845a46d57088/Wanted/GroupTheory/GroupAction/Jordan.lean) | [`MulAction.IsPreprimitive.is_two_pretransitive'`](../Mathlib/GroupTheory/GroupAction/Jordan.lean) | **Corrected.** Require at least two points in the complement. Use primitivity of the normal closure. |
| 20 | [`GroupTheory/GroupAction/Jordan`](https://github.com/KiringYJ/fidelitylib/blob/6d2bb8cfb2866e7663dabb65e5f5845a46d57088/Wanted/GroupTheory/GroupAction/Jordan.lean) | [`is_two_preprimitive_strong_jordan`](../Mathlib/GroupTheory/GroupAction/Jordan.lean) | **Proved.** Use double transitivity from 19, then apply Jordan’s primitivity criterion to the normal closure. |
| 21 | [`GroupTheory/GroupAction/Jordan`](https://github.com/KiringYJ/fidelitylib/blob/6d2bb8cfb2866e7663dabb65e5f5845a46d57088/Wanted/GroupTheory/GroupAction/Jordan.lean) | [`Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isCycle_mem`](../Mathlib/GroupTheory/GroupAction/Jordan.lean) | [#337](https://github.com/KiringYJ/fidelitylib/issues/337) · Jones, Theorem 1.1. The prime cycle fixes at least three points. |
| 22 | [`Order/KrullDimension`](https://github.com/KiringYJ/fidelitylib/blob/6d2bb8cfb2866e7663dabb65e5f5845a46d57088/Wanted/Order/KrullDimension.lean) | [`Order.height_of_linearOrder`](../Mathlib/Order/KrullDimension/LinearOrder.lean) | **Proved.** Bound chain length by cardinality and use strict growth of finite heights for the reverse bound. |
| 23 | [`Order/KrullDimension`](https://github.com/KiringYJ/fidelitylib/blob/6d2bb8cfb2866e7663dabb65e5f5845a46d57088/Wanted/Order/KrullDimension.lean) | [`Order.coheight_of_linearOrder`](../Mathlib/Order/KrullDimension/LinearOrder.lean) | **Proved.** Apply the height result to the dual order. |
| 24 | [`Probability/Combinatorics/BinomialRandomGraph/Defs`](https://github.com/KiringYJ/fidelitylib/blob/6d2bb8cfb2866e7663dabb65e5f5845a46d57088/Wanted/Probability/Combinatorics/BinomialRandomGraph/Defs.lean) | [`SimpleGraph.binomialRandom_map_ncard_edgeSet_singleton`](../Mathlib/Probability/Combinatorics/BinomialRandomGraph/EdgeCount.lean) | **Proved.** Push forward the Bernoulli law on pairs, then evaluate the binomial law at the singleton. |
| 25 | [`Probability/Distributions/Binomial`](https://github.com/KiringYJ/fidelitylib/blob/6d2bb8cfb2866e7663dabb65e5f5845a46d57088/Wanted/Probability/Distributions/Binomial.lean) | [`ProbabilityTheory.variance_of_hasLaw_binomial`](../Mathlib/Probability/Distributions/BinomialVariance.lean) | **Proved.** Reduce the second moment to the mean by singling out one trial. |
| 26 | [`RingTheory/Congruence/Basic`](https://github.com/KiringYJ/fidelitylib/blob/6d2bb8cfb2866e7663dabb65e5f5845a46d57088/Wanted/RingTheory/Congruence/Basic.lean) | [`RingCon.comap_ringConGen_equiv`](../Mathlib/RingTheory/Congruence/Equiv.lean) | **Corrected.** Use the function of the equivalence for both homomorphism laws and transport in both directions. |
| 27 | [`RingTheory/Etale/Descent`](https://github.com/KiringYJ/fidelitylib/blob/6d2bb8cfb2866e7663dabb65e5f5845a46d57088/Wanted/RingTheory/Etale/Descent.lean) | [`Algebra.FormallySmooth.of_formallySmooth_tensorProduct_of_faithfullyFlat`](../Mathlib/RingTheory/Etale/Descent.lean) | [#338](https://github.com/KiringYJ/fidelitylib/issues/338) · Stacks, Lemma 10.138.16, without finite presentation. |
| 28 | [`RingTheory/KrullDimension/Basic`](https://github.com/KiringYJ/fidelitylib/blob/6d2bb8cfb2866e7663dabb65e5f5845a46d57088/Wanted/RingTheory/KrullDimension/Basic.lean) | [`MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite`](../Mathlib/RingTheory/KrullDimension/Polynomial.lean) | **Corrected.** Use the existing result for Noetherian commutative rings with variables indexed by `Fin n`. |
| 29 | [`RingTheory/SimpleModule/Basic`](https://github.com/KiringYJ/fidelitylib/blob/6d2bb8cfb2866e7663dabb65e5f5845a46d57088/Wanted/RingTheory/SimpleModule/Basic.lean) | [`LinearMap.isSemisimpleModule_of_injective`](../Mathlib/RingTheory/SimpleModule/Semilinear.lean) | **Corrected.** For a surjective scalar homomorphism, transfer semisimplicity from the range. |
| 30 | [`RingTheory/SimpleModule/Basic`](https://github.com/KiringYJ/fidelitylib/blob/6d2bb8cfb2866e7663dabb65e5f5845a46d57088/Wanted/RingTheory/SimpleModule/Basic.lean) | [`LinearMap.isSemisimpleModule_of_surjective`](../Mathlib/RingTheory/SimpleModule/Semilinear.lean) | **Corrected.** For a surjective scalar homomorphism, transfer semisimplicity from the quotient by the kernel. |
| 31 | [`RingTheory/SimpleModule/WedderburnArtin`](https://github.com/KiringYJ/fidelitylib/blob/6d2bb8cfb2866e7663dabb65e5f5845a46d57088/Wanted/RingTheory/SimpleModule/WedderburnArtin.lean) | [`IsSemiprimaryRing.mulOpposite`](../Mathlib/RingTheory/Jacobson/SemiprimaryOpposite.lean) | **Proved.** Apply the equivalence below. |
| 32 | [`RingTheory/SimpleModule/WedderburnArtin`](https://github.com/KiringYJ/fidelitylib/blob/6d2bb8cfb2866e7663dabb65e5f5845a46d57088/Wanted/RingTheory/SimpleModule/WedderburnArtin.lean) | [`isSemiprimaryRing_mulOpposite_iff`](../Mathlib/RingTheory/Jacobson/SemiprimaryOpposite.lean) | **Proved.** The opposite quotient map has semisimple range and nilpotent kernel. |
| 33 | [`RingTheory/SimpleModule/WedderburnArtin`](https://github.com/KiringYJ/fidelitylib/blob/6d2bb8cfb2866e7663dabb65e5f5845a46d57088/Wanted/RingTheory/SimpleModule/WedderburnArtin.lean) | [`IsArtinianRing.isNoetherianRing_iff_isArtinianRing_mulOpposite`](../Mathlib/RingTheory/Jacobson/SemiprimaryOpposite.lean) | **Proved.** Apply Hopkins–Levitzki on the opposite semiprimary ring. |

## Boundaries

- **1.** Give a non-Archimedean ordered field with a positive infinite element `t` the additive
  topology of unions of rational cosets. The cone generated by the open coset `t + ℚ` is the
  positive ray. An open set containing 1 must also contain 0.
- **3.** The old existential universe could be smaller than the object universe. In the
  opposite of finite subsets of a sufficiently large set, an initial family would have to
  cover the set. A small family of finite sets cannot do so.
- **7.** The original hypothesis was `HasLimitsOfShape ℕ C`. Every diagram of that shape
  has a limit at its initial index 0. The ordered category ℕ has finite colimits but the
  identity diagram has no upper bound. The proved dual theorem assumes sequential colimits.
- **12–16.** The first three retain `T2Space M`. The last two quantify different witnesses.
  The dimension-indexed smooth sphere property remains a predicate. No universal smooth
  sphere theorem follows from these statements.
- **17.** At regularity zero, map a line onto the two boundary rays of a quadrant and include
  the quadrant in the upper half-plane. The two embeddings compose to a curve meeting the
  boundary on only one side of the origin. See the [formal counterexample](../Counterexamples/SmoothEmbedding.lean).
- **19.** In the natural action of the symmetric group on two points, fix one point. Its
  pointwise stabilizer is trivial and transitive on the singleton complement. Its normal
  closure cannot exchange the two points.
- **26.** The original independent `FunLike` and `EquivLike` instances can provide different
  functions. On a singleton family over ℤ use the zero homomorphism and the identity
  equivalence. For the empty relation the pullback of equality along zero is universal,
  whereas the generated congruence of the empty pullback is equality.
- **28.** The [Boolean semiring example](../Counterexamples/PolynomialKrullDimension.lean) is finite, Noetherian and zero-dimensional. In one variable
  let `P_d` consist of zero and polynomials whose support meets two distinct residue classes
  modulo `d`. Addition takes unions and multiplication takes sumsets. Hence this is an ideal,
  and the complement is multiplicatively closed. The proper prime ideals `P₂ ⊊ P₄ ⊊ P₈ ⊊ …`
  form a strict chain since `1 + X^d` belongs to `P_{2d}` but not `P_d`.
- **29–30.** [Both semilinear counterexamples](../Counterexamples/SemisimpleModule.lean) use a nonsurjective scalar map. The injection ℤ → ℚ has simple target over ℚ, but the regular ℤ-module is
  not semisimple. For the surjection take the identity on ℚ[X] over the scalar map
  ℚ → ℚ[X]. The source is a vector space, while the ideal (X) has no complement in
  the regular module of the domain ℚ[X].
