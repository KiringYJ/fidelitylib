# Changelog

Fidelity releases align with mathlib releases. Each entry summarizes the significant changes since
the preceding Fidelity release. Until the first Fidelity release, `Unreleased` records the current
mathlib baseline and major Fidelity changes.
When tagging a release, move its notes under the Fidelity tag and release date and start a new
`Unreleased` section.

## Unreleased

### Upstream changes

- Rebased Fidelity onto mathlib `v4.34.0` with the matching official Lean toolchain. See the
  [mathlib release](https://github.com/leanprover-community/mathlib4/releases/tag/v4.34.0).
- Future upstream updates use [stable release merges](AGENTS.md#mathlib-baseline-reconciliation-workflow).

### Fidelity changes

- **Conditional independence.** The binary and indexed predicates now require unique
  conditional event probabilities for the factors and intersections they test. A σ-finite
  trim suffices. On localizable trims finite cuts must recover the event measure.
  The finite-measure characterizations remain available.
  See [#72](https://github.com/KiringYJ/fidelitylib/issues/72).

- **Binary conditioning.** `exists_condKernel_binary_iff` and
  `hasUniqueCondKernel_binary_iff` classify Markov disintegrations for conditioning
  on one event, including infinite cells and arbitrary target σ-algebras.
  See [#106](https://github.com/KiringYJ/fidelitylib/issues/106).

- **Kernel densities.** For s-finite kernels, `Kernel.exists_isDensity_iff` tests
  domination and preservation of zero-infinity sets under countable determination.
  `Kernel.rnDerivClass` identifies weights giving the same measures.
  `posterior_eq_of_jointDensity` recovers posterior rows without identifying the original
  forward rows. See [#70](https://github.com/KiringYJ/fidelitylib/issues/70).

- **Rings and semirings of sets.** Use `SemiringOfSets` and its `generatedRing` for
  member operations. Differences admit finite partitions, and `AddContent.onGeneratedRing`
  gives their common sum. Density and vector measure extension use members of these families.
  See [#294](https://github.com/KiringYJ/fidelitylib/issues/294).
- **Dynkin systems.** For `A B : d`, use `d.union A B hd` for disjoint members and
  `d.sdiff A B h` for nested ones. The ambient system `d.restrictOn A` tests membership
  after intersection with `A.val`. See [#293](https://github.com/KiringYJ/fidelitylib/issues/293).
- **Matroid closure.** `M.closure` is a closure operator on `Set.Iic M.E`.
  Use `M.closure ⟨X, hX⟩` for a subset of the ground and project with `.val`
  for ambient set operations. The closure in a minor uses that minor's ground.
  See [#39](https://github.com/KiringYJ/fidelitylib/issues/39).
- **Matroid restrictions.** For `R : Set.Iic M.E`, `M ↾ R` carries a proof that its
  underlying matroid is a restriction of `M`. Use `M.extendByLoops` for a specified
  larger ground. Rank and deletion still accept ambient sets.
  See [#297](https://github.com/KiringYJ/fidelitylib/issues/297).
- **Graph regularity.** `Finpartition.NonuniformCuts` certifies the cuts for both
  orientations of each nonuniform pair together. A `SzemerediRegularity.Refinement`
  carries these cuts and the partitions used throughout the energy increment proof.
  See [#259](https://github.com/KiringYJ/fidelitylib/issues/259).
- **Graph numberings.** For a numbering `e : V ≃ Fin n`, use `G.comap e.symm` and the
  isomorphism `(Iso.comap e.symm G).symm`. The Turán density bound remains independent
  of the numbering. See [#257](https://github.com/KiringYJ/fidelitylib/issues/257).
- **Complete multipartite graphs.** `h.iso` decomposes the vertices into fibers of the
  nonadjacency quotient. A graph homomorphism acts on parts exactly when it reflects
  adjacency. Embeddings and isomorphisms can be reconstructed from maps on parts and
  their fibers. See [#258](https://github.com/KiringYJ/fidelitylib/issues/258).
- **Gamma and reflection.** Both `Complex.Gamma s hs` and `Real.Gamma s hs` require
  `hs : ∀ n : ℕ, s ≠ -n`. Use `GammaOn` for calculus on the regular domain. The complex
  meromorphic section has residue `(-1)^n / n!` at each `-n`, where the entire reciprocal
  has a simple zero. Euler's reflection formula takes a noninteger argument. Deligne
  factors and Dirichlet characters check their respective shifts.
  See [#80](https://github.com/KiringYJ/fidelitylib/issues/80) and
  [#280](https://github.com/KiringYJ/fidelitylib/issues/280).
- **Induced subgraphs.** `G.induce` takes a subset of the vertices of `G` and returns
  the greatest subgraph on those vertices. Use `G.addIsolated` to add new labels explicitly.
  Vertex deletion and edge cuts still accept arbitrary sets of labels.
  See [#298](https://github.com/KiringYJ/fidelitylib/issues/298).
- **Adjoined roots.** Use `h.map g = x` to say that `g` represents `x`. The inverse
  of the first isomorphism now recovers the unique kernel class, and `IsAdjoinRoot.lift`
  evaluates through the quotient. Over a nontrivial commutative ring, every class has
  a unique representative below the defining degree exactly when the leading coefficient
  is a unit. Use `h.toMonic hf` to obtain the monic presentation in this case.
  See [#262](https://github.com/KiringYJ/fidelitylib/issues/262).
- **Positive Mellin sources.** The Hurwitz kernels and the functions of a `WeakFEPair` take
  positive real arguments. Continued values still require target-valued Mellin integrals.
  A strong pair over an incomplete space can have values everywhere and fail to be differentiable.
- **Monic division.** Both `p /ₘ q` and `p %ₘ q` take a `Polynomial.MonicPolynomial R` as divisor.
  Bundle a polynomial once with `MonicPolynomial.mk`. Products, powers and coefficient maps
  preserve monicity. Reconstruction uses the divisor on the left, even over a noncommutative ring.
- **Walk positions.** `p.getVert` takes a position in `Fin (p.length + 1)`. Use `Fin.last _`
  for the endpoint. The second and penultimate vertices require a nonempty walk. Prefix and
  suffix lengths still accept arbitrary counts and stop at the end of the walk.
- **Real Lᵖ values.** `lpNorm f p μ hp hf` requires a positive exponent and
  `hf : MemLp f p μ`. The extended magnitude and membership predicate now require an
  explicit measure. See [#56](https://github.com/KiringYJ/fidelitylib/issues/56).
- **Integral averages.** Both `⨍` and `⨍⁻` require positive finite mass for the specified
  measure, including after restriction. Nonnegative averages may be infinite. The interval
  notation `⨍ x in a..b, f x` fixes Lebesgue measure.
  See [#57](https://github.com/KiringYJ/fidelitylib/issues/57).
- **Bochner integration.** `∫ x, f x ∂μ` requires `BochnerIntegralExists f μ`.
  In a complete space, `Integrable f μ` suffices. In an incomplete space,
  `HasBochnerIntegral f v μ` says the integral in the completion is the image of `v`.
  Restricted integrals check the restricted measure separately. Interval, circle
  and curve integrals, averages, moments and Mellin transforms now expose their
  domains. See [#91](https://github.com/KiringYJ/fidelitylib/issues/91).
- **Infinite sums and products.** `tsum` and `tprod` require a unique limit on the
  specified summation filter. `Summable` and `Multipliable` still assert existence.
  In a Hausdorff target, a convergence witness on a nontrivial filter suffices for
  `∑'[L]` and `∏'[L]`. Unconditional sums in `ℝ≥0∞` remain available for all families.
  Pointwise, locally uniform and almost-everywhere statements can use `HasSum`
  directly. See [#92](https://github.com/KiringYJ/fidelitylib/issues/92).
- **Finite sums and products.** `finsum` and `finprod` require finite support away
  from zero and one respectively. The binders `∑ᶠ` and `∏ᶠ` infer routine proofs.
  For an explicit witness use `finsum f hf` or `finprod f hf`. Restricted folds only
  need finite support within the specified set. Nested folds check each family
  separately. See [#93](https://github.com/KiringYJ/fidelitylib/issues/93).
- **Proof status.** `@[unproved]` marks ordinary theorems whose proofs are missing from
  this library. Use `#status` to see which of these theorems a proof depends on.
- **Equal sums of powers.** `Counterexample.sumOfPowersConjecture_false` refutes Euler's
  universal claim. `Counterexample.landerParkinSelfridgeConjecture` states the separate
  bound for positive exponents and nonempty, disjoint lists of positive integers.
  See [#14](https://github.com/KiringYJ/fidelitylib/issues/14).
- **Graham's conjecture.** `Nat.grahamConjecture` replaces the proposition alias
  `Nat.GrahamConjecture`. The squarefree case retains its independent proof.
  See [#13](https://github.com/KiringYJ/fidelitylib/issues/13).
- **Fermat's Last Theorem.** `fermatLastTheorem` replaces the proposition alias
  `FermatLastTheorem`. The odd-prime reduction and the proofs for exponents three and four
  remain independent. See [#12](https://github.com/KiringYJ/fidelitylib/issues/12).
- **Riemann hypothesis.** `riemannHypothesis` replaces the proposition alias
  `RiemannHypothesis`. Its external Lean proof has yet to be integrated.
  See [#10](https://github.com/KiringYJ/fidelitylib/issues/10).
- **Inversion, exact division, and powers.** Partial scalar operations use `Checked.inv`,
  `Checked.div`, and `Checked.zpow`. Ordinary notation can infer unit evidence from the context,
  including nonzero evidence in a field. Nonnegative integer powers retain the monoid domain.
  `Rat.fraction` requires a nonzero denominator, and square matrix inversion requires a unit
  determinant. See the [checked operation examples](FidelityTest/Algebra/CheckedOperations.lean).
- **Additive groups with an adjoined top.** Non-top elements are exactly the additive units.
  `Checked.neg`, `Checked.sub`, and `Checked.zsmul` use unit evidence. A finite subtrahend
  permits subtraction from `⊤`, and only negative scalars require a unit. Finite Archimedean
  classes form an ordered additive group. Multiplicative and tropical wrappers transport unit
  evidence to the checked inverse, quotient, and power operations.
  See [#86](https://github.com/KiringYJ/fidelitylib/issues/86).
- **Signed extended-real division.** On `EReal`, `a / b` requires a nonzero denominator and at
  least one finite operand. This is the maximal domain of continuous extension. Finite numerators
  divided by either infinity give zero. Finite nonzero denominators give unit division.
  See [#84](https://github.com/KiringYJ/fidelitylib/issues/84).
- **Extended-real differences.** Signed subtraction on `EReal` requires evidence that the operands
  are neither both `⊤` nor both `⊥`. On `ENNReal`, `ENNReal.monus a b` is the least `q` such that
  `a ≤ q + b`. See [#85](https://github.com/KiringYJ/fidelitylib/issues/85).
- **Natural differences.** Use `Nat.monus a b`, written `a ∸ b`, for the least natural `c` with
  `a ≤ b + c`. Cast natural operands explicitly to `ℤ` for signed subtraction. Use `n ∸ 1` for the
  total predecessor. `Nat.ppred` and `Nat.psub` preserve an absent result as `none`.
  Operand checks follow type inference through dependent binders and `where … finally` clauses.
  Clickable `rw??` suggestions reuse a core natural subtraction or predecessor only when the
  selected expression already contains that application. `#rw?? all` lists all matching rewrites.
  See [#87](https://github.com/KiringYJ/fidelitylib/issues/87).
- **Nonnegative extended-real division.** On `ENNReal`, slash requires a nonzero denominator and
  at least one finite operand. `ENNReal.extendedDiv` also admits nonzero numerators over zero.
  `ENNReal.divInf` is the infimum of the multipliers that make `b * q ≥ a`, while
  `Quantale.leftMulResiduation b a` is the greatest multiplier with `q * b ≤ a`.
  See [#108](https://github.com/KiringYJ/fidelitylib/issues/108).
- **Euclidean quotients.** Use `EuclideanDomain.quotient`, `Nat.euclideanDiv`, and `Int.euclideanDiv`
  with a nonzero divisor. `Int.exactQuotient` also requires divisibility. On `Nat` and `Int`, use
  the named quotients in place of `/`. The remainder law `a % 0 = a` continues to apply on these
  carriers. See the [native quotient examples](FidelityTest/Data/NativeDivision.lean).
- **Monoid algebras.** Write `MonoidAlgebra R M` for convolution over multiplication on `M` and
  `AddMonoidAlgebra R M` for convolution over addition. These replace the shared `R[M]` notation.
  See [#99](https://github.com/KiringYJ/fidelitylib/issues/99).
- **Polynomial and arithmetic APIs.** Monic division requires monicity. Finite root multisets and
  root multiplicities require a nonzero polynomial. The additive `p`-adic valuations require
  nonzero inputs, and `DirichletCharacter.rootNumber` requires primitivity. Use `RatFunc K` for
  the rational-function type and `F⟮x₁, ..., xₙ⟯` for the intermediate field generated by elements.
- **Quotients of fractional ideals.** `FractionalIdeal.quotientEquivOfMul` specifies the scalar
  acting on representatives. Use `FractionalIdeal.nonempty_quotientEquiv` when only existence
  matters. The [quotient API](Mathlib/RingTheory/DedekindDomain/Factorization.lean) also
  characterizes when two scalars induce the same map.
- **Number theory and arithmetic geometry.** Number-field Dirichlet density has a specifying
  relation and a certified value with equivalent zeta and logarithmic normalizations. Local
  elliptic Euler factors require ellipticity and finite residue fields and are invariant under
  changes of minimal model and passage to the completion. The split nodal criterion is formalized
  at a supplied singular point, including in characteristics two and three. The rational-node
  existence and torus identifications are documented from the source literature in the
  [reduction module](Mathlib/AlgebraicGeometry/EllipticCurve/Reduction.lean). See the
  [density asymptotics](Mathlib/NumberTheory/NumberField/DirichletDensity/Asymptotics.lean) and
  [local Euler factors](Mathlib/AlgebraicGeometry/EllipticCurve/LFunction.lean).
- **Analysis and geometry.** Completion extensions require uniform continuity and a complete,
  separated target. Cauchy-continuity classes govern operations on completions. Added a category of
  formal multilinear series with composition at matching basepoints. Added analytic and meromorphic
  germs and meromorphic sections. Sections support restriction, gluing, and regular-locus evaluation,
  including for the Weierstrass function and its derivative. Ordinary Gauss hypergeometric evaluation
  requires nonzero denominators and summability. Bundle coordinate changes take overlap evidence, and
  unoriented angles require nonzero vectors.
- **Simplicial normal forms.** `SimplexCategoryGenRel.standardσ` now requires `IsσWord` evidence
  for the index of each codegeneracy. Use `hL.isσWord` for an admissible list. Repeated and
  decreasing indices remain valid within bounds. The numerical lift `simplicialEvalσ` is private.
  For a composite of codegeneracies, `normalForm f hf` recovers the unique increasing word from
  adjacent equal values. `normalForm_spec` reconstructs the original arrow in the presented
  category. See [#26](https://github.com/KiringYJ/fidelitylib/issues/26).
- **Coface normal forms.** `SimplexCategoryGenRel.standardδ` composes cofaces in list order
  with `IsδWord` evidence for their indices. For a composite of cofaces, `normalFormδ f hf`
  reads the unique increasing word from the omitted vertices. `normalFormδ_spec` reconstructs
  the arrow in the presented category. Use `omittedIndices` for an arbitrary simplex map.
- **Archimedean ball subgroups.** `MulArchimedeanClass.ballSubgroup` and its additive form require
  evidence that the radius is not the largest class `⊤`, and `subgroup` requires a nonempty class
  cut. The discarded value at the empty cut is gone. The closed ball needs no hypothesis and is
  trivial at `⊤`, and the finite-class constructions agree with the all-class ones at the image cut.
  The subgroup generated by a class cut is defined for every cut and is trivial at the empty one;
  its values at `Ioi c` are the open filtration steps, and convex subgroups are exactly the
  nonempty cuts: `UpperSet (FiniteArchimedeanClass M) ≃o {H // Set.OrdConnected H}ᵒᵈ`.
  See [#18](https://github.com/KiringYJ/fidelitylib/issues/18).
- **Order and combinatorics.** Graph distance and girth have extended-valued forms with separate
  finite projections, and clique and independence numbers take values in `ℕ∞`. Fundamental
  matroid circuits and cocircuits require their existence hypotheses. Formalized countable
  cofinality and separation results for Boolean structures and stabilization of increasing
  sequences of set rings whose union is a σ-ring. See the [Boolean cofinality development](Mathlib/Order/BooleanAlgebra/Cofinality.lean)
  and [set-ring results](Mathlib/MeasureTheory/SetRing.lean).
- **Pushforward and probability laws.** `Measure.map` requires almost-everywhere measurability
  and `Kernel.map` requires measurability. Finite-measure normalization requires nonzero mass, and
  event conditioning requires a null-measurable event of positive finite mass. `ProbabilityTheory.cdf`
  gives unnormalized ray masses for measures finite on initial rays. Distribution constructors
  expose their parameter domains, including positive semidefinite covariance for
  `multivariateGaussian`.
- **Products of measures and kernels.** `Measure.prod` requires uniqueness for the rectangle law.
  The primitive and iterated product constructions have explicit names. Kernel products use
  `HasCompProd` and `HasParallelComp`. Measurable nonnegative Tonelli holds on the
  composition-product domain, including instances beyond s-finite inputs. See the
  [composition-product definitions](Mathlib/Probability/Kernel/Composition/MeasureCompProd/Defs.lean).
- **Conditional expectation and disintegration.** `condExp` and `condLExp` return almost-everywhere
  classes of versions, with `IsCondExp` and `IsCondLExp` available for version-level statements.
  Conditional independence and conditional sub-Gaussianity use these version relations.
  Conditional CDFs, kernels, distributions, and posteriors expose almost-everywhere classes on
  their uniqueness domains. A σ-finite first marginal supplies measure-level conditional CDFs and,
  for nonempty standard Borel targets, conditional kernels. See the
  [conditional expectation API](Mathlib/MeasureTheory/Function/ConditionalExpectation/Basic.lean)
  and [measure disintegration API](Mathlib/Probability/Kernel/Disintegration/StandardBorel.lean).
- **Validation.** Added declaration-level audits for retired operator dependencies, with separate
  reports on proof dependencies. Fidelity-specific regressions live in
  `FidelityTest`. The Lake test driver and fork-owned CI run it alongside `MathlibTest`.
  See the [CI documentation](.github/CI.md).
