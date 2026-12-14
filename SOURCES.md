# Source Repository Registry

## Purpose and Status

This registry records external source identities, recovery priorities, and
intake provenance. Track migration scope, status, and completion criteria in
[GitHub Issues](https://github.com/KiringYJ/fidelitylib/issues).
Issues labeled `recurring` and `source-migration` track successive review and
migration cycles for a source or a library with multiple sources. Reopen the
same issue for a new scoped cycle and close it after recording the reviewed
revisions, dispositions, and verification.

Adding remotes or dependencies, fetching source, copying material, merging,
committing, and publishing require separate authorization. The `upstream`
remote is reserved for the mathlib baseline. Additional remotes use distinct,
stable names.

## Repository Roles

### Destination

`origin` publishes this fork to
[KiringYJ/fidelitylib](https://github.com/KiringYJ/fidelitylib).

### Active baseline source

`upstream/master` tracks
[leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4).
The `v4.34.0` rebase established the shared baseline. Later stable release
merges are recorded in Git ancestry. The source root `LICENSE` is Apache 2.0.
Recheck the license and file notices at each import revision.
[Baseline reconciliation](AGENTS.md#mathlib-baseline-reconciliation-workflow)
· [Recurring tracker #272](https://github.com/KiringYJ/fidelitylib/issues/272)

### Official Lean toolchain dependency

[`lean-toolchain`](lean-toolchain) selects the official
[`leanprover/lean4` release `v4.34.0`](https://github.com/leanprover/lean4/releases/tag/v4.34.0)
at `293d5d0c0c3f3dded4688b3ccd6a33939ac5102b`. Its root license and rational
and Grind source headers use Apache 2.0. Preserve applicable notices and
authorship. See the
[toolchain boundary](FORK_DESIGN.md#official-lean-and-operator-fidelity),
[operator audit](.github/CI.md#operator-fidelity), and
[arithmetic changelog](CHANGELOG.md#fidelity-changes).

## Candidate Sources

Discovery sources include the [mathlib downstream inventory](scripts/downstream_repos.yml),
[Lean Reservoir](https://reservoir.lean-lang.org/), and the
[Palomar Registry](https://palomar-registry.org/).

Default refs are for discovery. Complete the [intake record](#required-intake-record)
at an immutable revision before accepting a candidate. Linked issues record
the scoped deliverable and any upstream readiness conditions. Continuously
developed sources such as TauCeti can supply successive, independently scoped
migrations.

### Lean 3 preservation and reconstruction leads

The priorities below are provisional. Use the
[contribution guide](.github/CONTRIBUTING.md#recovery-modes) to assess maintained
descendants, compare theorem coverage, and choose a recovery mode.

#### Priority A -- port pilot and reconstruction candidates

- [adamtopaz/lean-acl-pairs](https://github.com/adamtopaz/lean-acl-pairs) · [#117](https://github.com/KiringYJ/fidelitylib/issues/117)
- [leanprover-community/lean-liquid](https://github.com/leanprover-community/lean-liquid) · [#115](https://github.com/KiringYJ/fidelitylib/issues/115)
- [leanprover-community/lean-perfectoid-spaces](https://github.com/leanprover-community/lean-perfectoid-spaces) · [#137](https://github.com/KiringYJ/fidelitylib/issues/137)

#### Priority B -- theorem-level overlap audits

- [dagurtomas/lean-solid](https://github.com/dagurtomas/lean-solid) · [#138](https://github.com/KiringYJ/fidelitylib/issues/138)
- [b-mehta/topos](https://github.com/b-mehta/topos) · [#139](https://github.com/KiringYJ/fidelitylib/issues/139)

#### Existing Lean 4 descendant

- [ianklatzco/flypitch](https://github.com/ianklatzco/flypitch) · [#133](https://github.com/KiringYJ/fidelitylib/issues/133)

### Established mathlib-downstream leads

| Repository | Main issues |
| --- | --- |
| [ImperialCollegeLondon/FLT](https://github.com/ImperialCollegeLondon/FLT) | [#140](https://github.com/KiringYJ/fidelitylib/issues/140) |
| [leanprover-community/flt-regular](https://github.com/leanprover-community/flt-regular) | [#121](https://github.com/KiringYJ/fidelitylib/issues/121) |
| [fpvandoorn/carleson](https://github.com/fpvandoorn/carleson) | [#116](https://github.com/KiringYJ/fidelitylib/issues/116) |
| [teorth/pfr](https://github.com/teorth/pfr) | [#122](https://github.com/KiringYJ/fidelitylib/issues/122) |
| [YaelDillies/apap](https://github.com/YaelDillies/apap) | [#141](https://github.com/KiringYJ/fidelitylib/issues/141) |
| [YaelDillies/cam-combi](https://github.com/YaelDillies/cam-combi) | [#149](https://github.com/KiringYJ/fidelitylib/issues/149) |
| [AlexKontorovich/PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd) | [#142](https://github.com/KiringYJ/fidelitylib/issues/142) |
| [kbuzzard/ClassFieldTheory](https://github.com/kbuzzard/ClassFieldTheory) | [#143](https://github.com/KiringYJ/fidelitylib/issues/143) |
| [n-yamaguchi-0729/ClassFieldTheory](https://github.com/n-yamaguchi-0729/ClassFieldTheory) | [#143](https://github.com/KiringYJ/fidelitylib/issues/143) |
| [leanprover-community/sphere-eversion](https://github.com/leanprover-community/sphere-eversion) | [#119](https://github.com/KiringYJ/fidelitylib/issues/119) |
| [thefundamentaltheor3m/Sphere-Packing-Lean](https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean) | [#144](https://github.com/KiringYJ/fidelitylib/issues/144) |
| [emilyriehl/infinity-cosmos](https://github.com/emilyriehl/infinity-cosmos) | [Chapter 1 #150](https://github.com/KiringYJ/fidelitylib/issues/150) |
| [teorth/equational_theories](https://github.com/teorth/equational_theories) | [#148](https://github.com/KiringYJ/fidelitylib/issues/148) |
| [Paul-Lez/PersistentDecomp](https://github.com/Paul-Lez/PersistentDecomp) | [#145](https://github.com/KiringYJ/fidelitylib/issues/145) |
| [RemyDegenne/brownian-motion](https://github.com/RemyDegenne/brownian-motion) | [#146](https://github.com/KiringYJ/fidelitylib/issues/146) |
| [YaelDillies/gibbs-measure](https://github.com/YaelDillies/gibbs-measure) | [#134](https://github.com/KiringYJ/fidelitylib/issues/134) |
| [YijunYuan/HarderNarasimhan](https://github.com/YijunYuan/HarderNarasimhan) | [#126](https://github.com/KiringYJ/fidelitylib/issues/126) |
| [Whysoserioushah/BrauerGroup](https://github.com/Whysoserioushah/BrauerGroup) | [#151](https://github.com/KiringYJ/fidelitylib/issues/151) |
| [mcdoll/DispersiveEquations](https://github.com/mcdoll/DispersiveEquations) | [Schrödinger #152](https://github.com/KiringYJ/fidelitylib/issues/152) |
| [Ivan-Sergeyev/seymour](https://github.com/Ivan-Sergeyev/seymour) | [#147](https://github.com/KiringYJ/fidelitylib/issues/147) |
| [girving/series](https://github.com/girving/series) | [#153](https://github.com/KiringYJ/fidelitylib/issues/153) |

| Candidate | Scope to investigate | Observed default ref |
| --- | --- | --- |
| [leanprover-community/add-combi](https://github.com/leanprover-community/add-combi) | Balog--Szemerédi--Gowers and additive VC dimension. Compare convolution and energy with PFR. [Modules](https://github.com/leanprover-community/add-combi/blob/master/AddCombi.lean) | `master` |
| [qinz1yang/differential-geometry](https://github.com/qinz1yang/differential-geometry) | Evaluate a full in-tree port of the [v0.1.5 snapshot](https://github.com/qinz1yang/differential-geometry/tree/bafefb7ce5ce7e40417641d67e6e95727b7bba1f), including Riemannian geometry, geometric PDEs, Ricci flow, and manifold topology. Map equivalent Mathlib declarations and trace bundled sources. [Apache-2.0](https://github.com/qinz1yang/differential-geometry/blob/bafefb7ce5ce7e40417641d67e6e95727b7bba1f/LICENSE) · [NOTICE](https://github.com/qinz1yang/differential-geometry/blob/bafefb7ce5ce7e40417641d67e6e95727b7bba1f/NOTICE) | `main` |
| [formal-applied-math/formal-mathfin](https://github.com/formal-applied-math/formal-mathfin) | Stochastic calculus and mathematical finance. Compare Itô and Girsanov APIs and check reduced benchmark statements. [Coverage](https://github.com/formal-applied-math/formal-mathfin/blob/main/README.md) | `main` |
| [optsuite/optlib](https://github.com/optsuite/optlib) | Canonical Optlib `candidate` for convex analysis, optimality conditions, and convergence of optimization algorithms. Compare existing Mathlib gradient, strong convexity, and cone APIs before selecting missing results. The shared [`Optlib-v4.24` branch snapshot](https://github.com/optsuite/optlib/tree/1ab89cf2c1c46bee690b7a13f0fdf697a491ba38) is a separate porting lead. [Coverage](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/README.md#code-explanations) · [Root Apache-2.0 license](https://github.com/optsuite/optlib/blob/5da27c5f95aa6a8a45b8c14b968ade4c13ff18c3/LICENSE) | `main` |
| [DominikPeters/optlib](https://github.com/DominikPeters/optlib) | Shared-history `candidate` scoped to additions on the fork's diverged `main`, including capped Lindahl equilibria, core and Pareto results, domain-aware subgradients, and KKT conditions for affine inequalities. Audit the fork-specific additions against current Mathlib and canonical Optlib. [Lindahl and KKT modules](https://github.com/DominikPeters/optlib/commit/2b8644c60627342b47732f708ec5d0c79c60fd7e) · [Root Apache-2.0 license](https://github.com/DominikPeters/optlib/blob/2b8644c60627342b47732f708ec5d0c79c60fd7e/LICENSE) | `main` |
| [YaelDillies/toric](https://github.com/YaelDillies/toric) | toric varieties | `master` |
| [chris-dare-dev/derived-alg-geo-lean](https://github.com/chris-dare-dev/derived-alg-geo-lean) | Derived algebraic geometry, including coherent sheaves and their cohomology, dg and derived categories, Bridgeland stability conditions, and Fourier–Mukai foundations. Check overlap with Mathlib and the `BridgelandStability` source tracked in [#169](https://github.com/KiringYJ/fidelitylib/issues/169). [Modules](https://github.com/chris-dare-dev/derived-alg-geo-lean/blob/main/DerivedAlgGeo.lean) · [MIT license and file-level Apache-2.0 notices](https://github.com/chris-dare-dev/derived-alg-geo-lean/blob/main/LICENSE.md) | `main` |
| [mcdoll/DynamicalSystems](https://github.com/mcdoll/DynamicalSystems) | Carathéodory ODEs and LaSalle/Lyapunov stability. Compare the flow API. [Modules](https://github.com/mcdoll/DynamicalSystems/blob/main/DynamicalSystems.lean) | `main` |
| [leanprover-community/physlib](https://github.com/leanprover-community/physlib) | physics-specific formalization library. [Recurring tracker #275](https://github.com/KiringYJ/fidelitylib/issues/275) | `master` |
| [LionSR/QICLean](https://github.com/LionSR/QICLean) | TNLean's quantum-channel, entropy, and spectral library. Compare density matrices and completely positive maps with Physlib. [Modules](https://github.com/LionSR/QICLean/blob/main/QICLean.lean) | `main` |
| [lecopivo/SciLean](https://github.com/lecopivo/SciLean) | scientific computing and applied-mathematics infrastructure | `master` |
| [LeanMachineLearning/LML](https://github.com/LeanMachineLearning/LML) | Bregman divergence, subgradients, and KL data processing. Compare `ForMathlib` with Mathlib and `lean-stat-learning-theory`. [Modules](https://github.com/LeanMachineLearning/LML/blob/main/LeanMachineLearning.lean) | `main` |
| [vihdzp/combinatorial-games](https://github.com/vihdzp/combinatorial-games) | Grundy theory, Nim, canonical forms, and loopy games. Compare terminating-game sums with `Prod.GameAdd`. [Modules](https://github.com/vihdzp/combinatorial-games/blob/master/CombinatorialGames.lean) | `master` |
| [leanprover/cslib](https://github.com/leanprover/cslib) | Computer science library. Compare finite-automaton language results with `Mathlib/Computability`. [Modules](https://github.com/leanprover/cslib/blob/main/Cslib.lean) · [Recurring tracker #276](https://github.com/KiringYJ/fidelitylib/issues/276) | `main` |
| [cslib-community/cslib-frontier](https://github.com/cslib-community/cslib-frontier) | Theoretical computer science developments on CSLib. Compare coverage with CSLib and Mathlib by topic and trace reused material through the upstream [NOTICE](https://github.com/cslib-community/cslib-frontier/blob/main/NOTICE). [Apache-2.0](https://github.com/cslib-community/cslib-frontier/blob/main/LICENSE) | `main` |
| [Verified-zkEVM/ArkLib](https://github.com/Verified-zkEVM/ArkLib) | Interactive oracle reductions, coding theory, and FRI. [Adaptive FRI bound](https://github.com/Verified-zkEVM/ArkLib/blob/main/ArkLib/ProofSystem/Fri/Spec/AdaptiveSoundness.lean) | `main` |

### Econlib

The planned `Econlib` root has one recurring tracker for cycles across its
sources. Record the reviewed scope and revision for each participating
repository. [Recurring tracker #277](https://github.com/KiringYJ/fidelitylib/issues/277)

| Candidate | Role and scope | Observed default ref |
| --- | --- | --- |
| [matheconlib/matheconlib](https://github.com/matheconlib/matheconlib) | Primary source candidate for microeconomic foundations, including preferences, choice, finite Afriat rationalization, strategic and Bayesian games, mechanism design, auctions, matching, and pure-exchange equilibrium. [Module index](https://github.com/matheconlib/matheconlib/blob/6795adb2db3a7ee7295d4c6481c13b06a95d4527/MathEconLib.lean) | `main` |
| [LeanEconomics/LeanEconomics](https://github.com/LeanEconomics/LeanEconomics) | Major source candidate for dynamic programming and quantitative macroeconomics, including heterogeneous-agent and overlapping-generations models, stationary equilibrium, and selected econometrics. [Module index](https://github.com/LeanEconomics/LeanEconomics/blob/d349b23e5a3aa7c1c5b578d9f9e02c420aa05523/LeanEconomics.lean) | `main` |
| [danlyng/Econlib](https://github.com/danlyng/Econlib) | Major source candidate for political economy, including social choice, welfare theorems, production equilibrium, and advanced game theory. Compare preference and equilibrium interfaces with MathEconLib before selecting shared definitions. [Module index](https://github.com/danlyng/Econlib/blob/d7bd9477476cade1c6695c8891746048ceddc52f/Econlib.lean) | `main` |

### Paper-scale and specialty leads

| Repository | Main issues |
| --- | --- |
| [b-mehta/exponential-ramsey](https://github.com/b-mehta/exponential-ramsey) | [#154](https://github.com/KiringYJ/fidelitylib/issues/154) |
| [b-mehta/ABC-Exceptions](https://github.com/b-mehta/ABC-Exceptions) | [#155](https://github.com/KiringYJ/fidelitylib/issues/155) |
| [teorth/sendov](https://github.com/teorth/sendov) | [#129](https://github.com/KiringYJ/fidelitylib/issues/129) |
| [alonamaloh/schoenflies-lean](https://github.com/alonamaloh/schoenflies-lean) | [#128](https://github.com/KiringYJ/fidelitylib/issues/128) |
| [plby/HopfProblem](https://github.com/plby/HopfProblem) | [Six-sphere complex structure #218](https://github.com/KiringYJ/fidelitylib/issues/218) |
| [ARGO-LABORATORY/Wolstenholme_1862](https://github.com/ARGO-LABORATORY/Wolstenholme_1862) | [#130](https://github.com/KiringYJ/fidelitylib/issues/130) |
| [0stellensatz/MassFormula](https://github.com/0stellensatz/MassFormula) | [#118](https://github.com/KiringYJ/fidelitylib/issues/118) |
| [ashvin-swaminathan/quartic-invariant](https://github.com/ashvin-swaminathan/quartic-invariant) | [#156](https://github.com/KiringYJ/fidelitylib/issues/156) |
| [karlesmarin/godsil-gutman-lean](https://github.com/karlesmarin/godsil-gutman-lean) | [Papers I–II #157](https://github.com/KiringYJ/fidelitylib/issues/157) |
| [catskillsresearch/scott1964](https://github.com/catskillsresearch/scott1964) | [#158](https://github.com/KiringYJ/fidelitylib/issues/158) |
| [yawara/odd-order](https://github.com/yawara/odd-order) | [#159](https://github.com/KiringYJ/fidelitylib/issues/159) |
| [LionSR/TNLean](https://github.com/LionSR/TNLean) | [FT-MPS #160](https://github.com/KiringYJ/fidelitylib/issues/160) |
| [sinhp/HoTTLean](https://github.com/sinhp/HoTTLean) | [Groupoid model #161](https://github.com/KiringYJ/fidelitylib/issues/161) |
| [oliver-butterley/SpectralThm](https://github.com/oliver-butterley/SpectralThm) | [#127](https://github.com/KiringYJ/fidelitylib/issues/127) |
| [FormalizedFormalLogic/Foundation](https://github.com/FormalizedFormalLogic/Foundation) | [Incompleteness and provability #162](https://github.com/KiringYJ/fidelitylib/issues/162) |
| [YuanheZ/lean-stat-learning-theory](https://github.com/YuanheZ/lean-stat-learning-theory) | [Published core #163](https://github.com/KiringYJ/fidelitylib/issues/163) |
| [sven-manthe/A-formalization-of-Borel-determinacy-in-Lean](https://github.com/sven-manthe/A-formalization-of-Borel-determinacy-in-Lean) | [#120](https://github.com/KiringYJ/fidelitylib/issues/120) |
| [abenenson/rellich-kondrachov](https://github.com/abenenson/rellich-kondrachov) | [#125](https://github.com/KiringYJ/fidelitylib/issues/125) |
| [math-xmum/Brouwer](https://github.com/math-xmum/Brouwer) | [#123](https://github.com/KiringYJ/fidelitylib/issues/123) |
| [harfe/fixed-point-theorems-lean4](https://github.com/harfe/fixed-point-theorems-lean4) | [#164](https://github.com/KiringYJ/fidelitylib/issues/164) |
| [kim-em/KnuthClaudeLean](https://github.com/kim-em/KnuthClaudeLean) | [#113](https://github.com/KiringYJ/fidelitylib/issues/113) |
| [vltanh/lean4-moving-sofa](https://github.com/vltanh/lean4-moving-sofa) | [#124](https://github.com/KiringYJ/fidelitylib/issues/124) |
| [vltanh/lean4-ambidextrous-sofa](https://github.com/vltanh/lean4-ambidextrous-sofa) | [#124](https://github.com/KiringYJ/fidelitylib/issues/124) |
| [mathlib-initiative/sum_product](https://github.com/mathlib-initiative/sum_product) | [#165](https://github.com/KiringYJ/fidelitylib/issues/165) |
| [platypii/integer-mult-bounds-lean](https://github.com/platypii/integer-mult-bounds-lean) | [#166](https://github.com/KiringYJ/fidelitylib/issues/166) |
| [smmercuri/zeta](https://github.com/smmercuri/zeta) | [Height 10011 #167](https://github.com/KiringYJ/fidelitylib/issues/167) |
| [zksecurity/simple-rbr-fri](https://github.com/zksecurity/simple-rbr-fri) | [#168](https://github.com/KiringYJ/fidelitylib/issues/168) |
| [Harry-Tech-Guide/Lean-4-Four-Color-Theorem-Formalization](https://github.com/Harry-Tech-Guide/Lean-4-Four-Color-Theorem-Formalization) | [Combinatorial theorem #132](https://github.com/KiringYJ/fidelitylib/issues/132) · [Related formalizations](#four-color-theorem) |
| [mo271/FormalBook](https://github.com/mo271/FormalBook) | [#198](https://github.com/KiringYJ/fidelitylib/issues/198) |
| [lean-dojo/LeanMillenniumPrizeProblems](https://github.com/lean-dojo/LeanMillenniumPrizeProblems) | [#200](https://github.com/KiringYJ/fidelitylib/issues/200) |

| Candidate | Scope to investigate | Observed default ref |
| --- | --- | --- |
| [a-dangelo/Lean-AG](https://github.com/a-dangelo/Lean-AG) | algebraic geometry, including scheme and Krull-dimension material | `main` |
| [bochum-crypto/subexponential-ecdl](https://github.com/bochum-crypto/subexponential-ecdl) | `reference-only` pending license review. The pinned revision has no `LICENSE` or `NOTICE` file. `ECDLog` formalizes Boolean tensor network encodings and a discrete-logarithm reduction for finite abelian groups, with an elliptic-curve instance. The formal guarantees cover correctness, failure probability, and query bounds for a given contraction solver. The subexponential time bound remains a conditional result in the paper. [Pinned Lean README](https://github.com/bochum-crypto/subexponential-ecdl/blob/de03d4b7e49c94086d2132d87af71a3fbb7b528d/lean/README.md) · [Paper, Appendix D](https://github.com/bochum-crypto/subexponential-ecdl/blob/de03d4b7e49c94086d2132d87af71a3fbb7b528d/subexponential-ecdl.pdf) | `main` |
| [CBirkbeck/resolutionOfSingularities](https://github.com/CBirkbeck/resolutionOfSingularities) | `reference-only` pending license review. Mirror of an anonymous Lean development. Bhatt and Kollár report a build of the original sources for resolution and semistable reduction in positive and mixed characteristic. The mirror also identifies characteristic-zero resolution statements. Statement fidelity and axiom dependencies remain to be audited. The imported sources have no verified reuse license. The comparator's Apache-2.0 license applies to the comparison material. [IAS announcement](https://www.math.ias.edu/~bhatt/resolutions/index.html) · [Pinned mirror and statement index](https://github.com/CBirkbeck/resolutionOfSingularities/blob/a3b7fb2d5c8451b026ddd92aa40477c26adc55db/README.md) · [Comparator license scope](https://github.com/CBirkbeck/resolutionOfSingularities/blob/a3b7fb2d5c8451b026ddd92aa40477c26adc55db/Comparator/README.md) | `main` |
| [felixpernegger/pibase-lean](https://github.com/felixpernegger/pibase-lean) | Lean formalizations of π-Base topology implications. Compare source definitions with Mathlib before selecting a theorem or counterexample. [Coverage dashboard](https://felixpernegger.github.io/pibase-lean/) | `master` |
| [uzum4ke/Bounded-proof-search-and-CDEBot](https://github.com/uzum4ke/Bounded-proof-search-and-CDEBot) | `reference-only` pending license review. In [Conor Sheridan's construction](https://github.com/uzum4ke/Bounded-proof-search-and-CDEBot/blob/10d28d81e67c5d8907b804326211042880934c62/README.md), [`cdebot_literal`](https://github.com/uzum4ke/Bounded-proof-search-and-CDEBot/blob/10d28d81e67c5d8907b804326211042880934c62/CDEBot/Install/LiteralEncounters.lean) states that for all sufficiently large budgets CDEBot cooperates with DUPOC and defects against EUPOD, with logarithmic bounds on shortest certificate lengths. Review the [headline axiom audit](https://github.com/uzum4ke/Bounded-proof-search-and-CDEBot/blob/10d28d81e67c5d8907b804326211042880934c62/CDEBot/Audit.lean) with the [pinned Mathlib and Foundation dependencies](https://github.com/uzum4ke/Bounded-proof-search-and-CDEBot/blob/10d28d81e67c5d8907b804326211042880934c62/lakefile.toml) on Lean 4.36.0. | `main` |

#### Penrose polynomial categorification

[dtubbenhauer/graphhomology](https://github.com/dtubbenhauer/graphhomology)
is a `candidate` with `reference-only` intake. At
[revision `563d153871d18f3d422868cbfa9a7592de3c1510`](https://github.com/dtubbenhauer/graphhomology/commit/563d153871d18f3d422868cbfa9a7592de3c1510),
the Lean project is packaged as
[`penrose_lean.zip`](https://github.com/dtubbenhauer/graphhomology/blob/563d153871d18f3d422868cbfa9a7592de3c1510/penrose_lean.zip)
(Git blob `5a5b7248917afaea62795312d45b43b470baeeda`).
It uses Lean `v4.19.0` and Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
[Root license (Unlicense)](https://github.com/dtubbenhauer/graphhomology/blob/563d153871d18f3d422868cbfa9a7592de3c1510/LICENSE)

The `Penrose` library accompanies
[Collison and Tubbenhauer's paper](https://arxiv.org/abs/2607.01632).
It covers the signed cube of resolutions for finite ribbon graphs, invariance
of graded homology, and connections to the Penrose polynomial and face colorings.

Upstream lists 40 numbered results in the archive's `CLAIM_INDEX.md`.
As documented in `ASSUMPTIONS.md`, Lemma 3A.5 assumes the virtual move
classification and Theorem 4B.1 uses a fixed-boundary presentation of the
cobordism category. Independent proof verification and per-file license
review remain pending.

#### Symmetric q-stability on the Boolean cube

[google-research/symmetric-q-stability-lean](https://github.com/google-research/symmetric-q-stability-lean)
is a `candidate` with `reference-only` intake. The pinned revision is release
`v1.0.0` at [`d891d0d792fccc54fb9d4cd7a61ac6756678141d`](https://github.com/google-research/symmetric-q-stability-lean/commit/d891d0d792fccc54fb9d4cd7a61ac6756678141d).
It uses Lean `v4.33.1` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
[Release assets](https://github.com/google-research/symmetric-q-stability-lean/releases/tag/v1.0.0) ·
[Apache-2.0](https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/LICENSE) ·
[Dependency pins and third-party notices](https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/THIRD_PARTY_NOTICES.md)

The `QStab`, `YuHalf`, and `YuQ9` libraries cover symmetric q-stability of
balanced bounded functions for `q ∈ [1/2, 9]` and `ρ ∈ [-1, 1]`, including
the balanced Courtade–Kumar entropy inequality. The equality results
characterize signed dictators at `0 < |ρ| < 1` for the entropy inequality and
the power inequalities with `q ≠ 1`.
[Paper by Javanmard, Mirrokni, and Woodruff](https://arxiv.org/abs/2612.11578v1) ·
[Lean specifications and statement map](https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/REVIEW_GUIDE.md#22-propositions-and-the-papers-theorems)

Upstream reports compositional kernel verification. Its 30 gate runs checked
the backbone, which includes the nine `YuHalf` headline theorems, and 29
closed slab theorems. The Lean assembly check matched all 29 slab theorem
types to the hypotheses of the theorem deriving the 13 `YuQ9` propositions.
The gated declarations depend only on `propext`, `Classical.choice`, and
`Quot.sound`. The single-term assembly in `YuQ9/GateCheckFull.lean` remains
unelaborated and requires more than 220 GiB of RAM according to upstream. The
full release sources occupy 169.7 GiB unpacked. Verification on the Fidelity
toolchain remains pending.
[Verification record](https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/final/VERIFICATION_RECORD.md) ·
[Rebuild instructions](https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/HOW_TO_VERIFY.md)

A first porting audit could compare the noise operator and Fourier–Walsh
theory with the current library and assess the balanced Courtade–Kumar
inequality and its equality case in `YuQ9.HeadlineH0`, reusing `Real.binEntropy`.
[HeadlineH0 source](https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/browse/YuQ9/HeadlineH0.lean)

#### Elliptic regularity

The initial audit maps `PDEFoundation` to Mathlib and uses a representative
Harnack theorem to check compatibility. [PDE foundations audit #224](https://github.com/KiringYJ/fidelitylib/issues/224).

| Repository | Role and scope | Observed default ref |
| --- | --- | --- |
| [scottnarmstrong/EllipticRegularityLean](https://github.com/scottnarmstrong/EllipticRegularityLean) | Primary `candidate` for weak derivatives, Sobolev spaces, and divergence-form weak solutions in `PDEFoundation`. [Results index](https://github.com/scottnarmstrong/EllipticRegularityLean/blob/main/RESULTS.md) | `main` |
| [scottnarmstrong/CoarseDeGiorgi](https://github.com/scottnarmstrong/CoarseDeGiorgi) | Independent `candidate` for coarse elliptic estimates and sharpness with symmetric, possibly degenerate or unbounded coefficients. [Pinned `CoarseGraining` dependency](https://github.com/scottnarmstrong/CoarseDeGiorgi/blob/main/lake-manifest.json) | `main` |
| [scottnarmstrong/DeGiorgi](https://github.com/scottnarmstrong/DeGiorgi) | Archived `reference-only` source for comparing classical uniformly elliptic results on balls, including nonsymmetric coefficients, and for tracing proof provenance. | `main` |

#### LeanPDE

[LeanPDE](https://leandojo.org/leanpde.html) combines PDE theory in PDEAtlas,
symbolic computation and certificate checking in SymLean, and numerical
arithmetic in FloatLib. BlowupZoo uses all three at the revisions below. These
snapshots use Lean `v4.36.0`. Check compatibility with the
[Fidelity toolchain](lean-toolchain) during intake. [BlowupZoo dependency pins](https://github.com/lean-dojo/BlowupZoo/blob/a56b8587da692ac8e8125847ac18218575e9eecf/lake-manifest.json).

| Repository | Role and scope | Observed default ref |
| --- | --- | --- |
| [lean-dojo/PDEAtlas](https://github.com/lean-dojo/PDEAtlas) | `candidate` for weak derivatives, Sobolev spaces, and weak formulations. Compare with Mathlib and the `PDEFoundation` audit in [#224](https://github.com/KiringYJ/fidelitylib/issues/224). Apache-2.0 excludes 42 Alpöge–Buckmaster modules included with permission from their authors. [Blueprint](https://lean-dojo.github.io/PDEAtlas/) · [Pinned NOTICE](https://github.com/lean-dojo/PDEAtlas/blob/69b65dd04186182aa355898ce14a82f2ba3a8834/NOTICE) | `main` |
| [lean-dojo/SymLean](https://github.com/lean-dojo/SymLean) | `candidate` for symbolic computation and certified real bounds through `cas` and `cega`. Audit division and other definedness conditions under the [operator fidelity policy](FORK_DESIGN.md#official-lean-and-operator-fidelity). Check the trust boundary between certificate search and Lean proof checking. [Trust assumptions](https://github.com/lean-dojo/SymLean/blob/27d1ee4cf3ecfca6255ab19679a7850be10caa10/TRUST.md) · [Apache-2.0 and notices](https://github.com/lean-dojo/SymLean/blob/27d1ee4cf3ecfca6255ab19679a7850be10caa10/NOTICE) | `main` |
| [lean-dojo/FloatLib](https://github.com/lean-dojo/FloatLib) | `candidate` for exact dyadic arithmetic, formally verified floating-point arithmetic, and interval enclosures. Compare Mathlib's dyadic API and review the hypotheses and proof coverage of execution backends. [Trust assumptions](https://github.com/lean-dojo/FloatLib/blob/cae852a3ad458573386ec4574c0a46960fb5ac30/TRUST.md) · [Root MIT license](https://github.com/lean-dojo/FloatLib/blob/cae852a3ad458573386ec4574c0a46960fb5ac30/LICENSE) · [Third-party notices](https://github.com/lean-dojo/FloatLib/blob/cae852a3ad458573386ec4574c0a46960fb5ac30/third_party/README.md) | `main` |
| [lean-dojo/BlowupZoo](https://github.com/lean-dojo/BlowupZoo) | `reference-only` downstream benchmark for PDE foundations and numerical certificates. Level 8 covers nonuniqueness of suitable Leray–Hopf solutions for unforced Navier–Stokes. Level 9 unforced finite-time blowup remains conditional on a profile and certificate that have yet to be released. [Level 8 paper](https://arxiv.org/abs/2612.04720v1) · [Level 9 conditions](https://lean-dojo.github.io/BlowupZoo/ladder/assumptions/unforced-navier-stokes.html) · [Apache-2.0 and permission-only imports](https://github.com/lean-dojo/BlowupZoo/blob/a56b8587da692ac8e8125847ac18218575e9eecf/NOTICE) | `main` |

### Recent and AI-assisted leads

Review source-reported claims under the ordinary [intake procedure](#intake-procedure).

| Repository | Main issues |
| --- | --- |
| [mattrobball/BridgelandStability](https://github.com/mattrobball/BridgelandStability) | [#169](https://github.com/KiringYJ/fidelitylib/issues/169) |
| [marcmorningstar/lean4-ergodic-theory](https://github.com/marcmorningstar/lean4-ergodic-theory) | [Oseledets #170](https://github.com/KiringYJ/fidelitylib/issues/170) |
| [will1491/RiemannDynamics](https://github.com/will1491/RiemannDynamics) | [#171](https://github.com/KiringYJ/fidelitylib/issues/171) |
| [MerLeanProver/ACMaxConjecture](https://github.com/MerLeanProver/ACMaxConjecture) | [#172](https://github.com/KiringYJ/fidelitylib/issues/172) |
| [tadamcz/mean-value-problem](https://github.com/tadamcz/mean-value-problem) | [#173](https://github.com/KiringYJ/fidelitylib/issues/173) |
| [tadamcz/erdos548](https://github.com/tadamcz/erdos548) | [#174](https://github.com/KiringYJ/fidelitylib/issues/174) |
| [tadamcz/erdos571](https://github.com/tadamcz/erdos571) | [#175](https://github.com/KiringYJ/fidelitylib/issues/175) |
| [Yuren-Tang/erdos-306](https://github.com/Yuren-Tang/erdos-306) | [#176](https://github.com/KiringYJ/fidelitylib/issues/176) |
| [daizisheng/erdos-306](https://github.com/daizisheng/erdos-306) | `reference-only` pending license review. Compare S. Li's Lean formalization of the elementary proof with Tang's development for [#176](https://github.com/KiringYJ/fidelitylib/issues/176). The [pinned README](https://github.com/daizisheng/erdos-306/blob/1314c9a8bcedaaf986f61fb6cd7129a834116abb/README.md) reports a proof using only Lean's standard axioms. |
| [openai/NavierStokesAndEuler](https://github.com/openai/NavierStokesAndEuler) | [Navier–Stokes #179](https://github.com/KiringYJ/fidelitylib/issues/179) · [Euler #180](https://github.com/KiringYJ/fidelitylib/issues/180) |
| [openai/ten-proofs](https://github.com/openai/ten-proofs) | [#193](https://github.com/KiringYJ/fidelitylib/issues/193) |
| [openai/cdc-lean](https://github.com/openai/cdc-lean) | [#177](https://github.com/KiringYJ/fidelitylib/issues/177) |
| [anthropics/formal-math](https://github.com/anthropics/formal-math) | [Zeta and Dirichlet zeros #194](https://github.com/KiringYJ/fidelitylib/issues/194) · [3SUM and APSP #195](https://github.com/KiringYJ/fidelitylib/issues/195) · [Counting and ETH #196](https://github.com/KiringYJ/fidelitylib/issues/196) · [VP–VNP #197](https://github.com/KiringYJ/fidelitylib/issues/197) |
| [anthropics/fermats-last-theorem](https://github.com/anthropics/fermats-last-theorem) | [#140](https://github.com/KiringYJ/fidelitylib/issues/140) |
| [openai/PrimeGaps186](https://github.com/openai/PrimeGaps186) | [#178](https://github.com/KiringYJ/fidelitylib/issues/178) |
| [openai/LongGapsBetweenPrimes](https://github.com/openai/LongGapsBetweenPrimes) | [#131](https://github.com/KiringYJ/fidelitylib/issues/131) |
| [Vilin97/Autoformalization](https://github.com/Vilin97/Autoformalization) | [Landau #190](https://github.com/KiringYJ/fidelitylib/issues/190) · [Vanishing #191](https://github.com/KiringYJ/fidelitylib/issues/191) · [Splitting spheres #192](https://github.com/KiringYJ/fidelitylib/issues/192) |
| [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks) | [#114](https://github.com/KiringYJ/fidelitylib/issues/114) |
| [AxiomMath/ClusterAlgebras](https://github.com/AxiomMath/ClusterAlgebras) | [#182](https://github.com/KiringYJ/fidelitylib/issues/182) |
| [AxiomMath/CFSG](https://github.com/AxiomMath/CFSG) | [#183](https://github.com/KiringYJ/fidelitylib/issues/183) |
| [AxiomMath/CFSGCorollary](https://github.com/AxiomMath/CFSGCorollary) | [#184](https://github.com/KiringYJ/fidelitylib/issues/184) |
| [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis) | [#185](https://github.com/KiringYJ/fidelitylib/issues/185) |
| [mccorvie/riemann-masullo](https://github.com/mccorvie/riemann-masullo) | [Hecke foundations #186](https://github.com/KiringYJ/fidelitylib/issues/186) |
| [math-inc/strongpnt](https://github.com/math-inc/strongpnt) | [#142](https://github.com/KiringYJ/fidelitylib/issues/142) |
| [tristanbuckmaster/navier-stokes](https://github.com/tristanbuckmaster/navier-stokes) | [#181](https://github.com/KiringYJ/fidelitylib/issues/181) |
| [yang-mills-group/OpenAI-YM-20261028](https://github.com/yang-mills-group/OpenAI-YM-20261028) | [#187](https://github.com/KiringYJ/fidelitylib/issues/187) |
| [andersonwu2000/Asterism-formalizations](https://github.com/andersonwu2000/Asterism-formalizations) | [Five-body #188](https://github.com/KiringYJ/fidelitylib/issues/188) · [Cocircular #189](https://github.com/KiringYJ/fidelitylib/issues/189) |
| [gotrevor/lean-gallery](https://github.com/gotrevor/lean-gallery) | [#199](https://github.com/KiringYJ/fidelitylib/issues/199) |
| [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) | [#201](https://github.com/KiringYJ/fidelitylib/issues/201) |
| [leanprover/lean-eval](https://github.com/leanprover/lean-eval) | [#219](https://github.com/KiringYJ/fidelitylib/issues/219) |
| [ImperialCollegeLondon/AnnalsChallenge](https://github.com/ImperialCollegeLondon/AnnalsChallenge) | [#202](https://github.com/KiringYJ/fidelitylib/issues/202) |

| Candidate | Scope to investigate | Observed default ref |
| --- | --- | --- |
| [merely-true/merely-true](https://github.com/merely-true/merely-true) | AI-generated Lean library with CI-only merge decisions | `main` |
| [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti) | Continuously developed Lean library with human roadmaps and AI implementation and review. [Recurring tracker #273](https://github.com/KiringYJ/fidelitylib/issues/273) | `main` |
| [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) | PaperLib supplies reusable background theory for Formal Papers. Select coherent modules, check overlap with Mathlib, TauCeti, CSLib, and cslib-frontier, and audit transitive `megatheorem` axiom dependencies. [Dependency pins](https://github.com/google-deepmind/formal-papers/blob/main/lake-manifest.json) · [Apache-2.0](https://github.com/google-deepmind/formal-papers/blob/main/LICENSE) | `main` |
| [google-deepmind/superhuman](https://github.com/google-deepmind/superhuman) | Prioritize reusable class group theory for imaginary quadratic fields in the [Cohen–Lenstra archives](https://github.com/google-deepmind/superhuman/blob/40c1a885f5c9a8fee7fd857fce1d661ceb8210d9/cohen_lenstra/README.md#lean-4-formalization) on average 5-torsion (Lean 4.33.1) and the second moment of 3-torsion (Lean 4.33.0). The 3-torsion paper also treats real quadratic fields, which the Lean proof omits. Check the [archive hashes](https://github.com/google-deepmind/superhuman/blob/40c1a885f5c9a8fee7fd857fce1d661ceb8210d9/cohen_lenstra/SHA256SUMS) before review. Other leads include [Erdős–Hajnal for paths and co-paths](https://github.com/google-deepmind/superhuman/blob/40c1a885f5c9a8fee7fd857fce1d661ceb8210d9/FutureMath/Erdos-Hajnal/README.md) and [LEAP solutions](https://github.com/google-deepmind/superhuman/blob/40c1a885f5c9a8fee7fd857fce1d661ceb8210d9/leap/README.md). [License terms](https://github.com/google-deepmind/superhuman/blob/40c1a885f5c9a8fee7fd857fce1d661ceb8210d9/README.md#license-and-disclaimer) specify Apache-2.0 for software and CC BY 4.0 for other materials. | `main` |
| [CBirkbeck/AINTLIB](https://github.com/CBirkbeck/AINTLIB) | AI-reviewed library permitting `sorry`. Compare its [adic spaces](https://github.com/CBirkbeck/AINTLIB/tree/main/projects/AdicSpaces) with Lean 3 perfectoid and current valuation theory. | `main` |
| [anotb/collatz-density-87](https://github.com/anotb/collatz-density-87) | Rahil Banthia's [`density_87`](https://github.com/anotb/collatz-density-87/blob/b4f13fb5773eef57d9d4f98de1f6d2850a8ec2ce/Level/KorobovProof/Target.lean#L118-L130) states that for every `N`, at least `⌊N / 2^(2^(2^87))⌋` odd `n < N` reach 1 within `⌊10.46 log n⌋` ordinary and `⌊3.4881 log n⌋` accelerated Collatz steps. Review the new exponential sum estimate separately from Axiom Math's bundled formalization of Kenny Lau's theorem. [Apache-2.0](https://github.com/anotb/collatz-density-87/blob/b4f13fb5773eef57d9d4f98de1f6d2850a8ec2ce/LICENSE) · [NOTICE](https://github.com/anotb/collatz-density-87/blob/b4f13fb5773eef57d9d4f98de1f6d2850a8ec2ce/NOTICE) | `main` |
| [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics) | Colin Defant's [Lean formalization](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/formalization.yaml) of Richard P. Stanley's *Enumerative Combinatorics*, Vols. 1 and 2, including both appendices to Chapter 7. The [comparator configuration](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/Comparator/comparator.json) lists 957 distinct theorem names. Check for overlap with Mathlib's incidence algebras and Catalan numbers. [Apache-2.0](https://github.com/AxiomMath/EnumerativeCombinatorics/blob/21382f1a5df31de0b713e59fd2bd0f8318cd6bfa/LICENSE) | `main` |
| [Proszeopomoc/skolem-order6-lean](https://github.com/Proszeopomoc/skolem-order6-lean) | `reference-only` pending license review. [Michał Machura's formalization](https://github.com/Proszeopomoc/skolem-order6-lean/blob/720bba53d59ac7d0eaec347d752c9317bf90cbf1/README.md) of an earlier proof by Tornado guy treats a single order-six Skolem instance. [`Orbital.order6_no_zero`](https://github.com/Proszeopomoc/skolem-order6-lean/blob/720bba53d59ac7d0eaec347d752c9317bf90cbf1/FormerHard6.lean) states that the recurrence with closed form $u_n = 8\Re((8+i)^n) + 4\Re((-4+7i)^n) + n$ has no zero for $n \in \mathbb{N}$. The [Lean 4.35.0 verification log](https://github.com/Proszeopomoc/skolem-order6-lean/blob/720bba53d59ac7d0eaec347d752c9317bf90cbf1/LEAN_VERIFICATION.txt) reports only Lean's three standard axioms. Independent replay is pending. | `main` |

#### Property B for five-uniform hypergraphs

[johnaziz23/property-b-41](https://github.com/johnaziz23/property-b-41/blob/1d8270b8cfa37bbcafa628de0e75f81e1fba926e/VERIFICATION.md) ·
[Proof audit #285](https://github.com/KiringYJ/fidelitylib/issues/285) ·
`reference-only` pending license review.

John Aziz's [theorem](https://github.com/johnaziz23/property-b-41/blob/1d8270b8cfa37bbcafa628de0e75f81e1fba926e/PropertyB41/Finish41.lean)
states that every family of at most 40 five-element sets admits a two-coloring
with both colors on each edge, giving the lower bound `m(5) ≥ 41`.
The [statement](https://github.com/johnaziz23/property-b-41/blob/1d8270b8cfa37bbcafa628de0e75f81e1fba926e/PropertyB41/Core.lean)
allows repeated edges and arbitrary ambient types. The
[axiom report](https://github.com/johnaziz23/property-b-41/blob/1d8270b8cfa37bbcafa628de0e75f81e1fba926e/final-axioms.txt)
lists 138 compiler-backed `native_decide` dependencies. The saved replay
reused compiled modules. Review kernel-checkable certificates and compare
the list representation with [Mathlib's hypergraphs](Mathlib/Combinatorics/Hypergraph/Basic.lean).

#### By-The-Numbers

[John-Colvin/By-The-Numbers](https://github.com/John-Colvin/By-The-Numbers/blob/5580c0f6b130554bd190af72312b662d70b537fb/README.md) ·
[Recurring tracker #286](https://github.com/KiringYJ/fidelitylib/issues/286) ·
`reference-only` pending license review.

The initial catalogue covers results 0–16 in number theory, combinatorics
and probability, including several on odd Collatz orbits. Match the published
SHA-256 hashes to [original releases](https://github.com/John-Colvin/By-The-Numbers/tree/5580c0f6b130554bd190af72312b662d70b537fb/Results).
Check [revisions](https://github.com/John-Colvin/By-The-Numbers/tree/5580c0f6b130554bd190af72312b662d70b537fb/Improved)
separately for corrections and added references. Compare the binary Bₕ code
bounds in results 4–6 as a family.

#### Four Color Theorem

[Combinatorial theorem #132](https://github.com/KiringYJ/fidelitylib/issues/132)
tracks the [Harry-Tech-Guide specification](https://github.com/Harry-Tech-Guide/Lean-4-Four-Color-Theorem-Formalization/blob/5827daedcf71c0f9992a29fda7ecb4c588d3a6b2/Spec.lean)
for face coloring of finite hypermaps with an involutive edge permutation.
[Real-plane theorem #284](https://github.com/KiringYJ/fidelitylib/issues/284)
depends on that work. Compare both Lean developments below with
[Rocq fourcolor](https://github.com/rocq-community/fourcolor) and use one
combinatorial proof. Check the reduction from general hypermaps to the
required domain or prove a common generalization.

- [RBarish-UTokyo/FourColorTheorem-Lean4](https://github.com/RBarish-UTokyo/FourColorTheorem-Lean4/blob/20fa34599f5189dd569d96dd22f306c94ab1c446/README.md)
  is the primary candidate for [simple maps of the real plane](https://github.com/RBarish-UTokyo/FourColorTheorem-Lean4/blob/20fa34599f5189dd569d96dd22f306c94ab1c446/Solution.lean).
  It generates the 633 reducibility certificates in Lean during the build.
  [Apache-2.0](https://github.com/RBarish-UTokyo/FourColorTheorem-Lean4/blob/20fa34599f5189dd569d96dd22f306c94ab1c446/LICENSE) ·
  [NOTICE and CeCILL-B attribution](https://github.com/RBarish-UTokyo/FourColorTheorem-Lean4/blob/20fa34599f5189dd569d96dd22f306c94ab1c446/NOTICE)
- [corun1024/4ct](https://github.com/corun1024/4ct/blob/3db71e0a786a1f19be04c5266fe3d06fed216885/FourColor/Complete.lean)
  supplies an alternative proof and [equivalences with Mathlib topology](https://github.com/corun1024/4ct/blob/3db71e0a786a1f19be04c5266fe3d06fed216885/FourColor/RealPlaneMathlib.lean).
  Its [external generators](https://github.com/corun1024/4ct/blob/3db71e0a786a1f19be04c5266fe3d06fed216885/README.md#reproducing-the-certificates)
  produce Lean modules for kernel checking.
  [MIT and CeCILL-B attribution](https://github.com/corun1024/4ct/blob/3db71e0a786a1f19be04c5266fe3d06fed216885/LICENSE)

Both projects report only Lean's three standard axioms for the final
theorem. Independent replay and statement comparison remain pending.

#### Exotic four-spheres and the smooth four-dimensional Poincaré conjecture

- **OpenAI, `openai/math` (family 381), commit `231fff3d`**. `reference-only`.
  `OAI.Yamabe.exotic_four_sphere_exists` proves that a smooth four-manifold is
  homeomorphic to the standard four-sphere and has no diffeomorphism to it.
  [Lean proof](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Yamabe/ExoticSphere.lean) ·
  [Formalization scope](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/docs/381.md) ·
  [Lean directory license (Apache-2.0)](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/LICENSE)
- **Levent Alpöge (Anthropic), `manolesc/ExoticFourSphere`, commit `5845c7a2`**.
  `reference-only` pending verification of redistribution permission. Ciprian
  Manolescu posted the development with Alpöge's permission to share it.
  `MonopoleEquations.existsExoticFourSphere` gives a different construction
  of a smooth four-manifold homotopy equivalent to the standard four-sphere
  and with no diffeomorphism to it.
  [Lean proof](https://github.com/manolesc/ExoticFourSphere/blob/5845c7a2c1838138f1b73a862cb7225736977f77/ExoticFourSphere.lean) ·
  [Attribution and sharing permission](https://github.com/manolesc/ExoticFourSphere/blob/5845c7a2c1838138f1b73a862cb7225736977f77/README.md)
- **Kim Morrison and contributors, `kim-em/exotic-s4`, commit `2578fe30`**.
  `reference-only`. This project develops a Lean formalization of the Khovanov
  homology and skein lasagna module argument from the OpenAI preprints.
  At this revision, `ExoticS4.smooth_poincare_dimension_four_false` still
  depends on `sorryAx` through the existence of the derived gluing theory and
  the joint detection inputs.
  [Formalization plan](https://github.com/kim-em/exotic-s4/blob/2578fe30b65e81c00792126a2c068db768648af8/PLAN.md) ·
  [Proof status](https://github.com/kim-em/exotic-s4/blob/2578fe30b65e81c00792126a2c068db768648af8/blueprint/admissions.md) ·
  [Apache-2.0](https://github.com/kim-em/exotic-s4/blob/2578fe30b65e81c00792126a2c068db768648af8/LICENSE)

Andrew Sutherland independently rebuilt and kernel-checked the OpenAI and
Alpöge developments at the revisions above. His verification includes Lean
proofs of the equivalence of their two statements of the counterexample.
[Independent verification](https://math.mit.edu/~drew/exotic4sphere/)

#### Vaught's conjecture

Both `reference-only` candidates address the perfect-set formulation. Each
reports exactly ℵ₁ isomorphism classes of countably infinite models and no
nonempty perfect set of pairwise nonisomorphic models on ℕ. The count alone
refutes the cardinal formulation only if the continuum exceeds ℵ₁.

- [cameronfreer/vaught-conjecture-counterexample](https://github.com/cameronfreer/vaught-conjecture-counterexample/blob/7c5a55e45a93f3aba053c9afdcc306e3d04c99b3/README.md)
  by Nathanael Ackerman, Cameron Freer and Robin Knight (AFK) gives an
  [infinitary counterexample](https://github.com/cameronfreer/vaught-conjecture-counterexample/blob/7c5a55e45a93f3aba053c9afdcc306e3d04c99b3/VaughtConjecture/MainTheorem/GrowthLevelRoute.lean)
  using the sentence `baseLanguage.densitySentence` in $L_{\omega_1,\omega}$.
  [Apache-2.0](https://github.com/cameronfreer/vaught-conjecture-counterexample/blob/7c5a55e45a93f3aba053c9afdcc306e3d04c99b3/LICENSE)
- [MatthewHT/Vaughts-conjecture](https://github.com/MatthewHT/Vaughts-conjecture/blob/b8573d41cce7f417865b19a29c83e49da4bcb05c/lean/README.md)
  contains Matthew Harrison-Trainor's transfer to a complete first-order
  theory in a countable language. [`Transfer.complete_spectrum`](https://github.com/MatthewHT/Vaughts-conjecture/blob/b8573d41cce7f417865b19a29c83e49da4bcb05c/lean/VaughtSolution.lean)
  uses an [adaptation of AFK snapshot `abcfb65`](https://github.com/MatthewHT/Vaughts-conjecture/blob/b8573d41cce7f417865b19a29c83e49da4bcb05c/lean/vendor/README.md).
  [Apache-2.0 for code only](https://github.com/MatthewHT/Vaughts-conjecture/blob/b8573d41cce7f417865b19a29c83e49da4bcb05c/lean/LICENSE) ·
  [Third-party notices](https://github.com/MatthewHT/Vaughts-conjecture/blob/b8573d41cce7f417865b19a29c83e49da4bcb05c/lean/NOTICE)

Both projects restrict their main theorem checks to Lean's three standard
axioms. Independent replay and comparison of the two AFK revisions remain
pending.

### Reformalization references

These sources support comparisons across proof assistants under the
[reformalization policy](.github/CONTRIBUTING.md#recovery-modes).

| Repository | Main issues |
| --- | --- |
| [hol-light-family/Flyspeck](https://github.com/hol-light-family/Flyspeck) | [#135](https://github.com/KiringYJ/fidelitylib/issues/135) |
| [agda/cubical](https://github.com/agda/cubical) | [#136](https://github.com/KiringYJ/fidelitylib/issues/136) |
| [rocq-community/fourcolor](https://github.com/rocq-community/fourcolor) | [Combinatorial theorem #132](https://github.com/KiringYJ/fidelitylib/issues/132) · [Real-plane theorem #284](https://github.com/KiringYJ/fidelitylib/issues/284) |

### Discovery feeds

Use these catalogues to locate original repositories and review evidence.

| Feed | Use | Observed default ref |
| --- | --- | --- |
| [dzackgarza/formalization-corpus](https://github.com/dzackgarza/formalization-corpus) | searchable cross-repository formalization index for discovery and reuse checks | `main` |
| [LeanPool/lean-pool](https://github.com/LeanPool/lean-pool) | provenance-indexed collection. The earlier `Vilin97/lean-pool` is now a fork. [Recurring tracker #274](https://github.com/KiringYJ/fidelitylib/issues/274) | `main` |
| [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures) | [Problem catalogue](https://github.com/1337isnot1337/solved-conjectures/blob/main/CONTENTS.md) with proofs, counterexamples, and partial results in combinatorics, number theory, graph theory, and discrete geometry. Use the [per-result Lean status](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/lean-status.md) to identify formalizations for review. | `main` |
| [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents) | Left to Solve's catalogue of mathematical problems and Lean submissions. Use the [verification guide](https://github.com/lefttosolve2/open-math-agents/blob/main/VERIFY.md) to trace a result to its pinned statement and proof, and the [NOTICE](https://github.com/lefttosolve2/open-math-agents/blob/main/NOTICE) to check source attribution and licenses. | `main` |
| [prove2me/formalpedia](https://github.com/prove2me/formalpedia) | Daily export of the [Prove2Me catalogue](https://prove2.me/formalpedia) with Lean statements, definitions, and solutions. Use the [export documentation](https://github.com/prove2me/formalpedia/blob/main/README.md) and per-environment indexes to trace authorship, proof status, and dependencies. | `main` |
| [leanprover-community/LeanProject](https://github.com/leanprover-community/LeanProject) | template with a [catalogue of downstream projects](https://github.com/leanprover-community/LeanProject#selected-projects-using-this-template) | `main` |
| [leanprover/reservoir](https://github.com/leanprover/reservoir) | [public Lean package index](https://reservoir.lean-lang.org/) for locating package sources and releases | `master` |
| [PalomarRegistry/PalomarWeb](https://github.com/PalomarRegistry/PalomarWeb) | [Palomar Registry](https://palomar-registry.org/) entries point to pinned projects and review evidence. The [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate) documents the `formalization.yaml` metadata | `main` |
| [Formal Papers period repositories](https://github.com/google-deepmind/formal-papers#organization-of-downstream-formal-papers--repositories) | Search the [official catalogue](https://google-deepmind.github.io/formal-papers/) and locate the standalone package in `google-deepmind/formal-papers-<period>`. Record the work and version, repository commit, package path, and PaperLib pin. Compare statements with the source work and recheck the axioms reported in `formalization.yaml`. [Example work metadata](https://github.com/google-deepmind/formal-papers-2024/blob/main/arxiv/2407.14091/formalization.yaml) | `main` |
| [openai/math](https://github.com/openai/math) | manuscripts and Lean artifacts. Use the [per-result formalization catalogue](https://github.com/openai/math/blob/main/lean/formalization.yaml) to locate statements and verification configurations | `main` |
| [pi-base/data](https://github.com/pi-base/data) | topology counterexamples and implication references. Compare the underlying definitions and cited proofs with `pibase-lean` | `main` |
| [isabelle-prover/mirror-afp-devel](https://github.com/isabelle-prover/mirror-afp-devel) | development mirror of the [Isabelle Archive of Formal Proofs](https://isa-afp.org/). Follow the selected entry's authorship, dependencies, and license for reformalization | `master` |

## Required Intake Record

Promote a candidate to `accepted`, or add an active source, only after recording
all applicable fields:

```text
Source ID:
Repository owner/name:
Canonical URL:
Local remote name: none | <name>
Source revision:
Tracked refs:
History relationship: shared | unrelated | unknown
License and version:
License evidence at revision:
NOTICE / attribution obligations:
Third-party or per-file exceptions:
Intended mode: reference-only | dependency | cherry-pick | source-port
Mathematical scope:
In-tree destination modules (if applicable):
Proof status: verified | conditional | incomplete | unknown
Axioms / sorry / generated-code status:
Overlap and deduplication plan:
Provenance mapping:
Migration notes:
Verification:
Status: candidate | accepted | migrating | integrated | declined | paused
```

`accepted` records selection, `migrating` records work in progress, and
`integrated` requires completed provenance, migration, and verification. Apply
the [complete-migration contract](FORK_DESIGN.md#complete-migrations) and record
the proved boundaries of independently deferred foundational issues.

## Intake Procedure

1. Identify the exact repository and immutable source revision.
2. Inspect the license at that revision, per-file headers, bundled third-party
   material, and any `NOTICE` or attribution requirements. If permission is
   absent, unclear, or incompatible, keep the source reference-only pending a
   separate license review.
3. Audit the mathematical statements, assumptions, proof dependencies, axioms,
   `sorry`s, generated artifacts, and fidelity to the cited mathematics.
4. Search the maintained tree and other candidates for equivalent declarations
   before importing another version of the same concept.
5. Choose the integration mode. For shared history, review coherent commits
   for selective cherry-pick or porting. For an independent history, select
   a reviewed source port or a Lake dependency on an independently versioned
   library. Reference-only entries record the source without importing code.
   Remote discovery alone grants no integration authority. For in-tree work,
   record the proposed destination modules and any split between `Mathlib/`
   and `Archive/` under the
   [placement policy](FORK_DESIGN.md#mathematical-scope-and-placement).
6. Record file- or declaration-level provenance and preserve applicable notices
   before editing the imported material.
7. Integrate accepted content in the recorded mode. For in-tree work, reuse
   the canonical mathematical API and follow the conventions for the selected
   destination.
8. Run mathematical and technical review at the final integrated state, then
   update the record to `integrated` only when the evidence is complete.

## License References

Decide license compatibility for the exact source and distribution.

- [Apache License 2.0, section 4](https://www.apache.org/licenses/LICENSE-2.0.html)
  states its redistribution conditions, including providing the license,
  marking modified files, retaining applicable notices, and carrying forward
  applicable `NOTICE` attribution.
- [GitHub's repository licensing documentation](https://docs.github.com/en/repositories/managing-your-repositorys-settings-and-features/customizing-your-repository/licensing-a-repository)
  explains that public visibility without a license does not grant general
  permission to reproduce, distribute, or create derivative works.
