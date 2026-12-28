# Fidelity Design Charter

## Purpose

Fidelity is an independent downstream mathematical library built on mathlib.
It prioritizes mathematical fidelity, interoperability between theories, and
a public API that mathematicians can use in substantial formalizations.

This charter governs library-wide design decisions. The Lean definitions and
theorems specify the current API. Module docstrings explain its mathematical
meaning, design choices, and use. Regression tests and linters check the
behavior their coverage supports.

- [Contribution guide](.github/CONTRIBUTING.md) and
  [project maintenance guide](AGENTS.md) govern review, intake,
  reconciliation, and verification. The [fidelity gate](AGENTS.md#fidelity-gate)
  and [release fallback review](AGENTS.md#fidelity-release-fallback-review)
  govern audit work.
- [Changelog](CHANGELOG.md) records significant changes by release.
  [GitHub Issues](https://github.com/KiringYJ/fidelitylib/issues) tracks scoped work.

## Coequal Design Goals

Mathematical fidelity determines the objects, their domains, and the
meaning of statements. Design the public interface around how mathematicians
formulate definitions, state theorems, and conduct proofs. Preserve the
structural relationships that allow different theories to work together.

Use type theory to express mathematical distinctions, capture invariants,
and make valid constructions natural to use. Choose representations according
to the mathematical role of the objects in the theory. Among designs that
serve mathematical fidelity, interoperability, and usability equally well,
prefer the more type-theoretically natural representation.

Judge these choices in substantial mathematical formalizations.

### Mathematical practice

Take established mathematical practice as the starting point for public
API design. Identify which objects mathematicians treat as given, which
structures they vary, which choices they leave implicit, and which
distinctions their arguments depend on.

Preserve conventional terminology, notation, and levels of explicitness
wherever their mathematical meaning is unambiguous. Make implicit
mathematical assumptions recoverable and expose genuine choices at the
point where they matter.

Depart from conventional presentations when necessary to preserve
mathematical fidelity, resolve ambiguity, or improve interoperability.
Evaluate such departures through representative statements and proofs.

### Mathematical fidelity

- Give each partial operation its exact canonical domain. Use the largest
  domain on which the intended specification determines a unique value and
  extends the standard operation. Encode it in a type, a proof argument, or
  an explicit partiality type. Exclude arbitrary off-domain values.
- When there is no direct description of the domain, express existence and
  uniqueness of the specified object, with any hypotheses required to make
  the specification independent of library conventions. Provide convenient
  sufficient conditions through constructors, lemmas, instances, or tactics.
  State the specifying relation separately so callers working with an
  explicit solution can use it on its own.
- When the specification determines a class up to an equivalence, expose
  that class and the relation satisfied by its representatives. A witness
  chosen from the class may be used privately in a `Prop`-valued existence
  proof. Keep that choice out of the public API and its implementation of the
  class.
- Give any independently total operation its own mathematical specification
  and a name that expresses it. Require a mathematical source and laws
  determining its value at every input, including degenerate cases.
- Apply the same domain and canonicity requirements to notation, coercions,
  instances, defaults, and ambient structures. When the user must choose a
  construction, provide an explicit constructor or a deliberately selected
  local instance. Keep obligations visible in theorem statements and check
  the obligations of the original expression before simplification.
- Preserve domains, hypotheses, uniqueness, quotient structure, and
  naturality through bundled types and other abstractions. Require proved
  correspondences that preserve the relevant operations and laws. An
  objectwise equivalence alone leaves those obligations open.

#### Definitional equality and representation

Keep the mathematical meaning of public types and operations independent of
incidental choices of representation. Preserve the distinctions required by
the specification. Mathematical uniqueness can be proved by exhibiting a
solution and proving that every solution equals it. Such a proof establishes
agreement even when the constructions differ definitionally.

Prefer definitional equality for interoperability. Where representations
differ, provide the equalities, maps, or transport needed to use them
together. Distinguish equality from equivalence and make the relevant
choices and hypotheses clear.

Review direct uses of public definitions, including through unfolding,
coercion insertion, and instance synthesis. These uses must respect the same
mathematical obligations as named operations. Share representations where the
public interface preserves the specified distinctions, operations, and laws.

### Interoperability between mathematical theories

Make useful structural relationships available across the library. Supply
the maps, constructions, equivalences, or universal properties that state
each relationship at the right level of generality. State their sources,
targets, and hypotheses. Prove the composition, naturality, and
compatibility laws that make the relationships usable together.

Reuse existing results directly, specialize a common theorem, or transfer
a theorem along a specified map. Distinguish definitional equality,
isomorphism, equivalence of categories, and weaker correspondences.
Expose noncanonical choices in the interface. Place a relationship in a
module that can import both theories and use representative formalizations
to test its reuse and import cost.

Generalize to recognizable mathematical abstractions when the statement
uses their structure and downstream proofs can reuse it. Require evidence
from independent uses when proposing a new abstraction. Keep useful
specializations that supply a natural statement or theorem-search entry
point. Supply routine closure lemmas and instances with the structures
they serve.

### API quality and quality of life

- Use conventional mathematical operations and proof steps at the public
  surface. Keep representation details behind proved interfaces. A thin
  mathematician-facing interface can reuse a generic core and its theorems.
- Model a mathematical object together with its defining structure when
  the theory treats them as a single object. Keep structures on a fixed
  carrier independently accessible when the mathematics varies, compares,
  or transports those structures. Choose bundled and unbundled presentations
  according to the mathematical role of the arguments. Support natural
  passage between them through canonical projections, constructions, and
  proved correspondences.
- Express closure in the result type exactly when the operation preserves
  the invariant. Prefer coercions from constrained objects to their ambient
  carriers. Express one-off obligations as proof arguments. Use explicit
  partial maps where domains and their composition are part of the mathematics.
- Distinguish ambient objects, propositions about them, and objects carrying
  a property. When asking whether an ambient object belongs to a domain,
  use membership where the collection is explicit and membership is standard
  mathematical language. Retain a conventional predicate for ambient use or
  theorem search. Give each context one normal form and make the corresponding
  statements definitionally equal where possible.
- Give notation a searchable named declaration and a compositional meaning.
  Each operand should have a stable mathematical role under nesting. Prefer
  ordinary application, projection, or membership when it is equally clear.
  Pass configuration of an ordinary argument through the term structure.
  Use special syntax for conventional operators, literals, and binders
  where it clarifies the mathematics.
- Give each public parameter a role in specifying a mathematical object or
  operation, providing required evidence, or satisfying an independently
  specified interface. Remove parameters whose omission preserves the
  mathematical contract and the required interfaces.
- State ordinary multiargument functions and their theorems in curried form.
  Use product and dependent pair domains when the tuple itself is the
  mathematical input. Reuse curry and uncurry transports for alternate
  presentations. Separate structured theorems need mathematical content
  such as preservation of continuity or measurability.
- Let automation infer routine evidence through local hypotheses, smart
  constructors, and closure lemmas. Give errors that identify the unmet
  mathematical obligation. Design tactics alongside the API and require
  inspectable proofs.
- Fix the mathematical contract before optimizing imports, elaboration, or
  proof plumbing. Use measured costs and real consumers to guide module
  boundaries and shared infrastructure.

#### Priority-independent mathematical semantics

For each mathematical choice, consider all interpretations consistent with
the written expression, its explicit inputs, the available declarations and
scopes, the local hypotheses, and the type constraints established
independently of that choice. Exhibit an admissible interpretation and
establish that every admissible interpretation yields the same mathematical
object, by definitional equality or by proof of equality. A deterministic
search result alone does not establish uniqueness.

Proving equality of the data does not by itself make them interchangeable
in dependent types or computations. Require definitional agreement wherever
an implicit choice could otherwise make elaboration, conversion, or
computation depend on search order. Different constructions may coexist
when the interface fixes a common representation independently of priority
and proves that it realizes the intended object.

Priorities, declaration order, import order, and search heuristics may
affect computational cost. They must preserve mathematical meaning. Use
defaults only for choices already determined independently of them.
Proof search may choose any proof of an already determined proposition.

Design interfaces to make inference coherent by construction. Preserve
ordinary Lean syntax and automation wherever the interpretation is
determined. Require an explicit choice only where genuine ambiguity remains.

Verification tools must establish coherence. Their limitations must not
dictate mathematical interfaces or force authors to spell out information
the context already determines.

### Mathematical vocabulary first

Use established mathematical names where the literature supports them.
Otherwise follow mathlib's naming conventions. In a named family, reserve
the bare name for an established primary formulation and use consistent
variant suffixes for the others. Give coequal formulations consistent
suffixes. Record an established alternative name as an exact,
attribute-free alias to the canonical declaration.

Keep paper-local terminology, theorem numbers, and author credit in source
references. Require evidence of conventional usage for eponymous and other
named results. Mathematical objects and theorem statements determine the
public vocabulary. Internal class names and proof techniques belong in
implementation and exposition.

### Proofs are API tests

Test a design against mathematically sound, conceptually organized proofs
in real consumers. Diagnose unnecessary friction in representations,
hypotheses, normal forms, missing lemmas, elaboration, or automation.
Keep the intended statement and its domain while making the argument
expressible through the library's public mathematics.

Prove shared arguments once at a natural level of generality and derive
useful specializations. In choosing a proof, prefer the closest established
abstraction that explains the result, avoid unnecessary logical assumptions,
and favor stable public interfaces. Compare import, elaboration, and kernel
costs after these criteria are met. An alternative proof belongs in the
canonical API when it exposes reusable mathematics.

## Official Lean and Operator Fidelity

Use the official toolchain selected by `lean-toolchain`, including its
compiler, kernel, standard libraries, and metaprogramming infrastructure.
Keep legitimate core types and faithful operations on them.

For a selected operator migration, exclude retired operators from mathematical
statements and data, including predicate bodies, structure laws, and data
fields. Follow all transitive dependencies that determine a proposition,
value, domain, or choice of structure. Even on the valid domain, a definition
must not implement the operation with the retired operator.

Judge each independent mathematical declaration by its elaborated content.
Follow aliases, instances, coercions, and notation. Apply the same rule to
inherited and generated declarations. Check private helpers on the same
terms as public declarations, even when only proofs use them.

Proofs and proof-producing automation may use retired operators, including
their off-domain behavior, regardless of ownership or whether another proof
is available. The statement and any mathematical data must be independent
of these uses. The permission extends to local claims and witnesses confined
to a proof and to pure proof arguments and proof fields within statements
or definitions. Ordinary notation and instance inference retain their domain
obligations even in proofs.

When Lean extracts a local proof into a helper, treat both its signature
and its body as part of that proof. A name alone grants no exemption. Check
each caller's mathematical content independently. [Proof admission and trust
review](#conjectures-and-proof-status) still follow all actual proof dependencies.

## Choosing an Implementation Design

Choose a durable design that meets this charter and resolves the underlying
problem across the affected interfaces. Prefer the simplest design that fully
meets those requirements. When several designs meet them, compare their
implementation and maintenance costs.

Use the size of a change and the cost of migrating consumers to decide when
to undertake it. If the complete change needs to wait, record the intended
design and defer delivery. Split the work only where each part satisfies the
charter on its own and meets the rules for a complete migration. A smaller
diff or easier migration alone is insufficient grounds to weaken the final
specification.

## Complete Migrations

Deliver the final design for the selected scope in one complete delivery.
Migrate definitions, statements, proofs, implicit entry points, automation,
documentation, and all affected consumers. Remove retired interfaces and
fallback machinery, including compatibility aliases, version switches, and
private transitional adapters. Independently meaningful constructions can
coexist with proved mathematical conversions.

Preserve useful theorem coverage on the correct domains. Validate the
complete final state, exercise accepted and rejected inputs, and verify
the removal of retired semantics from statements and mathematical data.
Experiments and focused checks inform the final design during development.
Completion requires every in-scope proof, consumer migration, and removal.
Follow the [verification workflow](AGENTS.md#complete-migration-workflow).

### Independent foundational dependencies

Track a genuinely separate lower-level obligation as an issue when the selected
API already satisfies its full domain and specification.
Identify the underlying declarations, consumers, and remaining obligation.
Prove valid-domain use, unreachability, or independence from a lower-level
fallback. If an unchanged generic interface requires a total function,
keep the necessary off-domain branch anonymous at its construction site
under the same proof obligation. An issue blocking an in-scope proof or a
faithful public API is part of the selected migration.

## Conjectures and Proof Status

Proof status describes what this library proves. A theorem without a local
proof is **Unproved**, whether the mathematical question is open, settled
in the literature or formally verified elsewhere. Document the exact
statement, sources and external evidence in ordinary mathematical prose.
New external evidence alone leaves the declaration and its status unchanged.

Derive proof status from actual transitive dependencies under an explicitly
reviewed axiom and evaluation-trust base. Require ownership of every
permitted placeholder and reject unowned gaps and unapproved trust.
Admit a gap only as the entire proof of a theorem marked `@[unproved]`.
Show the unresolved roots on which a proof depends. A completed proof is
**Conditional** if it reaches such a root and **Unconditional** otherwise.
Incomplete evidence cannot establish either verdict. Keep ordinary
mathematical statements, names, and subject placement stable as proofs
change. Kernel checking validates the elaborated proposition under its
actual dependencies. Mathematical review establishes correspondence with
the intended result. See the [Lean proof validation guide](https://lean-lang.org/doc/reference/latest/ValidatingProofs/).

### Computer-assisted proofs

An original proof is computer-assisted if it relies on substantial
computation. Assess the Lean proof independently under the same trust
policy as any other proof.

**Trust the kernel, prove the checker, distrust the generator.** When a
proof relies on a generated certificate, prove in Lean that for every
input and every certificate, acceptance by the checker implies the claimed
result for that input. Have the kernel check both this soundness proof and
the proof of acceptance for the specific instance. Make no assumption
about how the generator found the certificate.

**Designing the certificate is doing mathematics.** Specify what the
certificate witnesses and prove why that evidence suffices. For an
exhaustive argument, prove that the checked cases cover every possibility,
even when the generator supplies the list of cases.

## Mathematical scope and placement

Welcome mathematics from every field, including specialized and unpublished
work. Apply the same standards for fidelity, proof status, provenance, and
licensing across the library. Evaluate a contribution through the mathematics
it supplies, its fit with existing theory, and the work required to integrate
and maintain it.

- `Mathlib/` holds canonical definitions, constructions, and reusable results
  of extensible theories. Specialized and research-level results belong here
  when they fit a theory, including before they acquire downstream users.
  Put generally useful material in its subject modules.
- `Archive/` holds standalone formalizations of particular results, problems,
  computations, classifications, or distinctive alternative proofs. Allow
  local interfaces suited to these developments and reuse canonical
  statements where available.

A development can span both locations. Keep the transitive import closure
of `Mathlib` and its modules free of `Archive` modules. Review any promotion
from the archive against the same mathematical and API standards as a new
contribution.

Admit external work through mathematical and technical review, licensing
review, and source recording. Bring in-tree material onto the canonical API
and preserve attribution and provenance through adaptation. See the
[contribution guide](.github/CONTRIBUTING.md#external-sources-and-provenance)
and [source registry](SOURCES.md).

## Relationship to Upstream

Reuse mathlib's implementations and theorems where they meet this charter.
Judge inherited, fork-written, and proposed interfaces by the same
mathematical and technical criteria, including evidence from downstream use.

Fidelity develops its own public API and can change upstream compatibility
through a complete migration. Fork-only changes serve Fidelity. Reconciliation
and publication procedures belong in the
[project maintenance guide](AGENTS.md#mathlib-baseline-reconciliation-workflow).
