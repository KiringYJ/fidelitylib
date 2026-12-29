# Fidelity continuous integration

Only the five reviewed files in `workflows/` are active. GitHub-hosted runners
execute them without upstream runner labels, Azure credentials, Zulip, bors,
or a local `master` branch. This configuration takes effect when published to
the repository; local validation does not establish a successful hosted run.

## Validation scope

| Workflow | Events | Checks |
| --- | --- | --- |
| `fidelity-ci.yml` | Push to `main`, PR to `main`, manual, reusable call | Workflow inventory, generated imports, strict builds of all libraries and repository tools, proof admission, companion operator audits, test driver, priority-independence replay, both linter families, portable cache publication on main pushes |
| `fidelity-proof-check.yml` | Monday at 02:23 UTC, manual | All Fidelity CI checks, fresh-kernel replay of `Mathlib` and `Batteries`, Mathlib test executable |
| `actionlint.yml` | Changes under `.github/` on `main` pushes and PRs, manual | Workflow syntax, expressions, shell snippets, SHA-pinned action references |
| `pre-commit.yml` | Push to `main`, PR to `main`, manual | Repository pre-commit hooks, without automated writeback |
| `cache_test.yml` | Cache/toolchain/configuration changes on `main` pushes and PRs, manual | Existing network-free cache unit tests on Linux and Windows |

Workflow policy, source hygiene, and workflow linting give feedback separately
from the full Lean build. After workflow policy passes, **Build Mathlib** runs:

```shell
lake env python3 -B scripts/test_archive_imports.py
lake env lean --run scripts/check_archive_imports.lean
lake --iofail exe cache get --cache-from=master,legacy
lake --iofail exe mk_all --check
lake build --iofail
```

The [Archive boundary](../FORK_DESIGN.md#mathematical-scope-and-placement) check
starts at `Mathlib` and every source under `Mathlib/`, including files missing
from the generated root. It resolves Lean headers through the Lake source search
path and follows all imports across packages, including private and meta imports.
A path to `Archive` or any of its submodules fails the job with the complete chain.
Missing sources and header errors also fail the check. Archive may import Mathlib.

**Build, tests and linters** receives that build and runs the following checks.

```shell
lake build --no-build --iofail
lake build --iofail MathlibTest FidelityTest Archive Counterexamples Cache docs FidelityAudit
lake env python3 -B scripts/proof_policy.py
lake build --iofail autolabel cache-test check-yaml check_title_labels nightly-testing-checklist
python3 scripts/operator_fidelity_packages.py
lake test
lake lint
```

**Priority-independence replay and source style** starts in parallel from the
same checked Mathlib artifact. It builds the certified pilot's companion import,
replays the uniform-convergence regression, runs the priority-independence unit
tests and both [replay scopes](#replay-scope-and-outstanding-coverage),
and runs `lake --iofail exe lint-style`. The environment linters stay with the
regression suites so they can reuse the full operator-fidelity test build.

CI runs the strict Mathlib, companion library, repository tool, and pilot import
builds through
[`fidelity_build_annotations.py`](../scripts/fidelity_build_annotations.py).
It streams the original log and preserves the build exit status. On failure, it
reports the first ten located Lean diagnostics per severity as GitHub annotations,
with errors first, warnings next, and informational messages as notices. Each
message includes up to 4,096 characters of multiline output. Diagnostics without
a source location remain in the log.

For a public check run, the
[annotations endpoint](https://docs.github.com/en/rest/checks/runs#list-check-run-annotations)
can be read without authentication. Use the failing job's check run ID in
`GET /repos/{owner}/{repo}/check-runs/{check_run_id}/annotations`.

The scheduled/manual proof workflow calls that same workflow and adds
**Fresh kernel checks**. This job starts after the strict Mathlib build and
can run in parallel with the other tests and linters:

```shell
lake env leanchecker --fresh Mathlib
lake env leanchecker --fresh Batteries
lake --iofail exe mathlib_test_executable
```

The bundled `leanchecker` replays declarations through Lean's kernel. These
workflows make no claim of independent verification by nanoda.
The `lake test` driver builds both `MathlibTest` and `FidelityTest` with the same
diagnostic threshold as `lake build --iofail`.
Mathematical statement fidelity is evaluated under the
[fork design policy](../FORK_DESIGN.md#mathematical-fidelity).

## Proof admission

After the strict builds, [the admission check](../scripts/proof_policy.py)
loads the full declarations of `Mathlib`, `Archive` and `Counterexamples`,
including private helpers. The regression suites stay outside this environment.
The same command runs during local `fidelity_dev.py verify`.

Under the [proof-status policy](../FORK_DESIGN.md#conjectures-and-proof-status),
only registered whole-theorem gaps are permitted. Unowned gaps, unapproved trust
dependencies or incomplete evidence fail the job. This check runs on every regular CI build,
independently of optional kernel replay.

Review the exact statement and known refutations before marking an ordinary
theorem [`@[unproved]`](../Mathlib/Util/OpenTheorem.lean). Give the source and
any external proof history in its docstring. During review, check that each new
root has a [dedicated issue](CONTRIBUTING.md#tracking-proof-gaps).
Only the complete proof `by sorry`
receives the warning exception. Other warnings still fail the strict build.
The [gate](../Mathlib/Util/ProofStatus.lean) allows only `propext`,
`Classical.choice` and `Quot.sound` as logical axioms. It follows all dependencies
of kernel-safe declarations and checks unsafe implementations for gaps. It
grants no exception for compiler-backed evaluation. When integrating a proof,
remove the attribute and replace `by sorry`. Rebuilding updates dependent statuses.

### Review and regression checks

The [manifest](proof-policy.json) records a SHA-256 digest for each unproved theorem
and the nonempty sets of unresolved dependencies of other declarations. The
[fingerprint](../scripts/ProofPolicyFingerprint.lean) covers the elaborated type
and recursively referenced definitions, including opaque bodies and inductives.
It ignores documentation, binder names, metadata and theorem proof bodies.
Even a mathematically equivalent refactor of a definition may change a digest.
The digest detects drift. Mathematical review still determines correctness.

After building the affected libraries and the proof-status fixtures, run
`lake env python3 -B scripts/proof_policy.py`. Inspect the reported differences.
To propose an intentional change, run the command with `--update` and include
the generated diff. Do this also when filling a proof or reducing dependencies,
so obsolete permissions do not survive. Never edit downstream status labels.
The local check verifies the current manifest. Hosted CI separately verifies authority.

On pushes and PRs the **Review proof policy against the base** job uses the
[comparison script](../scripts/review_proof_policy.py) from the previous main
commit or the PR base. It reads the candidate manifest from the exact tested
commit. The sole bootstrap from `64405a94af8e66e0c20c16db30aafb04de9fb035`
requires a repository-owner push with the pinned 15-root manifest.

| Change | Review result |
|---|---|
| New or changed root, including a proved theorem losing its proof | Owner approval required |
| Previously unconditional declaration becomes conditional | Reject |
| Existing conditional declaration gains any root | Owner approval required |
| Smaller dependency set, completed root, or new conditional declaration | Allowed |
| Unproved or dependent declaration in default automation | Reject |

Only newly conditional names absent from the old manifest need a full base build.
The [base check](../scripts/check_previous_declarations.lean) rejects a match with
any existing declaration. No name inventory or paths are stored in Git. Renames
are removal and addition. Review renames for disguised regressions.

Owner approval means a direct owner push to main, or an approving review by the
repository owner for the exact PR head containing the current base. Re-run the
job after approval. Changes to the enforcement code also require that review.
Require code-owner review of the [enforcement files](CODEOWNERS) and make both
**Review proof policy against the base** and **Build, tests and linters** required
checks in the repository rules. Protect the workflow independently of candidate
changes. Review build tooling and executable metaprograms. A push
check detects problems after publication and cannot roll back main.

The automation check examines the active default environment after full imports.
It covers simp and congruence rules, instances and default instances, grind, lia,
ext, Aesop default sets, fun_prop, gcongr, mono, norm_num and positivity.
Anonymous default Aesop tactics without an auditable declaration are rejected.
Explicit use such as `simp only [h]` remains possible. Local rules that expire,
opt-in rule sets and arbitrary dynamically generated tactic code are outside
this check. CI cannot establish consistency of the accepted assumptions.

## Operator fidelity

`lake lint` runs the [Mathlib operator audit](../FidelityAudit.lean)
before the environment linters. `FidelityTest.Linter.OperatorFidelityFull` builds the same
audit module as part of `lake test`. Lake compiles the checker into `operatorFidelityPlugin`
and loads it for the audit module. The checker
loads private declarations and rejects retired dependencies in statements,
predicate bodies, and mathematical data. Incomplete traversal also fails the
audit. To record the declarations and ownership of proof uses, run
`python3 scripts/operator_fidelity_packages.py Mathlib` and review
`.lake/operator-fidelity-packages/Mathlib.log` against the
[official Lean boundary](../FORK_DESIGN.md#official-lean-and-operator-fidelity).

### Tracing all callers

The semantic gate shares visited proof sources within each block. Its sample callers
do not measure the number of affected declarations. For a small set of declarations,
`collectProofUses` and `#operator_fidelity_proofs` traverse each caller independently.
For a full inventory, build all five libraries at the same revision, then run

```shell
python scripts/operator_fidelity_paths.py .lake/operators.jsonl --generate-main \
  --generate-companions .lake/operator-modules --official-only \
  --summary .lake/sources.csv --entries .lake/entries.csv --paths .lake/paths.csv
```

The native worker exports private and generated declarations, signatures, recursor
rules, values, projection references and recognized simp registrations. The graph
retains all direct edges. The reader stops at the checker's lawful boundaries and
retired roots. By default it follows project theorem bodies and imported theorem
signatures. Use `--include-imported-proofs` to inspect imported theorem bodies as well.
Use `--through-boundaries` to traverse the implementations of lawful operations and
continue past other retired roots. A path ends at its first visit to the selected root.
Each independently imported companion has its own declaration scope. Keep the
`.modules` and `.modules.owners` files together with the main graph during export.

The summary counts distinct callers per source and root. The entries report identifies
edges from those callers into external code. The paths report gives one shortest
witness per caller and pair. To enumerate every simple path for a particular case,
reuse the same snapshot with `--companions .lake/operator-modules`, `--caller NAME`,
`--source NAME`, `--root NAME`, `--all-paths` and `--paths FILE`. Use `--module`
to distinguish identically named test declarations. A CSV with `root,source` columns
passed to `--pairs` also reports selected pairs that disappeared. Regenerate both
graphs after any relevant input changes. A completion record checks the number of
rows, not the freshness of the compiled libraries.

The `edge_origins` array identifies where the selected traversal found each successive
edge in `path`. It distinguishes the signature (including recursor rules), the value,
and references in both. An imported theorem contributes only its signature unless
`--include-imported-proofs` is enabled. The caller's
`declaration_kind` distinguishes theorem declarations (`proof`), recognized elaboration
code (`host`) and remaining declarations (`data`). An independent theorem's signature
still needs a semantic check. A definition can supply a proof or contain proof fields.

These are syntactic dependency paths. They can cross a definition's implementation
even when a consumer uses only its specification. Check the semantic report and
the actual expressions before classifying a path. Ownership identifies where an
edge occurs. Operator fidelity permits proof-only uses regardless of their
source or the availability of a replacement. [Proof admission](#proof-admission)
still follows their dependencies.

The [`AuxLemma` linter](../Mathlib/Tactic/Linter/AuxLemma.lean) rejects constant
binders with [reserved proof-helper names](CONTRIBUTING.md#mathematical-and-api-requirements)
after macro expansion. Disabling `linter.auxLemma` suppresses only reference
warnings. The operator audit uses the same name pattern for extracted theorems
and checks each caller independently. Review custom generators that insert
declarations directly without emitting binder information.

### Reviewing the semantic report

For natural monus, the audit checks the primitive implementation of `Nat.monus`.
Lean's `Nat.sub_le_iff_le_add'` proves its order law. `Nat.sub_eq_zero_of_le` and
`Nat.add_sub_cancel'` establish the two linear arithmetic cases, and `Int.ofNat_sub`
proves the signed cast formula under `b ≤ a`. The natural quotient proof uses
`Nat.mod.inductionOn`, whose proof step is stated in the fork using monus. These
official dependencies establish monus or quotient laws in the proof terms.
The proof of `WittVector.map_frobeniusPoly.key₂` also reaches `Nat.Internal.Linear.Poly.cancelAux._f`.
Lean's coefficient cancellation compares the two coefficients of a common variable and subtracts
the smaller from the larger when they differ. `Poly.denote_eq_cancel_eq` and `Poly.denote_le_cancel_eq`
prove that this cancellation preserves the equality and order represented by the polynomials.
`Nat.nextPowerOfTwo_eq_iff` specifies the least power of two above its input, with equality
allowed. Subtraction in its termination measure is recorded as a proof dependency.
The tactic scope also records `instSubNat` in Lean's elaboration and proof routines and
`Substring.Raw.bsize`, which computes the byte distance between a substring's endpoints.
For comparisons of `∸`, `gcongr` applies the natural monus lemmas. Lean also supplies four
comparison lemmas for `HSub.hSub` expressions that already use its native natural subtraction
instance. These lemmas let `gcongr` handle those comparisons in imported propositions.
For lambdas, dependent function types and let expressions, Lean computes the body's loose
de Bruijn index range under one more binder. The audit checks the three official updates using
`n ∸ 1` and retains the inputs to the original metadata packing and hash computations.

After building the companion packages, Fidelity CI runs
`python3 scripts/operator_fidelity_packages.py` to audit `Archive`,
`Counterexamples`, `MathlibTest`, and `FidelityTest`. Each worker imports one
compiled module and the checker with private data enabled. Independent test declarations
can therefore share names. The checker uses the target module's kernel declaration list,
including generated declarations, and adds two layers of referenced Mathlib declarations.
Dependencies beyond these layers undergo the usual transitive traversal. If the only
findings are incomplete traversals of support declarations with no missing constants,
the checker expands the joint audit by two more layers in the same environment. It
checks every original root again. A violation, incomplete owner traversal, missing
dependency or incomplete expanded audit fails the check.

Lake builds the native `operator-fidelity-module` executable once. The script checks the
receipt for every discovered module, including import roots with no declarations. A failed
worker or missing receipt fails the job. The deliberate negative fixture and the full Mathlib
gate run in their own targets. The script writes individual proof reports and a coverage
manifest under `.lake/operator-fidelity-packages`. Use the same command after building the
companions locally, or `lake build --iofail +MathlibTest.Simps:operatorFidelity` for a
single fresh check. See the
[audit implementation](../Mathlib/Tactic/Linter/OperatorFidelity.lean) for
the current retired operators and report commands.

The [retired-instance policy](../Mathlib/Lean/Elab/OperatorPolicy.lean)
suppresses selected core instances in covered commands at elaboration time.
The declaration audit checks the resulting dependencies, including explicit
references and generated declarations in its scope. The general checks are tracked
in the [priority-independent elaboration issue](https://github.com/KiringYJ/fidelitylib/issues/16).

## Priority-independence evidence

The [design charter](../FORK_DESIGN.md#priority-independent-mathematical-semantics)
requires evidence for mathematical choices in ordinary Lean declarations.
For each native declaration, match the
[captured choices](https://github.com/KiringYJ/fidelitylib/issues/270)
and [coherence verdicts](https://github.com/KiringYJ/fidelitylib/issues/269)
to the source and generated outputs. Check preservation of the mathematical
API and registrations separately. A matching final term alone cannot rule
out a competing interpretation. Missing evidence and unresolved choices
block acceptance even when the ordinary build succeeds.

### Replay scope and outstanding coverage

The [driver](../scripts/priority_independence_audit.py) regenerates the tracked
Lean worklist using Lake targets. It loads each selected module with its owning
package's setup and records commands and produced declarations independently
of their verdicts. Run it with `--plan` to inspect the dependency order.

The [workflow](workflows/fidelity-ci.yml) uses two scopes from the driver.
Both replay the original sources with their actual imports and local context.

| Scope | CI command | Effect |
| --- | --- | --- |
| Certified sources in `CERTIFIED` | `--certified` | Any unresolved choice, uncovered command, missing producer, or invalid evidence fails CI. |
| Sources in `FIRST_WAVE` awaiting admission | `--in-progress --report-only` | Report coverage gaps by source. Replay failures, frontend errors, and malformed handoffs still fail CI. |

All other tracked sources remain on the worklist. The repository-wide
build, tests, operator audit, and linters retain their existing scopes.

The [native declaration migration](https://github.com/KiringYJ/fidelitylib/commit/24c3ffa12329ae954b1cc962651885ddce0bfb4b)
retired the grammar that supplied fully specified terms to the kernel.
Its receipts cannot establish which implicit choices ordinary Lean makes.
For this transition, the audited-definition pilot and the forwarding modules
`Data.Set.Accumulate` and `Data.Set.Dissipate` retain strict certification.
The 30 previously selected mathematical sources return to diagnostic replay
alongside `Mathlib.Algebra.Order.Field.Basic`, `Mathlib.Order.Basic`, and
`Mathlib.Order.Filter.Basic`. Together they form the 33 sources of
[#271](https://github.com/KiringYJ/fidelitylib/issues/271).

For each completed source, run strict `--path` verification and add its
path to `CERTIFIED` in the same commit. Keep it in `FIRST_WAVE` so that
`--first-wave` continues to require the entire batch. The diagnostic scope
excludes certified paths. Follow the [scope policy](../AGENTS.md#progressive-audit-coverage)
for any exception. A green CI run alone does not close #271 or #16.

Acceptance includes all sources split from the original targets. These
include the four tensor product modules, the three measure modules, both
normed field modules and the uniform convergence entry point with its 13
submodules. Verify the mathematical interfaces alongside their generated
declarations, including the laws of `Algebra.toModule`, the cancellation
instances and predicate equivalences in `GroupWithZero.Defs`, and the two
unfolding equations of `seqOfForallFinsetExistsAux` in `Fintype.Basic`.

### Native evidence

A producer receipt ties a declaration to the source command that introduced
it. Each generated output needs its own evidence. In particular, a receipt
for the primary definition does not cover its auxiliary proofs, unfolding
equations or the implicit choices in its type and body.

For supported native applications, the collector matches instance arguments
to the original metavariables and binder positions. It checks the inputs
against independently written arguments before comparing the synthesized
dictionary with the admissible outcomes. An unresolved earlier argument
can prevent certification of a later one.

The notation checks cover the parser, expansion macro and unexpander for
supported registrations. The nonzero tactic registration records the named
equivalences used by the compiled macro. Each application still requires
evidence in the consuming context.

In `Functor.Basic`, two standalone `simps` commands generate three projection
equations. The checker matches the earlier native definition's producer
receipt, derives the equations from its constructor fields and projection
table, then verifies their types, proofs and registrations. The original
definition's choices remain separate obligations. For a generated size
function and its specification, the two numerals require distinct occurrence
keys and producer records even when they share a source range.

The rational-cast replay joins native dispatch frames, typed captures and verdicts by
source span and Lean occurrence key.
The regression exercises the historical ambiguity, the definitionally equal native routes for
the canonical algebra, the repaired explicit map and omission of either handoff record.
The canonical and repaired casts require coherence both for the registered routes and for the
broader class lookup. An identity transport through a type synonym can be removed from a
finite derivation only after checking that its sole premise has the same class, arguments,
outputs and dictionary for arbitrary rigid inputs. Such a step cannot supply a missing instance.
Expected ambiguities require a diagnostic assertion at the same cast occurrence. Dropping the
error or matching only a generic error prefix does not discharge the obligation.

Postponed instances retain their original hole and local
instances along with the later written arguments that determine their inputs. The gate checks
those records again when it reads saved evidence. It fingerprints the source, toolchain,
configuration, import artifacts of both the collector and target, and audit implementation.

CI also re-elaborates [the uniform-convergence regression](../FidelityTest/Topology/UniformConvergenceFamilies.lean)
required by #271. For functions
from `PUnit` to `ℕ`, it checks continuity and uniform continuity from the whole family to the
empty family, and proves discontinuity in the reverse direction using both explicit topologies.
It checks both family-indexed carriers and the one-way comparison for continuous semilinear maps.

### Running the audit

Run the two CI checks from the repository root. The last two commands
require strict acceptance of a single source and of the entire first wave.

```sh
python3 -B scripts/priority_independence_audit.py --certified
python3 -B scripts/priority_independence_audit.py --in-progress --report-only
python3 -B scripts/priority_independence_audit.py --path Mathlib/Algebra/Algebra/Field.lean
python3 -B scripts/priority_independence_audit.py --first-wave
```

The driver reports unknown commands, unresolved or conflicting sites, and
missing producer receipts for each replayed source. It gives the count and
the first location and occurrence key in each category. The full worklist and
capture records are under `.lake/priority-independence`. Add `--report-only`
to inspect gaps without running the acceptance gate. The strict pilot uses the
warm build's import artifacts and collects new evidence from the selected source. Repository-wide
coverage and the first-wave acceptance conditions remain tracked in [#16](https://github.com/KiringYJ/fidelitylib/issues/16)
and [#271](https://github.com/KiringYJ/fidelitylib/issues/271).

For a whole-worklist run, use `--all` or partition that same worklist by adding
`--shard-count N --shard-index I` with each zero-based index exactly once. Keep each run directory
at its original path in the same warm workspace. Pass one `--verify-shard RUN_DIRECTORY` per
partition to a single invocation of the driver. It re-enumerates the current worklist, checks
the partition boundaries, and verifies the original source and import fingerprints. Missing
partitions, changed inputs and report-only runs cannot establish repository-wide acceptance.

## Workflow lint before pushing

Install the `pre-push` hook in each clone used to publish `main`. It runs
`actionlint` with ShellCheck on the active workflows in the outgoing commit.
A missing tool or a lint failure stops the push.

The hook requires Python 3, actionlint, and ShellCheck. Use the actionlint version
pinned in `workflows/actionlint.yml`. Put the linter executables on `PATH` or in
`fidelity-ci/bin` under the directory returned by `git rev-parse --git-common-dir`.
Run the following from the repository root in Bash, using Git Bash on Windows.

```shell
hook=$(git rev-parse --git-path hooks/pre-push)
if test -e "$hook"; then
  printf 'Integrate the workflow lint hook with the existing hook at %s\n' "$hook" >&2
else
  install -m 0755 .github/hooks/pre-push "$hook"
fi
```

## Revision and trust boundary

Every checkout explicitly selects `github.sha` and disables credential
persistence. For a PR this is GitHub's test merge commit with the base. The
Mathlib build job verifies and records that exact checkout SHA in its summary.
Rerun affected checks when the tested revision changes, including after an
upstream release merge changes a PR's test merge commit.

Contributor code runs only through `pull_request` with `contents: read`.
The main-push cache publisher also has `actions: read` to look up earlier
snapshots, with no OIDC, PR write, or repository write permissions in the
workflows. The scheduled checker uses the default branch revision
captured by its triggering event. A manual run uses the selected ref's event
SHA. No workflow posts messages, merges PRs, tags releases, or publishes caches
to upstream services.

## Caches and hosted-runner limits

The Lean jobs use `ubuntu-24.04` and two Lean threads. The Mathlib build has
six hours. The tests and linters, priority replay and source style, fresh kernel
checks, and portable cache publisher each have their own two-hour limit. Each
Lean runner removes unused Android, .NET, and GHC installations to make room
for Lean artifacts. A cold build can still exhaust that runner's time, disk,
or memory and fail CI.

The Mathlib job hands off `.lake/build` and `.lake/packages` by artifact ID
within the same workflow run. The compressed tar preserves executable
permissions and build traces. Each consumer requires up-to-date Mathlib
artifacts before proceeding. The handoff expires after three days. After
expiry, rerun all jobs to regenerate it.

The GitHub Actions build cache contains `.lake/build` and `.lake/packages`.
Keys include OS, architecture, the toolchain and dependency manifest, the
Lakefile, and the commit SHA. On a push to this repository's `main`, the
strict Mathlib build saves a complete checkpoint before handing off its
artifacts. If the build command fails and Mathlib traces are available, CI
saves a partial checkpoint under a key unique to the attempt. A setup failure
or cancellation before the checkpoint step skips the save.

Restore prefers the complete checkpoint for the exact commit, then the newest
compatible complete or partial checkpoint with the same Lakefile. The historical
key formats still work as fallbacks, and a matching toolchain and manifest can
supply a checkpoint after a Lakefile edit. Every run checks the restored traces
through the strict build. A successful retry can save a complete checkpoint
under the exact commit's key. Cache quotas and eviction can make a run cold again.

The test job restores a separate cache of regression, companion library and
operator audit outputs after checking the Mathlib handoff. It leaves Mathlib
and its dependencies intact. Lake checks the companion traces in the strict
build. Only successful test jobs on main pushes to this repository save these
outputs, under a separate key for the platform, configuration and commit.

After all required checks in Fidelity CI pass on a push to
`KiringYJ/fidelitylib:main`,
**Publish portable Mathlib cache** runs on its own runner. It seeds an isolated
directory from the latest compatible successful main snapshot when available.
The seed attempt has a five-minute limit. Lake packs any missing archives and
stages the current revision's module hashes for upload. With no compatible
seed, Lake packs the whole snapshot.
The portable `.ltar` bundle excludes native executables and shared libraries
and remains available for 14 days.

Run `python scripts/fidelity_main_cache.py` with an authenticated GitHub CLI
to seed the local Mathlib cache. The helper matches the checkout's toolchain,
manifest, and Lakefile, prefers the exact commit, and otherwise uses the newest
available compatible snapshot. It checks that the artifact is attached to a
successful main-push run of `fidelity-ci.yml` in this repository before
downloading its exact artifact ID. Lake's existing cache tool selects matching
modules by their source and transitive import hashes and fetches any remaining
upstream artifacts. The helper reuses a downloaded snapshot while its files
remain in the local cache. This lets subsequent plain `cache get` commands
reuse the same files across worktrees.

Public upstream cache downloads use only the `master` and `legacy` containers.
Fork changes to `lakefile.lean` or dependencies can invalidate all upstream
artifact hashes. A new compatible Fidelity snapshot becomes available after
the next successful main-push build.

## Workflow review during reconciliation

Review upstream workflows directly in Git. Use the revisions saved by the
[reconciliation procedure](../AGENTS.md#mathlib-baseline-reconciliation-workflow).
For a later review, the release merge's first parent is `pre_merge_main` and
its second parent is `upstream_commit`.

Set `previous_upstream` to the second parent of the preceding **release**
merge, or the verified mathlib `v4.34.0` baseline for the first reconciliation.
Check the upstream changes even when the merge leaves the fork's files untouched.

```shell
git diff "$previous_upstream" "$upstream_commit" -- .github/workflows
```

Keep only reviewed workflows in the fork. Drop unneeded upstream additions
during conflict resolution. For an intentional addition, review its triggers,
permissions and actions and update the inventory in
[`check_fidelity_workflows.py`](../scripts/check_fidelity_workflows.py).

Before the first push, inspect the actual changes to the fork, including edits
to existing files that the filename check cannot detect. A new workflow can
run on that same push. For a historical review, substitute the reviewed merge
commit for `main`.

```shell
git diff "$pre_merge_main" main -- .github/workflows
python3 scripts/check_fidelity_workflows.py
python3 -B -m unittest discover -s scripts -p 'test_fidelity_*.py'
```
