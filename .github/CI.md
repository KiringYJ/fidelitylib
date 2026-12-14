# Fidelity continuous integration

Only the five reviewed files in `workflows/` are active. GitHub-hosted runners
execute them without upstream runner labels, Azure credentials, Zulip, bors,
or a local `master` branch. This configuration takes effect when published to
the repository; local validation does not establish a successful hosted run.

## Validation scope

| Workflow | Events | Checks |
| --- | --- | --- |
| `fidelity-ci.yml` | Push to `main`, PR to `main`, manual, reusable call | Workflow inventory, generated imports, strict builds of all libraries and repository tools, companion operator audits, test driver, both linter families, portable cache publication on main pushes |
| `fidelity-proof-check.yml` | Monday at 02:23 UTC, manual | All Fidelity CI checks, fresh-kernel replay of `Mathlib` and `Batteries`, Mathlib test executable |
| `actionlint.yml` | Changes under `.github/` on `main` pushes and PRs, manual | Workflow syntax, expressions, shell snippets, SHA-pinned action references |
| `pre-commit.yml` | Push to `main`, PR to `main`, manual | Repository pre-commit hooks, without automated writeback |
| `cache_test.yml` | Cache/toolchain/configuration changes on `main` pushes and PRs, manual | Existing network-free cache unit tests on Linux and Windows |

Workflow policy, source hygiene, and workflow linting give feedback separately
from the full Lean build. After workflow policy passes, **Build Mathlib** runs:

```shell
lake --iofail exe cache get --cache-from=master,legacy
lake --iofail exe mk_all --check
lake build --iofail
```

**Build, tests and linters** receives that build and runs:

```shell
lake build --no-build --iofail
lake build --iofail MathlibTest FidelityTest Archive Counterexamples Wanted Cache docs FidelityAudit
lake build --iofail autolabel cache-test check-yaml check_title_labels nightly-testing-checklist
python3 scripts/operator_fidelity_packages.py
lake test
lake lint
lake --iofail exe lint-style
```

CI runs the three `lake build --iofail` commands above through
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

The bundled `leanchecker` replays declarations through Lean's kernel; it is
not an independently implemented verifier or an axiom admission audit. No
nanoda result is claimed by these workflows. The conjecture registry, named
root dependency analysis, reviewed axiom base, and three-status admission gate
are tracked as separate implementation work in the
[registry and admission gate issue](https://github.com/KiringYJ/fidelitylib/issues/3).
The `lake test` driver builds both `MathlibTest` and `FidelityTest` with the same
diagnostic threshold as `lake build --iofail`.
Mathematical statement fidelity is evaluated under the
[fork design policy](../FORK_DESIGN.md#mathematical-fidelity).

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
`Counterexamples`, `Wanted`, `MathlibTest`, and `FidelityTest`. Each audit also checks the Mathlib
declarations referenced by that package and a second layer referenced by those declarations.
Dependencies beyond these two layers undergo the usual transitive traversal. The script obtains
the native checker from `lake --json query operatorFidelityPlugin`. A failed package
audit fails the CI job. To reproduce the check locally, build those targets and
run the same script from the repository root. The deliberate negative fixture
runs in its own regression target. See the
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
The current pilot also uses a restricted declaration language that supplies
fully specified terms to the kernel. Its receipts cover those declarations
only. They give no assurance about how ordinary Lean would infer the omitted
arguments in a rewrite.

The [first migration wave](https://github.com/KiringYJ/fidelitylib/issues/271)
will replace these commands and their receipt checks together. For each
native declaration, match the [captured choices](https://github.com/KiringYJ/fidelitylib/issues/270)
and [coherence verdicts](https://github.com/KiringYJ/fidelitylib/issues/269)
to the source and generated outputs. Check preservation of the mathematical
API and registrations separately. A matching final term alone cannot rule
out a competing interpretation. Missing evidence and unresolved choices
block acceptance even when the ordinary build succeeds.

### Current checks

CI requires complete evidence for the audited-definition pilot, `Mathlib.Algebra.Algebra.Field`,
`Mathlib.Algebra.Algebra.Rat`, `Mathlib.Algebra.Algebra.Defs`,
`Mathlib.Algebra.GroupWithZero.Defs`, `Mathlib.Algebra.Module.Basic`,
`Mathlib.CategoryTheory.Functor.Basic`, `Mathlib.Data.Fintype.Basic`, the tensor product,
normed field and measure sources listed below, and the paired forwarding modules
`Data.Set.Accumulate` and `Data.Set.Dissipate`. The forwarding replays check the deprecation
directives against the resulting module metadata. The driver regenerates the tracked Lean
worklist using Lake targets and loads each selected module with its owning package's setup.
It records source commands and produced declarations independently of the verdicts.

A producer receipt identifies a declaration at its actual insertion. The algebra modules
supply their explicit declarations' telescopes, types and values directly to the kernel.
The audit checks protected visibility, exposed definitions, abbreviation reducibility, instance
priorities and registrations for simp and extensionality. The `Algebra.toModule` replay requires a
single compiled instance with all six laws in its checked body. The `GroupWithZero.Defs` regression
checks the declarations for nonzero units, their definitional equality and both cancellation
instances. It checks the
eight outputs of each explicit predicate class, including the named equivalence. For a native
`@[mk_iff]` on a predicate with independent proof fields, the equivalence receipt identifies
the attribute invocation while the class's own mathematical choices still require evidence.
When simp turns an equivalence into an equality, the replay checks the generated helper's
name, telescope and proof against its source theorem and requires both output records.

Native classes with explicit field types must match their constructor telescopes, including
the written parent applications. The independent producer check covers inherited projections,
constructor wrappers, no-confusion declarations and inherited defaults. For scoped notation,
the registration check verifies the parser, expansion macro and unexpander. Each use of the
notation still requires its own evidence in the consuming context.

The `Mathlib.LinearAlgebra.TensorProduct` sources are `Construction`, `Action`,
`ModuleStructure` and `Defs`. The gate checks the generating relation and its constructors,
the notation registrations, the induction rule, the scalar actions and the canonical
bilinear map. It checks the unsafe flag on the representative printer separately from
the safe mathematical declarations.

The original `Mathlib.MeasureTheory.Measure.Basic` scope spans `Measure.Union`,
`Measure.Difference` and `Measure.Basic` under `Mathlib.MeasureTheory`. Both the CI command
and `--first-wave` replay all three sources.

The same checks cover `Mathlib.Analysis.Normed.Field.DivisionRing` and
`Mathlib.Analysis.Normed.Field.Basic`. The nonzero tactic registration records the exact
equivalences used by the compiled macro. Each subsequent invocation has its own evidence
obligations.

The 14 original migration targets now span 33 sources. The
[workflow](workflows/fidelity-ci.yml) selects 30 of them for strict replay.
`--first-wave` also includes `Mathlib.Algebra.Order.Field.Basic`,
`Mathlib.Order.Basic`, and `Mathlib.Order.Filter.Basic`.

For uniform convergence the gate replays
`Mathlib.Topology.UniformSpace.UniformConvergenceTopology` and its 13 imported
submodules. It checks the written family parameter against the structure and constructor
telescopes. The size function and its specification each replay their numeral under the
original local instances, including function-valued size dictionaries.

`FidelityTest.Topology.UniformConvergenceFamilies` checks the family indices of
`UniformOnFun` and `UniformConvergenceCLM`. It compares the empty family with the family
containing the whole space on `PUnit → ℕ` in both directions, with explicit topology and
uniformity arguments.

In `Fintype.Basic`, the finite sequence construction uses natural-number recursion.
The audit checks its two unfolding theorems against the original definition and the
one-step law for `WellFounded.Nat.fix`. The product projections retain their original
`instance_reducible` status. The checker verifies that status and the registered handler.

In `Functor.Basic`, the two `simps` commands generate three projection equations. The checker
compares their types, proofs and registrations with the checked constructor fields and the
projection table. The generated size function and its specification each contain a numeral.
They have separate occurrence keys and producer records even though both are anchored at
the structure name. A competing dictionary at either occurrence blocks acceptance.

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

CI also re-elaborates the uniform-convergence regression required by #271. For functions
from `PUnit` to `ℕ`, it checks continuity and uniform continuity from the whole family to the
empty family, and proves discontinuity in the reverse direction using both explicit topologies.
It checks both family-indexed carriers and the one-way comparison for continuous semilinear maps.

Replay one module or inspect the first wave from the repository root.

```sh
python3 -B scripts/priority_independence_audit.py --path Mathlib/Algebra/Algebra/Field.lean
python3 -B scripts/priority_independence_audit.py --first-wave --report-only
```

Each run writes its worklist and capture records under `.lake/priority-independence`.
`--report-only` exposes unresolved commands without approving them. The strict pilot uses the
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
six hours, and the tests and linters, fresh kernel checks, and portable cache
publisher each have their own two-hour limit. Each Lean runner removes unused
Android, .NET, and GHC installations to make room for Lean artifacts. A cold
build can still exhaust that runner's time, disk, or memory and fail CI.

The Mathlib job hands off `.lake/build` and `.lake/packages` by artifact ID
within the same workflow run. The compressed tar preserves executable
permissions and build traces. Each consumer requires up-to-date Mathlib
artifacts before proceeding. The handoff expires after three days. After
expiry, rerun all jobs to regenerate it.

The GitHub Actions build cache contains `.lake/build` and `.lake/packages`.
Keys include OS, architecture, the toolchain and dependency manifest, the
Lakefile, and the exact commit SHA. Restore prefers a matching Lakefile and
can reuse an earlier build with the same toolchain and manifest after a
Lakefile edit. Lake checks traces and rebuilds affected targets. Successful
`main` push builds save this cache, which is available to subsequent CI runs.
Cache quotas and eviction can make a run cold again.

After the build checks pass on a push to `KiringYJ/fidelitylib:main`,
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

## Preserved upstream automation and reconciliation

`upstream-workflows/` preserves the inherited workflows byte for byte as
inactive reference material. GitHub only discovers workflow YAML directly
under `.github/workflows/`; the archived bot, release, privileged PR, daily,
and reusable-build workflows are not executable entry points. Supporting
`.github/actions/` and upstream scripts remain in place for reference. Do not
call archived reusable workflows from an active workflow.

After merging an upstream release, review the workflow diff against the
`pre_merge_main` tip saved in the
[reconciliation procedure](../AGENTS.md#mathlib-baseline-reconciliation-workflow).
The merge commit's first parent identifies that tip for later reviews. Run
the inventory check and its tests before publication.

```shell
git diff "$pre_merge_main" main -- .github/workflows .github/upstream-workflows
python3 scripts/check_fidelity_workflows.py
python3 -B -m unittest discover -s scripts -p 'test_fidelity_*.py'
```

An upstream merge can add workflow files alongside the reviewed active ones.
Move inherited additions into the inactive snapshot, or explicitly review and
admit them and update the inventory. Complete that review locally before the
first push, which can trigger any newly active workflow.
