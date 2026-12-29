# Miscellaneous scripts for working on mathlib

This directory contains miscellaneous scripts that are useful for working on or with mathlib.
When adding a new script, please make sure to document it here, so other readers have a chance
to learn about it as well!

## Where does a new script belong?

A script belongs in [**`leanprover-community/mathlib-ci`**](https://github.com/leanprover-community/mathlib-ci)
if it is a CI automation script that interacts with GitHub (e.g. managing labels, posting
comments, triggering bots), runs from a trusted external checkout in CI, or requires access
to secrets. CI automation scripts have been moved there; workflows that use them execute
them from external checkouts (typically under `ci-tools/`).

A script belongs in **this directory** (`scripts/`) if it is a developer or maintainer tool
to be run locally, a code maintenance or analysis utility, a style linting tool, or a data
file used by the library's own linters.


## Current scripts and their purpose

**Repository analysis and reporting**
- `proof_status.py` builds the selected modules and writes a Markdown reference for
  their theorems to stdout. Run `python -B scripts/proof_status.py Mathlib.Data.Nat.Basic`
  from the repository root. Save the report there for relative source links.
  Add `--unconditional` to restrict the results or `--depends-on FULL.NAME` to find
  downstream theorems using a specific open result. Each invocation checks the current
  build. Regenerate saved reports after changing a proof. `Unproved` refers to the
  current library. Follow the source links for mathematical context and citations.
- `bench` is mathlib's benchmark suite. View its [README.md](bench/README.md) for more details.
- `user_activity_report.py`
  Generates a comprehensive report of all users with repository access and their last commit activity.
  Shows username, age of last commit, and access level, sorted by commit recency (most recent first).

  **Features:**
  - Fetches repository collaborators and organization members via GitHub API
  - Intelligent caching: user lists (24h TTL) and commit data (6h TTL) for performance
  - Access level filtering: `--admin` (admin users only), `--write` (write+ access)
  - Single user analysis: `--user USERNAME` for debugging specific users
  - Result limiting: `--limit N` for testing with smaller datasets
  - Inactive user cleanup: `--remove N` generates (but doesn't execute) gh commands
    to remove write access from non-admin users inactive for more than N days
  - Fallback to contributors API if collaborators access is restricted (`--contributors-only`)

  **Caching:** Results cached in `scripts/users_cache.json` and `scripts/commits_cache.json`
  (automatically added to .gitignore). Cache saved after each commit lookup to prevent data loss.

  **Requirements:** `gh` (GitHub CLI) installed and authenticated (`gh auth login`).

**Tools for manual maintenance**
- `fix_unused.py`
  Bulk processing of unused variable warnings, replacing them with `_`.
- `fix_deprecations.py`
  Automatically fixes deprecation warnings by replacing deprecated identifiers with their suggested
  replacements. Runs `lake build --no-build` to collect deprecation warnings, then applies
  minimal changes by verifying the deprecated term appears at the expected column position before
  replacement. Handles both fully-qualified names (e.g., `Fin.lt_iff_val_lt_val`) and unqualified
  names used within namespaces (e.g., `lt_iff_val_lt_val`). Only processes files that exist in the
  current repository. Safe to run multiple times; processes all warnings in a single pass.
  Usage: `python3 scripts/fix_deprecations.py`
- `add_deprecations.sh` is a text-based script that automatically adds deprecation statements.
  It assumes that the only difference between master and the current status of the PR consists
  of renames. More precisely, any change on a line that contains a declaration name
  and is not a rename, will likely confuse the script.
- `create_deprecated_modules.lean` defines the `#create_deprecated_modules` command that
  automatically generates the `deprecated_module` entries, gathering information from `git`.
  To check the script and inspect its suggestions, run from the repository root
  with Git history available:

  ```shell
  lake env lean scripts/create_deprecated_modules.lean
  ```

- `runSkimmer.sh` applies all interactive text suggestions generated within Mathlib (the
  `lean_lib`). `runSkimmer.sh --on tgt1 tgt2 ...` applies only to those lake targets (libraries,
  modules) within mathlib. If oleans for the refactored targets are already present, it will use them;
  else it will build any necessary oleans. This script may be copy-pasted to other repos with altered
  config variables, then set up with `runSkimmer.sh --init`. This sets up a minimal side package
  `SideSkimmer` which avoids the need for including `skimmer` as a dependency.
  See `runSkimmer.sh -h` and the bash module doc for more details.
  NOTE: the functionality exposed by this script is very experimental, and subject to change.
  Please report issues to Thomas Murrills on Zulip.
- `migrate_to_fork.py`
  Helps contributors migrate from having direct write access to the main repository
  to using a fork-based workflow. This comprehensive script automates the entire migration process:
  * Validates the current branch (prevents migration of system branches like master, nightly-testing)
  * Checks GitHub CLI installation/authentication with OS-specific installation instructions
  * Creates or syncs a fork of mathlib4 automatically
  * Sets up git remotes correctly (`upstream` for leanprover-community/mathlib4, `origin` for user's fork)
  * Detects already-completed migration steps and skips them for efficiency
  * Migrates the current branch to the fork with proper upstream tracking
  * Intelligently handles existing PRs (migrates main repo PRs to fork-based PRs, detects existing fork PRs)
  * Uses fast delete/re-add approach for remote operations to avoid slow branch tracking updates
  * Provides comprehensive status reporting and next steps guidance
  Run with `python3 scripts/migrate_to_fork.py` (interactive) or `python3 scripts/migrate_to_fork.py -y` (auto-accept).
  Requires GitHub CLI (`gh`) installed and authenticated. Safe to run multiple times.
- `githelper.py`
  The subcommand `githelper.py fix` helps contributors fix their git repository setup
  by step-by-step converting it from its current state to a well-defined target state.
  The target state mostly matches the state after of a freshly cloned fork (`gh repo clone <fork>`)
  and looks like this:

  - The remote `upstream` points to `leanprover-community/mathlib4`
  - The remote `origin` points to the contributor's own fork
  - The `gh` default repo points to `leanprover-community/mathlib4`
  - `master`s remote is `upstream` but its pushRemote is `origin`

  Other subcommands to automate git-related actions may be added in the future.

**Analyzing Mathlib's import structure**
- `proof_policy.py` runs `check_proof_status.lean` with full imports after the strict
  library builds. Run `lake env python3 -B scripts/proof_policy.py` for
  [proof admission](../.github/CI.md#proof-admission). `ProofPolicyFingerprint.lean`
  serializes statements, while `ProofPolicyAutomation.lean` and `ProofPolicyAesop.lean`
  check default rules. The driver runs `test_proof_policy_fingerprint.lean`,
  `test_proof_policy_automation.lean`, `test_proof_policy_aesop.lean` and
  `test_proof_policy_imports.lean` in separate environments.
- `review_proof_policy.py` compares the candidate policy with the trusted base in CI.
  `check_previous_declarations.lean` checks newly conditional names in the base build.
  `test_fidelity_proof_policy.py` exercises manifest comparison and approvals.
- `check_archive_imports.lean` follows imports from `Mathlib.lean` and every module under
  `Mathlib/`, including private imports and paths through other packages. It reports the
  import chain if it reaches `Archive` or cannot read a required header.
  Run `lake env lean --run scripts/check_archive_imports.lean` from the repository root.
- `test_archive_imports.py` tests the checker on temporary Lean projects with direct and
  transitive imports, permitted imports, missing sources and malformed headers.
  Run `lake env python3 -B scripts/test_archive_imports.py`.

- `unused_in_pole.sh` (followed by an optional `<target>`, defaulting to `Mathlib`)
  calls `lake exe pole --loc --to <target>` to compute the longest
  pole to a given target module, and then feeds this into
  `lake exe unused` to analyze transitively unused imports.
  Generates `unused.md` containing a markdown table showing the unused imports,
  and suggests `lake exe graph` commands to visualize the largest "rectangles" of unused imports.

- `topological_sort.py`
  Prints Mathlib modules in topological (import-DAG) order. By default leaves come last
  (roots first); use `--reverse` for leaves first. If filenames or module names are
  provided on stdin, outputs only those modules in topological order.
  Usage: `python3 scripts/topological_sort.py [--reverse]`

**Local migration checks**

Use `fidelity_dev.py` from a Git checkout with the pinned Lean toolchain and Lake dependencies.
On a cold checkout, seed the cache first as described below. A typical session is:

```sh
python scripts/fidelity_dev.py impact --base origin/main
python scripts/fidelity_dev.py check Mathlib.Order.SetAccumulate --limit 2
python scripts/fidelity_dev.py build --background
python scripts/fidelity_dev.py status
python scripts/fidelity_dev.py verify
```

- `impact` and `check` default to staged, unstaged and nonignored new sources relative to
  `HEAD`. Explicit dotted modules or repository-relative Lean paths select those sources
  alone. `fidelity_impact.py` uses Lean's header parser and the current import graph. It
  follows references to deleted modules, flags broad configuration changes, and suggests
  up to three consumers. Ranking favors direct imports, coverage of different changes
  and widely imported consumers. Automatic suggestions exclude the Mathlib umbrella
  and its importers. Use `impact --json` for the complete lists. Counts estimate possible
  impact. Lake traces determine actual rebuilds.
- `check` strictly builds selected modules, checks operator dependencies including private
  declarations, and runs applicable priority replays before building suggested consumers.
  It also runs focused environment and style lint. Use `--limit 0` to omit suggestions.
  A changed umbrella can itself require the whole library. Specify a smaller scope during
  iteration. Review proof reports, real consumers, and migration-specific negative scans
  separately. A focused pass cannot establish complete coverage.
- `build` runs `lake build --iofail` for the given modules or the default library.
  `verify` runs the full local sequence in `fidelity_checks.py`, including import roots,
  strict builds, operator audits, priority checks, tests, linters and Git whitespace checks.
  It stops on failure. A retry checks every step and reuses valid local evidence as described
  below. Use `python -B scripts/fidelity_dev.py verify --fresh` to ignore previous verification
  results and refresh them. This still lets Lake reuse build outputs.
  Hosted cache transport, scheduled fresh-kernel checks and the separate Actions workflows
  are outside this command. See [Fidelity CI](../.github/CI.md).
- `check`, `build` and `verify` support `--background`. A successful launch confirms startup.
  Use `status` for the outcome, recent diagnostics, remaining steps and log path. Add
  `--operation verify` to select the last verification or `--json` for machine-readable
  results. Lake can silently reuse cached targets. The log lists observed rebuilds and
  failures, and successful build steps confirm their requested targets. The helper allows
  one run per checkout. Avoid running a separate Lake build in the same workspace.
- Each run keeps a separate log in `.lake/fidelity-dev/` and replaces the latest status
  record for its operation. Match the run ID and targets, then require `state: passed`
  and `stale: false`. A run that finishes its steps with changed inputs returns exit code 2.
  Status reports the reason for stale evidence, including incompatible older snapshots.
- Snapshots compare working file bytes, tracked membership, nonignored new files, selected
  Lean environment variables and the requested scope. For an automatic `check`, changing
  the paths selected relative to `--base` can also invalidate the run. JSON records the
  HEAD and index digest separately in `git_start`, `git_end` and `git_current`. Staging a
  tracked edit without changing its contents or scope preserves the result.
- The root files `AGENTS.md`, `AI_AGENT_GUIDE.md`, `CHANGELOG.md`, `FORK_DESIGN.md` and
  `SOURCES.md` can change independently of the Lean checks. README files and nested
  documentation remain inputs. Before confirming a completed `verify`, the helper reruns
  both staged and unstaged Git whitespace checks, including on those root documents.
  Snapshots cannot detect transient edits reverted between reads or every environment change.
  Keep ignored build outputs and dependencies stable during a run. Rerun affected checks on stable
  final inputs. Status never authorizes skipping checks.

**Local verification reuse**

`fidelity_reuse.py` manages checkout-local evidence under `.lake/fidelity-dev/reuse`.
Only local `verify` uses it. CI, focused checks and standalone audits keep fresh execution.
Git checks, workflow policy, import generation, strict Lake builds, `lake test` and source style
remain live. Lake decides which build outputs to refresh. The JSON status reports elapsed
`seconds` by step and `reused` maps whole-step hits to their originating run IDs.

- Tool and priority tests, the uniform-convergence check and environment lint can reuse
  successful results. Keys bind the command, compiler and library files, configuration,
  scripts, dependency checkouts, relevant environment and declared module inputs. Update
  `STEP_MODULES` when a test suite starts loading additional Lean modules. Lake setup files
  identify transitive imports. Keys cover source and compiled bytes including private parts.
  Missing module evidence forces fresh work. External Lean search paths disable reuse.
- Companion operator audits rediscover the current modules and check a separate receipt for
  each one. A changed module or dependency invalidates the affected reports. The current
  coverage manifest lists the exact targets, report hashes and reuse decisions. Old log
  files outside that manifest do not establish coverage.
- Priority replay always checks the live inventory. Unchanged targets can reuse native
  reports from `.lake/priority-independence` after checking their hashes, handoffs and input
  fingerprints. The log identifies each reused report. Strict certification still runs the
  gate and diagnostic results cannot certify a source.
- Results become reusable after a stable final input check, including completed steps before
  a later failure. A failed step, interrupted refresh or stale run publishes no new pass for
  the affected step. Treat local evidence as trusted workspace data. Never import it from
  another checkout or use it as hosted CI evidence.

`test_fidelity_reuse.py`, `test_fidelity_operator_modules.py` and `test_fidelity_replay_cache.py`
cover invalidation, module isolation and replay evidence in the offline suite.

`test_fidelity_dev.py`, `test_fidelity_impact.py` and `test_fidelity_checks.py` exercise the
runner, dependency planning and check selection. Run them with the offline tool suite:
`python -B -m unittest discover -s scripts -p 'test_fidelity_*.py'`.

**Build cache tools**
- `fidelity_main_cache.py` seeds the local Mathlib cache with a compatible snapshot from a
  successful `main` push in the Fidelity CI workflow, then runs Lake's usual cache fetch.
  Run `python3 scripts/fidelity_main_cache.py` with an authenticated `gh` CLI. Optional module
  names or paths are passed to Lake's cache fetch. The CI workflow uses `--artifact-name` to print
  the snapshot name derived from the Lakefile, Lean toolchain, and dependency manifest.
  See the [CI cache documentation](../.github/CI.md#caches-and-hosted-runner-limits).
- `test_fidelity_main_cache.py` checks snapshot naming, selection, local reuse, and archive
  validation with mocked GitHub requests and temporary caches. Run the tests offline with
  `python3 -B -m unittest discover -s scripts -p test_fidelity_main_cache.py`.

**CI debugging tools**
- `check_fidelity_workflows.py`
  Rejects active GitHub workflows outside the reviewed fork inventory and missing required workflows.
  Run it before publishing an upstream reconciliation, since a newly introduced upstream workflow
  could otherwise trigger on that same push. Follow the
  [workflow review procedure](../.github/CI.md#workflow-review-during-reconciliation).
  `test_fidelity_workflows.py` tests this boundary with isolated temporary repositories:
  `python3 -B -m unittest discover -s scripts -p test_fidelity_workflows.py`.
- `fidelity_build_annotations.py`
  Run `python3 scripts/fidelity_build_annotations.py lake build --iofail` in GitHub Actions
  to stream the build log and preserve the command's exit status. If the build fails, the
  wrapper turns Lean diagnostics with source locations into annotations on the affected files.
  It disables workflow command processing while streaming the raw log.
  `test_fidelity_build_annotations.py` checks diagnostic parsing, escaping, output limits,
  and exit status propagation. Run the tests with
  `python3 -B -m unittest discover -s scripts -p test_fidelity_build_annotations.py`.
- `find-ci-errors.sh`
  Searches through recent failed CI workflow runs to find open PRs whose current CI
  contains a specific error string. Useful for diagnosing widespread CI issues affecting
  multiple PRs (e.g., infrastructure problems, toolchain bugs).

  **Usage:**
  ```bash
  # Find all PRs currently failing with a specific error
  ./scripts/find-ci-errors.sh "Error parsing args: cannot parse arguments"

  # Find PRs and automatically add please-merge-master label to trigger rebuilds
  ./scripts/find-ci-errors.sh --please-merge-master "cannot parse arguments"
  ```

  **Options:**
  - `--please-merge-master`: Adds the `please-merge-master` label to all matching PRs,
    except those with the `merge-conflict` label.

  **Notes:**
  - Downloads CI logs to `/tmp/gh-run-*.log` (cached to avoid re-downloading)
  - Checks up to 200 recent failed runs
  - Only reports PRs whose current CI status is failing (ignores PRs fixed by retries)

  **Requirements:** `gh` (GitHub CLI) installed and authenticated, `jq` for JSON parsing.

**Backward-compatibility `set_option` migration tools**

These scripts help with testing Lean PRs that change backward-compatibility option
behaviour. They share a common DAG traversal library that parallelises work in import-graph order.

***Using these scripts in a downstream project.***  Each script depends on sibling
files in the same directory.  Minimally:

1. Copy the script you want plus `dag_traversal.py` and `set_option_utils.py` into
   a `scripts/` directory in your project.  `fix_nonlocal_set_option.py` additionally
   requires `add_module_set_option.py` and `rm_module_set_option.py`.
2. From the project root, run e.g. `python3 scripts/rm_set_option.py --dry-run --option <name>`.
3. If you see "warning: no .lean files found", pass `--directories <your-source-dir>`
   (e.g. `--directories FLT`).
4. If you have a `lakefile.toml` and have configured the option in `leanOptions`,
   remove the entry manually — these scripts only edit `lakefile.lean`.

Module-name derivation assumes a Mathlib-style layout where `Foo/Bar.lean` corresponds
to module `Foo.Bar` (no `srcDir` indirection).

- `dag_traversal.py`
  Reusable parallel DAG traversal for Lean import graphs. Parses the import DAG from `.lean`
  source files and parallelises an action over a forward or backward traversal. Each module is
  submitted to the thread pool the moment its last in-DAG dependency finishes.

  **Library usage:**
  ```python
  from dag_traversal import DAG, traverse_dag

  dag = DAG.from_directories(Path("."))
  results = traverse_dag(dag, my_action, direction="forward", stop_on_failure=True)
  ```

  **CLI usage:**
  ```bash
  scripts/dag_traversal.py --forward 'lake build {}'       # {} = file path
  scripts/dag_traversal.py --backward --module 'echo {}'   # {} = module name
  scripts/dag_traversal.py --forward -j4 'my_script {}'
  ```

- `set_option_utils.py`
  Shared configuration for `add_set_option.py` and `rm_set_option.py`. Contains the list of
  managed options (`backward.isDefEq.respectTransparency`, `backward.whnf.reducibleClassField`)
  and helpers for generating `set_option` lines and regex patterns.

- `add_set_option.py`
  Adds `set_option ... false in` before declarations that fail to build. Traverses the DAG
  **forward** (roots first) so each module is only built after all its imports are clean. For
  each error, finds the enclosing declaration and tries candidate option combinations
  (most-recently-successful first, then each single option, then all together).
  Usage: `python3 scripts/add_set_option.py [--option NAME] [--max-workers N] [--timeout N] [--files FILE ...]`

- `rm_set_option.py`
  Removes unnecessary `set_option ... false in` lines. Only targets lines without a trailing
  comment; lines like `set_option ... false in -- reason` are left untouched. Traverses the DAG
  **backward** (leaves first) so removing an option from an upstream file doesn't invalidate
  cached builds of downstream files. Tries removing all occurrences at once; if that fails,
  falls back to one-at-a-time removal.
  Usage: `python3 scripts/rm_set_option.py [--option NAME] [--dry-run] [--max-workers N] [--files FILE ...] [--resume]`

- `add_module_set_option.py`, `rm_module_set_option.py`
  File-level variants of `add_set_option.py` / `rm_set_option.py`: they insert or remove a
  `set_option ...` at the top of the file rather than scoped to individual declarations.
  Both accept `--directories <root>` for downstream projects whose source files aren't
  directly under the project root.

- `fix_nonlocal_set_option.py`
  Helper that bisects the import DAG to find the upstream file whose missing
  `set_option ...` is causing a downstream failure — useful when the direct fix is in a
  different module than the one reporting the error.  Accepts `--directories <root>` for
  downstream projects.

- `fix_unused_simp_args.py`
  Parses `lake build` warnings of the form `This simp argument is unused: X` and removes `X`
  from the corresponding `simp`/`simp only` call. For `← X` arguments it rewrites to `- X`
  instead, because the `←` form has side effects on the simp set even when the rewrite itself
  is unused.
  Usage: `lake build 2>&1 | scripts/fix_unused_simp_args.py`

- `fix_long_lines.py`
  Breaks a too-long line at the last comma before column 100 and indents the continuation.
  Takes `path:line` pairs as arguments; intended as a follow-up to scripts that rewrite simp
  lists (which occasionally leave lines over the 100-char limit).
  Usage: `scripts/fix_long_lines.py path:line ...`

**CI workflow**
- `lake-build-with-retry.sh`
  Runs `lake build` on a target until `lake build --no-build` succeeds. Used in the main build workflows.
- `lake-build-wrapper.py`
  A wrapper script for `lake build` which collapses normal build into log groups and saves a build summary JSON file. See file for usage.
- `mk_all.lean`
  run via `lake exe mk_all`, regenerates the import-only files
  `Mathlib.lean`, `Mathlib/Tactic.lean`, `Archive.lean` and `Counterexamples.lean`
- `lint-style.lean`, `lint-style.py`, `test_lint_style.py`, `print-style-errors.sh`
  style linters, written in Python and Lean, with Python regression tests. Run the linters via
  `lake exe lint-style`.
  Medium-term, the Python linter and shell wrapper should be rewritten and incorporated in
  `lint-style.lean`.
- `operator_fidelity_source_inventory.py`
  lists source references to retired operators with their file and line numbers.
  Run `python scripts/operator_fidelity_source_inventory.py` from the repository root.
  The elaborated operator audit classifies the mathematical and proof dependencies.
- `operator_fidelity_packages.py` and `operator-fidelity-module.lean`
  run the semantic and proof audits for Archive, Counterexamples, MathlibTest,
  and FidelityTest. Run `python -B scripts/operator_fidelity_packages.py` after building those
  targets. Use `--jobs N` to limit concurrent processes. The default uses at most six locally
  and two in CI. Reports and `coverage.json` live under `.lake/operator-fidelity-packages`.
  To build and audit one module, run
  `lake build --iofail +MathlibTest.Attribute.ToAdditive.Basic:operatorFidelity`.
  This fresh check writes its proof report to `.lake/build/operator-fidelity/<module>.log`.
- `operator_fidelity_paths.py` traces callers and syntactic dependency paths to retired
  operators in compiled declarations. See [Tracing all callers](../.github/CI.md#tracing-all-callers)
  for export and query examples. `test_fidelity_operator_paths.py` checks caller attribution
  and path coverage on small dependency graphs.
- `priority_independence_inventory.lean`
  enumerates tracked Lean inputs and their Lake or standalone invocation contexts.
  Run `python3 -B scripts/priority_independence_audit.py --inventory-only`.
- `priority_independence_capture.lean`, `test_priority_independence_capture.py`
  replay a source file with its Lake setup and record the commands and generated outputs.
  Tests join native rational-cast dispatches, typed alternatives and diagnostics at the
  written ascription. Postponement receipts retain the original instance hole and the
  source arguments that fixed its input types.
- `priority_independence_audit.py`
  runs the source replay and checks the collected evidence. CI uses
  [separate scopes](../.github/CI.md#replay-scope-and-outstanding-coverage)
  for strict verification (`--certified`) and diagnostics (`--in-progress --report-only`).
  Run
  `python3 -B scripts/priority_independence_audit.py --first-wave --report-only`
  to inspect the first migration wave. Omit `--report-only` to require complete evidence for
  the selected paths. Both the source and the collector use their own warm Lake setup.
  A nested package needs its pinned dependencies and compiled imports in its owning workspace.
  Each run writes its records under `.lake/priority-independence`.
- `test_priority_independence_invocations.py` verifies the native setup of nested packages and
  standalone scripts, including module identity, pinned imports and stale-artifact rejection.
- `priority_independence_gate.py`, `test_priority_independence_gate.py`
  match a worklist and source-command inventory against audit verdicts and current input
  fingerprints. Run the gate regressions with
  `python3 -B -m unittest discover -s scripts -p 'test_priority_independence_gate.py'`.
- `check_title_labels.lean` verifies that a (non-WIP, non-draft) PR has a well-formed title.
  In the future, it may also check that a feature PR has a topic label.
- `lint-bib.sh`
  normalize the BibTeX file `docs/references.bib` using `bibtool`.
- `yaml_check.py`, `check-yaml.lean`
  Sanity checks for `undergrad.yaml`, `overview.yaml`, `100.yaml` and `1000.yaml`.
- `export_crossrefs.lean`
  Exports a JSON dictionary of every declaration tagged with `@[wikidata]`, `@[stacks]`,
  `@[kerodon]`, `@[lmfdb]`, or `@[dlmf]` (declaration name, source file, line number, and the cross-reference ids).
  It runs as a Lean command over the fully-imported `Mathlib` environment (like `#stacks_tags`),
  so it is invoked with `lake env lean scripts/export_crossrefs.lean` rather than `lake exe`.
  The output path defaults to `crossrefs.json` (override with `CROSSREFS_OUT`); the embedded
  mathlib commit SHA is read from `CROSSREFS_COMMIT`. The
  [`export_crossrefs.yml`](../.github/workflows/export_crossrefs.yml) workflow runs this after every
  successful master build and publishes the result to the
  [`crossref-exports`](https://github.com/leanprover-community/crossref-exports) repository
  (committing only when the entries actually change).
- `autolabel.lean` is the Lean script in charge of automatically adding a `t-`label on eligible PRs.
  Autolabelling is inferred by which directories the current PR modifies.
- `auto_commit.sh` runs a command and creates a commit with the result. The commit message format
  `x scripts/auto_commit.sh <command>` enables a rebase workflow: during interactive rebase,
  you can convert `pick abc # x scripts/auto_commit.sh cmd` to `x scripts/auto_commit.sh cmd`
  (by deleting the "pick abc # " prefix), and git will re-run the command via exec.
  Example: `scripts/auto_commit.sh lake exe mk_all`
- `parse_shake_output.py` parses the captured output of `lake shake` and reports the number of
  files changed and imports added/removed. Used by the `shake` workflow to populate the PR body
  and Zulip notification. Counts are printed to stdout and, if a second argument is given
  (typically `$GITHUB_OUTPUT`), appended there as `changed_files=`, `added=`, `removed=`.
  Usage: `scripts/parse_shake_output.py <shake-output.txt> [$GITHUB_OUTPUT]`

**Nightly testing**
- `nightly-testing-checklist.lean` reports and fixes the state of `nightly-testing` branches
  at Batteries and Mathlib. Run via `lake exe nightly-testing-checklist`.

  **What it checks:**
  - Whether each repo's toolchain matches the latest lean4 nightly
  - Whether upstream dependencies (e.g. Batteries in Mathlib) are up to date
  - CI status, with inline display of failing jobs and Lean error messages

  **What it can fix:**
  - Bumps stale `lean-toolchain` files
  - Runs `lake update` for stale upstream dependencies
  - Removes duplicate declarations ("has already been declared" errors) using Lean's parser
    to identify command boundaries

  **Flags:**
  - `--watch`: wait for in-progress CI runs to complete (wakes on first job failure)
  - `--fix`: commit and push fixes (default is dry-run: generate `.patch` files)
  - `--no-clone`: report only, don't clone repos to `/tmp`
  - `--no-build`: clone and update deps, but don't build or fix errors

- `find_command_range.lean` is a helper used by `nightly-testing-checklist.lean`.
  Given a file and position, it uses Lean's parser to find the byte range of the enclosing
  top-level command (including preceding attributes and doc comments). It is copied to
  cloned repos at runtime and executed via `lake env lean --run`.

**Managing downstream repos**
- `downstream_repos.yml` contains basic information about significant downstream repositories.
- `downstream-tags.py` is a script to check whether a given tag exists on the downstream
  repositories listed in `downstream_repos.yml`.
- `extract-unique-nonascii.lean` is used for updating the list of non-ascii characters in
  `Mathlib/Tactic/Linter/TextBased/UnicodeLinter.lean`
  which have an abbreviation provided by the Lean VSCode extension.
- `downstream_dashboard.py` inspects the CI infrastructure of each repository in
  `downstream_repos.yml` and makes actionable suggestions for improvement or automation.

**Version tag verification**
- `verify_version_tags.py` verifies that Mathlib version tags are correctly published across git, GitHub, elan toolchains, and build cache.

**Data files with linter exceptions**
- `nolints.json` contains exceptions for all `env_linter`s in mathlib.
  For permanent and deliberate exceptions, add a `@[nolint lintername]` in the .lean file instead.
- `nolints_prime_decls.txt` contains temporary exceptions for the `docPrime` linter

Both of these files should tend to zero over time;
please do not add new entries to these files. PRs removing (the need for) entries are welcome.

**Grind tactic analysis**
- `grind_unused_lemmas.sh` `[N] [logfile]`
  Builds Mathlib with `set_option grind.unusedLemmaThreshold N` (default 10) and reports
  E-matching lemmas that are activated N+ times but do not appear in the final proof term.
  Outputs `grind-unused-lemmas.md` with a table of lemmas ranked by how many files they
  appear as unused in. If a logfile is given, skips the build and processes that log instead.
  Requires a Lean toolchain with `grind.unusedLemmaThreshold` support
  (leanprover/lean4#12805 or later).

**API surrounding CI**
- `check_title_labels.lean` is used to check whether a PR title follows our [commit style conventions](https://leanprover-community.github.io/contribute/commit.html).

**Docker images**
- `docker_build.sh` builds the `lean4`, `gitpod4`, and `gitpod4-blueprint` Docker images.
  These are used by some CI workflows, as well as places such as Gitpod.
- `docker_push.sh` first runs `docker_build.sh`, and then pushes the images to Docker Hub,
  appropriately tagged with the date on which the images were built.
  This should be re-run after breaking changes to `elan`, so that CI and Gitpod have access to
  updated versions of `elan`.
