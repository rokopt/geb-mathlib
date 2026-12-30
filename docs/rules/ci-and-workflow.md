---
paths:
  - ".github/workflows/**"
  - "scripts/**"
---

# CI and workflow conventions

<!-- START doctoc generated TOC please keep comment here to allow auto update -->
<!-- DON'T EDIT THIS SECTION, INSTEAD RE-RUN doctoc TO UPDATE -->

- [Commit-message convention (mathlib-derived)](#commit-message-convention-mathlib-derived)
- [Pre-push checklist](#pre-push-checklist)
- [Verso manual build](#verso-manual-build)
- [Literate site build](#literate-site-build)
- [Loading modes](#loading-modes)
- [Certificates](#certificates)
- [Proof documents](#proof-documents)
- [Benchmarks](#benchmarks)
- [Releases](#releases)
- [Action pinning policy](#action-pinning-policy)

<!-- END doctoc generated TOC please keep comment here to allow auto update -->

Applies to GitHub Actions workflow files and scripts.

## Commit-message convention (mathlib-derived)

See `https://leanprover-community.github.io/contribute/commit.html`
for mathlib's full convention.

```text
<type>(<optional-scope>): <subject>

<body>

<footers>
```

Types: `feat | fix | doc | style | refactor | test | chore | perf | ci`.
Imperative present tense, no capital, no trailing period. Subject
at most 72 characters: `scripts/check-commit-msg.sh` rejects a
longer one, so the bound is enforced rather than advisory.

Documented footers: `Closes #123, #456`, `BREAKING CHANGE: ...`,
`- [ ] depends on: #XXXX`. Mathlib's published convention does not
include `Moves:` or `Deletions:`, so nor does ours.

## Pre-push checklist

The checklist is split by what a change touches. `scripts/pre-push.sh`
checks repository content: the Lean sources, the Verso manual and
literate site rendered from them (§ Verso manual build and
§ Literate site build), and the Markdown that the build system acts
on. `scripts/test-tooling.sh` runs the build system's own self-tests.
`scripts/pre-push-full.sh` runs `scripts/pre-push.sh` then
`scripts/test-tooling.sh`, and is the one to run for a change
touching the build system itself; content-only changes need
`scripts/pre-push.sh` alone. Each exits non-zero on any failure.
This summary groups what they run; consult the scripts for the
exact order.

`scripts/test-tooling.sh` discovers its tests by glob over
`scripts/tests/test-*.sh` and `scripts/hooks/tests/test-*.sh`, so a
new test script runs by virtue of existing. Several of those tests
drive `lake` against the live project, which is why
`pre-push-full.sh` runs `pre-push.sh` first: they need the built
tree and populated olean cache its `lake exe cache get` and
`lake build` steps leave behind. Running `test-tooling.sh` on its
own requires a prior `lake build`.

`scripts/pre-push.sh` runs the build and Lean linters:

- `lake exe cache get` populates the full mathlib olean cache
  (mirroring CI's `leanprover/lean-action`). The cache fetch is
  required because `lake build` alone fetches only the oleans the
  root library `Geb` imports; the `lake shake` step
  injects an arbitrary mathlib import and needs that module's
  olean present, which after a toolchain bump it otherwise would
  not be. The fetch runs only when `lean-toolchain` or
  `lake-manifest.json` differs from the copy recorded at the last
  fetch (`.lake/cache-get.stamp`), and holds a lock in the cache
  directory while it runs. Both guards follow from `cache get`
  unpacking each module whose local Lake `depHash` differs from the
  archive's: part of the dependency tree disagrees on that hash
  while the artifacts are identical, so an unguarded fetch
  overwrites a locally built tree that Lake rebuilds, and the cache
  directory is shared across jj workspaces while downloads use a
  fixed temporary name.
- `lake build`, `lake test`.
- `scripts/bootstrap.sh check`: the bootstrap's committed image and
  emitted Lean regenerate byte for byte, and the compiler built from
  the emitted Lean reproduces both (the manual's Bootstrap chapter,
  § Speed and a second host), each module of the programs' emitted Lean
  with the definitions of `bootstrap/accelerations` bound to the Lean
  functions run in their place (`scripts/accelerate.py`); the
  environment variable `GEB_ACCELERATION` selects another binding for
  an experiment (`shadow`, which runs both and compares them, or
  `none`), and the committed Lean is that of the variable unset; the
  committed images of the programs the developments of the internal
  language are about, the modules of `bootstrap/lean/GebMirror/Image/`,
  are those the committed image writes from their sources
  (§ Certificates); every
  source under `bootstrap/` is a
  fixed point of `geb-fmt --chains`, formatted with each sequence of
  bindings a `let*` and each of tests a `cond` (§ Modules), and, where
  the release pinned in `scripts/parinfer/` is installed, of both of
  parinfer's modes (§ Source documents and the formatter); and
  `geb-doc --check` accepts the comments of every manifest and of its
  program's sources (§ Documentation).
- `lake build GebTests`, then `lake build GebExperiments lf-canonical`
  (the experiments with Canonical, which call definitions of `Geb` and
  which no default target, test or CI job builds, so that this build is
  the one check that a change to those definitions leaves them
  compiling; where the solver's native library is absent, Lake fetches
  the release of Canonical that holds it), then
  `scripts/certificates.sh check` (the
  searches, in parallel; § Certificates), skipped while its inputs are
  those recorded at its last passing run
  (`.lake/certificates-check.stamp`), then
  `lake exe batteries/runLinter GebTests`, then
  `scripts/literate.sh build` (§ Literate site build), whose
  `lake lint` lints `Geb`, then
  `scripts/manual.sh build` (§ Verso manual build). The axiom
  env_linter (`GebMeta.detectNonstandardAxiom`) runs under every
  `batteries/runLinter` invocation (`Geb`, `GebTests` and
  `GebManual`), failing when a
  declaration depends on an axiom outside `{propext, Quot.sound}`,
  except that modules in `GebMeta.classicalAllowedModules`
  additionally permit `Classical.choice` (and only that).
- `scripts/shake.sh`, which CI also runs: `lake shake --add-public
  --keep-implied --keep-prefix --explain Geb GebTests`. A failing
  report passes
  `scripts/lib/shake-congr-eq.py` when each of its suggestions
  stems from a matcher congruence lemma (`match_n.congr_eq_k`)
  that `lake shake`, not recognising the name as reserved,
  attributes to a module outside the reported module's imports.

then the Markdown and project-rule checks:

- `scripts/lint-imports.sh` (the subtree import rules; see
  `docs/rules/upstream-eligible.md`).
- `scripts/check-commit-msg.sh` over the branch's commit subjects.
  This step, the branch diff behind the two checks below it, and
  the branch name `scripts/lake-update-warning.sh` reads come from
  whichever VCS the checkout uses, as `scripts/lib/vcs.sh` decides
  per `AGENTS.md` § Version control follows the checkout.
- `doctoc --dryrun --update-only .` (TOC freshness; skipped when
  `doctoc` is absent) and `markdownlint-cli2 '**/*.md'` (required:
  the run fails when it is absent).
- `scripts/check-md-links.sh` (every internal Markdown link target
  exists; see `docs/rules/markdown-writing.md` § Link conventions).
- `scripts/lake-update-warning.sh` (warns on a `lake-manifest.json`
  change outside a `bump/*` or `chore/bootstrap` branch).
- Docs-coverage reminder: Lean changes under an upstream-eligible
  subtree or `Geb/Prototypes/` without a `docs/index.md` change.

`scripts/test-tooling.sh` runs the script and hook self-tests. Each
exercises the tool named in its own filename against staged
fixtures:

- `scripts/tests/test-lint-imports.sh`,
  `scripts/tests/test-lake-shake.sh`,
  `scripts/tests/test-extract-pr.sh`,
  `scripts/tests/test-axiom-linter.sh`,
  `scripts/tests/test-lint-driver.sh`,
  `scripts/tests/test-check-md-links.sh`,
  `scripts/tests/test-check-commit-msg.sh`,
  `scripts/tests/test-eal.sh` (its tests of `scripts/eal/eal.py`
  skipped when the `z3-solver` Python package is absent),
  `scripts/tests/test-geb-compile.sh`,
  `scripts/tests/test-support.sh`,
  `scripts/tests/test-layers.sh`,
  `scripts/tests/test-holes.sh`,
  `scripts/tests/test-manifest.sh`,
  `scripts/tests/test-geb-doc.sh`,
  `scripts/tests/test-requests.sh`,
  `scripts/tests/test-polymorphic.sh`,
  `scripts/tests/test-release.sh`,
  `scripts/tests/test-accelerate.sh`.
- `scripts/tests/test-mathlib-bump-detect.sh`,
  `scripts/tests/test-jj-bump-detect.sh`,
  `scripts/tests/test-regenerate-integration.sh`,
  `scripts/tests/test-diff-against-main.sh`,
  `scripts/tests/test-vcs.sh`,
  `scripts/tests/test-dependency-patches.sh`.
- `scripts/hooks/tests/test-block-mutating-git.sh`.

The scripts report what the checks found and nothing else. Project
rules that bind the contributor rather than the tree, and the tool
invocations an agent is expected to make, live in the Markdown that
states them; restating either in build output addresses the reader
who runs the checklist as though they were its subject. The
docs-coverage notice above is the one printed line that does not
fail the run, because the check behind it is a heuristic over the
branch diff rather than a decision about the tree.

## Verso manual build

The manual (`lean_lib GebManual`, `lean_exe geb-manual`, sources
under `manual/`) builds only through `scripts/manual.sh build`:
`lake build verso/verso-literate`, `lake build GebManual`,
`lake exe batteries/runLinter GebManual`,
`lake exe geb-manual --output manual/_out`, in that order: build
precedes lint so a clean checkout lints built oleans, and the lint
runs the axiom linter over the manual
(`docs/rules/lean-coding.md` § Verso manual modules). A chapter that
includes a literate module runs `lake query +Mod:literate` in a
subprocess while it elaborates, which builds that module's literate
facet on demand. Preparing the shared `verso-literate` executable before
chapter elaboration prevents those independent Lake processes from linking
the same output concurrently. The generator step, like `doc-build.yml`'s doc-gen4
steps, runs with `--log-level=warning`: each links a dependency's C
sources (`leansqlite`'s bundled SQLite), whose compiler warnings Lake
logs, and replays on every later run, at its informational level, so
that a contributor does not take them for a warning in code of this
repository. Warnings and errors stay visible, and a Lean warning in
this repository is an error under `warningAsError`; the steps that
compile this repository's Lean run at the default level. CI runs the
script in `doc-build.yml`, for every
pull request and on a monthly schedule, and uploads the HTML as the
`geb-manual` artifact; `scripts/pre-push.sh` runs it locally.
`pages.yml` runs it on every push to `main` and deploys the HTML
to GitHub Pages at the site root, beside the literate site
(§ Literate site build).
The manual is outside `defaultTargets` and the test driver, so
`lake build` and `lake test` build no Verso;
`scripts/tests/test-lint-driver.sh` § 3 guards the workflow step.

## Literate site build

The literate site (the `Geb` library rendered by Verso's literate
pipeline) builds only through `scripts/literate.sh build`:
`lake build`, `lake lint`, `lake build :literateHtml`, in that order,
so a clean checkout lints built oleans. `literate.toml` scopes the
site to the library; without that scoping the package facet renders
and builds every library and executable of the package. Rendering the
site builds the literate facet of every module of the library, so
it is the check that each module is renderable, which
`docs/rules/lean-coding.md` § Literate modules requires of every new
one. CI runs the script in `doc-build.yml`, for every pull request,
and uploads the HTML as the `geb-literate` artifact, beside
`lake build Geb:docs` for the doc-gen4 reference;
`scripts/pre-push.sh` runs it locally, and `pages.yml` deploys it
to GitHub Pages under `literate/` beside the manual
(§ Verso manual build); that workflow is derived from the one
`lake exe verso setup-literate` generates, and its header says why
it is not that file. The rendering is outside `defaultTargets`, as
the manual is; the library itself is the `defaultTargets`,
so an ordinary `lake build` compiles it without Verso, which the
first Verso build compiles from source.
`scripts/tests/test-lint-driver.sh` § 3 guards the workflow step.

The build verbs of `scripts/manual.sh` and `scripts/literate.sh` first
apply each `scripts/patches/<package>/*.patch` to the checkout of that
dependency under `.lake/packages/` (`scripts/lib/dependency-patches.sh`).
A patch carries an upstream fix that the pinned revision lacks, its header
states the defect, and `TODO.md` § Triggers records when it is removed.
Application is idempotent, and a patch that no longer applies fails the
build. Lake keeps the patched checkout across builds, logging a warning
that the dependency has local changes.

The pre-push and document build scripts default `LEAN_NUM_THREADS` to four,
preserving an explicit setting. Roots other than `Geb` invoke
`batteries/runLinter` directly, because `lake lint` prepends its configured
`Geb` argument. The full checklist records that single `lake lint` run in a
temporary file and passes its path as `GEB_LINT_LOG` to the lint-driver
regression test. The test validates the recorded invocation and coverage;
when run standalone it executes `lake lint` itself.

A doc-gen4 build needs `DOCGEN_SRC=file` when it is run outside CI.
doc-gen4 resolves source links by running `git remote get-url origin` in the
package directory: a secondary `jj` workspace has no `.git` directory, and in
the colocated workspace the command succeeds but returns an `ssh://` URL,
which doc-gen4 does not accept, taking `git@host:org/repo.git` and
`https://host/org/repo` alone. The variable selects the source-link scheme
(`github`, `vscode` or `file`) and changes nothing else about the generated
pages, so a local measurement of page content is unaffected by it. CI's
checkout provides an `https` remote, so the workflows set nothing.

## Loading modes

The loading of the program whose agreement with Lean is proved, the
metalogic's, declared by the modules `scripts/bootstrap.sh` generates
under `bootstrap/lean/GebMirror/Metalogic/Load/`, is
checked in one of two modes, which the environment variable
`GEB_LOADING` selects (`Geb/Prototypes/Kernel/LoadCommand.lean`). In
the mode `proof`, the default, each definition's loading step, the fact
that the checker-evaluator gives the definition its mirror as its
denotation, is a theorem proved by the checker-evaluator's equation at
each node of the definition, which the kernel checks in minutes, and
the axiom linter permits no axiom of the loading. In the mode `native`
each step is an axiom declared after the compiled checker-evaluator has
loaded the program, and the linter permits the axioms of those modules
(`GebMeta.loadingAxiomModules`). Every workflow builds in the mode
`proof`; `scripts/pre-push.sh` and `scripts/pre-push-full.sh` take
`--loading=proof` or `--loading=native`. Lake does not track the
variable, so a module built in one mode is reused in the other: the
mode `proof` of `scripts/pre-push.sh` deletes the outputs of the modules
declaring the loading and of those depending on them unless its last
run, which it records in `.lake/loading.stamp`, was in the mode `proof`.
A build in the mode `native` outside that script leaves no record, and
a stale module it leaves in a later build depends on an axiom of the
loading, which the linter then rejects.

The modes apply to the steps the command `geb_load` declares in those
modules. The command `geb_program`
(`GebTests/Prototypes/ProgramCommand.lean`) proves each step it declares
itself, in either mode: the program the datatype language's soundness is
stated in is loaded so, from its image, in seconds
(`GebTests/Prototypes/FreeTopos/Certified/DatatypeLoad.lean`).

## Certificates

The developments the internal language proves about the bootstrap's
programs (the fundamental lemma of the evaluator, weakening, substitution,
the expansion of kernel forms and the lemmas of trees) are found by
searches for derivations, which take from seconds to minutes compiled, and are
committed as certificates, `bootstrap/certificates/*.cert`, as the
bootstrap's image is. A development reads the definitions of the program
it is about from the program's image, committed as a generated module of
`bootstrap/lean/GebMirror/Image/` holding the image's bytes in
hexadecimal, which `scripts/bootstrap.sh regen` writes from the
program's manifest and `scripts/bootstrap.sh check` compares with the
image of its sources: a development depends on its program and not on
the compiler that compiled it, so a change to a compiler's source under
which the program compiles to the image it compiled to rebuilds neither
the development's modules nor those checking its certificate, and
leaves the executable `geb-certify` unchanged. A certificate stores a
development's declarations,
each theorem with its certificate of the checker with a step of
conversion, as the table of the distinct nodes of their tree
(`GebTests/Prototypes/FreeTopos/Stored.lean`). In a certificate a
reduction whose derivation has more nodes than the provers' bound
(`Geb.FreeTopos.Internal.stepBound`) is the step that names it, which
the check computes again; no reduction of the stored developments
reaches the bound, so that their certificates hold derivations, which
the base checker checks. The modules of
`GebTests/Prototypes/FreeTopos/Certified/` read the certificates of
weakening, substitution, the expansion's identity, the lemmas of trees,
the fundamental lemma and the datatype language's soundness, and state
that each development proves its theorem in the program it is about, a
development that continues from others by checking it after their
statements and composing by validity
(`Geb/Prototypes/FreeTopos/Internal/Composition.lean`). The check is
decided by Lean's evaluator and
declared by the command `evaluation_axiom` as an axiom in either loading
mode, the kernel's reduction of a check of that size being out of reach.
The axiom linter
permits an axiom so declared only where the modules of
`GebMeta.evaluationAxiomModules` declare it, and `#print axioms` lists it
for every declaration that depends on it.

Each new datatype development includes a replay of its certificate in
`Certified/` against the theorems it continues from. The datatype
search reads its generated table with the base reader. When that reader
accepts the table, the replay supplies the proof check. When a table
requires conversion steps, the search decodes and checks it with the
conversion checker before writing it.

The developments of the datatype language's soundness are read from
their certificates in one module, `Certified/DatatypeDeclarations.lean`,
with the lists of the declarations each continues from. A module that
checks them imports it and no other check, the checks at structural
recursion one module to a development, so that Lake builds the checks at
the same time, `LEAN_NUM_THREADS` of them, each in a process of its own;
`Certified/DatatypeValid.lean` composes them by validity. A check holds
gigabytes of resident memory (the manual's chapter on the cost of
checking gives each), so where the environment variable
`GEB_EVALUATION_LOCK` names a file, the evaluations of `evaluation_axiom`
hold its exclusive lock and run one at a time, the processes of the
other modules waiting for it. `ci.yml` sets the variable for its build,
whose hosted runner's memory holds one check at a time; Lake does not
track the variable, which changes no module's output.

`scripts/certificates.sh regen` runs the searches, by the executable
`geb-certify`, and writes the certificates; `scripts/certificates.sh
check` writes them into a temporary directory and compares them with the
committed ones. A search may continue a development from the certificates
of the searches before it, which it reads from the directory it writes
into. Either command takes the names of searches to run, which
`scripts/certificates.sh searches` lists; `check` runs each search
named, or with none named every search, each in a process of its own,
`LEAN_NUM_THREADS` at a time, reading the committed certificates it
continues from, and with none named also checks that every committed
certificate is one a search writes. With none named the searches start
in the order of their times at the last passing check, the longest
first, which it records in `.lake/certificates-check.times`, a search
with no record starting before them; with no record they start as they
are listed. Where the environment variable
`GEB_CERTIFY` names a built `geb-certify`, the script runs it and builds
none. A change to a program a development is about is followed by
`scripts/bootstrap.sh regen`, which writes the program's image, and
then, as a change to a development's proofs is, by
`scripts/certificates.sh regen`.

A search's certificates are a function of the compiled code of
`geb-certify` and of the committed certificates it reads, so a search
that passed with the same executable and certificates is not run again.
`ci.yml` builds the executable in one job and runs `check` in one job to
a search, so that each runs within the hosted runners' limit on a job's
time; each job keys a passing run by the executable's SHA-256 and the
hash of the committed certificates and of `scripts/certificates.sh`,
records it in the GitHub cache, and runs `check` at a key with no
record. A record the GitHub cache evicts, after seven days without
access or by the repository's limit on its size, runs the search again,
and dispatching the workflow with its input `searches` runs every
search. `scripts/pre-push.sh` records the same inputs, the SHA-256 of
each, at its last passing run of `check`, and runs it where they differ.
The executable is built reproducibly and linked statically, so a change
that alters no compiled code leaves it, and so the key, unchanged.
Documentation compiles to no code, but an operation that panics reports
its source position, which is compiled into its message. The other
workflows check the committed certificates and do not search.

## Proof documents

The documents under `bootstrap/proofs/` state and prove developments in the
proof-source profile of `bootstrap/authoring.geb` (the manual's chapter
Writing a first Geb development), each against the program it names. A
development's search runs the prover written in Geb, compiled. The
datatype-soundness development takes hours. `scripts/tests/test-proof-scripts.sh`,
which `ci.yml` and `scripts/test-tooling.sh` run, proves and replays the
development of `tree-cases.proofs.geb` and exercises each form of the
profile on the example of `examples/authoring/`, and
`scripts/tests/test-proof-cache.sh`, which they run too, exercises the
cache from which `geb-author prove` and `geb-author check` resume a
development (`--cache DIRECTORY`), under an unchanged and a changed
program, and the transport of a certificate to a changed program
(`geb-author transport`), `scripts/tests/test-proof-typed.sh` the
statements over the datatype language, on the documents of `library/`,
`scripts/tests/test-proof-members.sh` the case analysis of a member
of a datatype, on `library/Members.proofs.geb`, and
`scripts/tests/test-proof-formulas.sh` the formula statements and the
logical scripts, on the example of `examples/authoring/`.
`scripts/proofs.sh` proves
and replays every development, each document that no other imports (a
root) with those it imports, side by side, or the roots it names;
`slow-checks.yml` runs it daily and on demand, one runner a root, since
side by side on one runner the roots exceed the six hours a
GitHub-hosted job may run. With `--cache DIRECTORY` the script proves
first each document of a root's development that has no cache in the
directory, imports before importers, its cache begun from the largest
cache of the documents it imports (`geb-author cache-path` names the
file), so that a run stopped partway keeps the documents it finished
and leaves no cache of the one it was proving, which the next run proves
again; `slow-checks.yml` keeps the directory between runs as an
artifact, which resumes a development longer than a job's limit over
several runs. Each such
document is proved as a stage (`geb-author prove --stage`), which
takes the cached derivations of theorems whose dependencies are
unchanged without checking them and replays no certificate, so that a
stage costs the search of the theorems its cache lacks. The root is
proved without the option, and its certificate is replayed in every
run, so a cache adds no trust. A change to `bootstrap/authoring.geb`,
to a tactic it composes, or
to a document or the program it is about, is followed by
`scripts/proofs.sh`.

## Benchmarks

Measurements of the prototypes' programs are the modules of the library
`GebBench`, run by `lake exe geb-bench`, each printing a table of its
timings; they are not tests, and neither `lake build` nor `lake test`
builds them. Lake has no command of its own for benchmarks, and an
executable runs its measurements anew each time, where a module's
elaboration is cached and replays the timings of the run that built it.
The executable is compiled, and each benchmark's measured computations
are not extracted as closed terms, so that they run when they are timed
rather than when the program starts. `slow-checks.yml` runs the
benchmarks daily and on demand, and the correctness facts a benchmark
observes are checked by the tests. A benchmark that reads its input
from files the environment names, such as the step-cost benchmark's
certificates written with the provers' bound at zero, runs only when
named. The executable reads the stored
certificates when it starts, which recurses deeper than the default
stack allows, so the workflow runs it with the stack limit raised to the
hard limit, as `scripts/certificates.sh` runs the generator.
`scripts/bench-bootstrap.sh` times the bootstrap's compilers, and
compares two builds, on demand.

## Releases

A tag `v*` runs `.github/workflows/release.yml`, which publishes a GitHub
release of the tools a client of Geb runs. On each platform of its
matrix, Linux on x86-64 and on Arm and macOS on Apple silicon, it runs
`scripts/release.sh package`, which builds the executables the editor
runs and writes an archive of them, stripped, with the shared library's
sources, the toolchain pin and the license, under one directory `geb/`
holding `geb-release.json`, which names the release's version, platform
and revision and the SHA-256 of each executable, and the archive's
SHA-256 sum beside it. A job on Linux packages the Geb and patched
Paredit editor extensions. The release holds the archives, their sums
and the extensions, its notes generated by GitHub from the merged pull
requests. A dispatch of the workflow builds the same assets as artifacts
of the run and publishes nothing.

A client pins a release by the sums of its archives and places it at
`geb/` by `examples/client/fetch-geb.sh`, where the editor's launcher
(`editors/vscode/tools.py`) runs its executables and builds nothing.
`scripts/tests/test-release.sh` checks the packaged archive locally.
After publication, the release workflow runs
`scripts/tests/client-acceptance.sh WORKDIR --release TAG` in VS Code
Insiders on a fresh clone of the template client. It fetches the
published archive and both VSIX files, follows an import into the
pinned library, and compares the editor's run with the client CI check.

## Action pinning policy

All third-party actions in `.github/workflows/*.yml` are pinned to
a specific commit SHA, with the SHA followed by a comment naming
the corresponding tag for human readers. Dependabot
(`.github/dependabot.yml`) opens a pull request bumping the SHA and
its tag comment when an action publishes a new release; review the
upstream release notes before merging.
